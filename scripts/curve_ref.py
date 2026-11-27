"""Independent reference for the ConDiS demo curve and the private code proof.

The Lean test suite (VeriDiscloseTestsMain.lean) pins several values to the output of this
script: the generator G, the Pedersen point H, the Recovery Credential point and number, and one
deterministic proof. Nothing here is imported from the Lean code; it follows the definitions in
VeriDisclose/Exec/Backend.lean.

Curve: y^2 = x^3 + x over F_p, subgroup of prime order q = 2^255 + 95.
Statement of a private code: the point Y = (a2*w^2 + a1*w + a0)*G.

Run: python3 scripts/curve_ref.py
"""
import hashlib, struct, sys

q = (1 << 255) + 95
cof = 4 * ((1 << 255) + 111)
p = cof * q - 1
assert p % 4 == 3

def is_prime(n, rounds=24):
    import random
    if n < 2: return False
    for s in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29):
        if n % s == 0: return n == s
    d, r = n - 1, 0
    while d % 2 == 0: d //= 2; r += 1
    rnd = random.Random(7)
    for _ in range(rounds):
        a = rnd.randrange(2, n - 1)
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(r - 1):
            x = x * x % n
            if x == n - 1: break
        else:
            return False
    return True

INF = None
def on_curve(P):
    if P is INF: return True
    x, y = P
    return 0 <= x < p and 0 <= y < p and (y * y - (x * x * x + x)) % p == 0
def neg(P):
    return INF if P is INF else (P[0], (-P[1]) % p)
def add(P, Q):
    if P is INF: return Q
    if Q is INF: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return INF
        lam = (3 * x1 * x1 + 1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)
def mul(k, P):
    R = INF
    while k > 0:
        if k & 1: R = add(R, P)
        P = add(P, P)
        k >>= 1
    return R
def sub(P, Q): return add(P, neg(Q))

def sha(b): return hashlib.sha256(b).digest()
def mgf1(seed, n):
    out = b''
    for c in range((n + 31) // 32):
        out += sha(seed + struct.pack('>I', c))
    return out[:n]

def gen():
    x0 = 2
    y0 = pow((x0 ** 3 + x0) % p, (p + 1) // 4, p)
    assert on_curve((x0, y0))
    return mul(cof, (x0, y0))

def hash_to_curve(seed):
    for ctr in range(64):
        x = int.from_bytes(mgf1(seed + struct.pack('>I', ctr), 65), 'big') % p
        rhs = (x * x * x + x) % p
        if rhs != 0 and pow(rhs, (p - 1) // 2, p) == 1:
            y = pow(rhs, (p + 1) // 4, p)
            pt = mul(cof, (x, y))
            if pt is not INF: return pt
    return gen()

G = gen()
H = hash_to_curve(b'VeriDisclose.PedersenH.v1|')

def to_bytes(P):
    if P is INF: return b'\x00'
    return b'\x01' + P[0].to_bytes(65, 'big') + P[1].to_bytes(65, 'big')
def to_nat(P): return int.from_bytes(to_bytes(P), 'big')
def of_nat(n):
    if n >> 1040 != 1: return None
    x = (n >> 520) & ((1 << 520) - 1); y = n & ((1 << 520) - 1)
    P = (x, y)
    if not on_curve(P) or mul(q, P) is not INF: return None
    return P

def code_scalar_v2(a2, a1, a0, code):
    seed = ('ConDiS.PrivateCode.v2|%d|%d|%d|' % (a2, a1, a0) + code).encode()
    return 1 + int.from_bytes(mgf1(seed, 48), 'big') % (q - 1)
def poly(a2, a1, a0, w): return (a2 * w * w + a1 * w + a0) % q
def statement(a2, a1, a0, w): return mul(poly(a2, a1, a0, w), G)

def challenge(a2, a1, a0, Y, C, A1, A2):
    tr = ('VeriDisclose.FS.PolyWitness.v3|%d|%d|%d|' % (a2, a1, a0)).encode() + \
         to_bytes(Y) + to_bytes(C) + to_bytes(A1) + to_bytes(A2)
    return int.from_bytes(mgf1(tr, 48), 'big') % q
def prove(a2, a1, a0, Y, w, r, kw, kr, ka):
    C = add(mul(w, G), mul(r, H))
    A1 = add(mul(kw, G), mul(kr, H))
    A2 = add(mul(kw, mul(a2, C)), mul(ka, H))
    e = challenge(a2, a1, a0, Y, C, A1, A2)
    return (C, A1, A2, (kw + e * w) % q, (kr + e * r) % q, (ka - e * r * (a2 * w + a1)) % q)
def in_sub(P): return on_curve(P) and mul(q, P) is INF
def verify(a2, a1, a0, y_nat, pi):
    C, A1, A2, zw, zr, za = pi
    Y = of_nat(y_nat)
    if Y is None: return False
    if not (a2 < q and a1 < q and a0 < q) or (a2 == 0 and a1 == 0): return False
    if not (in_sub(C) and in_sub(A1) and in_sub(A2)): return False
    if not (zw < q and zr < q and za < q): return False
    e = challenge(a2, a1, a0, Y, C, A1, A2)
    ok1 = add(mul(zw, G), mul(zr, H)) == add(A1, mul(e, C))
    tgt = sub(sub(Y, mul(a0, G)), mul(a1, C))
    ok2 = add(mul(zw, mul(a2, C)), mul(za, H)) == add(A2, mul(e, tgt))
    return ok1 and ok2

if __name__ == '__main__':
    def hx(P): return to_bytes(P).hex()
    print('p prime:', is_prime(p), ' q prime:', is_prime(q), ' p bits:', p.bit_length())
    print('G in subgroup:', in_sub(G), ' H in subgroup:', in_sub(H), ' H != G:', H != G)
    print('G bytes:', hx(G))
    print('H bytes:', hx(H))

    # Recovery Credential: coefficients (1, 97, 1337), public demo code "tulip-harbor-42".
    w_rec = code_scalar_v2(1, 97, 1337, 'tulip-harbor-42')
    Y_rec = statement(1, 97, 1337, w_rec)
    assert of_nat(to_nat(Y_rec)) == Y_rec and of_nat(to_nat(G)) == G
    print('Recovery Credential w:', w_rec)
    print('Recovery Credential Y bytes:', hx(Y_rec))

    # One deterministic proof: w = 84729, blinding scalars 11, 22, 33, 44.
    w = 84729
    Y = statement(1, 97, 1337, w)
    pi = prove(1, 97, 1337, Y, w, 11, 22, 33, 44)
    assert verify(1, 97, 1337, to_nat(Y), pi)
    print('proof Y bytes:', hx(Y))
    print('proof C_w bytes:', hx(pi[0]))
    print('proof zW:', pi[3])
    print('proof zR:', pi[4])
    print('proof zAlpha:', pi[5])

    # The mutations the Lean tests reject are rejected here too.
    C, A1, A2, zw, zr, za = pi
    T2 = (0, 0)  # a point of order 2
    yN = to_nat(Y)
    rejected = [
        verify(2, 97, 1337, yN, pi), verify(1, 98, 1337, yN, pi), verify(1, 97, 1338, yN, pi),
        verify(1 + q, 97, 1337, yN, pi),
        verify(1, 97, 1337, to_nat(statement(1, 97, 1337, w + 1)), pi),
        verify(1, 97, 1338, to_nat(add(Y, G)), pi),
        verify(1, 97, 1337, to_nat(neg(Y)), pi),
        verify(1, 97, 1337, to_nat(add(Y, T2)), pi),
        verify(1, 97, 1337, yN, (C, A1, A2, (zw + 1) % q, zr, za)),
        verify(1, 97, 1337, yN, (C, A1, A2, zw, (zr + 1) % q, za)),
        verify(1, 97, 1337, yN, (C, A1, A2, zw, zr, (za + 1) % q)),
        verify(1, 97, 1337, yN, (C, A1, A2, zw + q, zr, za)),
        verify(1, 97, 1337, yN, (add(C, G), A1, A2, zw, zr, za)),
        verify(1, 97, 1337, yN, (C, add(A1, G), A2, zw, zr, za)),
        verify(1, 97, 1337, yN, (C, A1, add(A2, G), zw, zr, za)),
        verify(1, 97, 1337, yN, prove(1, 97, 1337, Y, w + 1, 11, 22, 33, 44)),
        verify(0, 0, 1337, to_nat(mul(1337, G)), prove(0, 0, 1337, mul(1337, G), 5, 11, 22, 33, 44)),
    ]
    assert not any(rejected)
    w_conj = (q - 97 - w) % q
    assert verify(1, 97, 1337, yN, prove(1, 97, 1337, Y, w_conj, 11, 22, 33, 44))
    print('mutations rejected:', len(rejected), ' conjugate root accepted: True')

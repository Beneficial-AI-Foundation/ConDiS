/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

module

/-!
# Disclosure Policy Syntax

Abstract syntax for conditional secret disclosure policies over real-world oracle events,
together with the target Negation Normal Form (`MonotonePolicy`) used by the linear
secret-sharing compiler.

- `EventAtom`: an atomic real-world proposition identified by a trusted source `oracleId`,
  a canonical `topic` string, and an optional expiration `deadline`.
- `SignedLit`: an explicit boolean outcome `(atom, expected)` attested by `atom.oracleId`.
- `Policy`: surface Boolean and `k`-of-`n` threshold formulas including negation (`not`).
- `MonotonePolicy`: negation-free monotone formulas over `SignedLit` leaves.
-/

@[expose] public section

namespace ConDiS

/-- Identifier of a trusted real-world data source (oracle public-key alias). -/
abbrev OracleId : Type := String

/-- Reserved identifier of the dedicated Time Beacon entity (`pk_time`). -/
def timeBeaconId : OracleId := "time_beacon"

/-- Reserved identifier of the Stateless zkSNARK Verifier Bridge entity (`pk_zk`, private `w`). -/
def zkVerifierId : OracleId := "zk_verifier"

/-- Reserved identifier of the Stateless Public-Witness Verifier entity (`pk_pub`, revealed `w`). -/
def pubWitnessId : OracleId := "pub_witness_verifier"

/-- Reserved identifier of the Stateless Relative-Time Verifier entity (`pk_rel`). -/
def relTimeId : OracleId := "rel_time_verifier"

/-- Reserved identifier of the Append-Only Ledger Timestamp / Inclusion Log (`pk_log`). -/
def logAuthorityId : OracleId := "timestamp_log"

/-- Reserved pseudo-identifier for Trustless Linear Witness Encryption (`Regime A`, no signer). -/
def linWitnessId : OracleId := "lin_we"

/-! ## `drand` / `tlock` Wall-Clock Beacon Schedule (`UTC ↔ Round r`, `1 round = 1 minute`) -/

/-- Genesis day count since `1970-01-01` for `round = 0` (`2026-11-24`). -/
def beaconGenesisDays : Nat := 20781

/-- Genesis UTC hour (`09:00 UTC`) for `round = 0` (`2026-11-24 09:00 UTC`, 1 round = 1 minute). -/
def beaconGenesisHour : Nat := 9

/-- Total hours since `1970-01-01 00:00 UTC` at `round = 0`. -/
def beaconGenesisTotalHours : Nat := beaconGenesisDays * 24 + beaconGenesisHour

/-- Total minutes since `1970-01-01 00:00 UTC` at deterministic test start (`2026-11-24 09:00 UTC`). -/
def beaconGenesisTotalMinutes : Nat := beaconGenesisTotalHours * 60

/-- Default deterministic Unix timestamp (`2026-11-24 09:00:00 UTC` = `1795510800` s) used by pure
`initialEditorState`; the live server initializes from the OS UTC clock. -/
def defaultStartUnixSec : Nat := beaconGenesisTotalMinutes * 60

/-- Convert days since `1970-01-01` to proleptic Gregorian `(year, month, day)` (Hinnant). -/
def civilFromDays (daysSince1970 : Nat) : Nat × Nat × Nat :=
  let z := daysSince1970 + 719468
  let era := z / 146097
  let doe := z - era * 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let y := yoe + era * 400
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  let yr := if m ≤ 2 then y + 1 else y
  (yr, m, d)

/-- Convert proleptic Gregorian `(year, month, day)` to days since `1970-01-01` (Hinnant). -/
def daysFromCivil (yr m d : Nat) : Nat :=
  let cm := min (max m 1) 12
  let cd := min (max d 1) 31
  let y := if cm ≤ 2 then yr - 1 else yr
  let era := y / 400
  let yoe := y - era * 400
  let mp := if cm > 2 then cm - 3 else cm + 9
  let doy := (153 * mp + 2) / 5 + (cd - 1)
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  let z := era * 146097 + doe
  if z ≥ 719468 then z - 719468 else 0

/-- Zero-pad a 2-digit natural number (`0..99`). -/
def pad2Nat (n : Nat) : String :=
  if n < 10 then s!"0{n}" else toString n

/-- Short 3-letter English month abbreviation for `1..12`. -/
def shortMonthName : Nat → String
  | 1 => "Jan" | 2 => "Feb" | 3 => "Mar" | 4 => "Apr"
  | 5 => "May" | 6 => "Jun" | 7 => "Jul" | 8 => "Aug"
  | 9 => "Sep" | 10 => "Oct" | 11 => "Nov" | 12 => "Dec"
  | _ => "UTC"

/-- Decompose Unix timestamp `unixSec` (seconds since `1970-01-01 00:00:00 UTC`) into
`(year, month, day, hour, minute, second)`. -/
def beaconRoundToCivil (unixSec : Nat) : Nat × Nat × Nat × Nat × Nat × Nat :=
  let (yr, mo, dy) := civilFromDays (unixSec / 86400)
  (yr, mo, dy, (unixSec / 3600) % 24, (unixSec / 60) % 60, unixSec % 60)

/-- Format Unix timestamp `unixSec` as full ISO-like UTC string (`"2026-11-24 09:00:00 UTC"`). -/
def formatBeaconUtc (unixSec : Nat) : String :=
  let (yr, mo, dy, hr, mn, sc) := beaconRoundToCivil unixSec
  s!"{yr}-{pad2Nat mo}-{pad2Nat dy} {pad2Nat hr}:{pad2Nat mn}:{pad2Nat sc} UTC"

/-- Format Unix timestamp `unixSec` as `<input type="date">` value (`"2026-11-24"`). -/
def formatBeaconDateInput (unixSec : Nat) : String :=
  let (yr, mo, dy, _, _, _) := beaconRoundToCivil unixSec
  s!"{yr}-{pad2Nat mo}-{pad2Nat dy}"

/-- Extract UTC hour (`0..23`) of Unix timestamp `unixSec`. -/
def beaconHourOf (unixSec : Nat) : Nat :=
  (beaconRoundToCivil unixSec).2.2.2.1

/-- Compact wall-clock label for SVG leaf pills (`"Nov 24 09:00:00"`). -/
def formatBeaconCompact (unixSec : Nat) : String :=
  let (_, mo, dy, hr, mn, sc) := beaconRoundToCivil unixSec
  s!"{shortMonthName mo} {pad2Nat dy} {pad2Nat hr}:{pad2Nat mn}:{pad2Nat sc}"

/-- Compile a civil UTC date & time `(yr, mo, dy, hr, mn, sc)` deterministically to a Unix
timestamp in seconds (`≥ 1`). -/
def utcToBeaconRound (yr mo dy hr : Nat) (mn : Nat := 0) (sc : Nat := 0) : Nat :=
  max 1 (((daysFromCivil yr mo dy * 24 + min hr 23) * 60 + min mn 59) * 60 + min sc 59)

/-- Format a second count cleanly across human timescales (`"10s"`, `"1m"`, `"6h"`, `"24h"`, `"1w"`, `"1mo"`). -/
def formatDuration (secs : Nat) : String :=
  if secs == 0 then "0s"
  else if secs == 86400 then "24h"
  else if secs % 2592000 == 0 then s!"{secs / 2592000}mo"
  else if secs % 604800 == 0 then s!"{secs / 604800}w"
  else if secs % 86400 == 0 then s!"{secs / 86400}d"
  else if secs % 3600 == 0 then s!"{secs / 3600}h"
  else if secs % 60 == 0 then s!"{secs / 60}m"
  else s!"{secs}s"

/-- Split `secs` into `(amount, unitSlug)` (`"s"`, `"m"`, `"h"`, `"w"`, `"mo"`) for UI inputs. -/
def splitDurationForInput (secs : Nat) : Nat × String :=
  if secs == 86400 then (24, "h")
  else if secs > 0 && secs % 2592000 == 0 then (secs / 2592000, "mo")
  else if secs > 0 && secs % 604800 == 0 then (secs / 604800, "w")
  else if secs > 0 && secs % 3600 == 0 then (secs / 3600, "h")
  else if secs > 0 && secs % 60 == 0 then (secs / 60, "m")
  else (max 1 secs, "s")

/-- Multiply `(amount, unitSlug)` into total seconds (`≥ 1`). -/
def durationMinutesOf (amt : Nat) (unit : String) : Nat :=
  let cleanAmt := max 1 amt
  match unit with
  | "m" => cleanAmt * 60
  | "h" => cleanAmt * 3600
  | "d" => cleanAmt * 86400
  | "w" => cleanAmt * 604800
  | "mo" => cleanAmt * 2592000
  | _ => cleanAmt

/-- Parse `"YYYY-MM-DD"` into `(year, month, day)`. -/
def parseDateYMD (s : String) : Option (Nat × Nat × Nat) :=
  match s.trimAscii.toString.splitOn "-" with
  | [ys, ms, ds] => do
      let yr ← ys.toNat?
      let mo ← ms.toNat?
      let dy ← ds.toNat?
      guard (yr ≥ 1970 && 1 ≤ mo && mo ≤ 12 && 1 ≤ dy && dy ≤ 31)
      some (yr, mo, dy)
  | _ => none

/-- Realistic computable predicate families for `Public Proof` (where `w : Nat` is publicly
revealed on-ledger, unlocking non-quadratic trapdoor, hashlock, discrete-log, and PoW checks). -/
inductive PubPredKind where
  /-- Semiprime factorization bounty: `1 < w ∧ w < target ∧ target % w == 0`. -/
  | factor
  /-- Cryptographic SHA-256 preimage hashlock: `sha256Tag(w) == target % 1000`. -/
  | hashMod
  /-- Modular discrete logarithm trapdoor (`5^w ≡ target (mod 65537)`). -/
  | discreteLog
  /-- SHA-256 Proof-of-Work puzzle (`SHA256(challenge ‖ w)` has `≥ 9` leading zero bits). -/
  | powNonce
  /-- Claim-code hash lock: `target` is the full 256-bit SHA-256 digest of a claim code, and the
  revealed `w` encodes the code's bytes. Unlike the bounded puzzles above, no search finds `w` and
  a wrong code never passes; only someone who knows the code can reveal it. -/
  | hashLock
  deriving DecidableEq, Repr, Inhabited, Hashable

namespace PubPredKind

/-- Short slug for serialization and UI dropdowns. -/
def slug : PubPredKind → String
  | .factor => "factor"
  | .hashMod => "hash"
  | .discreteLog => "dlog"
  | .powNonce => "pow"
  | .hashLock => "code"

/-- Parse slug back into `PubPredKind`. -/
def ofSlug : String → PubPredKind
  | "hash" => .hashMod
  | "dlog" => .discreteLog
  | "pow" => .powNonce
  | "code" => .hashLock
  | _ => .factor

/-- Concise human description of `PubPredKind` at `target` (`≤ 13` chars for SVG pills). -/
def describe (k : PubPredKind) (target : Nat) : String :=
  match k with
  | .factor => s!"Factor({target})"
  | .hashMod => s!"SHA256(w)≡{target % 1000}"
  | .discreteLog => s!"5^w≡{target % 65537}"
  | .powNonce => s!"PoW(#{target})"
  | .hashLock => "Claim code"

end PubPredKind

/-- Format a degree-`≤ 2` polynomial `a₂·v² + a₁·v + a₀` cleanly (e.g. `"w² + w"`, `"2w² + 3w + 1"`). -/
def formatQuadPoly (v : String) (a2 a1 a0 : Nat) : String :=
  let t2 :=
    if a2 == 0 then []
    else if a2 == 1 then [s!"{v}²"]
    else [s!"{a2}{v}²"]
  let t1 :=
    if a1 == 0 then []
    else if a1 == 1 then [v]
    else [s!"{a1}{v}"]
  let t0 :=
    if a0 == 0 && !(t2.isEmpty && t1.isEmpty) then []
    else [toString a0]
  String.intercalate "+" (t2 ++ t1 ++ t0)

/-- Short hex label of the curve point in a `Private Proof` statement
`y = 2^1040 + x·2^520 + y'`: the first and last hex digits of the x-coordinate. Plain arithmetic
on the number, so a `y` of any other form still gets a label. -/
def zkPointShort (y : Nat) : String :=
  let digits := Nat.toDigits 16 ((y >>> 520) % (1 <<< 520))
  let hex := String.ofList (List.replicate (130 - digits.length) '0' ++ digits)
  "0x" ++ (hex.take 8).toString ++ "…" ++ (hex.drop 122).toString

/-- Atomic disclosure condition spanning the five base classes plus shifted relative-time leaves:
- `sig signerId tag`: public-key entity `signerId` signs `(tag, expected)`.
- `time epoch`: **Absolute Time** — oblivious `drand`/`tlock` beacon (`timeBeaconId`) attests round `t ≥ epoch`.
- `snark a2 a1 a0 y`: **Private Proof** — stateless ZK verifier (`zkVerifierId`) verifies
  knowledge of a *hidden* `w ∈ 𝔽_q` with `(a₂·w² + a₁·w + a₀)·G = Y`, where `y` holds the curve
  point `Y` as one number.
- `pubWitness kind target`: **Public Proof** — stateless evaluator (`pubWitnessId`) directly
  checks a *publicly revealed* `w` against an arbitrary computable predicate.
- `kzg polyId z y`: **Sealed Commitment** — signer-free KZG vector opening `polyId[z] = y`.
- `after anchor deltaHours`: **Relative Time** — `anchor` was verified and timestamped on the
  append-only log at round `r₀`, and the oblivious beacon has reached `r₁ ≥ r₀ + deltaHours`. -/
inductive EventAtom where
  /-- Public-key signer `signerId` attests boolean outcome on message `tag`. -/
  | sig (signerId : OracleId) (tag : String)
  /-- Oblivious wall-clock beacon attests round `t ≥ epoch`. -/
  | time (epoch : Nat)
  /-- Zero-knowledge proof of a hidden `w` with `(a₂·w² + a₁·w + a₀)·G = Y`; `y` holds the curve
  point `Y` as one number. -/
  | snark (a2 a1 a0 y : Nat)
  /-- Publicly revealed witness `w` satisfying computable predicate `(kind, target)`. -/
  | pubWitness (kind : PubPredKind) (target : Nat)
  /-- Signer-free evaluation opening `polyId[z] = y` on a KZG-committed public record. -/
  | kzg (polyId : String) (z : Nat) (y : Nat)
  /-- Past-shifted modality: `anchor` was logged at `r₀` and `r_now ≥ r₀ + deltaHours`. -/
  | after (anchor : EventAtom) (deltaHours : Nat)
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- A signed literal `(atom, expected)` representing an explicit `true` or `false` outcome
attested by an entity signature or a direct linear pairing witness. -/
structure SignedLit where
  /-- Underlying atomic proposition. -/
  atom : EventAtom
  /-- Expected boolean outcome (`true` = `1` / satisfied, `false` = `0` / negated). -/
  expected : Bool
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- Design-time signature tag placeholder (`"@blob"`) resolved at secret-deposit time to the
locked secret's unique `blobId` (`"blob-" ++ SHA256(Com ‖ macTag)[0..12]`), preventing
cross-secret signature replay. -/
def blobScopeTag : String := "@blob"

namespace EventAtom

/-- Strip any outer `.after` temporal shifts to recover the underlying base `EventAtom`. -/
def baseAtom : EventAtom → EventAtom
  | .after a _ => baseAtom a
  | other => other

/-- Resolve design-time dynamic `Absolute Time` (`Now + delta`) to a concrete wall-clock round
`nowRound + delta` when locking a secret onto the Ledger. -/
def resolveNow (nowRound : Nat) : EventAtom → EventAtom
  | .time delta => .time (nowRound + delta)
  | .after anchor d => .after (anchor.resolveNow nowRound) d
  | other => other

/-- Resolve design-time per-secret signature placeholder `blobScopeTag` (`"@blob"`) to the
specific locked secret's `blobId` at deposit time. -/
def resolveBlob (blobId : String) : EventAtom → EventAtom
  | .sig oid tag => .sig oid (if tag == blobScopeTag then blobId else tag)
  | .after anchor d => .after (anchor.resolveBlob blobId) d
  | other => other

/-- Underlying entity identifier (`linWitnessId` for signer-free Regime A leaves). -/
def oracleId : EventAtom → OracleId
  | .sig oid _ => oid
  | .time _ => timeBeaconId
  | .snark _ _ _ _ => zkVerifierId
  | .pubWitness _ _ => pubWitnessId
  | .kzg _ _ _ => linWitnessId
  | .after _ _ => relTimeId

/-- Compact operational label for an `EventAtom`. -/
def pretty : EventAtom → String
  | .sig oid tag => s!"Sig({oid},{tag})"
  | .time ep => s!"Time>={ep}"
  | .snark a2 a1 a0 y => s!"ZK(({formatQuadPoly "w" a2 a1 a0})·G={zkPointShort y})"
  | .pubWitness k t => s!"PubW({k.describe t})"
  | .kzg pid z y => s!"Record({pid}[{z}]={y})"
  | .after anchor d => s!"After(+{formatDuration d},{pretty anchor})"

/-- Intuitive human-readable label with explicit event class tag. -/
def prettyHuman : EventAtom → String
  | .sig oid tag =>
      if tag == blobScopeTag then s!"Sign · {oid}(blob)"
      else if tag.startsWith "blob-" then s!"Sign · {oid}({tag})"
      else s!"Sign · {oid}:\"{tag}\""
  | .time ep => s!"Elapsed Time · {formatBeaconUtc ep}"
  | .snark a2 a1 a0 y =>
      s!"Private Proof · ({formatQuadPoly "w" a2 a1 a0})·G = {zkPointShort y}"
  | .pubWitness k t => s!"Public Proof · {k.describe t}"
  | .kzg pid z y => s!"Sealed · {pid}[#{z}] = {y}"
  | .after anchor d => s!"Relative Time · +{formatDuration d} after ({prettyHuman anchor})"

end EventAtom

namespace SignedLit

/-- Dual literal with flipped expected polarity. -/
def negate (l : SignedLit) : SignedLit :=
  { l with expected := !l.expected }

/-- Human-readable label for a signed literal. -/
def pretty (l : SignedLit) : String :=
  if l.expected then s!"+{l.atom.pretty}" else s!"!{l.atom.pretty}"

/-- Intuitive human-readable label for a literal requirement on the Ledger (with explicit class). -/
def prettyHuman : SignedLit → String
  | { atom := .sig oid tag, expected := true } => s!"Sign · {oid}:\"{tag}\""
  | { atom := .sig oid tag, expected := false } => s!"¬Sign · {oid}:\"{tag}\""
  | { atom := .time ep, expected := true } => s!"Elapsed Time · ≥ {formatBeaconUtc ep}"
  | { atom := .time ep, expected := false } => s!"Unprovable · before {formatBeaconUtc ep}"
  | { atom := .snark a2 a1 a0 y, expected := true } =>
      s!"Private Proof · ({formatQuadPoly "w" a2 a1 a0})·G = {zkPointShort y}"
  | { atom := .snark a2 a1 a0 y, expected := false } =>
      s!"Never met · ¬Private Proof · ({formatQuadPoly "w" a2 a1 a0})·G = {zkPointShort y}"
  | { atom := .pubWitness k t, expected := true } => s!"Public Proof · {k.describe t}"
  | { atom := .pubWitness k t, expected := false } => s!"No w · {k.describe t}"
  | { atom := .kzg pid z y, expected := true } => s!"Sealed · {pid}[#{z}] = {y}"
  | { atom := .kzg pid z y, expected := false } => s!"Sealed · {pid}[#{z}] ≠ {y}"
  | { atom := .after anchor d, expected := exp } =>
      let inner := prettyHuman { atom := anchor, expected := exp }
      s!"Relative Time · +{formatDuration d} after ({inner})"

end SignedLit

/-- Surface disclosure policy supporting Boolean connectives, `k`-of-`n` thresholds, and
relative cooldown windows (`after`). -/
inductive Policy where
  /-- Atomic real-world event proposition. -/
  | atom (a : EventAtom)
  /-- Logical negation (`NOT`). -/
  | not (p : Policy)
  /-- Relative time operator. Every literal of the child policy is shifted by the delay. -/
  | after (deltaHours : Nat) (p : Policy)
  /-- Conjunction (`AND`) over a non-empty list of sub-policies. -/
  | and (ps : List Policy)
  /-- Disjunction (`OR`) over a non-empty list of sub-policies. -/
  | or (ps : List Policy)
  /-- Threshold gate requiring at least `k` satisfied sub-policies (`1 ≤ k ≤ ps.length`). -/
  | threshold (k : Nat) (ps : List Policy)
  deriving Repr, Inhabited

mutual

/-- Structural decidable equality for `Policy`. -/
def Policy.decEq : (a b : Policy) → Decidable (a = b)
  | .atom x, .atom y =>
      match _root_.decEq x y with
      | isTrue h => isTrue (by rw [h])
      | isFalse h => isFalse (by intro heq; injection heq with h'; exact h h')
  | .not x, .not y =>
      match Policy.decEq x y with
      | isTrue h => isTrue (by rw [h])
      | isFalse h => isFalse (by intro heq; injection heq with h'; exact h h')
  | .after dx x, .after dy y =>
      match _root_.decEq dx dy, Policy.decEq x y with
      | isTrue hd, isTrue hp => isTrue (by rw [hd, hp])
      | isFalse hd, _ => isFalse (by intro heq; injection heq with hd' _; exact hd hd')
      | _, isFalse hp => isFalse (by intro heq; injection heq with _ hp'; exact hp hp')
  | .and xs, .and ys =>
      match Policy.decEqList xs ys with
      | isTrue h => isTrue (by rw [h])
      | isFalse h => isFalse (by intro heq; injection heq with h'; exact h h')
  | .or xs, .or ys =>
      match Policy.decEqList xs ys with
      | isTrue h => isTrue (by rw [h])
      | isFalse h => isFalse (by intro heq; injection heq with h'; exact h h')
  | .threshold kx xs, .threshold ky ys =>
      match _root_.decEq kx ky, Policy.decEqList xs ys with
      | isTrue hk, isTrue hxs => isTrue (by rw [hk, hxs])
      | isFalse hk, _ => isFalse (by intro heq; injection heq with hk' _; exact hk hk')
      | _, isFalse hxs => isFalse (by intro heq; injection heq with _ hxs'; exact hxs hxs')
  | .atom _, .not _ | .atom _, .after _ _ | .atom _, .and _ | .atom _, .or _ | .atom _, .threshold _ _
  | .not _, .atom _ | .not _, .after _ _ | .not _, .and _ | .not _, .or _ | .not _, .threshold _ _
  | .after _ _, .atom _ | .after _ _, .not _ | .after _ _, .and _ | .after _ _, .or _ | .after _ _, .threshold _ _
  | .and _, .atom _ | .and _, .not _ | .and _, .after _ _ | .and _, .or _ | .and _, .threshold _ _
  | .or _, .atom _ | .or _, .not _ | .or _, .after _ _ | .or _, .and _ | .or _, .threshold _ _
  | .threshold _ _, .atom _ | .threshold _ _, .not _ | .threshold _ _, .after _ _
  | .threshold _ _, .and _ | .threshold _ _, .or _ =>
      isFalse (by intro heq; nomatch heq)

/-- Structural decidable equality for `List Policy`. -/
def Policy.decEqList : (xs ys : List Policy) → Decidable (xs = ys)
  | [], [] => isTrue rfl
  | x :: xs, y :: ys =>
      match Policy.decEq x y, Policy.decEqList xs ys with
      | isTrue h1, isTrue h2 => isTrue (by rw [h1, h2])
      | isFalse h1, _ => isFalse (by intro heq; injection heq with h1' _; exact h1 h1')
      | _, isFalse h2 => isFalse (by intro heq; injection heq with _ h2'; exact h2 h2')
  | [], _ :: _ => isFalse (by intro heq; nomatch heq)
  | _ :: _, [] => isFalse (by intro heq; nomatch heq)

end

instance : DecidableEq Policy := Policy.decEq

/-- Monotone disclosure policy in Negation Normal Form over signed oracle literals. -/
inductive MonotonePolicy where
  /-- Leaf requiring an oracle signature on `l`. -/
  | lit (l : SignedLit)
  /-- Conjunction requiring all children (`AND`). -/
  | all (ps : List MonotonePolicy)
  /-- Disjunction requiring at least one child (`OR`). -/
  | any (ps : List MonotonePolicy)
  /-- Threshold gate requiring at least `k` children (`1 ≤ k ≤ ps.length`). -/
  | thresh (k : Nat) (ps : List MonotonePolicy)
  deriving Repr, Inhabited

mutual

/-- Structural decidable equality for `MonotonePolicy`. -/
def MonotonePolicy.decEq : (a b : MonotonePolicy) → Decidable (a = b)
  | .lit x, .lit y =>
      match _root_.decEq x y with
      | isTrue h => isTrue (by rw [h])
      | isFalse h => isFalse (by intro heq; injection heq with h'; exact h h')
  | .all xs, .all ys =>
      match MonotonePolicy.decEqList xs ys with
      | isTrue h => isTrue (by rw [h])
      | isFalse h => isFalse (by intro heq; injection heq with h'; exact h h')
  | .any xs, .any ys =>
      match MonotonePolicy.decEqList xs ys with
      | isTrue h => isTrue (by rw [h])
      | isFalse h => isFalse (by intro heq; injection heq with h'; exact h h')
  | .thresh kx xs, .thresh ky ys =>
      match _root_.decEq kx ky, MonotonePolicy.decEqList xs ys with
      | isTrue hk, isTrue hxs => isTrue (by rw [hk, hxs])
      | isFalse hk, _ => isFalse (by intro heq; injection heq with hk' _; exact hk hk')
      | _, isFalse hxs => isFalse (by intro heq; injection heq with _ hxs'; exact hxs hxs')
  | .lit _, .all _ | .lit _, .any _ | .lit _, .thresh _ _
  | .all _, .lit _ | .all _, .any _ | .all _, .thresh _ _
  | .any _, .lit _ | .any _, .all _ | .any _, .thresh _ _
  | .thresh _ _, .lit _ | .thresh _ _, .all _ | .thresh _ _, .any _ =>
      isFalse (by intro heq; nomatch heq)

/-- Structural decidable equality for `List MonotonePolicy`. -/
def MonotonePolicy.decEqList : (xs ys : List MonotonePolicy) → Decidable (xs = ys)
  | [], [] => isTrue rfl
  | x :: xs, y :: ys =>
      match MonotonePolicy.decEq x y, MonotonePolicy.decEqList xs ys with
      | isTrue h1, isTrue h2 => isTrue (by rw [h1, h2])
      | isFalse h1, _ => isFalse (by intro heq; injection heq with h1' _; exact h1 h1')
      | _, isFalse h2 => isFalse (by intro heq; injection heq with _ h2'; exact h2 h2')
  | [], _ :: _ => isFalse (by intro heq; nomatch heq)
  | _ :: _, [] => isFalse (by intro heq; nomatch heq)

end

instance : DecidableEq MonotonePolicy := MonotonePolicy.decEq

namespace Policy

mutual

/-- Boolean structural well-formedness check on a `Policy`: every `and` and `or` node is
non-empty, and every `threshold k ps` node satisfies `1 ≤ k ≤ ps.length`. -/
def wellFormedB : Policy → Bool
  | .atom _ => true
  | .not p => wellFormedB p
  | .after _ p => wellFormedB p
  | .and ps => !ps.isEmpty && wellFormedListB ps
  | .or ps => !ps.isEmpty && wellFormedListB ps
  | .threshold k ps => decide (1 ≤ k ∧ k ≤ ps.length) && wellFormedListB ps

/-- Structural helper checking `wellFormedB` across a list of sub-policies. -/
def wellFormedListB : List Policy → Bool
  | [] => true
  | p :: ps => wellFormedB p && wellFormedListB ps

end

/-- Propositional well-formedness predicate `p.wellFormedB = true`. -/
def WellFormed (p : Policy) : Prop :=
  p.wellFormedB = true

instance (p : Policy) : Decidable p.WellFormed :=
  inferInstanceAs (Decidable (p.wellFormedB = true))

/-- Whether a surface `Policy` belongs to the `Atomic` primitive family (`true`) or `Composed` (`false`). -/
def isAtomic : Policy → Bool
  | .atom _ => true
  | .after _ (.atom _) => true
  | _ => false

mutual

/-- Collect all effective `EventAtom`s referenced in a policy in DFS order. -/
def atoms : Policy → List EventAtom
  | .atom a => [a]
  | .not p => atoms p
  | .after d p => (atoms p).map (fun a ↦ .after a d)
  | .and ps => atomsList ps
  | .or ps => atomsList ps
  | .threshold _ ps => atomsList ps

/-- Collect atoms across a list of sub-policies. -/
def atomsList : List Policy → List EventAtom
  | [] => []
  | p :: ps => atoms p ++ atomsList ps

end

mutual

/-- Render a surface policy as a compact human-readable formula string. -/
def pretty : Policy → String
  | .atom a => a.pretty
  | .not p => s!"NOT({pretty p})"
  | .after d p => s!"AFTER(+{formatDuration d}, {pretty p})"
  | .and ps => "(" ++ String.intercalate " AND " (prettyList ps) ++ ")"
  | .or ps => "(" ++ String.intercalate " OR " (prettyList ps) ++ ")"
  | .threshold k ps =>
      s!"Thresh({k}/{ps.length}: " ++ String.intercalate ", " (prettyList ps) ++ ")"

/-- Render a list of surface sub-policies. -/
def prettyList : List Policy → List String
  | [] => []
  | p :: ps => pretty p :: prettyList ps

end

mutual

/-- Render a surface policy using intuitive human-readable condition labels. -/
def prettyHuman : Policy → String
  | .atom a => a.prettyHuman
  | .not p => s!"¬({prettyHuman p})"
  | .after d p => s!"+{formatDuration d} after ({prettyHuman p})"
  | .and ps => "(" ++ String.intercalate " ∧ " (prettyHumanList ps) ++ ")"
  | .or ps => "(" ++ String.intercalate " ∨ " (prettyHumanList ps) ++ ")"
  | .threshold k ps =>
      s!"{k}-of-{ps.length}(" ++ String.intercalate ", " (prettyHumanList ps) ++ ")"

/-- Render a list of sub-policies using `prettyHuman`. -/
def prettyHumanList : List Policy → List String
  | [] => []
  | p :: ps => prettyHuman p :: prettyHumanList ps

end

mutual

/-- Resolve every dynamic `Absolute Time` (`Now + delta`) leaf in a design-time `Policy` into its
fixed wall-clock beacon round `nowRound + delta` when locking a secret onto the Ledger. -/
def resolveNow (nowRound : Nat) : Policy → Policy
  | .atom a => .atom (a.resolveNow nowRound)
  | .not p => .not (resolveNow nowRound p)
  | .after d p => .after d (resolveNow nowRound p)
  | .and ps => .and (resolveNowList nowRound ps)
  | .or ps => .or (resolveNowList nowRound ps)
  | .threshold k ps => .threshold k (resolveNowList nowRound ps)

/-- List helper for `Policy.resolveNow`. -/
def resolveNowList (nowRound : Nat) : List Policy → List Policy
  | [] => []
  | p :: ps => resolveNow nowRound p :: resolveNowList nowRound ps

end

mutual

/-- Resolve every per-secret `blobScopeTag` (`"@blob"`) signature leaf in `Policy` to the
locked secret's unique `blobId` at deposit time. -/
def resolveBlob (blobId : String) : Policy → Policy
  | .atom a => .atom (a.resolveBlob blobId)
  | .not p => .not (resolveBlob blobId p)
  | .after d p => .after d (resolveBlob blobId p)
  | .and ps => .and (resolveBlobList blobId ps)
  | .or ps => .or (resolveBlobList blobId ps)
  | .threshold k ps => .threshold k (resolveBlobList blobId ps)

/-- List helper for `Policy.resolveBlob`. -/
def resolveBlobList (blobId : String) : List Policy → List Policy
  | [] => []
  | p :: ps => resolveBlob blobId p :: resolveBlobList blobId ps

end

end Policy

namespace MonotonePolicy

mutual

/-- Boolean structural well-formedness check on a `MonotonePolicy`. -/
def wellFormedB : MonotonePolicy → Bool
  | .lit _ => true
  | .all ps => !ps.isEmpty && wellFormedListB ps
  | .any ps => !ps.isEmpty && wellFormedListB ps
  | .thresh k ps => decide (1 ≤ k ∧ k ≤ ps.length) && wellFormedListB ps

/-- Structural helper checking `wellFormedB` across a list of monotone sub-policies. -/
def wellFormedListB : List MonotonePolicy → Bool
  | [] => true
  | p :: ps => wellFormedB p && wellFormedListB ps

end

/-- Propositional well-formedness predicate `mp.wellFormedB = true`. -/
def WellFormed (mp : MonotonePolicy) : Prop :=
  mp.wellFormedB = true

instance (mp : MonotonePolicy) : Decidable mp.WellFormed :=
  inferInstanceAs (Decidable (mp.wellFormedB = true))

mutual

/-- Ordered list of signed literals at the leaves of a `MonotonePolicy` (DFS left-to-right). -/
def leafLiterals : MonotonePolicy → List SignedLit
  | .lit l => [l]
  | .all ps => leafLiteralsList ps
  | .any ps => leafLiteralsList ps
  | .thresh _ ps => leafLiteralsList ps

/-- Ordered list of signed literals across a list of monotone sub-policies. -/
def leafLiteralsList : List MonotonePolicy → List SignedLit
  | [] => []
  | p :: ps => leafLiterals p ++ leafLiteralsList ps

end

/-- Total number of leaf shares generated by a `MonotonePolicy`. -/
def leafCount (mp : MonotonePolicy) : Nat :=
  mp.leafLiterals.length

mutual

/-- Exact number of uniform scalar field draws consumed by `SecretSharing.shareM` on `mp`. -/
def shareCoinCount : MonotonePolicy → Nat
  | .lit _ => 0
  | .all ps => (ps.length - 1) + shareCoinCountList ps
  | .any ps => shareCoinCountList ps
  | .thresh k ps => (k - 1) + shareCoinCountList ps

/-- Sum of `shareCoinCount` across a list of monotone sub-policies. -/
def shareCoinCountList : List MonotonePolicy → Nat
  | [] => 0
  | p :: ps => shareCoinCount p + shareCoinCountList ps

end

mutual

/-- Maximum branching arity appearing in any `thresh` gate of `mp`. -/
def maxThreshWidth : MonotonePolicy → Nat
  | .lit _ => 0
  | .all ps => maxThreshWidthList ps
  | .any ps => maxThreshWidthList ps
  | .thresh _ ps => max ps.length (maxThreshWidthList ps)

/-- Maximum branching arity across a list of monotone sub-policies. -/
def maxThreshWidthList : List MonotonePolicy → Nat
  | [] => 0
  | p :: ps => max (maxThreshWidth p) (maxThreshWidthList ps)

end

mutual

/-- Render a monotone NNF policy as a compact human-readable formula string. -/
def pretty : MonotonePolicy → String
  | .lit l => l.pretty
  | .all ps => "(" ++ String.intercalate " AND " (prettyList ps) ++ ")"
  | .any ps => "(" ++ String.intercalate " OR " (prettyList ps) ++ ")"
  | .thresh k ps =>
      s!"Thresh({k}/{ps.length}: " ++ String.intercalate ", " (prettyList ps) ++ ")"

/-- Render a list of monotone sub-policies. -/
def prettyList : List MonotonePolicy → List String
  | [] => []
  | p :: ps => pretty p :: prettyList ps

end

mutual

/-- Replace each literal’s atom by its shift through `deltaHours` beacon units, preserving
the literal’s polarity and the shape of the policy. -/
-- ANCHOR: shiftAfter
def shiftAfter (deltaHours : Nat) : MonotonePolicy → MonotonePolicy
  | .lit l => .lit { l with atom := .after l.atom deltaHours }
  | .all ps => .all (shiftAfterList deltaHours ps)
  | .any ps => .any (shiftAfterList deltaHours ps)
  | .thresh k ps => .thresh k (shiftAfterList deltaHours ps)
-- ANCHOR_END: shiftAfter

/-- Push `shiftAfter` across a list of monotone sub-policies. -/
def shiftAfterList (deltaHours : Nat) : List MonotonePolicy → List MonotonePolicy
  | [] => []
  | p :: ps => shiftAfter deltaHours p :: shiftAfterList deltaHours ps

end

end MonotonePolicy

end ConDiS

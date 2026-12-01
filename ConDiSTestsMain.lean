/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

import ConDiS.Server.HttpMain

open ConDiS
open ConDiS.Exec
open ConDiS.Wire
open ConDiS.UI
open ConDiS.Server

private def assertCond (label : String) (cond : Bool) : IO Unit := do
  if cond then
    IO.println s!"  [PASS] {label}"
  else
    throw <| IO.userError s!"  [FAIL] {label}"

open Std Async Http in
/-- Exercise the manual through the same response builder as the app's HTTP handler. -/
private def testDocumentation : IO Unit := IO.FS.withTempDir fun root => do
  let chapter := root / "threshold"
  IO.FS.createDirAll chapter
  IO.FS.writeFile (chapter / "index.html") "<h1>Threshold</h1>"
  IO.FS.writeFile (root / "style.css") "h1 { color: navy; }"
  let page ← Async.block (serveDocumentation root "/docs/threshold/")
  let body ← Async.block page.body.recv
  assertCond "Documentation chapter index is served" (page.line.status == .ok &&
    (body.map (·.data)) == some "<h1>Threshold</h1>".toUTF8)
  let redirect ← Async.block (serveDocumentation root "/docs/threshold?q=shares")
  assertCond "Documentation directory redirect retains the query"
    (redirect.line.status == .permanentRedirect &&
      (redirect.line.headers.get? .location).map toString == some "/docs/threshold/?q=shares")
  let asset ← Async.block (serveDocumentation root "/docs/style.css")
  assertCond "Documentation stylesheet has its CSS media type" (asset.line.status == .ok &&
    (asset.line.headers.get? .contentType).map toString == some "text/css; charset=utf-8")
  let absent ← Async.block (serveDocumentation root "/docs/absent/")
  assertCond "Missing documentation returns 404" (absent.line.status == .notFound)

/-- The top bar: the pink `Work in progress` capsule, then `Show math` and `Show proofs`. The
link opens the manual in the same tab (the manual has a link back), by a relative address, so
it also works where the app is published under a sub-path. Hover text is in `data-tip`, never
in `title`. -/
private def testTopBar : IO Unit := do
  let html := renderStudioInner initialEditorState
  let bar := ((html.splitOn "<div class=\"topbar\">").getD 1 "").splitOn "<span id=\"ui-ctx\""
    |>.headD ""
  let zone := ((bar.splitOn "<div class=\"top-tools\">").getD 1 "")
  assertCond "Top bar: the Work in progress capsule, then Show math and Show proofs"
    ((zone.splitOn "id=\"math-toggle\"").length == 2 &&
      (zone.splitOn ">Show math</button>").length == 2 &&
      (zone.splitOn "id=\"proofs-link\"").length == 2 &&
      (zone.splitOn ">Show proofs</a>").length == 2 &&
      (zone.splitOn "<span class=\"wip-mark\">Work in progress</span>").length == 2 &&
      ((zone.splitOn "wip-mark").headD "").length < ((zone.splitOn "math-toggle").headD "").length)
  assertCond "Top bar: the manual link is relative, opens in the same tab, and is no page tab"
    ((zone.splitOn " href=\"docs/\"").length == 2 &&
      (zone.splitOn "target=").length == 1 &&
      (html.splitOn "href=\"/docs").length == 1 &&
      (html.splitOn "Documentation</a>").length == 1 &&
      (bar.splitOn " title=\"").length == 1)

/-- Lock Secret, `Commitment Match` row, before (`unchosen`) and after (`picked`) Clinical Trial
is chosen. -/
private def commitRowOk (unchosen picked : String) : Bool :=
  -- The Commitments Chain sits in the condition's box. It has five entries: with none chosen
  -- the box shows the latest three and folds the two earlier ones; with one chosen it shows
  -- that one, marked, and folds the whole chain.
  (unchosen.splitOn "class=\"pf-chain pick-com\"").length == 2 &&
    (unchosen.splitOn ">Show 2 earlier</span>").length == 2 &&
    (unchosen.splitOn "class=\"chain-row chain-pick\"").length == 6 &&
    (unchosen.splitOn "class=\"chain-row chain-pick chosen\"").length == 1 &&
    (picked.splitOn ">Show all 5</span>").length == 2 &&
    (picked.splitOn "class=\"pick-solo\"").length == 2 &&
    (picked.splitOn "class=\"chain-row chain-pick chosen\"").length == 3 &&
    (picked.splitOn "<span class=\"pick-used\">in use</span>").length == 3 &&
    -- The row has no math line: its condition is in the policy formula above the diagram,
    -- `open(blob) ⇔ ∃opening ∈ Ledger : open(Clinical Trial, opening) = ‹value›`. No bytes and
    -- no proof-system names.
    (picked.splitOn "<div class=\"math\">∃").length == 1 &&
    (picked.splitOn ("∃<b class=\"fk fk-commit\">opening</b> ∈ Ledger : " ++
      "open(Clinical Trial, <b class=\"fk fk-commit\">opening</b>) = <i class=\"fslot\">value</i></div>")).length == 2 &&
    (picked.splitOn ("<div class=\"math\"><b class=\"fk fk-open\">open</b>(" ++
      "<span class=\"fblob\"")).length == 2 &&
    (((picked.splitOn "<details class=\"tech-drawer\"").headD "").splitOn "1-pt KZG").length == 1

-- `main` is one long definition; it needs more than the compiler's default budget.
set_option maxHeartbeats 800000 in
/-- Comprehensive end-to-end executable test suite covering SS512 Tate pairings, OS CSPRNG
rejection scalar sampling (`0 .. q - 1`), Lagrange vector-table interpolation
(`interpolateEntriesModQ`), Signer-Free `Record Match` KZG WE, `Knowledge Proof` NIZKs,
`Atomic` vs `Composed` Policy List separation, Named Secrets, and Expandable Live Policy Trees
on the `Ledger`. -/
def main : IO Unit := do
  testDocumentation
  testTopBar
  IO.println "=== ConDiS End-to-End Verification & Conformance Suite ==="
  let (kzgParams, kzgEntries) := defaultKzgRegistry
  let recTrial := (kzgEntries.find? (·.id == "trial")).getD default
  let recExam := (kzgEntries.find? (·.id == "exam")).getD default
  let recOffer := (kzgEntries.find? (·.id == "offer")).getD default
  let recAudit := (kzgEntries.find? (·.id == "audit")).getD default

  -- 1. Zero-bias rejection scalar sampler boundary checks (`0`, `q - 1`, `q`, `2^256 - 1`)
  assertCond "Scalar rejection sampler accepts 0 (full Fq support)"
    (acceptScalarCandidate (natToBytesBE 0 32) == some 0)
  assertCond "Scalar rejection sampler accepts q - 1"
    (acceptScalarCandidate (natToBytesBE (ss512Q - 1) 32) == some (ss512Q - 1))
  assertCond "Scalar rejection sampler rejects q (zero modulo bias)"
    (acceptScalarCandidate (natToBytesBE ss512Q 32) == none)
  assertCond "Scalar rejection sampler rejects 2^256 - 1"
    (acceptScalarCandidate (ByteArray.mk (Array.replicate 32 0xff)) == none)

  -- 2. Lagrange public-record table interpolation check
  let sampleTable := [18, 21, 24, 19]
  let interpPoly := interpolateEntriesModQ sampleTable
  assertCond "Lagrange record interpolation matches all 4 table entries exactly"
    ([0, 1, 2, 3].map (evalPolyModQ interpPoly) == sampleTable)

  -- 3. Zero-scalar (`0 ∈ Fq`) edge-case deposit + disclosure roundtrip
  let aM1 : EventAtom := .sig "pk1" "m1"
  let aM2 : EventAtom := .sig "pk2" "m2"
  let polZero : Policy := .threshold 2 [.atom aM1, .atom aM2]
  let zeroCoins : DepositCoins := {
    opening := ByteArray.mk (Array.replicate 32 0x42)
    rootScalar := 0
    shareScalars := [0]
    leafScalars := [0, 0]
  }
  let some zeroBlob := execDepositWithCoins defaultOracles kzgParams kzgEntries
      polZero "ZERO-COIN-SECRET".toUTF8 zeroCoins
    | throw <| IO.userError "execDepositWithCoins failed on all-zero field scalars"
  let o1 := (defaultOracles.find? (·.id == "pk1")).getD default
  let o2 := (defaultOracles.find? (·.id == "pk2")).getD default
  let att1 : ExecAttestation := {
    lit := { atom := aM1, expected := true }
    witness := [execBlsSign (o1.simSecretKey?.getD 1) { atom := aM1, expected := true }]
  }
  let att2 : ExecAttestation := {
    lit := { atom := aM2, expected := true }
    witness := [execBlsSign (o2.simSecretKey?.getD 1) { atom := aM2, expected := true }]
  }
  let some zeroProof := execDisclose defaultOracles kzgParams kzgEntries zeroBlob [att1, att2]
    | throw <| IO.userError "execDisclose failed when rootScalar=0, shareScalar=0, leafScalar=0"
  assertCond "All-zero scalar coins (`0 ∈ Fq`) roundtrip & verify cleanly"
    (zeroProof.secret == "ZERO-COIN-SECRET".toUTF8 &&
      execVerifyDisclosure defaultOracles kzgParams kzgEntries zeroBlob zeroProof)

  -- 4. Two deposits of the same (policy, secret) with fresh OS randomness differ; Tate pairing
  -- bilinearity on one example
  let some csprngBlob1 ← execDepositIO defaultOracles kzgParams kzgEntries polZero "SAME-SECRET".toUTF8
    | throw <| IO.userError "execDepositIO #1 failed"
  let some csprngBlob2 ← execDepositIO defaultOracles kzgParams kzgEntries polZero "SAME-SECRET".toUTF8
    | throw <| IO.userError "execDepositIO #2 failed"
  assertCond "OS CSPRNG deposits of identical (policy, secret) produce distinct commitments & ciphertexts"
    (csprngBlob1.commitment != csprngBlob2.commitment &&
      csprngBlob1.payloadCt != csprngBlob2.payloadCt &&
      csprngBlob1.encryptedLeaves != csprngBlob2.encryptedLeaves)

  let e1 := tatePairing (CurvePoint.smulQ 7 ss512Gen) (CurvePoint.smulQ 13 ss512Gen)
  let e2 := Fp2.pow (tatePairing ss512Gen ss512Gen) (7 * 13)
  assertCond "SS512 Tate pairing bilinearity e(7G, 13G) = e(G, G)^91"
    (e1 == e2 && e1 != Fp2.one)

  -- 5. Commitment conditions (KZG) with an empty oracle list (`oracles = []`): deposit, opening,
  -- disclosure
  let blind1 := mkCommittedRecord kzgParams.srsG1Powers "tmp" "Blinded#1" [1, 1, 1, 0] 111
  let blind2 := mkCommittedRecord kzgParams.srsG1Powers "tmp" "Blinded#2" [1, 1, 1, 0] 222
  assertCond "Blinded KZG batch commitments hide identical [1,1,1,0] tables under distinct randomness"
    (blind1.commitment != blind2.commitment &&
      [0, 1, 2, 3].map (evalPolyModQ blind1.proverCoeffs) == [1, 1, 1, 0] &&
      [0, 1, 2, 3].map (evalPolyModQ blind2.proverCoeffs) == [1, 1, 1, 0])

  let polOffer : Policy := .atom (.kzg "offer" 0 250)
  let some offerBlob ← execDepositIO [] kzgParams kzgEntries polOffer "BUYOUT-DEED-SECRET".toUTF8
    | throw <| IO.userError "Sealed Buyout Offer deposit failed"
  let (litO, witO) := execProveKzgOpening kzgParams recOffer 0 250
  let some offerProof := execDisclose [] kzgParams kzgEntries offerBlob
      [{ lit := litO, witness := witO }]
    | throw <| IO.userError "Sealed Buyout Offer disclosure failed"
  let (litT, witT) := execProveKzgOpening kzgParams recTrial 0 1
  let (litE, witE) := execProveKzgOpening kzgParams recExam 0 42
  assertCond "Blinded Clinical Trial (Passed=1), Contest Key (Answer1=42), and Buyout Offer (Price=250) verify with ZERO signers"
    (offerProof.secret == "BUYOUT-DEED-SECRET".toUTF8 &&
      execVerifyDisclosure [] kzgParams kzgEntries offerBlob offerProof &&
      litT.expected && witT.length == 1 &&
      litE.expected && witE.length == 1)

  let polAuditNeg : Policy := .not (.atom (.kzg "audit" 0 0))
  let some negBlob ← execDepositIO [] kzgParams kzgEntries polAuditNeg "BUG-BOUNTY-ALERT-SECRET".toUTF8
    | throw <| IO.userError "Bézout KZG deposit failed"
  let (litNeg, witNeg) := execProveKzgOpening kzgParams recAudit 0 0
  let some negProof := execDisclose [] kzgParams kzgEntries negBlob
      [{ lit := litNeg, witness := witNeg }]
    | throw <| IO.userError "Bézout KZG disclosure failed"
  assertCond "Negated Sealed Security Audit Bugs≠0 (2-pt Bézout WE, Bugs=2) discloses with ZERO signers"
    (witNeg.length == 2 && negProof.secret == "BUG-BOUNTY-ALERT-SECRET".toUTF8 &&
      execVerifyDisclosure [] kzgParams kzgEntries negBlob negProof)

  -- 6. Private-proof prover: a proof for the right `w` verifies; no proof is made for a wrong `w`
  let yRecov := zkStatementNat 1 97 1337 84729
  let yLinear := zkStatementNat 0 7 3 5
  let some zkRecov ← execProveR1csIO 1 97 1337 yRecov 84729
    | throw <| IO.userError "No proof for the right w"
  let some zkLinear ← execProveR1csIO 0 7 3 yLinear 5
    | throw <| IO.userError "No proof for the right w"
  let zkWrong ← execProveR1csIO 1 97 1337 yRecov 84730
  let zkNoStatement ← execProveR1csIO 1 97 1337 0 84729
  assertCond "Private code prover: proofs for the right w verify, and no proof is made for a wrong w"
    (execVerifyR1csNizk 1 97 1337 yRecov zkRecov &&
      execVerifyR1csNizk 0 7 3 yLinear zkLinear &&
      zkWrong.isNone && zkNoStatement.isNone)

  -- 6b. A curve point as one number
  let gNat := ss512Gen.toNat
  let recW := codeToZkScalar 1 97 1337 "tulip-harbor-42"
  let recPoint := CurvePoint.smulQ (zkPolyValue 1 97 1337 recW) ss512Gen
  let offSubgroup := CurvePoint.add ss512Gen (.affine 0 0)
  assertCond "Point encoding: one subgroup point, one number; G and H match an independent computation"
    (bytesToHex ss512Gen.toBytes ==
        "0100386f880a5448fc21ba361d207959c4121ed0580bc5eaee2ec7499f7a70b195757770c8e6fa0d" ++
        "b79ed2026e8a300f747bef84b0f427389284edd94051ee3cbb9700a914e5e875acfcfe76e02566ce" ++
        "1191f4ed3e9968e7a4b45955ce6c6026ba4afbc80e4a3ede66a9c9d5a5adce7ac8e2ba2a3a6e6be1" ++
        "9829a9fb751a8275cf169b" &&
      bytesToHex pedersenH.toBytes ==
        "0100655348450e2d0340c3361d9805203b8ccca52df836aa192ae04ac297654b70bc53a9b3fc827d" ++
        "c46be662f42592b1157a64cf3d5e9c166b21c26a46b361699077008e09b519f3a559e19776f3bae6" ++
        "87acb3a08807473f133397bc2bf23b904f0ae0396c2529081eaaf7d12e3569dfeb1cff6df3ac4a22" ++
        "7b8a9884cd91f7547d0f6f" &&
      bytesToHex recPoint.toBytes ==
        "0100a6f41efa30480be393547f5db619f9a97d91d9c683bec9cd8ca0dc7c43b1102243f0468a1b1b" ++
        "dfc048c919a2c0a14a66803b699b3b4fbae9bac3b149cca35c7e00b982f3d46c8f3cc0341f59fec9" ++
        "c3d8e6f8bc833ab25e5a5543ea4c02a5c0c3b7c880c0c52a2e17be163d9491e0fb348e58bdbdd6d6" ++
        "a1e940acaaa7709863624e" &&
      ss512Gen != pedersenH &&
      recW == 43791001799552643708476214841998870102209962886503611640497426145195045551169 &&
      recW != codeToZkScalar 2 19 257 "tulip-harbor-42" &&
      [ss512Gen, pedersenH, recPoint].all (fun P ↦
        CurvePoint.ofNat? P.toNat == some P && P.toNat == bytesToNatBE P.toBytes) &&
      CurvePoint.inf.toNat == 0 && CurvePoint.ofNat? 0 == none &&
      CurvePoint.ofNat? (gNat - (1 <<< 1040)) == none &&
      CurvePoint.ofNat? (gNat + (1 <<< 1040)) == none &&
      CurvePoint.ofNat? (gNat + ss512P * (1 <<< 520)) == none &&
      CurvePoint.ofNat? (gNat + ss512P) == none &&
      CurvePoint.ofNat? (gNat + 1) == none &&
      (CurvePoint.affine 0 0).onCurveB && CurvePoint.ofNat? (1 <<< 1040) == none &&
      offSubgroup.onCurveB && CurvePoint.ofNat? offSubgroup.toNat == none)

  -- 6c. The proof for a point statement `Y = P(w)·G`, and the bridge that signs for it
  let pointStmt := fun (a2 a1 a0 w : Nat) ↦
    CurvePoint.smulQ (zkPolyValue a2 a1 a0 w) ss512Gen
  let q := ss512Q
  let w0 := 84729
  let yPt := pointStmt 1 97 1337 w0
  let yN := yPt.toNat
  let pf := execProveR1csDet 1 97 1337 yPt w0 11 22 33 44
  let some pfIO ← execProveR1csIO 1 97 1337 yN w0
    | throw <| IO.userError "No proof for the right w"
  let wConj := (q - 97 - w0) % q
  let yMax := pointStmt (q - 1) (q - 1) (q - 1) w0
  let yLin := pointStmt 0 7 3 5
  let yNoLin := pointStmt 3 0 5 w0
  assertCond "Point proof: agrees with an independent computation and accepts honest proofs"
    (bytesToHex yPt.toBytes ==
        "0100f441a0d335c8ebab0dfa54fe72cec3d63989a79ba333f4296089d3033bf5be3c23e8c932d2e9" ++
        "0b5cbce3cede672b2840c214b5df5922b5094f6587c4de86232e00fd755f0f88114af52cb89ab017" ++
        "190ee9d066d16125b86eb66e45748a8128c454c1f4eb5960a7f9638503da67c13ccccc20ef193b1d" ++
        "3754e0e1b9075beab8d840" &&
      bytesToHex pf.commW.toBytes ==
        "01001aaec57f61efef282d8b31d2bc629a25fefdd4eae960c0514e77a99800f14ffef6c8e5110aa6" ++
        "0ab2a7a861ce8489448fb208770778f723861df091ed29235d7600c586a8054dcd6c7c9dd8d004de" ++
        "c265009046347ec9b3a829b3a6fecd131ffb1e67b93de710c1c678d92fe60c262990cce75ca99f4e" ++
        "f0764e48f2f082495e279c" &&
      pf.zW == 30748589196762399499545216076277308208032746201778082463474204203484609851982 &&
      pf.zR == 2979800408306723812736144852804316936831353513173197926365436927421180121358 &&
      pf.zAlpha == 9581370035100470499236989986714360031983416663663996261353083845337032880652 &&
      zkStatementNat 1 97 1337 w0 == yN &&
      execVerifyR1csNizk 1 97 1337 yN pf &&
      execVerifyR1csNizk 1 97 1337 yN pfIO &&
      wConj != w0 && zkPolyValue 1 97 1337 wConj == zkPolyValue 1 97 1337 w0 &&
      execVerifyR1csNizk 1 97 1337 yN (execProveR1csDet 1 97 1337 yPt wConj 11 22 33 44) &&
      execVerifyR1csNizk (q - 1) (q - 1) (q - 1) yMax.toNat
        (execProveR1csDet (q - 1) (q - 1) (q - 1) yMax w0 11 22 33 44) &&
      execVerifyR1csNizk 0 7 3 yLin.toNat (execProveR1csDet 0 7 3 yLin 5 11 22 33 44) &&
      execVerifyR1csNizk 3 0 5 yNoLin.toNat (execProveR1csDet 3 0 5 yNoLin w0 11 22 33 44))
  let yConst := CurvePoint.smulQ 1337 ss512Gen
  let yTwisted := CurvePoint.add yPt (.affine 0 0)
  let pointRejects : List (String × Nat × Nat × Nat × Nat × ExecR1csZkProof) := [
    ("a2 + 1", 2, 97, 1337, yN, pf),
    ("a1 + 1", 1, 98, 1337, yN, pf),
    ("a0 + 1", 1, 97, 1338, yN, pf),
    ("a2 + q", 1 + q, 97, 1337, yN, pf),
    ("a1 + q", 1, 97 + q, 1337, yN, pf),
    ("a0 + q", 1, 97, 1337 + q, yN, pf),
    ("another Y", 1, 97, 1337, (pointStmt 1 97 1337 (w0 + 1)).toNat, pf),
    ("shifted statement (a0 + 1, Y + G)", 1, 97, 1338, (CurvePoint.add yPt ss512Gen).toNat, pf),
    ("Y = 0", 1, 97, 1337, 0, pf),
    ("Y off the curve", 1, 97, 1337, yN + 1, pf),
    ("the number P(w) in place of the point", 1, 97, 1337, zkPolyValue 1 97 1337 w0, pf),
    ("-Y", 1, 97, 1337, yPt.neg.toNat, pf),
    ("Y + a point of order 2", 1, 97, 1337, yTwisted.toNat, pf),
    ("zW + 1", 1, 97, 1337, yN, { pf with zW := (pf.zW + 1) % q }),
    ("zR + 1", 1, 97, 1337, yN, { pf with zR := (pf.zR + 1) % q }),
    ("zAlpha + 1", 1, 97, 1337, yN, { pf with zAlpha := (pf.zAlpha + 1) % q }),
    ("zW + q", 1, 97, 1337, yN, { pf with zW := pf.zW + q }),
    ("zR + q", 1, 97, 1337, yN, { pf with zR := pf.zR + q }),
    ("zAlpha + q", 1, 97, 1337, yN, { pf with zAlpha := pf.zAlpha + q }),
    ("commW + G", 1, 97, 1337, yN, { pf with commW := CurvePoint.add pf.commW ss512Gen }),
    ("ann1 + G", 1, 97, 1337, yN, { pf with ann1 := CurvePoint.add pf.ann1 ss512Gen }),
    ("ann2 + G", 1, 97, 1337, yN, { pf with ann2 := CurvePoint.add pf.ann2 ss512Gen }),
    ("a proof made with w + 1", 1, 97, 1337, yN,
      execProveR1csDet 1 97 1337 yPt (w0 + 1) 11 22 33 44),
    ("a constant polynomial", 0, 0, 1337, yConst.toNat,
      execProveR1csDet 0 0 1337 yConst 5 11 22 33 44)
  ]
  let wronglyAccepted := pointRejects.filterMap fun (label, a2, a1, a0, y, π) ↦
    if execVerifyR1csNizk a2 a1 a0 y π then some label else none
  let wronglySigned := pointRejects.filterMap fun (label, a2, a1, a0, y, π) ↦
    if (execStatelessSnarkBridgePos defaultOracles a2 a1 a0 y π).isSome then some label else none
  let zkOracle := (defaultOracles.find? (·.id == zkVerifierId)).getD default
  let bridged := execStatelessSnarkBridgePos defaultOracles 1 97 1337 yN pf
  assertCond s!"Point proof: every one-change mutation of an honest proof is rejected and nothing is signed for it {wronglyAccepted} {wronglySigned}"
    (wronglyAccepted.isEmpty && wronglySigned.isEmpty && pointRejects.length == 24 &&
      yTwisted.onCurveB &&
      bridged.map (·.lit) == some { atom := .snark 1 97 1337 yN, expected := true } &&
      bridged.any (fun a ↦ a.witness.length == 1 &&
        a.witness.all (execBlsVerify zkOracle.pubKey a.lit)))

  -- 7. Studio flow through `EditorState.update`: a commitment condition and a private proof, each
  -- locked, then opened or proven
  let stOneBlobPol :=
    ((initialEditorState.update (.selectSavedPolicy "data_check")).update
      (.commitValues "My Bid" [777] 12345)).update
      (.setCommitmentMatch true "c6" 777 false)
  let htmlOneBlobPol := renderFullStudioPage stOneBlobPol
  let cBid ← sampleDepositCoinsIO (Policy.atom (.kzg "c6" 0 777)).toNNF
  let cBezoutLed ← sampleDepositCoinsIO (Policy.not (.atom (.kzg "audit" 0 0))).toNNF
  let stAfterBidSeal := ([
    UIAction.setSecretNameDraft "Bid Vault",
    UIAction.setSecretDraft "BID-777-WINNING-KEY",
    UIAction.sealSecret cBid,
    UIAction.setTab 1,
    UIAction.setCommitmentMatch true "audit" 0 true
  ]).foldl EditorState.update stOneBlobPol
  let htmlSecComm := renderFullStudioPage stAfterBidSeal
  let stLedOpened := ([
    UIAction.setSecretNameDraft "Audit Alert",
    UIAction.setSecretDraft "AUDIT-BUGS-FOUND-KEY",
    UIAction.sealSecret cBezoutLed,
    UIAction.openCommitment "c6" none,
    UIAction.openCommitment "audit" none
  ]).foldl EditorState.update stAfterBidSeal
  let htmlLedOpened := renderFullStudioPage stLedOpened
  let bidUnlocked := (stLedOpened.ledger.find? (·.secretName == "Bid Vault")).getD default
  let bezoutUnlocked := (stLedOpened.ledger.find? (·.secretName == "Audit Alert")).getD default
  let st0 := initialEditorState.update (.publishCustomRecord "Oracle Table" 11 22 33 44)
  assertCond "Commitment Match: 1-blob ledger commitments, zero saved instances, Lock Secret on-the-fly, & 1-click Open with 0 signers"
    (kzgEntries.all (fun e ↦ e.tableEntries.length == 1) &&
      starterInstances.isEmpty &&
      stAfterBidSeal.policyInstances.isEmpty &&
      st0.kzgEntries.any (fun e ↦ e.id == "rec6" && evalPolyModQ e.proverCoeffs 3 == 44) &&
      (htmlOneBlobPol.splitOn ">Commitment<").length ≥ 2 &&
      (htmlOneBlobPol.splitOn ">Commitments Chain</button>").length ≥ 2 &&
      (htmlOneBlobPol.splitOn "Save Instance").length == 1 &&
      (htmlOneBlobPol.splitOn ">My Bid = 777</text>").length ≥ 2 &&
      (htmlSecComm.splitOn ">My Bid").length ≥ 2 &&
      stAfterBidSeal.livePolicySummary == "Security Audit ≠ 0" &&
      (htmlLedOpened.splitOn "✓ Opened: 777").length ≥ 2 &&
      bidUnlocked.unlockedProof?.isSome &&
      bidUnlocked.verified &&
      bezoutUnlocked.unlockedProof?.isSome &&
      bezoutUnlocked.verified)

  -- Private proof: register a statement on the Ledger, lock a secret under it, then prove
  let customSecretW := 91234
  let customTargetY := zkStatementNat 1 97 1337 customSecretW
  let stZkPol := ([
    UIAction.selectSavedPolicy "secret_proof",
    UIAction.registerZkConstraint "Founder Passcode" 1 97 1337 customSecretW,
    UIAction.updateInstanceLeaf [] (.snark 1 97 1337 customTargetY),
    UIAction.setSecretNameDraft "FounderZK Vault",
    UIAction.setSecretDraft "ZK-CONSTRAINT-CHAIN-OK"
  ]).foldl EditorState.update initialEditorState
  let htmlZkLock := renderFullStudioPage stZkPol
  let cZkCustom ← sampleDepositCoinsIO stZkPol.canvas.toPolicy.toNNF
  let stZkSealed := stZkPol.update (.sealSecret cZkCustom)
  let some zkCustomProof ← execProveR1csIO 1 97 1337 customTargetY customSecretW
    | throw <| IO.userError "No proof for the right w"
  let stZkProven := stZkSealed.update (.emitWorldEventsNow [.snarkPos 1 97 1337 customTargetY zkCustomProof])
  let htmlZkProven := renderFullStudioPage stZkProven
  let zkVaultEntry := (stZkProven.ledger.find? (·.secretName == "FounderZK Vault")).getD default
  assertCond "Private proofs: registering keeps P(w)=y public without storing w, and Prove unlocks the secret"
    (stZkPol.zkConstraints.any (fun t ↦ t.title == "Founder Passcode" && t.sampleY == customTargetY) &&
      (htmlZkLock.splitOn ">Private Proofs Chain</button>").length ≥ 2 &&
      (htmlZkLock.splitOn "ZK Constraints Chain").length == 1 &&
      (htmlZkLock.splitOn "Founder Passcode").length ≥ 2 &&
      stZkSealed.activeTab == 2 &&
      zkVaultEntry.unlockedProof?.isSome &&
      zkVaultEntry.verified &&
      (htmlZkProven.splitOn "Private Proofs Chain</span></h2>").length ≥ 2 &&
      (htmlZkProven.splitOn "ZK Constraints Chain").length == 1 &&
      (htmlZkProven.splitOn "✓ Proven").length ≥ 2)

  let stCustom := ([
    UIAction.createNewPolicy "Oracle + Proof Gate",
    UIAction.setGateKind [] .andGate,
    UIAction.updateLeaf [0] (.kzg "rec6" 3 44),
    UIAction.updateLeaf [1] (.snark 0 7 3 yLinear),
    UIAction.toggleStructureMode,
    UIAction.setSecretNameDraft "Merger Vault Key",
    UIAction.setSecretDraft "MERGER-SECRET-9000"
  ]).foldl EditorState.update st0
  let coins1 ← sampleDepositCoinsIO stCustom.canvas.toPolicy.toNNF
  let stSealed := stCustom.update (.sealSecret coins1)
  let sealedBid := (stSealed.ledger.headD default).blob.blobId
  assertCond "Named secret 'Merger Vault Key' sealed onto Ledger"
    (stSealed.ledger.length == 1 &&
      (stSealed.ledger.headD default).secretName == "Merger Vault Key")

  -- Expand the policy panel on the Ledger, then step the clock with two events
  let stExpanded := (stSealed.update (.toggleLedgerPolicy sealedBid)).update (.stepWorld [
    .kzgEvent "rec6" 3 44,
    .snarkPos 0 7 3 yLinear zkLinear
  ])
  let topEntry := stExpanded.ledger.headD default
  assertCond "Named secret auto-unlocks inline on Ledger with expanded Policy Tree"
    (topEntry.unlockedProof?.isSome && topEntry.verified &&
      stExpanded.expandedBlobIds.contains sealedBid)

  let htmlPage1 := renderFullStudioPage (stExpanded.update (.setTab 1))
  let htmlPage2 := renderFullStudioPage (stExpanded.update (.setTab 2))
  let htmlLedger := renderFullStudioPage stExpanded
  assertCond "Unified Lock Secret & Multi-Chain Ledger pages are minimal (zero 'Slot' labels) and render Policy Tree"
    ((htmlPage1.splitOn "Atomic").length ≥ 2 &&
      (htmlPage1.splitOn "Composed").length ≥ 2 &&
      (htmlPage1.splitOn "Lock Secret").length ≥ 3 &&
      (htmlPage1.splitOn "Slot").length == 1 &&
      (htmlPage2.splitOn "Slot").length == 1 &&
      (htmlLedger.splitOn "Secrets Chain</span></h2>").length ≥ 2 &&
      (htmlLedger.splitOn "Commitments Chain</span></h2>").length ≥ 2 &&
      (htmlLedger.splitOn "Private Proofs Chain</span></h2>").length ≥ 2 &&
      (htmlLedger.splitOn "Public Proofs Chain</span></h2>").length ≥ 2 &&
      (htmlLedger.splitOn "Signatures Chain</span></h2>").length ≥ 2 &&
      (htmlLedger.splitOn "Chain</span></h2>").length == 6 &&
      (htmlLedger.splitOn "ZK Constraints Chain").length == 1 &&
      (htmlLedger.splitOn "Policy Tree · Oracle + Proof Gate").length ≥ 2)

  -- 8. Public proof predicates, and parameters chosen on `Lock Secret`
  -- 321 is the 3-digit tag of 42 under the prefix `ConDiS.PubWitness.Hash|`, computed outside Lean
  -- (Python `hashlib`); the same search there finds answers to puzzle #7 (the first is 436).
  let hTag42 := sha256TagMod1000 42
  let powSols := solvePubWitnessBounded .powNonce 7
  assertCond "Public Proof evaluates Factor(2021), SHA256(321), DiscreteLog(48694), and PoW(#7)"
    (hTag42 == 321 &&
      evalPubWitnessPred .factor 2021 43 &&
      !evalPubWitnessPred .factor 2021 2021 &&
      evalPubWitnessPred .hashMod 321 42 &&
      powSols.head? == some 436 &&
      evalPubWitnessPred .discreteLog 48694 19 &&
      !powSols.isEmpty &&
      execIsPubWitnessUnsatisfiable .factor 97 &&
      execIsPubWitnessUnsatisfiable .discreteLog 0 &&
      execIsPubWitnessUnsatisfiable .powNonce 0)

  -- Edit `pub_witness` template on the fly twice (Factor(2021) & DiscreteLog(48694)) and lock
  -- directly.
  let stInst1Pre := ([
    UIAction.selectSavedPolicy "pub_witness",
    UIAction.updateInstanceLeaf [] (.pubWitness .factor 2021),
    UIAction.setSecretNameDraft "Factor Bounty",
    UIAction.setSecretDraft "FACTOR-2021-UNLOCKED"
  ]).foldl EditorState.update initialEditorState
  let cInst1 ← sampleDepositCoinsIO stInst1Pre.canvas.toPolicy.toNNF
  let stAfter1 := stInst1Pre.update (.sealSecret cInst1)

  let stInst2Pre := ([
    UIAction.selectSavedPolicy "pub_witness",
    UIAction.updateInstanceLeaf [] (.pubWitness .discreteLog 48694),
    UIAction.setSecretNameDraft "DLP Escape",
    UIAction.setSecretDraft "DLOG-19-UNLOCKED"
  ]).foldl EditorState.update stAfter1
  let cInst2 ← sampleDepositCoinsIO stInst2Pre.canvas.toPolicy.toNNF
  let stAfter2 := stInst2Pre.update (.sealSecret cInst2)

  -- Step 1: reveal w=43 for Factor(2021) only -> Factor Bounty unlocks, DLP Escape stays locked.
  let stTick1 := stAfter2.update (.stepWorld [.pubWitnessPos .factor 2021 43])
  let facEntry := (stTick1.ledger.find? (·.secretName == "Factor Bounty")).getD default
  let dlogEntry1 := (stTick1.ledger.find? (·.secretName == "DLP Escape")).getD default
  assertCond "Two secrets locked from on-the-fly template edits evolve independently; Factor(2021) unlocks with w=43"
    (facEntry.unlockedProof?.isSome && facEntry.verified &&
      dlogEntry1.unlockedProof?.isNone &&
      stTick1.revealedWitnesses.contains (.pubWitness .factor 2021, 43))

  -- Step 2: reveal w=19 for 5^w ≡ 48694 (mod 65537): the second secret unlocks and its Ledger row
  -- reads `solved 19`.
  let stTick2 := stTick1.update (.stepWorld [.pubWitnessPos .discreteLog 48694 19])
  let dlogEntry2 := (stTick2.ledger.find? (·.secretName == "DLP Escape")).getD default
  let htmlTick2 := renderFullStudioPage stTick2
  assertCond "Second secret unlocks on Discrete Log witness and its Ledger row reads `solved 19`"
    (dlogEntry2.unlockedProof?.isSome && dlogEntry2.verified &&
      (htmlTick2.splitOn "solved 19").length ≥ 2)

  -- The open policy with parameters unchosen and chosen, and in edit mode. The page shows no
  -- commitment value before it is typed or opened, and value fields start empty.
  let stLiveSwap := initialEditorState.update (.selectSavedPolicy "htlc_swap")
  let htmlLiveSwap := renderFullStudioPage stLiveSwap
  let htmlLiveSwapPicked :=
    renderFullStudioPage (stLiveSwap.update (.updateInstanceLeaf [0, 1] defaultPwAtom))
  let stStructSwap := stLiveSwap.update .toggleStructureMode
  let htmlStructSwap := renderFullStudioPage stStructSwap
  let stPureComm := initialEditorState.update (.selectSavedPolicy "data_check")
  let htmlPureComm := renderFullStudioPage stPureComm
  let htmlPickTrial :=
    renderFullStudioPage (stPureComm.update (.setCommitmentMatch false "trial" 0 false))
  let stSwitchExam := stPureComm.update (.setCommitmentMatch false "exam" 0 false)
  let htmlSwitchExam := renderFullStudioPage stSwitchExam
  let stTypedExam := stSwitchExam.update (.setCommitmentMatch true "exam" 42 false)
  let htmlTypedExam := renderFullStudioPage stTypedExam
  let stSelBezout := stPureComm.update (.setCommitmentMatch false "audit" 0 true)
  let htmlSelBezout := renderFullStudioPage stSelBezout
  let stPureZk :=
    (initialEditorState.update (.selectSavedPolicy "secret_proof")).update
      (.registerZkConstraint "test" 0 0 0 54321)
  let newZkTpl := stPureZk.zkConstraints.getLastD default
  let htmlPureZk := renderFullStudioPage stPureZk
  let stPurePw :=
    (initialEditorState.update (.selectSavedPolicy "pub_witness")).update
      (.registerPubWitness "Alice DLog" .discreteLog 137)
  let newPwTpl := stPurePw.pubWitnessEntries.getLastD default
  let htmlPurePw := renderFullStudioPage stPurePw
  let stPureRel := initialEditorState.update (.selectSavedPolicy "time_after_sig")
  let htmlPureRel := renderFullStudioPage stPureRel
  let htmlPickedRel := renderFullStudioPage (stPureRel.update (.updateInstanceAfter [] 21600))
  assertCond "Lock Secret leaves parameters unselected until chosen, derives Public Proofs & Private Proofs cleanly, and leaks zero values"
    ((htmlLiveSwap.splitOn ">proof ?</text>").length ≥ 2 &&
      (htmlLiveSwapPicked.splitOn "Swap code").length ≥ 2 &&
      (htmlLiveSwap.splitOn ">Public Proofs Chain</button>").length ≥ 2 &&
      (htmlLiveSwap.splitOn "inst-pwtgt-").length == 1 &&
      (htmlStructSwap.splitOn ">a code or answer</text>").length ≥ 2 &&
      (htmlStructSwap.splitOn ">after a delay</text>").length ≥ 2 &&
      (htmlPureComm.splitOn ">? = ?</text>").length ≥ 2 &&
      (htmlPureComm.splitOn "Choose commitment...").length ≥ 2 &&
      (htmlPickTrial.splitOn "Trial = ?").length ≥ 2 &&
      commitRowOk htmlPureComm htmlPickTrial &&
      (htmlSwitchExam.splitOn "Contest = ?").length ≥ 2 &&
      (htmlSwitchExam.splitOn "value=\"42\"").length == 1 &&
      (htmlTypedExam.splitOn "Contest = 42").length ≥ 2 &&
      (htmlTypedExam.splitOn "value=\"42\"").length ≥ 2 &&
      (htmlPureZk.splitOn "inst-y-0").length == 1 &&
      (htmlPurePw.splitOn ">Public Proofs Chain</button>").length ≥ 2 &&
      (htmlPurePw.splitOn "Alice DLog").length ≥ 2 &&
      evalPubWitnessPred .discreteLog newPwTpl.target 137 &&
      !(newZkTpl.a2 == 1 && newZkTpl.a1 == 97 && newZkTpl.a0 == 1337) &&
      zkStatementNat newZkTpl.a2 newZkTpl.a1 newZkTpl.a0 54321 == newZkTpl.sampleY &&
      (htmlPureComm.splitOn "Saved Instances:").length == 1 &&
      (htmlPureComm.splitOn ">Time<").length ≥ 2 &&
      (htmlPureComm.splitOn "Time after Signature").length ≥ 2 &&
      (htmlPureRel.splitOn "TIME +?").length ≥ 2 &&
      (htmlPickedRel.splitOn "TIME +6h").length ≥ 2 &&
      (htmlSelBezout.splitOn "[sealed]").length == 1 &&
      (htmlSelBezout.splitOn "Sealed").length == 1 &&
      (htmlSelBezout.splitOn "+ New commitment").length ≥ 2 &&
      (htmlSelBezout.splitOn "class=\"pf-chip pf-shown pf-com\"").length ≥ 2 &&
      (htmlSelBezout.splitOn ">Post commitment</button>").length ≥ 2 &&
      (htmlSelBezout.splitOn "(now:").length == 1)

  -- 9. Dynamic Elapsed Time (`Now + 1s`, `Now + 1m`, `Now + 24h`, `Now + 1w`, `Now + 1mo` resolved at lock time)
  let t0 := defaultStartUnixSec
  let emptyWorld1 := initialEditorState.update (.stepWorld [])
  let emptyWorld2 := emptyWorld1.update (.stepWorld [])
  let blockedNotTime := CanvasNode.wrapNodeOp .notGate (.leaf (.time 86400))
  let blockedNotAfter :=
    CanvasNode.wrapNodeOp .notGate (.gate (.afterGate 21600) [.leaf (.sig "pk1" "ok")])
  assertCond "1-second Unix UTC schedule roundtrips & beacon emits timestamps obliviously (even on empty ledger)"
    (formatBeaconUtc t0 == "2026-11-24 09:00:00 UTC" &&
      formatBeaconUtc (t0 + 1) == "2026-11-24 09:00:01 UTC" &&
      formatBeaconUtc (t0 + 86400) == "2026-11-25 09:00:00 UTC" &&
      formatDuration 1 == "1s" &&
      formatDuration 60 == "1m" &&
      formatDuration 86400 == "24h" &&
      formatDuration 604800 == "1w" &&
      formatDuration 2592000 == "1mo" &&
      utcToBeaconRound 2026 11 25 9 0 0 == t0 + 86400 &&
      emptyWorld2.ledger.isEmpty &&
      emptyWorld2.bulletin.any (fun a ↦ a.lit == { atom := .time (t0 + 1), expected := true }) &&
      emptyWorld2.bulletin.any (fun a ↦ a.lit == { atom := .time (t0 + 2), expected := true }) &&
      blockedNotTime == .leaf (.time 86400) &&
      blockedNotAfter == .gate (.afterGate 21600) [.leaf (.sig "pk1" "ok")])

  -- Dynamic `Now + 1s` edited on the fly: resolves relative to `currentTime` at each lock.
  let stDyn1Pre := ([
    UIAction.selectSavedPolicy "timelock",
    UIAction.setElapsedDuration 1,
    UIAction.setSecretNameDraft "Flash Secret #1",
    UIAction.setSecretDraft "FLASH-1S-FIRST"
  ]).foldl EditorState.update initialEditorState
  let cDyn1 ← sampleDepositCoinsIO stDyn1Pre.canvas.toPolicy.toNNF
  let stDyn1Locked := stDyn1Pre.update (.sealSecret cDyn1)
  let stDyn1After1s := stDyn1Locked.update (.stepWorld [])
  let stAtNextDay := stDyn1After1s.update (.stepWorldBy 86400 [])
  let stDyn2Pre := ([
    UIAction.setTab 1,
    UIAction.setSecretNameDraft "Flash Secret #2",
    UIAction.setSecretDraft "FLASH-1S-SECOND"
  ]).foldl EditorState.update stAtNextDay
  let cDyn2 ← sampleDepositCoinsIO stDyn2Pre.canvas.toPolicy.toNNF
  let stDyn2Locked := stDyn2Pre.update (.sealSecret cDyn2)
  let dyn2Before := (stDyn2Locked.ledger.find? (·.secretName == "Flash Secret #2")).getD default
  let stDyn2After1s := stDyn2Locked.update (.stepWorld [])
  let dyn2After := (stDyn2After1s.ledger.find? (·.secretName == "Flash Secret #2")).getD default
  assertCond "On-the-fly `Now + 1s` resolves dynamically relative to `currentTime` at each lock"
    ((stDyn1After1s.ledger.headD default).unlockedProof?.isSome &&
      dyn2Before.blob.policy == .atom (.time (t0 + 86402)) &&
      dyn2Before.unlockedProof?.isNone &&
      dyn2After.unlockedProof?.isSome &&
      dyn2After.verified)

  -- 10. Atomic `Time` (`Now + Δ`) vs the composed `Time after Signature`, a Time gate over a
  -- signature: its waiting time starts when the signature is given, not at locking.
  let stAbsPol := initialEditorState.update (.selectSavedPolicy "timelock")
  let htmlAbsPol := renderFullStudioPage stAbsPol
  let stTasBase := initialEditorState.update (.selectSavedPolicy "time_after_sig")
  let htmlTasPol := renderFullStudioPage stTasBase
  let stTasPre := ([
    UIAction.updateInstanceAfter [] 21600,
    UIAction.updateInstanceLeaf [0] (.sig "pk2" blobScopeTag),
    UIAction.setSecretNameDraft "Exploit Advisory Key",
    UIAction.setSecretDraft "RESPONSIBLE-DISCLOSURE-6H"
  ]).foldl EditorState.update stTasBase
  let cTas ← sampleDepositCoinsIO stTasPre.canvas.toPolicy.toNNF
  let stTasLocked := stTasPre.update (.sealSecret cTas)
  let tasBid :=
    ((stTasLocked.ledger.find? (·.secretName == "Exploit Advisory Key")).getD default).blob.blobId
  -- The Security Auditor signs at t0 + 1s, so +6h (21600s) means the secret opens at t0 + 21601s.
  let stRelR1 := stTasLocked.update (.stepWorld [.sigEvent "pk2" tasBid true])
  let stRelR360 := stRelR1.update (.stepWorldBy 21599 [])
  let entryAtR360 := (stRelR360.ledger.find? (·.secretName == "Exploit Advisory Key")).getD default
  let stRelR361 := stRelR360.update (.stepWorld [])
  let entryAtR361 := (stRelR361.ledger.find? (·.secretName == "Exploit Advisory Key")).getD default
  assertCond "Atomic Time has zero Add Event clutter; Time after Signature opens exactly 6h after the signature"
    ((htmlAbsPol.splitOn ">Set</button>").length == 1 &&
      (htmlAbsPol.splitOn "Save Instance").length == 1 &&
      (htmlAbsPol.splitOn "+ Add Event").length == 1 &&
      (htmlAbsPol.splitOn "After Event").length == 1 &&
      (htmlAbsPol.splitOn "Now +").length ≥ 2 &&
      (htmlTasPol.splitOn "After event +").length ≥ 2 &&
      (htmlTasPol.splitOn "TIME +?").length ≥ 2 &&
      (htmlTasPol.splitOn "inst-trigkind-").length == 1 &&
      stRelR360.currentTime == t0 + 21600 &&
      entryAtR360.unlockedProof?.isNone &&
      stRelR361.currentTime == t0 + 21601 &&
      entryAtR361.unlockedProof?.isSome &&
      entryAtR361.verified)

  -- 11. A Time gate over an AND (`AFTER +6h (pk₁ ∧ pk₂)` built in a custom policy → unlocks at max(t₁,t₂)+21600)
  let stGovPre := ([
    UIAction.createNewPolicy "DAO Timelock",
    UIAction.setGateKind [] .andGate,
    UIAction.updateLeaf [0] (.sig "pk1" blobScopeTag),
    UIAction.updateLeaf [1] (.sig "pk2" blobScopeTag),
    UIAction.wrapNode [] (.afterGate 21600),
    UIAction.toggleStructureMode,
    UIAction.setSecretNameDraft "DAO Execution Key",
    UIAction.setSecretDraft "DAO-TIMELOCK-EXEC-OK"
  ]).foldl EditorState.update initialEditorState
  let cGov ← sampleDepositCoinsIO stGovPre.canvas.toPolicy.toNNF
  let stGov0 := stGovPre.update (.sealSecret cGov)
  let govBid := ((stGov0.ledger.find? (·.secretName == "DAO Execution Key")).getD default).blob.blobId
  let stGovR3 := ([
    UIAction.stepWorld [.sigEvent "pk1" govBid true],
    UIAction.stepWorld [],
    UIAction.stepWorld [.sigEvent "pk2" govBid true]
  ]).foldl EditorState.update stGov0
  let stGovR362 := stGovR3.update (.stepWorldBy 21599 [])
  let govAtR362 := (stGovR362.ledger.find? (·.secretName == "DAO Execution Key")).getD default
  let stGovR363 := stGovR362.update (.stepWorld [])
  let govAtR363 := (stGovR363.ledger.find? (·.secretName == "DAO Execution Key")).getD default
  assertCond "Time gate `AFTER +6h (pk₁ ∧ pk₂)` unlocks exactly +21600s after second signature"
    (stGovR362.currentTime == t0 + 21602 &&
      govAtR362.unlockedProof?.isNone &&
      stGovR363.currentTime == t0 + 21603 &&
      govAtR363.unlockedProof?.isSome &&
      govAtR363.verified)

  -- 12. A signature is bound to one secret: `@blob` becomes that secret's `blobId`, so a signature
  -- for one secret does not open another. The `SIGN` card shows the authority's key label.
  let stSigLive := initialEditorState.update (.selectSavedPolicy "single_sig")
  let htmlUnpickedSig := renderFullStudioPage stSigLive
  let htmlBoardSig :=
    renderFullStudioPage (stSigLive.update (.updateInstanceLeaf [] (.sig "pk1" blobScopeTag)))
  let htmlStructSig := renderFullStudioPage (stSigLive.update .toggleStructureMode)
  let stVaultA := ([
    UIAction.selectSavedPolicy "single_sig",
    UIAction.setSecretNameDraft "Vault Alpha",
    UIAction.setSecretDraft "VAULT-ALPHA-SECRET"
  ]).foldl EditorState.update initialEditorState
  let cVaultA ← sampleDepositCoinsIO stVaultA.canvas.toPolicy.toNNF
  let stVaultASealed := stVaultA.update (.sealSecret cVaultA)
  let stVaultB := ([
    UIAction.selectSavedPolicy "single_sig",
    UIAction.setSecretNameDraft "Vault Beta",
    UIAction.setSecretDraft "VAULT-BETA-SECRET"
  ]).foldl EditorState.update stVaultASealed
  let cVaultB ← sampleDepositCoinsIO stVaultB.canvas.toPolicy.toNNF
  let stBothSealed := stVaultB.update (.sealSecret cVaultB)
  let entryAlpha0 := (stBothSealed.ledger.find? (·.secretName == "Vault Alpha")).getD default
  let entryBeta0 := (stBothSealed.ledger.find? (·.secretName == "Vault Beta")).getD default
  let bidAlpha := entryAlpha0.blob.blobId
  let bidBeta := entryBeta0.blob.blobId
  -- Authority pk₁ signs only Vault Alpha's blobId -> Vault Alpha unlocks, Vault Beta stays locked.
  let stAfterAlphaSig := stBothSealed.update (.stepWorld [.sigEvent "pk1" bidAlpha true])
  let entryAlpha1 := (stAfterAlphaSig.ledger.find? (·.secretName == "Vault Alpha")).getD default
  let entryBeta1 := (stAfterAlphaSig.ledger.find? (·.secretName == "Vault Beta")).getD default
  let stAfterBetaSig := stAfterAlphaSig.update (.stepWorld [.sigEvent "pk1" bidBeta true])
  let entryBeta2 := (stAfterBetaSig.ledger.find? (·.secretName == "Vault Beta")).getD default
  assertCond "Single Signature on-the-fly, key-only SIGN → Secret lock box SVG, and per-secret replay isolation"
    ((htmlStructSig.splitOn ">any authority</text>").length ≥ 2 &&
      (htmlUnpickedSig.splitOn ">authority ?</text>").length ≥ 2 &&
      (htmlUnpickedSig.splitOn "Choose authority...").length ≥ 2 &&
      (htmlBoardSig.splitOn "data-tip=\"Secret\"").length ≥ 2 &&
      (htmlBoardSig.splitOn "inst-preset-").length == 1 &&
      (htmlBoardSig.splitOn "Signs:").length == 1 &&
      (htmlBoardSig.splitOn "marker-end=\"url(#vdArrow)\"").length ≥ 2 &&
      (htmlBoardSig.splitOn ">Board (pk₁)</text>").length ≥ 2 &&
      bidAlpha != bidBeta &&
      entryAlpha0.blob.policy == .atom (.sig "pk1" bidAlpha) &&
      entryBeta0.blob.policy == .atom (.sig "pk1" bidBeta) &&
      entryAlpha1.unlockedProof?.isSome &&
      entryAlpha1.verified &&
      entryBeta1.unlockedProof?.isNone &&
      entryBeta2.unlockedProof?.isSome &&
      entryBeta2.verified)

  -- Wire codec roundtrip check on `pubWitness` + `Policy.after` + `EventAtom.after` blobs & policies
  assertCond "Wire codec roundtrips Public Proof & Time gate (`Policy.after`) blobs & policies losslessly"
    (decodePolicyFrames (encodePolicyFrames stInst2Pre.canvas.toPolicy) ==
        some stInst2Pre.canvas.toPolicy &&
      decodePolicyFrames (encodePolicyFrames stGovPre.canvas.toPolicy) ==
        some stGovPre.canvas.toPolicy &&
      decodeBlobFrames (encodeBlobFrames govAtR363.blob) == some govAtR363.blob &&
      decodeBlobFrames (encodeBlobFrames dlogEntry2.blob) == some dlogEntry2.blob)

  -- 12b. HTTP layer (`applyClientRequestIO`): a request names a statement by its chain entry id,
  -- never by its numbers; a refused action leaves a notice and changes nothing.
  let stHttp0 := initialEditorState.update (.selectSavedPolicy "secret_proof")
  let stHttp1 ← applyClientRequestIO stHttp0
    "{\"kind\":\"instActiveSnark\",\"path\":\"root\",\"zkId\":\"rabin_pass\"}"
  let rabinTpl := (witnessPolyTemplates.find? (·.id == "rabin_pass")).getD default
  assertCond "HTTP: a message naming a chain entry by id selects exactly that statement"
    (stHttp1.canvas == .leaf (.snark rabinTpl.a2 rabinTpl.a1 rabinTpl.a0 rabinTpl.sampleY) &&
      rabinTpl.title == "Beneficiary Passcode" && stHttp1.notice.isEmpty)

  let stHttp2 ← applyClientRequestIO stHttp1
    "{\"kind\":\"instActiveSnark\",\"path\":\"root\",\"zkId\":\"no_such_entry\"}"
  let htmlHttp2 := renderFullStudioPage stHttp2
  let stHttp3 ← applyClientRequestIO stHttp2 "{\"kind\":\"setTab\",\"tab\":1}"
  assertCond "HTTP: an unknown entry id changes nothing and shows a notice until the next action"
    (stHttp2.canvas == stHttp1.canvas && stHttp2.noticeIsError &&
      (htmlHttp2.splitOn "class=\"notice notice-error\"").length ≥ 2 &&
      stHttp3.notice.isEmpty && !stHttp3.noticeIsError)

  let stHttpPw0 := initialEditorState.update (.setTab 2)
  let stHttpPw1 ← applyClientRequestIO stHttpPw0
    "{\"kind\":\"triggerPubWitnessNow\",\"pwId\":\"pw_factor\",\"secretText\":\"5\"}"
  let stHttpPw2 ← applyClientRequestIO stHttpPw1
    "{\"kind\":\"triggerPubWitnessNow\",\"pwId\":\"pw_factor\",\"secretText\":\"43\"}"
  assertCond "HTTP: Reveal by entry id refuses a wrong candidate and publishes a right one"
    (stHttpPw1.noticeIsError && stHttpPw1.revealedWitnesses.isEmpty &&
      stHttpPw1.worldLog == stHttpPw0.worldLog &&
      stHttpPw2.notice.isEmpty &&
      stHttpPw2.revealedWitnesses.contains (.pubWitness .factor 2021, 43))

  let htmlLedgerIds := renderFullStudioPage (initialEditorState.update (.setTab 2))
  let htmlZkIds := renderFullStudioPage stHttp1
  assertCond "Pages name statements by entry id; statement numbers stay out of the handlers"
    ((htmlLedgerIds.splitOn "submitProve('rabin_pass'").length ≥ 2 &&
      (htmlLedgerIds.splitOn "submitReveal('pw_factor'").length ≥ 2 &&
      (htmlLedgerIds.splitOn s!"y:{rabinTpl.sampleY}").length == 1 &&
      (htmlLedgerIds.splitOn "target:2021").length == 1 &&
      (htmlZkIds.splitOn "value=\"rabin_pass\" selected").length ≥ 2 &&
      (htmlZkIds.splitOn s!"value=\"{rabinTpl.a2},{rabinTpl.a1},{rabinTpl.a0},").length == 1)

  -- 13. Claim codes are a full SHA-256 hash lock (`PubPredKind.hashLock`). The reference values
  -- below were computed outside Lean (Python `hashlib`), so they check SHA-256, the domain prefix
  -- and the witness encoding together.
  let swapLockRef : Nat := 0x2dbabc5688ef2559fdcc94cfd464d31e41e7749c0adede7850781fcc4693d2e2
  let lockBlue := hashLockTarget "blue-heron-17"
  assertCond "Claim code: the lock is SHA-256 of the code (reference value); the witness reads back as text"
    (hashLockTarget demoSwapCode == swapLockRef &&
      swapClaimCode.target == swapLockRef &&
      claimCodeToNat "swap-alpha" == 1754200148851125335910497 &&
      natToClaimCode? (claimCodeToNat "swap-alpha") == some "swap-alpha" &&
      natToClaimCode? (claimCodeToNat "") == some "" &&
      natToClaimCode? (claimCodeToNat "clé-ñ-✓") == some "clé-ñ-✓" &&
      natToClaimCode? 0 == none &&
      revealedText .hashLock (claimCodeToNat "swap-alpha") == "“swap-alpha”" &&
      revealedText .factor 43 == "43")
  assertCond "Claim code: only the right code passes, no search finds it, it is never certified unsatisfiable"
    (evalPubWitnessPred .hashLock lockBlue (claimCodeToNat "blue-heron-17") &&
      !evalPubWitnessPred .hashLock lockBlue (claimCodeToNat "blue-heron-18") &&
      !evalPubWitnessPred .hashLock lockBlue 42 &&
      (solvePubWitnessBounded .hashLock lockBlue).isEmpty &&
      !execIsPubWitnessUnsatisfiable .hashLock lockBlue &&
      (execStatelessPubWitnessNeg defaultOracles .hashLock lockBlue).isNone &&
      decodePolicyFrames (encodePolicyFrames (.atom defaultPwAtom)) ==
        some (Policy.atom defaultPwAtom))

  -- A claim code registered from text through the HTTP layer: only its lock is kept, a wrong code
  -- is refused, the right code reveals itself and unlocks the secret.
  let stCode0 := initialEditorState.update (.selectSavedPolicy "pub_witness")
  let stCode1 ← applyClientRequestIO stCode0
    ("{\"kind\":\"registerPubWitness\",\"title\":\"Buyer Claim Code\"," ++
      "\"secretText\":\"blue-heron-17\",\"mode\":\"policy\",\"path\":\"root\"}")
  let codeTpl := stCode1.pubWitnessEntries.getLastD default
  let htmlCode1 := renderFullStudioPage stCode1
  let cCode ← sampleDepositCoinsIO stCode1.canvas.toPolicy.toNNF
  let stCode2 := ([
    UIAction.setSecretNameDraft "Swap Vault",
    UIAction.setSecretDraft "SWAP-VAULT-PAYLOAD",
    UIAction.sealSecret cCode
  ]).foldl EditorState.update stCode1
  let stCode3 ← applyClientRequestIO stCode2
    s!"\{\"kind\":\"triggerPubWitnessNow\",\"pwId\":\"{codeTpl.id}\",\"secretText\":\"blue-heron-18\"}"
  let stCode4 ← applyClientRequestIO stCode3
    s!"\{\"kind\":\"triggerPubWitnessNow\",\"pwId\":\"{codeTpl.id}\",\"secretText\":\" blue-heron-17 \"}"
  let htmlCode4 := renderFullStudioPage stCode4
  let swapVault := (stCode4.ledger.find? (·.secretName == "Swap Vault")).getD default
  assertCond "Claim code from text: the code is not kept, a wrong code is refused, the right one unlocks"
    (codeTpl.kind == .hashLock && codeTpl.target == lockBlue &&
      codeTpl.title == "Buyer Claim Code" &&
      stCode1.canvas == .leaf (.pubWitness .hashLock lockBlue) &&
      (htmlCode1.splitOn "blue-heron-17").length == 1 &&
      stCode3.noticeIsError && stCode3.revealedWitnesses.isEmpty &&
      (stCode3.ledger.find? (·.secretName == "Swap Vault")).any (·.unlockedProof?.isNone) &&
      stCode4.notice.isEmpty &&
      swapVault.unlockedProof?.isSome && swapVault.verified &&
      (htmlCode4.splitOn "Revealed “blue-heron-17”").length ≥ 2)

  -- A private proof registered from a phrase: only its statement is kept, a wrong or missing
  -- phrase is refused, the right phrase proves, and the page never shows the phrase.
  let stPhr0 := initialEditorState.update (.selectSavedPolicy "secret_proof")
  let stPhr1 ← applyClientRequestIO stPhr0
    ("{\"kind\":\"registerZkConstraint\",\"title\":\"Vault Phrase\"," ++
      "\"secretText\":\"zebra-orchid-secret\",\"mode\":\"policy\",\"path\":\"root\"}")
  let phrTpl := stPhr1.zkConstraints.getLastD default
  let htmlPhr1 := renderFullStudioPage stPhr1
  let cPhr ← sampleDepositCoinsIO stPhr1.canvas.toPolicy.toNNF
  let stPhr2 := ([
    UIAction.setSecretNameDraft "Phrase Vault",
    UIAction.setSecretDraft "PHRASE-VAULT-PAYLOAD",
    UIAction.sealSecret cPhr
  ]).foldl EditorState.update stPhr1
  let stPhr3 ← applyClientRequestIO stPhr2
    s!"\{\"kind\":\"proveZkConstraint\",\"zkId\":\"{phrTpl.id}\",\"secretText\":\"zebra-orchid-secrex\"}"
  let stPhr3b ← applyClientRequestIO stPhr3
    s!"\{\"kind\":\"proveZkConstraint\",\"zkId\":\"{phrTpl.id}\"}"
  let stPhr4 ← applyClientRequestIO stPhr3b
    s!"\{\"kind\":\"proveZkConstraint\",\"zkId\":\"{phrTpl.id}\",\"secretText\":\"zebra-orchid-secret\"}"
  let htmlPhr4 := renderFullStudioPage stPhr4
  let phraseVault := (stPhr4.ledger.find? (·.secretName == "Phrase Vault")).getD default
  assertCond "Private proof from a phrase: the phrase is not kept, a wrong or missing one is refused, the right one proves"
    (phrTpl.title == "Vault Phrase" &&
      phrTpl.sampleY ==
        zkStatementNat phrTpl.a2 phrTpl.a1 phrTpl.a0
          (codeToZkScalar phrTpl.a2 phrTpl.a1 phrTpl.a0 "zebra-orchid-secret") &&
      stPhr1.canvas == .leaf (.snark phrTpl.a2 phrTpl.a1 phrTpl.a0 phrTpl.sampleY) &&
      (htmlPhr1.splitOn "zebra-orchid-secret").length == 1 &&
      stPhr3.noticeIsError && stPhr3.bulletin.length == stPhr2.bulletin.length &&
      stPhr3b.noticeIsError && stPhr3b.bulletin.length == stPhr2.bulletin.length &&
      phraseVault.unlockedProof?.isSome && phraseVault.verified &&
      (htmlPhr4.splitOn "zebra-orchid-secret").length == 1 &&
      (htmlPhr4.splitOn "✓ Proven").length ≥ 2)

  -- Starter entries come from public demo codes. `recPoint` is pinned above to a value computed
  -- outside Lean.
  let recoveryRef : Nat := recPoint.toNat
  let (recX, recYc) := match recPoint with
    | .affine x y => (x, y)
    | .inf => (0, 0)
  let recFull :=
    s!"x = 0x{bytesToHex (natToBytesBE recX 65)} and y = 0x{bytesToHex (natToBytesBE recYc 65)}"
  let provenLit := fun (t : WitnessPolyTemplate) ↦
    ({ atom := .snark t.a2 t.a1 t.a0 t.sampleY, expected := true } : SignedLit)
  let stDemo0 := initialEditorState.update (.setTab 2)
  let stDemo1 ← applyClientRequestIO stDemo0
    "{\"kind\":\"proveZkConstraint\",\"zkId\":\"salted_cred\",\"secretText\":\"tulip-harbor-42\"}"
  let stDemo2 ← applyClientRequestIO stDemo1
    "{\"kind\":\"proveZkConstraint\",\"zkId\":\"rabin_pass\"}"
  let stDemo3 ← applyClientRequestIO stDemo2
    "{\"kind\":\"triggerPubWitnessNow\",\"pwId\":\"pw_code\"}"
  assertCond "Starters: the demo code proves (reference value), an empty field uses it, the demo claim code reveals"
    (recoveryCredential.sampleY == recoveryRef &&
      defaultZkAtom == .snark 1 97 1337 recoveryRef &&
      stDemo1.bulletin.any (fun a ↦ a.lit == provenLit recoveryCredential) &&
      !stDemo1.bulletin.any (fun a ↦ a.lit == provenLit rabinTpl) &&
      stDemo2.bulletin.any (fun a ↦ a.lit == provenLit rabinTpl) &&
      stDemo3.revealedWitnesses.contains (defaultPwAtom, claimCodeToNat demoSwapCode))

  -- The structure toolbar offers no NOT anywhere. A hand-made request can still wrap one, and a
  -- NOT over a claim code could never be met (nothing can prove a hash lock wrong): locking such a
  -- policy is refused.
  let stNot0 := initialEditorState.update (.selectSavedPolicy "pub_witness")
  let htmlNotBar := renderFullStudioPage (stNot0.update .toggleStructureMode)
  let htmlSigBar := renderFullStudioPage
    ((initialEditorState.update (.selectSavedPolicy "single_sig")).update .toggleStructureMode)
  let stNot1 ← applyClientRequestIO stNot0
    "{\"kind\":\"wrapNode\",\"path\":\"root\",\"gate\":\"not\"}"
  let stNot2 ← applyClientRequestIO stNot1
    "{\"kind\":\"sealSecret\",\"secretName\":\"Never\",\"secret\":\"x\"}"
  -- The same holds for a private code, on the leaf and on a gate that contains one.
  let stCode0 := initialEditorState.update (.selectSavedPolicy "secret_proof")
  let htmlCodeBar := renderFullStudioPage (stCode0.update .toggleStructureMode)
  let htmlCodeGateBar := renderFullStudioPage
    ((stCode0.update (.wrapNode [] .andGate)).update .toggleStructureMode)
  let htmlSigGateBar := renderFullStudioPage
    (((initialEditorState.update (.selectSavedPolicy "single_sig")).update
      (.wrapNode [] .andGate)).update .toggleStructureMode)
  let stCode1 ← applyClientRequestIO stCode0
    "{\"kind\":\"wrapNode\",\"path\":\"root\",\"gate\":\"not\"}"
  let stCode2 ← applyClientRequestIO stCode1
    "{\"kind\":\"sealSecret\",\"secretName\":\"Never\",\"secret\":\"x\"}"
  assertCond "NOT is not offered anywhere, and locking a hand-made NOT over a claim code or a private code is refused"
    ((htmlSigBar.splitOn "gate:'not'").length == 1 &&
      (htmlSigBar.splitOn ">NOT</button>").length == 1 &&
      (htmlNotBar.splitOn "gate:'not'").length == 1 &&
      stNot1.canvas == .gate .notGate [.leaf defaultPwAtom] &&
      stNot2.noticeIsError && stNot2.ledger.isEmpty &&
      (htmlCodeBar.splitOn "gate:'not'").length == 1 &&
      (htmlCodeGateBar.splitOn "gate:'not'").length == 1 &&
      (htmlSigGateBar.splitOn "gate:'not'").length == 1 &&
      stCode1.canvas == .gate .notGate [.leaf defaultZkAtom] &&
      stCode2.noticeIsError && stCode2.ledger.isEmpty &&
      (stCode2.notice.splitOn "a private code").length == 2 &&
      (stNot2.notice.splitOn "a claim code").length == 2 &&
      cannotBeDisproved (.after defaultZkAtom 360) && !cannotBeDisproved (.sig "pk1" "t"))

  -- The seeded swap secret opens when the starter's demo code is revealed on its own chain.
  let seedAct ← buildSeedDemoActionIO initialEditorState
  let stSeed := initialEditorState.update seedAct
  let stSeed1 ← applyClientRequestIO stSeed
    "{\"kind\":\"triggerPubWitnessNow\",\"pwId\":\"pw_code\"}"
  let swapSeed := (stSeed1.ledger.find? (·.secretName == "Atomic Swap Key")).getD default
  assertCond "The seeded swap secret opens once the starter's demo code is revealed on its chain"
    (swapSeed.policyName == "Swap Claim Code" &&
      swapSeed.unlockedProof?.isSome && swapSeed.verified)

  -- Only the holder of a private code proves it; "Simulate holder" and "Let the world act" are gone.
  let stNoSim ← applyClientRequestIO stDemo0
    "{\"kind\":\"simulateZkHolder\",\"zkId\":\"rabin_pass\"}"
  let stNoActs ← applyClientRequestIO stDemo0 "{\"kind\":\"worldActs\"}"
  let fullDemoPage := renderFullStudioPage stDemo0
  assertCond "Only a code's holder proves: Simulate holder and Let the world act are gone"
    (stNoSim.bulletin.isEmpty && stNoActs.bulletin.isEmpty &&
      (fullDemoPage.splitOn "Simulate holder").length == 1 &&
      (fullDemoPage.splitOn "simulateZkHolder").length == 1 &&
      (fullDemoPage.splitOn "Let the world act").length == 1 &&
      (fullDemoPage.splitOn "worldActs").length == 1 &&
      (fullDemoPage.splitOn "1 min/s").length == 1 &&
      (fullDemoPage.splitOn "+1 min").length ≥ 2)

  -- 14. Plain view. Outside the math view (between the `<!--math-->` markers), no page shows a
  -- formula, a hex tag or a round number. (`plainBody` still cuts at a `tech-drawer` element; the
  -- page has none.)
  let plainBody := fun (st : EditorState) ↦
    let main := ((renderStudioInner st).splitOn "<details class=\"tech-drawer\"").headD ""
    String.join <| (main.splitOn "<!--math-->").map fun part ↦
      match part.splitOn "<!--/math-->" with
      | _ :: rest@(_ :: _) => String.intercalate "<!--/math-->" rest
      | other => String.join other
  let jargon := ["w²", "·G", "SHA-256(", "mod 65537", "0x", "P(w)", "R(x, w)", "KZG", "NIZK",
    "Bézout", "Round #", "r#", "σ_", "Δ", "≡", "∧", "(mod q)"]
  let offenders := fun (text : String) ↦ jargon.filter fun j ↦ (text.splitOn j).length != 1
  let lockPages := starterPolicies.map fun sp ↦
    initialEditorState.update (.selectSavedPolicy sp.id)
  let structPages := lockPages.map (·.update .toggleStructureMode)
  -- A busy Ledger: seeded secrets, a proof, a revealed code, two opened commitments, a clock step,
  -- every policy panel open, and a refused answer.
  let seedBusy ← buildSeedDemoActionIO initialEditorState
  let stBusy0 := initialEditorState.update seedBusy
  let stBusy1 ← applyClientRequestIO stBusy0
    "{\"kind\":\"proveZkConstraint\",\"zkId\":\"salted_cred\"}"
  let stBusy2 ← applyClientRequestIO stBusy1
    "{\"kind\":\"triggerPubWitnessNow\",\"pwId\":\"pw_code\"}"
  let stBusy3 := (stBusy2.update (.openCommitment "audit" none)).update
    (.openCommitment "offer" none)
  let stBusy4 := stBusy3.update (.stepWorldBy 43200 [])
  let stBusy5 := stBusy4.ledger.foldl
    (fun st e ↦ st.update (.toggleLedgerPolicy e.blob.blobId)) stBusy4
  let stBusy6 ← applyClientRequestIO stBusy5
    "{\"kind\":\"triggerPubWitnessNow\",\"pwId\":\"pw_factor\",\"secretText\":\"5\"}"
  let ledgerPages := [stBusy0, stBusy1, stBusy2, stBusy3, stBusy4, stBusy5, stBusy6]
  let badPages := (lockPages ++ structPages ++ ledgerPages).filterMap fun st ↦
    match offenders (plainBody st) with
    | [] => none
    | js => some s!"{st.activeTab}:{st.activePolicyId}:{js}"
  let badLogs := stBusy5.worldLog.filter fun ln ↦ !(offenders ln).isEmpty
  assertCond s!"Plain view: no formula, hex tag or round number outside the math view {badPages} {badLogs}"
    (badPages.isEmpty && badLogs.isEmpty &&
      stBusy5.ledger.all (·.unlockedProof?.isSome) &&
      stBusy5.worldLog.any (fun ln ↦ (ln.splitOn "6h have passed since").length ≥ 2))

  -- The math view shows the statement with a short label of its point, the full lock, the
  -- commitment and the unlock time, and never the words "Round" or "r#". The full coordinates of
  -- a point are printed only by `zkMathText … true`, which no page calls.
  let htmlBusy := renderStudioInner stBusy5
  assertCond "Math view: exact statement, lock, commitment, and UTC unlock time with zero Round vocabulary"
    ((htmlBusy.splitOn (s!"<b>Public:</b> the point <span style=\"white-space:nowrap;\">" ++
        s!"{recPoint.shortLabel}</span></span>")).length ≥ 2 &&
      zkPointShort recoveryRef == recPoint.shortLabel &&
      ((zkMathText 1 97 1337 recoveryRef true).splitOn recFull).length == 2 &&
      (htmlBusy.splitOn "id=\"details-drawer\"").length == 1 &&
      (htmlBusy.splitOn "anyone can solve").length == 1 &&
      (htmlBusy.splitOn "anyone could solve").length == 1 &&
      (htmlBusy.splitOn "<b>Witness:</b> a number made from the private code, with (witness² + 97·witness + 1337)·G = point.").length ≥ 2 &&
      (htmlBusy.splitOn ("<b>Public:</b> the lock " ++
        "0x2dbabc5688ef2559fdcc94cfd464d31e41e7749c0adede7850781fcc4693d2e2</span>")).length ≥ 2 &&
      (htmlBusy.splitOn ("<b>Witness:</b> a code (text) with " ++
        "SHA-256(“ConDiS.ClaimCode.v1|” ‖ code) = lock")).length ≥ 2 &&
      (htmlBusy.splitOn "· unlocked 24 Nov 2026, 21:00:00 UTC").length ≥ 2 &&
      (htmlBusy.splitOn "Round").length == 1 &&
      (htmlBusy.splitOn "r#").length == 1 &&
      (htmlBusy.splitOn "unlocked at round").length == 1 &&
      (htmlBusy.splitOn "· blinded KZG").length ≥ 2 &&
      (htmlBusy.splitOn "<div class=\"math\">commitment 0x").length ≥ 2 &&
      (htmlBusy.splitOn "id=\"math-toggle\"").length ≥ 2 &&
      ((renderFullStudioPage stBusy5).splitOn "function toggleMath").length ≥ 2)

  -- 15. Ledger. A secret's policy panel says in words what the secret waits for, and every name in
  -- that sentence links to the entry it depends on. Events happen on their own chains, never on a
  -- secret's row.
  let stSeedLedger := stSeed.update (.setTab 2)
  let htmlSeedLedger := renderStudioInner stSeedLedger
  let fullSeedLedger := renderFullStudioPage stSeedLedger
  let htmlSeedOpen := renderStudioInner <| stSeedLedger.ledger.foldl
    (fun st e ↦ st.update (.toggleLedgerPolicy e.blob.blobId)) stSeedLedger
  let offerLink := renderBlobLink stSeedLedger (.kzg "offer" 0 250) "Buyout Offer"
  let recoveryLink := renderBlobLink stSeedLedger defaultZkAtom "Recovery Credential"
  let swapLink := renderBlobLink stSeedLedger defaultPwAtom "Swap Claim Code"
  let auditLink := renderBlobLink stSeedLedger (.kzg "audit" 0 0) "Security Audit"
  assertCond "Ledger: each seeded secret's policy panel says what it waits for, with links to its entries"
    ((htmlSeedOpen.splitOn
        s!"<b>Opens when</b> {offerLink} is opened and equals 250.").length == 2 &&
      (htmlSeedOpen.splitOn s!"<b>Opens when</b> {recoveryLink} is proven.").length == 2 &&
      (htmlSeedOpen.splitOn s!"<b>Opens when</b> {swapLink} is revealed.").length == 2 &&
      (htmlSeedOpen.splitOn
        s!"<b>Opens when</b> {auditLink} is opened and differs from 0, then 6h pass.").length == 2 &&
      -- With its panel closed a secret's row is one line: no sentence, no links.
      (htmlSeedLedger.splitOn "Opens when").length == 1 &&
      (htmlSeedLedger.splitOn "blob-link").length == 1 &&
      -- Each link has its target on a chain.
      (htmlSeedLedger.splitOn "class=\"chain-item\" id=\"entry-com-offer\"").length == 2 &&
      (htmlSeedLedger.splitOn "class=\"chain-item\" id=\"entry-com-audit\"").length == 2 &&
      (htmlSeedLedger.splitOn "class=\"chain-item\" id=\"entry-zk-salted_cred\"").length == 2 &&
      (htmlSeedLedger.splitOn "class=\"chain-item\" id=\"entry-pw-pw_code\"").length == 2 &&
      (fullSeedLedger.splitOn "function showEntry").length == 2 &&
      -- A secret's row carries no event controls.
      (htmlSeedLedger.splitOn "secret-steps").length == 1 &&
      (fullSeedLedger.splitOn "actOnSecretLit").length == 1 &&
      (fullSeedLedger.splitOn "submitSecretStep").length == 1 &&
      -- Explanations are one phrase per kind, on hover only: no entry carries its own.
      (htmlSeedLedger.splitOn s!"data-tip=\"{commitmentTip}\"").length == 6 &&
      (htmlSeedLedger.splitOn s!"data-tip=\"{privateCodeTip}\"").length == 4 &&
      (htmlSeedLedger.splitOn s!"data-tip=\"{publicWitnessTip .hashLock}\"").length == 2 &&
      (htmlSeedLedger.splitOn s!"data-tip=\"{publicWitnessTip .factor}\"").length == 3 &&
      -- Every hover explanation goes through the one tooltip: no native `title` tooltips are left.
      (htmlSeedLedger.splitOn " title=\"").length == 1 &&
      (htmlSeedLedger.splitOn "<title>").length == 1 &&
      (fullSeedLedger.splitOn "condis-tip").length ≥ 3 &&
      (htmlSeedLedger.splitOn "proves they know the").length == 1 &&
      (htmlSeedLedger.splitOn "stays private").length == 1 &&
      (htmlSeedLedger.splitOn "posted sealed for all to see").length == 1 &&
      -- Beside each chain runs a smaller one: a data tile per entry (4 + 5 + 3 + 3), whose
      -- picture is drawn from the entry's public data. No seeded secret asks for a signature.
      (htmlSeedLedger.splitOn "class=\"blob-tile ").length == 16 &&
      (htmlSeedLedger.splitOn " rail-first").length == 5 &&
      (htmlSeedLedger.splitOn " rail-last").length == 5 &&
      (htmlSeedLedger.splitOn "chain-joint").length == 1 &&
      (htmlSeedLedger.splitOn "No secret asks for a signature yet.").length == 2 &&
      blobPictureSvg "one blob".toUTF8 == blobPictureSvg "one blob".toUTF8 &&
      blobPictureSvg "one blob".toUTF8 != blobPictureSvg "another blob".toUTF8)

  let seedBlobOf := fun (name : String) ↦
    ((stSeed.ledger.find? (·.secretName == name)).getD default).blob.blobId
  let secretNamed := fun (st : EditorState) (name : String) ↦
    (st.ledger.find? (·.secretName == name)).getD default
  let recovBlob := seedBlobOf "Emergency Recovery Key"

  -- The actual policy opens in a panel on the secret: its diagram, and under it the sentence that
  -- puts the diagram into words.
  let stPanel := stSeedLedger.update (.toggleLedgerPolicy recovBlob)
  let htmlPanel := renderStudioInner stPanel
  let stPanelProven ← applyClientRequestIO stPanel
    "{\"kind\":\"proveZkConstraint\",\"zkId\":\"salted_cred\",\"secretText\":\"tulip-harbor-42\"}"
  let htmlPanelProven := renderStudioInner stPanelProven
  assertCond "Ledger: a secret's policy opens in a panel with its diagram and its sentence"
    ((htmlSeedLedger.splitOn "ledger-tree-panel").length == 1 &&
      (htmlPanel.splitOn "ledger-tree-panel").length == 2 &&
      (htmlPanel.splitOn "Policy Tree · Recovery Credential").length == 2 &&
      (htmlPanel.splitOn s!"<b>Opens when</b> {recoveryLink} is proven.").length == 2 &&
      (recoveryLink.splitOn "blob-link-tile blob-zk").length == 2 &&
      (htmlPanel.splitOn "Opens when").length == 2 &&
      (htmlPanel.splitOn "Depends on").length == 1 &&
      (secretNamed stPanelProven "Emergency Recovery Key").unlockedProof?.isSome &&
      (let recoveryDoneLink := renderBlobLink stPanelProven defaultZkAtom "Recovery Credential"
       (recoveryDoneLink.splitOn "blob-link-done").length == 2 &&
       (htmlPanelProven.splitOn s!"<b>Opened when</b> {recoveryDoneLink} is proven.").length == 2) &&
      policyDependencies (.after 21600 (.not (.atom (.kzg "audit" 0 0)))) == [.kzg "audit" 0 0])

  -- Seeded secrets open through events on their own chains: a commitment is opened, the clock is
  -- moved, a claim code is revealed.
  let stEmbargo1 ← applyClientRequestIO stSeedLedger
    "{\"kind\":\"openCommitment\",\"polyId\":\"audit\"}"
  let stEmbargo2 ← applyClientRequestIO stEmbargo1 "{\"kind\":\"stepWorld\",\"steps\":21600}"
  let stOffer1 ← applyClientRequestIO stSeedLedger
    "{\"kind\":\"openCommitment\",\"polyId\":\"offer\"}"
  let htmlPuzzleLedger := renderStudioInner (stAfter2.update (.setTab 2))
  assertCond "Ledger: seeded secrets open through events on their own chains"
    ((secretNamed stOffer1 "Asset Transfer Key").unlockedProof?.isSome &&
      (secretNamed stEmbargo1 "Exploit Embargo Key").unlockedProof?.isNone &&
      stEmbargo2.currentTime == stEmbargo1.currentTime + 21600 &&
      (secretNamed stEmbargo2 "Exploit Embargo Key").unlockedProof?.isSome &&
      stEmbargo2.worldLog.any (· == "Exploit Embargo Key unlocked.") &&
      (secretNamed stSeed1 "Atomic Swap Key").unlockedProof?.isSome)

  -- Signatures Chain. Signing happens there: one entry per signature that a secret asks for. The
  -- page offers Sign and no Decline. Escrow with Timeout opens when both sign, or after a day.
  let stEsc0 := initialEditorState.update (.selectSavedPolicy "escrow_timeout")
  let stEscUnset ← applyClientRequestIO stEsc0
    "{\"kind\":\"sealSecret\",\"secretName\":\"Escrow Key\",\"secret\":\"ESCROW-PAYLOAD\"}"
  let stEscReady := ([
    UIAction.updateInstanceLeaf [0, 0] (.sig "pk1" blobScopeTag),
    UIAction.updateInstanceLeaf [0, 1] (.sig "pk2" blobScopeTag),
    UIAction.updateInstanceLeaf [1] (.time 86400)
  ]).foldl EditorState.update stEsc0
  let stEsc1 ← applyClientRequestIO stEscReady
    "{\"kind\":\"sealSecret\",\"secretName\":\"Escrow Key\",\"secret\":\"ESCROW-PAYLOAD\"}"
  let escBlob := (secretNamed stEsc1 "Escrow Key").blob.blobId
  let signAs := fun (oid : String) (expected : Bool) ↦
    s!"\{\"kind\":\"triggerSigNow\",\"oracleId\":\"{oid}\",\"tag\":\"{escBlob}\",\"expected\":{expected}}"
  let htmlEsc1 := renderStudioInner stEsc1
  let htmlEscOpen := renderStudioInner (stEsc1.update (.toggleLedgerPolicy escBlob))
  let boardLink := renderBlobLink stEsc1 (.sig "pk1" escBlob) "Governance Board"
  let auditorLink := renderBlobLink stEsc1 (.sig "pk2" escBlob) "Security Auditor"
  let stEsc2 ← applyClientRequestIO stEsc1 (signAs "pk1" true)
  let htmlEsc2 := renderStudioInner stEsc2
  let stEscTwice ← applyClientRequestIO stEsc2 (signAs "pk1" true)
  let stEscStranger ← applyClientRequestIO stEsc1
    "{\"kind\":\"triggerSigNow\",\"oracleId\":\"pk1\",\"tag\":\"no-such-secret\",\"expected\":true}"
  let stEsc3 ← applyClientRequestIO stEsc2 "{\"kind\":\"stepWorld\",\"steps\":86400}"
  assertCond "Signatures Chain: authorities sign there and nothing offers Decline; Escrow with Timeout opens after a day with one signature"
    (stEscUnset.noticeIsError && stEscUnset.ledger.isEmpty &&
      stEsc1.ledger.length == 1 &&
      signatureRequests stEsc1 == [("pk1", escBlob), ("pk2", escBlob)] &&
      (htmlEsc1.splitOn "Signatures Chain</span></h2>").length == 2 &&
      (htmlEsc1.splitOn s!"class=\"chain-item\" id=\"entry-sig-pk2-{escBlob}\"").length == 2 &&
      (htmlEsc1.splitOn
        "Security Auditor <span class=\"entry-for\">for Escrow Key</span>").length == 2 &&
      (htmlEsc1.splitOn "expected:true})\">Sign</button>").length == 3 &&
      (htmlEsc1.splitOn "Decline").length == 1 &&
      (htmlEsc1.splitOn "expected:false").length == 1 &&
      (htmlEscOpen.splitOn (s!"<b>Opens when</b> ({boardLink} signs and {auditorLink} signs) " ++
        "or the clock reaches ")).length == 2 &&
      (htmlEsc1.splitOn "secret-steps").length == 1 &&
      (secretNamed stEsc2 "Escrow Key").unlockedProof?.isNone &&
      stEsc2.worldLog.any (· == "Governance Board signed for Escrow Key.") &&
      (htmlEsc2.splitOn "✓ Signed").length == 2 &&
      (htmlEsc2.splitOn "expected:true})\">Sign</button>").length == 2 &&
      stEscTwice.noticeIsError && stEscTwice.bulletin.length == stEsc2.bulletin.length &&
      stEscStranger.noticeIsError && stEscStranger.bulletin.length == stEsc1.bulletin.length &&
      stEsc3.currentTime == stEsc1.currentTime + 86400 &&
      (secretNamed stEsc3 "Escrow Key").unlockedProof?.isSome &&
      (secretNamed stEsc3 "Escrow Key").verified &&
      stEsc3.worldLog.any (· == "Escrow Key unlocked."))

  -- The clock only moves time: no authority signs behind the user's back.
  let stEscClock ← applyClientRequestIO stEsc1 "{\"kind\":\"stepWorld\",\"steps\":36000}"
  let noSignatures := fun (st : EditorState) ↦
    st.bulletin.all fun a ↦ match a.lit.atom with | .sig _ _ => false | _ => true
  -- Secret numbers follow the order of locking and stay put as newer secrets are added above.
  let numberedName := fun (html : String) (n : Nat) ↦
    match html.splitOn s!"\">#{n}</span>" with
    | _ :: after :: _ => (after.splitOn "</span>").headD ""
    | _ => ""
  assertCond "Ledger: the clock only moves time, secret numbers are stable"
    (stEscClock.currentTime == stEsc1.currentTime + 36000 && noSignatures stEscClock &&
      (secretNamed stEscClock "Escrow Key").unlockedProof?.isNone &&
      (htmlEsc1.splitOn "kind:'worldActs'").length == 1 &&
      (htmlEsc1.splitOn "kind:'toggleClockPause'").length ≥ 2 &&
      (htmlEsc1.splitOn ">Rewind</button>").length ≥ 2 &&
      ((numberedName htmlPuzzleLedger 1).splitOn ">Factor Bounty").length ≥ 2 &&
      ((numberedName htmlPuzzleLedger 2).splitOn ">DLP Escape").length ≥ 2)

  -- Live 1s clock (`tickClock`, `toggleClockPause`, `mkInitialStudioStateIO` starting from current
  -- UTC time, and `Rewind` returning to `startTime`).
  let stLiveInit ← mkInitialStudioStateIO
  let stLiveJumped ← applyClientRequestIO stLiveInit "{\"kind\":\"stepWorld\",\"steps\":3600}"
  let stLiveRewound ← applyClientRequestIO stLiveJumped "{\"kind\":\"replayWorld\"}"
  let stTick0 := ([
    UIAction.selectSavedPolicy "timelock",
    UIAction.setElapsedDuration 2
  ]).foldl EditorState.update initialEditorState
  let stTick1 ← applyClientRequestIO stTick0
    "{\"kind\":\"sealSecret\",\"secretName\":\"Auto-Tick Secret\",\"secret\":\"LIVE-CLOCK-OK\"}"
  let stTickWithNotice ← applyClientRequestIO (stTick1.update (.setTab 2))
    "{\"kind\":\"triggerPubWitnessNow\",\"pwId\":\"pw_factor\",\"secretText\":\"5\"}"
  let htmlTickRun := renderStudioInner stTickWithNotice
  let stAfterIdleTick ← applyClientRequestIO stTickWithNotice "{\"kind\":\"tickClock\"}"
  let stPaused ← applyClientRequestIO stAfterIdleTick "{\"kind\":\"toggleClockPause\"}"
  let htmlTickPaused := renderStudioInner stPaused
  let stWhilePaused ← applyClientRequestIO stPaused "{\"kind\":\"tickClock\"}"
  let stResumed ← applyClientRequestIO stWhilePaused "{\"kind\":\"toggleClockPause\"}"
  let stUnlockedOnTick ← applyClientRequestIO stResumed "{\"kind\":\"tickClock\"}"
  let stPrunedTicks :=
    (List.range 10).foldl (fun st _ ↦ st.update .tickWorld) stUnlockedOnTick
  assertCond "Live 1s clock: starts at current UTC time, rewinds cleanly, ticks +1s quietly, preserves notices, and respects Pause"
    (stLiveInit.startTime ≥ 1700000000 &&
      stLiveInit.currentTime == stLiveInit.startTime &&
      stLiveJumped.currentTime == stLiveInit.startTime + 3600 &&
      stLiveRewound.currentTime == stLiveInit.startTime &&
      stTickWithNotice.noticeIsError &&
      (htmlTickRun.splitOn "data-clock-run=\"true\"").length == 2 &&
      (htmlTickRun.splitOn ">Pause</button>").length == 2 &&
      (htmlTickRun.splitOn ">Paused</span>").length == 1 &&
      stAfterIdleTick.currentTime == t0 + 1 &&
      stAfterIdleTick.notice == stTickWithNotice.notice &&
      stAfterIdleTick.noticeIsError &&
      stAfterIdleTick.worldLog == stTickWithNotice.worldLog &&
      (secretNamed stAfterIdleTick "Auto-Tick Secret").unlockedProof?.isNone &&
      stPaused.clockPaused &&
      (htmlTickPaused.splitOn "data-clock-run=\"false\"").length == 2 &&
      (htmlTickPaused.splitOn ">Resume</button>").length == 2 &&
      (htmlTickPaused.splitOn ">Paused</span>").length == 2 &&
      stWhilePaused.currentTime == t0 + 1 &&
      !stResumed.clockPaused &&
      stUnlockedOnTick.currentTime == t0 + 2 &&
      (secretNamed stUnlockedOnTick "Auto-Tick Secret").unlockedProof?.isSome &&
      stUnlockedOnTick.worldLog.any (· == "Auto-Tick Secret unlocked.") &&
      stPrunedTicks.bulletin.length ≤ 3)

  -- A secret whose condition was settled the wrong way says so instead of waiting forever. Here
  -- the waiting period can never start: the audit opens as exactly the value it had to differ from.
  let auditValue :=
    ((initialEditorState.kzgEntries.find? (·.id == "audit")).map
      (fun e ↦ evalPolyModQ e.proverCoeffs 0)).getD 0
  let pLost : Policy := .after 21600 (.not (.atom (.kzg "audit" 0 auditValue)))
  let cLost ← sampleDepositCoinsIO pLost.toNNF
  let stLost0 :=
    (initialEditorState.update
      (.seedDemoSecrets [("Lost Embargo", "Embargo", pLost, "never-shown-payload", cLost)])).update
      (.setTab 2)
  let htmlLost0 := renderStudioInner stLost0
  let stLost1 := stLost0.update (.openCommitment "audit" none)
  let htmlLost1 := renderStudioInner stLost1
  let htmlLostOpen := renderStudioInner
    (stLost1.update (.toggleLedgerPolicy (secretNamed stLost1 "Lost Embargo").blob.blobId))
  assertCond "Ledger: a secret that can no longer open says so"
    (stLost0.ledger.length == 1 &&
      (htmlLost0.splitOn "kind:'openCommitment', polyId:'audit'").length == 2 &&
      (htmlLost0.splitOn "That can no longer happen.").length == 1 &&
      (secretNamed stLost1 "Lost Embargo").unlockedProof?.isNone &&
      (let auditOpenedLink := renderBlobLink stLost1 (.kzg "audit" 0 auditValue) "Security Audit"
       (htmlLostOpen.splitOn (s!"It needed: {auditOpenedLink} is opened and differs from {auditValue}, " ++
         "then 6h pass. That can no longer happen.")).length == 2) &&
      (htmlLost1.splitOn ">Cannot open</span>").length ≥ 2 &&
      (htmlLost1.splitOn "never-shown-payload").length == 1)

  -- 16. Lock Secret. A public proof condition names the object behind it in plain words; the
  -- math view says what is public and what the witness is. The chain it draws on sits in its row.
  -- (`aboveDetails` cuts the page at a `tech-drawer` element. The Details drawer is gone, so it
  -- returns the whole page.)
  let aboveDetails := fun (st : EditorState) ↦
    ((renderStudioInner st).splitOn "<details class=\"tech-drawer\"").headD ""
  let stPw := initialEditorState.update (.selectSavedPolicy "pub_witness")
  let htmlPw := aboveDetails stPw
  let stPwCode ← applyClientRequestIO stPw
    "{\"kind\":\"instActivePubWitness\",\"path\":\"root\",\"pwId\":\"pw_code\"}"
  let htmlPwCode := aboveDetails stPwCode
  let stPwFactor ← applyClientRequestIO stPw
    "{\"kind\":\"instActivePubWitness\",\"path\":\"root\",\"pwId\":\"pw_factor\"}"
  let htmlPwFactor := aboveDetails stPwFactor
  let pwRows := (htmlPwCode.splitOn "class=\"param-list\"").getLastD ""
  assertCond "Lock Secret: a public proof names its object, what is public and what the witness is"
    ((htmlPw.splitOn "Choose public proof...").length == 2 &&
      -- The row is the chain to pick from and nothing else: the sentence above the diagram says
      -- what must happen, so the row has no witness chip and no line of its own. The form under
      -- it is a strip (the code goes in, the lock comes out as a slot).
      (htmlPw.splitOn "class=\"pf-chip pf-slot\"").length == 2 &&
      (htmlPwCode.splitOn "class=\"pf-chip pf-shown\"").length == 2 &&
      (htmlPwCode.splitOn "<span>code</span>").length == 2 &&
      (htmlPw.splitOn "code or answer</span>").length == 1 &&
      (htmlPwCode.splitOn "class=\"pf-chain pick-pw\"").length == 2 &&
      (pwRows.splitOn ">Public Proofs Chain</button>").length == 2 &&
      (htmlPwCode.splitOn ">hashes to<svg").length == 2 &&
      (pwRows.splitOn "class=\"pf-rel\"").length == 2 &&
      -- (Only the form under the row has a math line of its own; the row's relation is in the
      -- policy formula, `∃code ∈ Ledger : SHA-256(“ConDiS.ClaimCode.v1|” ‖ code) = lock(…)`.)
      (htmlPwCode.splitOn
        "<div class=\"math\">SHA-256(“ConDiS.ClaimCode.v1|” ‖ code) = lock</div>").length == 2 &&
      (htmlPwCode.splitOn ("∃<b class=\"fk fk-pub\">code</b> ∈ Ledger : " ++
        "SHA-256(“ConDiS.ClaimCode.v1|” ‖ <b class=\"fk fk-pub\">code</b>) = lock(Swap Claim Code)")).length == 2 &&
      (htmlPwCode.splitOn "y = 0x").length == 1 &&
      (htmlPwCode.splitOn "class=\"mo\"").length == 1 &&
      (htmlPwCode.splitOn "class=\"po\"").length == 1 &&
      -- The chain is the picker: three entries, each with its data tile; the one in use is
      -- marked, and shown alone until the whole chain is asked for.
      (htmlPw.splitOn "class=\"chain-row chain-pick\"").length == 4 &&
      (htmlPw.splitOn "class=\"blob-tile blob-pw\"").length == 4 &&
      (htmlPw.splitOn "class=\"pick-all\"").length == 1 &&
      (htmlPwCode.splitOn "class=\"chain-row chain-pick chosen\"").length == 3 &&
      (htmlPwCode.splitOn ">Show all 3</span>").length == 2 &&
      (htmlPwCode.splitOn "cond-what").length == 1 &&
      (htmlPwCode.splitOn "<b>Witness:</b>").length == 1 &&
      stPwFactor.canvas == .leaf (.pubWitness .factor 2021) &&
      (htmlPwFactor.splitOn "<span>factor</span>").length == 1 &&
      (htmlPwFactor.splitOn "<div class=\"math\">factor divides 2021").length == 1 &&
      (htmlPwFactor.splitOn
        ("∃<b class=\"fk fk-pub\">factor</b> ∈ Ledger : <b class=\"fk fk-pub\">factor</b> divides 2021, " ++
          "1 &lt; <b class=\"fk fk-pub\">factor</b> &lt; 2021")).length == 2 &&
      -- The form creates a claim code and is shaped like the strip: the code goes in on the left,
      -- the lock comes out on the right. A link at the foot of the chain opens it.
      (htmlPw.splitOn "+ New claim code</summary>").length == 2 &&
      (htmlPw.splitOn ">+ New claim code</button>").length == 2 &&
      (htmlPw.splitOn "class=\"btn btn-new\"").length == 1 &&
      (htmlPw.splitOn "aria-label=\"Claim code\"").length == 2 &&
      (htmlPw.splitOn ">Post lock</button>").length == 2 &&
      (htmlPw.splitOn "New public witness").length == 1 &&
      (htmlPw.splitOn "btn-amber").length == 1 &&
      (starterPolicies.find? (·.id == "secret_proof")).map (·.title) == some "Private Proof" &&
      (starterPolicies.find? (·.id == "pub_witness")).map (·.title) == some "Public Proof")

  -- 16b. Status words say what each condition waits for once chosen. An opened commitment shows
  -- its value, and the empty field beside it asks for the value to compare with. The two kinds of
  -- proof condition are named Private Proof and Public Proof; no page uses the old names.
  let stCm0 :=
    (initialEditorState.update (.selectSavedPolicy "data_check")).update
      (.setCommitmentMatch false "trial" 0 false)
  let stCm1 := stCm0.update (.openCommitment "trial" none)
  let trialVal := ((initialEditorState.kzgEntries.find? (·.id == "trial")).map
    (fun e ↦ evalPolyModQ e.proverCoeffs 0)).getD 0
  let htmlCm0 := aboveDetails stCm0
  let htmlCm1 := aboveDetails stCm1
  let stZkPicked :=
    (initialEditorState.update (.selectSavedPolicy "secret_proof")).update
      (.updateInstanceLeaf [] defaultZkAtom)
  let htmlZkRow := aboveDetails stZkPicked
  let everyPage :=
    (lockPages ++ structPages ++ ledgerPages ++ [stCm0, stCm1, stZkPicked, stPwCode, stPwFactor]).map
      renderStudioInner
  let oldWords := ["◌ Waiting", "enter a value", "Public Witness", "Witness Relation",
    "witness relation", "Private Codes Chain", ">Private Code<", "WITNESS<", "Code (the witness)"]
  let oldWordsFound := oldWords.filter fun w ↦ everyPage.any fun h ↦ (h.splitOn w).length != 1
  assertCond s!"Lock Secret says what each condition waits for, and the old category names are gone {oldWordsFound}"
    ((htmlCm0.splitOn "<span class=\"pill pill-unknown\">◌ Not opened yet</span>").length == 2 &&
      (htmlCm0.splitOn "placeholder=\"type a value\"").length ≥ 2 &&
      (htmlCm1.splitOn s!"<span class=\"pill pill-info\">✓ Opened: {trialVal}</span>").length == 2 &&
      (htmlZkRow.splitOn "<span class=\"pill pill-unknown\">◌ Not proven yet</span>").length == 2 &&
      (htmlPwCode.splitOn "<span class=\"pill pill-unknown\">◌ Not revealed yet</span>").length == 2 &&
      (htmlPwFactor.splitOn "<span class=\"pill pill-unknown\">◌ Not solved yet</span>").length == 2 &&
      (htmlZkRow.splitOn ">Private Proof</span>").length ≥ 2 &&
      (htmlPw.splitOn ">Public Proof</span>").length ≥ 2 &&
      (htmlBusy.splitOn "Private Proofs Chain</span></h2>").length ≥ 2 &&
      (htmlBusy.splitOn "Public Proofs Chain</span></h2>").length ≥ 2 &&
      oldWordsFound.isEmpty)

  -- Nothing is filled in silently at lock time: an empty secret, an unchosen commitment, a
  -- comparison value nobody typed, and a value that is not a number are each refused with a
  -- notice. A reshaped diagram forgets which parameters and values were chosen.
  let stDc0 := initialEditorState.update (.selectSavedPolicy "data_check")
  let sealAs := fun (name secret : String) ↦
    s!"\{\"kind\":\"sealSecret\",\"secretName\":\"{name}\",\"secret\":\"{secret}\"}"
  let matchWith := fun (text : String) ↦
    "{\"kind\":\"setCommitmentMatch\",\"onSecretTab\":true,\"polyId\":\"trial\"," ++
      s!"\"yText\":\"{text}\",\"negated\":false}"
  let stDcEmpty ← applyClientRequestIO stDc0 (sealAs "Trial Key" "  ")
  let stDcNoComm ← applyClientRequestIO stDc0 (sealAs "Trial Key" "trial-payload")
  let stDcPicked ← applyClientRequestIO stDc0
    "{\"kind\":\"setCommitmentMatchAuto\",\"polyId\":\"trial\",\"hasFeed\":true,\"negated\":false}"
  let stDcUnset ← applyClientRequestIO stDcPicked (sealAs "Trial Key" "trial-payload")
  let stDcBad ← applyClientRequestIO stDcPicked (matchWith "abc")
  let stDcSet ← applyClientRequestIO stDcPicked (matchWith " 5 ")
  let stDcLocked ← applyClientRequestIO stDcSet (sealAs "Trial Key" "trial-payload")
  assertCond "Lock Secret: an unchosen condition or missing/invalid value is refused, never filled in silently"
    (stDcEmpty.noticeIsError && stDcEmpty.ledger.isEmpty &&
      stDcNoComm.noticeIsError && stDcNoComm.ledger.isEmpty &&
      (stDcNoComm.notice.splitOn "Choose a commitment").length == 2 &&
      stDcUnset.noticeIsError && stDcUnset.ledger.isEmpty &&
      (stDcUnset.notice.splitOn "Clinical Trial").length == 2 &&
      stDcBad.noticeIsError && stDcBad.editedValuePaths.isEmpty &&
      stDcSet.notice.isEmpty && stDcSet.canvas == .leaf (.kzg "trial" 0 5) &&
      !stDcSet.selectedFeedPaths.isEmpty && !stDcSet.editedValuePaths.isEmpty &&
      (stDcSet.update (.wrapNode [] .andGate)).selectedFeedPaths.isEmpty &&
      (stDcSet.update (.wrapNode [] .andGate)).editedValuePaths.isEmpty &&
      stDcLocked.ledger.length == 1 && stDcLocked.activeTab == 2 &&
      !stDcLocked.noticeIsError && stDcLocked.notice == "Locked “Trial Key”.")

  -- No starter has a negated row, kinds explain themselves in the hover bubble, and Enter in a
  -- field does what its button does.
  let htmlEscLock := renderStudioInner
    (initialEditorState.update (.selectSavedPolicy "escrow_timeout"))
  assertCond "Lock Secret: no negated rows, kinds explain themselves on hover, Enter submits"
    ((htmlEscLock.splitOn "class=\"pill pill-not\"").length == 1 &&
      -- Each signature row has the authorities to pick from and a link for a new one, with no
      -- witness chip of its own; the form shows a hidden signing key.
      (htmlEscLock.splitOn "class=\"pf-chip pf-shown pf-sig\"").length == 1 &&
      (htmlEscLock.splitOn "class=\"pf-chip pf-hidden pf-sig\"").length == 3 &&
      (htmlEscLock.splitOn "class=\"pf-chain pick-sig\"").length == 3 &&
      (htmlEscLock.splitOn ">+ New authority</button>").length == 3 &&
      (htmlPw.splitOn "class=\"pill pill-not\"").length == 1 &&
      (htmlEscLock.splitOn
        "Signed on the Signatures Chain once the secret is locked").length == 3 &&
      (htmlPw.splitOn
        s!"data-tip=\"{publicWitnessTip .hashLock}\">Public Proof</span>").length == 2 &&
      (htmlPw.splitOn ("event.key === 'Enter' &amp;&amp; !event.isComposing) " ++
        "{ submitSealSecret(); }")).length == 3 &&
      (htmlPw.splitOn " title=\"").length == 1)

  -- 17. Consistency and accessibility, checked on these pages: Lock Secret for each starter
  -- policy (plain and in structure mode) and three Ledger states.
  let pages5 : List String :=
    (lockPages ++ structPages ++ [stBusy5, stEsc1, stSeedLedger]).map renderStudioInner
  -- Attributes of every `<tag …>` in a page (the text up to the first `>`).
  let tagsOf := fun (html tag : String) ↦
    ((html.splitOn s!"<{tag} ").drop 1).map fun part ↦ (part.splitOn ">").headD ""
  let lacks := fun (text piece : String) ↦ (text.splitOn piece).length == 1
  let untypedButtons := pages5.flatMap fun html ↦
    (tagsOf html "button").filter fun attrs ↦ lacks attrs "type=\"button\""
  let unnamedFields := pages5.flatMap fun html ↦
    (tagsOf html "input" ++ tagsOf html "select").filter fun attrs ↦
      lacks attrs "aria-label=\"" && lacks attrs "type=\"hidden\"" &&
        lacks attrs "id=\"secret-name-input\"" && lacks attrs "id=\"secret-input\""
  -- A size such as `11.5px` in tenths (115); 0 when the text does not start with a number.
  let tenthsOf := fun (s : String) ↦
    let cs := s.toList.takeWhile fun ch ↦ ch.isDigit || ch == '.'
    let whole := (cs.takeWhile Char.isDigit).foldl (fun acc ch ↦ acc * 10 + (ch.toNat - 48)) 0
    let frac :=
      match cs.dropWhile Char.isDigit with
      | '.' :: d :: _ => d.toNat - 48
      | _ => 0
    whole * 10 + frac
  let sizesAfter := fun (text marker : String) ↦
    ((text.splitOn marker).drop 1).filterMap fun part ↦
      let part := (part.dropWhile (· == ' ')).toString
      if (part.toList.headD 'x').isDigit then some (tenthsOf part) else none
  let smallHtmlText := pages5.flatMap fun html ↦ (sizesAfter html "font-size:").filter (· < 110)
  let smallDiagramText := pages5.flatMap fun html ↦
    (sizesAfter html "font-size=\"").filter (· < 95)
  let smallCssText := (sizesAfter studioCss "font-size:").filter (· < 110)
  -- One green family, one red family, and the calmer violet of Private Proof: none of the shades
  -- they replaced is left in the pages or the stylesheet.
  let offFamily := ["#10b981", "#6ee7b7", "#047857", "#166534", "#d1fae5", "#b91c1c", "#f87171",
    "#fecaca", "#fff5f5", "#7e22ce", "#9333ea", "#f3e8ff"]
  let strayColours := offFamily.filter fun h ↦
    !(lacks studioCss h) || pages5.any (fun html ↦ !(lacks html h))
  assertCond s!"Consistency: buttons typed, fields named, text sizes above the floor, one green and one red {untypedButtons.length} {unnamedFields} {smallHtmlText} {smallDiagramText} {smallCssText} {strayColours}"
    (untypedButtons.isEmpty && unnamedFields.isEmpty &&
      smallHtmlText.isEmpty && smallDiagramText.isEmpty && smallCssText.isEmpty &&
      strayColours.isEmpty &&
      pages5.all (fun html ↦ (html.splitOn "aria-current=\"page\"").length == 2) &&
      (studioCss.splitOn ":focus-visible").length ≥ 2 && lacks studioCss "outline: none" &&
      lacks studioCss ".ledger-card" && lacks studioCss ".picker-pill" &&
      !(lacks studioCss ".chip-ok") && !(lacks studioCss "--ok-line") &&
      pages5.any (fun html ↦ !(lacks html "class=\"chip chip-ok\"")) &&
      pages5.any (fun html ↦ !(lacks html "class=\"pill pill-code\"")))

  -- 18. Policy header descriptions & symbolic formulas (`.policy-head-desc` + `Show math`):
  -- default unselected generic variant, parameter-selected concrete variant, and edit mode (the
  -- `Edit` button).
  let stHdSig := initialEditorState.update (.selectSavedPolicy "single_sig")
  let stHdSigPicked := stHdSig.update (.updateInstanceLeaf [] (.sig "pk1" blobScopeTag))
  let stHdSigStruct := stHdSig.update .toggleStructureMode
  let stHdTime := initialEditorState.update (.selectSavedPolicy "timelock")
  let stHdTimePicked := stHdTime.update (.setElapsedDuration 86400)
  let stHdComm0 := initialEditorState.update (.selectSavedPolicy "data_check")
  let stHdCommNeg := stHdComm0.update (.setCommitmentMatch true "audit" 0 true)
  let stHdZk := initialEditorState.update (.selectSavedPolicy "secret_proof")
  let stHdPw := initialEditorState.update (.selectSavedPolicy "pub_witness")
  let stHdRel := initialEditorState.update (.selectSavedPolicy "time_after_sig")
  let stHdRelPicked :=
    (stHdRel.update (.updateInstanceAfter [] 21600)).update
      (.updateInstanceLeaf [0] (.sig "pk1" blobScopeTag))
  let stHdSwap := initialEditorState.update (.selectSavedPolicy "htlc_swap")
  let stHdSwapPicked := ([
    UIAction.updateInstanceLeaf [0, 0] (.sig "pk1" blobScopeTag),
    UIAction.updateInstanceLeaf [0, 1] defaultPwAtom,
    UIAction.updateInstanceLeaf [1] (.time 86400)
  ]).foldl EditorState.update stHdSwap
  let stHdSwapStruct := stHdSwap.update .toggleStructureMode
  let stHdEsc := initialEditorState.update (.selectSavedPolicy "escrow_timeout")
  let stHdMf := initialEditorState.update (.selectSavedPolicy "multi_factor")
  let stHdMfPicked := ([
    UIAction.updateInstanceLeaf [0] (.time 86400),
    UIAction.switchLeafFeed [1, 0] (.kzg "trial" 0 0) true,
    UIAction.updateInstanceLeaf [1, 1] defaultZkAtom
  ]).foldl EditorState.update stHdMf
  assertCond "Policy header: generic unselected prose/formulas by default, concrete once selected, and Edit Structure"
    (renderPolicyHeadProse stHdSig == "Opens when a chosen authority signs the blob of this secret." &&
      renderPolicyHeadFormula stHdSig == "open(blob) ⇔ ∃signature ∈ Ledger : verify(‹authority›, blob, signature)" &&
      renderPolicyHeadProse stHdSigPicked == "Opens when Governance Board signs the blob of this secret." &&
      renderPolicyHeadFormula stHdSigPicked == "open(blob) ⇔ ∃signature ∈ Ledger : verify(pk₁, blob, signature)" &&
      renderPolicyHeadProse stHdSigStruct ==
        "Opens when a chosen authority signs the blob of this secret." &&
      renderPolicyHeadFormula stHdSigStruct == "open(blob) ⇔ ∃signature ∈ Ledger : verify(key, blob, signature)" &&
      renderPolicyHeadProse stHdTime ==
        "Opens once a chosen waiting period has passed since locking." &&
      renderPolicyHeadFormula stHdTime == "open(blob) ⇔ time(Ledger) ≥ now + ‹delay›" &&
      renderPolicyHeadProse stHdTimePicked == "Opens once 1d has passed since locking." &&
      renderPolicyHeadFormula stHdTimePicked == "open(blob) ⇔ time(Ledger) ≥ now + 24h" &&
      renderPolicyHeadProse stHdComm0 ==
        ("Opens when a chosen commitment on the Commitments Chain is opened " ++
          "and equals a chosen value.") &&
      renderPolicyHeadFormula stHdComm0 == "open(blob) ⇔ ∃opening ∈ Ledger : open(‹commitment›, opening) = ‹value›" &&
      renderPolicyHeadProse stDcPicked ==
        "Opens when Clinical Trial is opened on the Commitments Chain and equals a chosen value." &&
      renderPolicyHeadFormula stDcPicked == "open(blob) ⇔ ∃opening ∈ Ledger : open(Clinical Trial, opening) = ‹value›" &&
      renderPolicyHeadProse stDcSet ==
        "Opens when Clinical Trial is opened on the Commitments Chain and equals 5." &&
      renderPolicyHeadFormula stDcSet == "open(blob) ⇔ ∃opening ∈ Ledger : open(Clinical Trial, opening) = 5" &&
      renderPolicyHeadProse stHdCommNeg ==
        "Opens when Security Audit is opened on the Commitments Chain and differs from 0." &&
      renderPolicyHeadFormula stHdCommNeg == "open(blob) ⇔ ∃opening ∈ Ledger : open(Security Audit, opening) ≠ 0" &&
      renderPolicyHeadProse stHdZk ==
        "Opens when a holder proves knowledge of a chosen private code without revealing it." &&
      renderPolicyHeadFormula stHdZk == "open(blob) ⇔ ∃proof ∈ Ledger : verify(P(witness)·G = ‹point›, proof)" &&
      renderPolicyHeadProse stZkPicked ==
        "Opens when a holder proves knowledge of Recovery Credential without revealing the code." &&
      renderPolicyHeadFormula stZkPicked == "open(blob) ⇔ ∃proof ∈ Ledger : verify((witness² + 97·witness + 1337)·G = point(Recovery Credential), proof)" &&
      renderPolicyHeadProse stHdPw ==
        ("Opens when a chosen claim code or puzzle solution is published " ++
          "on the Public Proofs Chain.") &&
      renderPolicyHeadFormula stHdPw == "open(blob) ⇔ ∃witness ∈ Ledger : relation(‹statement›, witness)" &&
      renderPolicyHeadProse stPwCode ==
        "Opens when the code for Swap Claim Code is published on the Public Proofs Chain." &&
      renderPolicyHeadFormula stPwCode ==
        "open(blob) ⇔ ∃code ∈ Ledger : SHA-256(“ConDiS.ClaimCode.v1|” ‖ code) = lock(Swap Claim Code)" &&
      renderPolicyHeadFormula stPwFactor == "open(blob) ⇔ ∃factor ∈ Ledger : factor divides 2021, 1 < factor < 2021" &&
      renderPolicyHeadProse stHdRel ==
        "Opens a chosen waiting period after a chosen authority signs." &&
      renderPolicyHeadFormula stHdRel == "open(blob) ⇔ ‹delay› after (∃signature ∈ Ledger : verify(‹authority›, blob, signature))" &&
      renderPolicyHeadProse stHdRelPicked == "Opens 6h after Governance Board signs." &&
      renderPolicyHeadFormula stHdRelPicked == "open(blob) ⇔ 6h after (∃signature ∈ Ledger : verify(pk₁, blob, signature))" &&
      renderPolicyHeadProse stHdSwap ==
        ("Opens when (a chosen authority signs and a chosen public proof is published) " ++
          "or a waiting period passes.") &&
      renderPolicyHeadFormula stHdSwap ==
        "open(blob) ⇔ ((∃signature ∈ Ledger : verify(‹authority›, blob, signature)) ∧ (∃witness ∈ Ledger : relation(‹statement›, witness))) ∨ time(Ledger) ≥ now + ‹delay›" &&
      renderPolicyHeadProse stHdSwapPicked ==
        "Opens when (Governance Board signs and Swap Claim Code is revealed) or 24h pass." &&
      renderPolicyHeadFormula stHdSwapPicked ==
        "open(blob) ⇔ ((∃signature ∈ Ledger : verify(pk₁, blob, signature)) ∧ (∃code ∈ Ledger : SHA-256(“ConDiS.ClaimCode.v1|” ‖ code) = lock(Swap Claim Code))) ∨ time(Ledger) ≥ now + 24h" &&
      renderPolicyHeadProse stHdSwapStruct ==
        ("Opens when (a chosen authority signs and a chosen public proof is published) " ++
          "or a waiting period passes.") &&
      renderPolicyHeadFormula stHdSwapStruct ==
        "open(blob) ⇔ ((∃signature ∈ Ledger : verify(key, blob, signature)) ∧ (∃witness ∈ Ledger : relation(statement, witness))) ∨ time(Ledger) ≥ now + delay" &&
      renderPolicyHeadProse stHdEsc ==
        ("Opens when (a chosen authority signs and a chosen authority signs) or " ++
          "a waiting period passes.") &&
      renderPolicyHeadFormula stHdEsc ==
        "open(blob) ⇔ ((∃signature ∈ Ledger : verify(‹authority›, blob, signature)) ∧ (∃signature ∈ Ledger : verify(‹authority›, blob, signature))) ∨ time(Ledger) ≥ now + ‹delay›" &&
      renderPolicyHeadProse stEscReady ==
        "Opens when (Governance Board signs and Security Auditor signs) or 24h pass." &&
      renderPolicyHeadFormula stEscReady ==
        "open(blob) ⇔ ((∃signature ∈ Ledger : verify(pk₁, blob, signature)) ∧ (∃signature ∈ Ledger : verify(pk₂, blob, signature))) ∨ time(Ledger) ≥ now + 24h" &&
      renderPolicyHeadProse stHdMf ==
        ("Opens when a waiting period passes and (a chosen commitment equals a chosen value " ++
          "or a chosen private code is proven).") &&
      renderPolicyHeadFormula stHdMf ==
        ("open(blob) ⇔ time(Ledger) ≥ now + ‹delay› ∧ " ++
          "((∃opening ∈ Ledger : open(‹commitment›, opening) = ‹value›) ∨ (∃proof ∈ Ledger : verify(P(witness)·G = ‹point›, proof)))") &&
      renderPolicyHeadProse stHdMfPicked ==
        ("Opens when 24h pass and (Clinical Trial is opened and equals a chosen value " ++
          "or Recovery Credential is proven).") &&
      renderPolicyHeadFormula stHdMfPicked ==
        ("open(blob) ⇔ time(Ledger) ≥ now + 24h ∧ " ++
          "((∃opening ∈ Ledger : open(Clinical Trial, opening) = ‹value›) ∨ (∃proof ∈ Ledger : verify((witness² + 97·witness + 1337)·G = point(Recovery Credential), proof)))") &&
      (lockPages ++ structPages).all fun st ↦
        ((renderStudioInner st).splitOn "class=\"policy-head-desc\"").length == 2)

  -- 19. Registering a new signing authority (`+ New authority...` / `registerAuthority`) samples a
  -- fresh BLS keypair `(sk, pk = sk·G)`, selects it on the active leaf, names it in the sentence
  -- (`Escrow Agent`), the formula (`pk₄`) and the diagram (`Escrow… (pk₄)`), lists it on the
  -- `Signatures Chain` once locked, and unlocks on `Sign`.
  let stAuth0 := initialEditorState.update (.selectSavedPolicy "single_sig")
  let htmlAuth0 := renderStudioInner stAuth0
  let stAuth1 ← applyClientRequestIO stAuth0
    "{\"kind\":\"registerAuthority\",\"path\":\"root\",\"name\":\"Escrow Agent\",\"mode\":\"policy\"}"
  let auth4 := (signerOracles stAuth1.oracles).getLastD default
  let htmlAuth1 := renderStudioInner stAuth1
  let stAuthLocked ← applyClientRequestIO stAuth1 (sealAs "Agent Key" "agent-secret-payload")
  let agentBlob := (secretNamed stAuthLocked "Agent Key").blob.blobId
  let htmlAuthLed := renderStudioInner stAuthLocked
  let stAuthSigned ← applyClientRequestIO stAuthLocked
    s!"\{\"kind\":\"triggerSigNow\",\"oracleId\":\"pk4\",\"tag\":\"{agentBlob}\",\"expected\":true}"
  assertCond "New authority registration: fresh BLS keypair pk₄, auto-selection, Signatures Chain, and unlock"
    ((htmlAuth0.splitOn "+ New authority...</option>").length == 2 &&
      (htmlAuth0.splitOn "+ New authority</summary>").length == 2 &&
      auth4.id == "pk4" &&
      auth4.displayName == "Escrow Agent (pk₄)" &&
      auth4.pubKey != .inf && auth4.pubKey.inSubgroupB &&
      !(signerOracles initialEditorState.oracles).any (·.pubKey == auth4.pubKey) &&
      !stAuth1.noticeIsError &&
      renderPolicyHeadProse stAuth1 == "Opens when Escrow Agent signs the blob of this secret." &&
      renderPolicyHeadFormula stAuth1 == "open(blob) ⇔ ∃signature ∈ Ledger : verify(pk₄, blob, signature)" &&
      (htmlAuth1.splitOn ">Escrow… (pk₄)</text>").length == 2 &&
      (htmlAuthLed.splitOn "Escrow Agent <span class=\"entry-for\">for Agent Key</span>").length == 2 &&
      (secretNamed stAuthSigned "Agent Key").unlockedProof?.isSome &&
      (secretNamed stAuthSigned "Agent Key").verified)

  -- Two browser tabs share one state. A request that read the state before a pick made in the
  -- other tab (a clock tick takes about a second) must not store its result over that pick.
  let sharedRef ← IO.mkRef initialEditorState
  let sharedLock ← Std.Mutex.new ()
  let sharedSeenMs ← IO.mkRef (0 : Nat)
  let shared : StudioHandler :=
    { stateRef := sharedRef, lock := sharedLock, clockSeenMs := sharedSeenMs }
  let slowTick ← IO.asTask (shared.change fun st ↦ do IO.sleep 400; pure st)
  IO.sleep 100
  let afterPick ← shared.change fun st ↦ pure (st.update (.selectSavedPolicy "timelock"))
  let _ ← IO.wait slowTick
  let finalShared ← sharedRef.get
  assertCond "Two tabs at once: a slow request that read the state earlier does not undo a pick"
    (initialEditorState.activePolicyId != "timelock" &&
      afterPick.activePolicyId == "timelock" && finalShared.activePolicyId == "timelock")

  -- 20. Simplified atomic policy names (`Signature`, `Time`, `Commitment`) and no Details drawer.
  assertCond "Atomic policy names simplified to Signature, Time, Commitment, and Details drawer removed"
    (let hInit := renderStudioInner initialEditorState
     (starterPolicies.take 3).map (·.title) == ["Signature", "Time", "Commitment"] &&
       (hInit.splitOn ">Signature</span>").length ≥ 2 &&
       (hInit.splitOn ">Time</span>").length ≥ 2 &&
       (hInit.splitOn ">Commitment</span>").length ≥ 2 &&
       (hInit.splitOn "Single Signature").length == 1 &&
       (hInit.splitOn "Elapsed Time").length == 1 &&
       (hInit.splitOn "Commitment Match").length == 1 &&
       (hInit.splitOn "details-drawer").length == 1)

  -- 21. Built-in templates, atomic and composed, are fixed: no Rename and no Edit, and the server
  -- refuses both. Policies made with `+ New` are listed under Custom, next to `+ New`, and have
  -- one Edit button for their name and structure; while editing, the button reads Done and the
  -- policy's entry in the list is the field for its name. The header has no name row.
  let atomicTplIds := ["single_sig", "timelock", "data_check", "secret_proof", "pub_witness"]
  let composedTplIds :=
    ["time_after_sig", "time_after_reveal", "htlc_swap", "escrow_timeout", "multi_factor",
      "quorum", "vault_recovery"]
  let editBtn := "onclick=\"startPolicyEdit()\">Edit</button>"
  let doneBtn := "onclick=\"finishPolicyEdit()\">Done</button>"
  let nameField := "id=\"pol-title-input\""
  let nameInList := "<div class=\"dock-item active editing\">"
  let countIn (html pat : String) : Nat := (html.splitOn pat).length - 1
  let noNameRow (h : String) : Bool :=
    countIn h "<span class=\"pill pill-unknown\">Policy</span>" == 0 &&
      countIn h ">Rename</button>" == 0
  -- The part of the template list under one group label, up to the next divider.
  let groupPart (h label : String) : String :=
    (((h.splitOn s!"<div class=\"dock-section-lbl\">{label}</div>").getD 1 "").splitOn
      "<div class=\"dock-divider\"></div>").headD ""
  let pageOf (pid : String) : String :=
    renderStudioInner (initialEditorState.update (.selectSavedPolicy pid))
  let builtInFixed := (atomicTplIds ++ composedTplIds).all fun pid ↦
    let h := pageOf pid
    countIn h editBtn == 0 && countIn h doneBtn == 0 && countIn h nameField == 0 && noNameRow h
  let titleOf (st : EditorState) (pid : String) : Option String :=
    (st.savedPolicies.find? (·.id == pid)).map (·.title)
  let stSwapTpl := initialEditorState.update (.selectSavedPolicy "htlc_swap")
  let stSwapEdit ← applyClientRequestIO stSwapTpl "{\"kind\":\"toggleStructureMode\"}"
  let stSwapRen ← applyClientRequestIO stSwapTpl
    "{\"kind\":\"renameActivePolicy\",\"title\":\"Mine\"}"
  let stSigTpl := initialEditorState.update (.selectSavedPolicy "single_sig")
  let stSigEdit ← applyClientRequestIO stSigTpl "{\"kind\":\"toggleStructureMode\"}"
  -- A custom policy opens in edit mode; Done applies the typed name; Edit opens it again.
  let stNewPol ← applyClientRequestIO initialEditorState
    "{\"kind\":\"createNewPolicy\",\"title\":\"Board Release\"}"
  let htmlNewPol := renderStudioInner stNewPol
  let newId := stNewPol.activePolicyId
  let stNewDone ← applyClientRequestIO stNewPol
    "{\"kind\":\"toggleStructureMode\",\"title\":\"Board and Time\"}"
  let htmlNewDone := renderStudioInner stNewDone
  let stNewAgain ← applyClientRequestIO stNewDone "{\"kind\":\"toggleStructureMode\"}"
  let h0 := renderStudioInner initialEditorState
  assertCond "Built-in templates are fixed; custom policies, listed under Custom with + New, have one Edit"
    (builtInFixed &&
      !stSwapEdit.structureMode && titleOf stSwapRen "htlc_swap" == titleOf stSwapTpl "htlc_swap" &&
      !stSigEdit.structureMode &&
      countIn (groupPart h0 "Custom") "id=\"new-pol-name\"" == 1 &&
      countIn (groupPart h0 "Atomic") "id=\"new-pol-name\"" == 0 &&
      countIn (groupPart h0 "Composed") "<span>Time after Signature</span>" == 1 &&
      countIn (groupPart h0 "Composed") "<span>Time after Reveal</span>" == 1 &&
      stNewPol.structureMode && countIn htmlNewPol doneBtn == 1 &&
      countIn htmlNewPol nameInList == 1 && countIn (groupPart htmlNewPol "Custom") nameField == 1 &&
      noNameRow htmlNewPol &&
      !stNewDone.structureMode && titleOf stNewDone newId == some "Board and Time" &&
      stNewDone.policyNameDraft == "Board and Time" &&
      countIn htmlNewDone editBtn == 1 &&
      countIn (groupPart htmlNewDone "Custom") "<span>Board and Time</span>" == 1 &&
      stNewAgain.structureMode)

  -- 22. Editing never moves a policy to another group: a custom policy edited down to one
  -- condition stays under Custom and editable, and a built-in composed template changed through
  -- `update` (the page offers no Edit for it) stays under Composed.
  let stCustCut := stNewAgain.update (.deleteNode [1])
  let htmlCustCut := renderStudioInner stCustCut
  let custOneCondition :=
    match (stCustCut.savedPolicies.find? (·.id == newId)).map (·.policy) with
    | some (.atom _) => true
    | _ => false
  let stMfCut :=
    (initialEditorState.update (.selectSavedPolicy "multi_factor")).update (.deleteNode [1])
  let htmlMfCut := renderStudioInner stMfCut
  assertCond "Editing never moves a policy to another group (Atomic, Composed, Custom)"
    (custOneCondition && stCustCut.structureMode && !stCustCut.activePolicyIsFixed &&
      countIn htmlCustCut doneBtn == 1 && countIn (groupPart htmlCustCut "Custom") nameField == 1 &&
      countIn (groupPart htmlMfCut "Composed") "Multi-Factor Release" == 1 &&
      countIn (groupPart htmlMfCut "Atomic") "Multi-Factor Release" == 0)

  -- 23. Time is a gate like AND, OR and k-of-n: in a custom policy the gate row offers it and a
  -- condition's Combine row offers `+ Time`. There is no Relative Time template, and no template
  -- lets its events change kind. The page and every answer carry the same build tag, which makes
  -- an open tab load itself again after the studio is restarted with another script.
  let htmlGateSel := renderStudioInner (stNewAgain.update (.selectNode []))
  let htmlLeafSel := renderStudioInner (stNewAgain.update (.selectNode [0]))
  let stTimeGate := stNewAgain.update (.wrapNode [] (.afterGate 21600))
  let htmlTimeGate := renderStudioInner (stTimeGate.update (.selectNode []))
  let fullPage := renderFullStudioPage initialEditorState
  let tagIn (h : String) : String :=
    (((h.splitOn "data-build=\"").getD 1 "").splitOn "\"").headD ""
  let allTplPages := (atomicTplIds ++ composedTplIds).map pageOf
  assertCond "Time is a gate beside AND, OR and k-of-n; no Relative Time; a tab reloads itself after an upgrade"
    (countIn htmlGateSel "gate:'after', delta:21600})\">Time</button>" == 1 &&
      countIn htmlGateSel ">k-of-n</button>" == 1 &&
      countIn htmlLeafSel "gate:'after', delta:21600})\">+ Time</button>" == 1 &&
      countIn htmlLeafSel "wrapWithTime" == 0 &&
      countIn htmlTimeGate "TIME +6h" ≥ 1 && countIn htmlTimeGate ">Unwrap Time</button>" == 1 &&
      allTplPages.all (fun h ↦
        countIn h "Relative Time" == 0 && countIn h "inst-trigkind-" == 0 && countIn h "AFTER +" == 0) &&
      countIn h0 "Relative Time" == 0 &&
      tagIn fullPage == studioAssetsTag && tagIn h0 == studioAssetsTag &&
      studioAssetsTag.length == 12 &&
      countIn studioClientJs "window.location.reload()" == 1)

  -- 24. A signature's exact check is in the policy's formula above the diagram: a signature is on
  -- the Ledger and verifies for the blob of this secret. The Signature row has no math line of its
  -- own.
  let stSig24 := (initialEditorState.update (.selectSavedPolicy "single_sig")).update
    (.updateInstanceLeaf [] (.sig "pk1" blobScopeTag))
  let htmlSig24 := renderStudioInner stSig24
  let htmlSig24Unset := renderStudioInner (initialEditorState.update (.selectSavedPolicy "single_sig"))
  assertCond "Each condition is stated exactly in the formula above the diagram; the rows have no math lines"
    (countIn htmlSig24 "∃<b class=\"fk fk-sig\">signature</b> ∈ Ledger : verify(pk₁, " == 1 &&
      countIn (renderStudioInner stZkPicked) "<div class=\"math\">(witness² + 97·witness + 1337)·G" == 0 &&
      countIn (renderStudioInner stZkPicked)
        ("∃<b class=\"fk fk-priv\">proof</b> ∈ Ledger : verify(" ++
          "(witness² + 97·witness + 1337)·G = point(Recovery Credential), " ++
          "<b class=\"fk fk-priv\">proof</b>)") == 1 &&
      -- The word bound on the Ledger keeps its colour wherever the condition uses it.
      countIn htmlSig24 ", <b class=\"fk fk-sig\">signature</b>)" == 1 &&
      -- The banner is the one place that says `verify(`: no row repeats it.
      countIn htmlSig24 "verify(" == 1 && countIn htmlSig24Unset "verify(" == 1 &&
      countIn htmlSig24Unset "<i class=\"fslot\">authority</i>" ≥ 1)

  -- 25. The chain entry a condition uses, clicked again, is deselected: the condition stays and
  -- is unchosen again, as before anything was picked (a commitment's typed value goes too).
  let stSig25 := (initialEditorState.update (.selectSavedPolicy "single_sig")).update
    (.updateInstanceLeaf [] (.sig "pk1" blobScopeTag))
  let htmlSig25 := renderStudioInner stSig25
  let stSig25Off ← applyClientRequestIO stSig25 "{\"kind\":\"clearLeafChoice\",\"path\":\"root\"}"
  let stMf25 := (initialEditorState.update (.selectSavedPolicy "multi_factor")).update
    (.updateInstanceLeaf [1, 0] (.kzg "trial" 0 5))
  let stMf25Off ← applyClientRequestIO stMf25 "{\"kind\":\"clearLeafChoice\",\"path\":\"1.0\"}"
  assertCond "Clicking the chain entry in use again deselects it; the condition stays, unchosen"
    (countIn htmlSig25 "kind:'clearLeafChoice'" ≥ 1 &&
      countIn htmlSig25 "data-tip=\"In use. Click again to deselect it.\"" ≥ 1 &&
      stSig25.selectedFeedPaths.contains [] && !stSig25Off.selectedFeedPaths.contains [] &&
      stSig25Off.canvas == stSig25.canvas &&
      renderPolicyHeadFormula stSig25Off == "open(blob) ⇔ ∃signature ∈ Ledger : verify(‹authority›, blob, signature)" &&
      stMf25.selectedFeedPaths.contains [1, 0] && !stMf25Off.selectedFeedPaths.contains [1, 0] &&
      !stMf25Off.editedValuePaths.contains [1, 0])

  -- 26. Quorum and Vault Recovery show the `k of n` gate. A group cannot name one authority
  -- twice: one signature would meet both rows, so a `2 of 3` could be met by one signer. The
  -- picker greys the authority out, and the server refuses the pick and, for a duplicate made
  -- some other way, the lock.
  let stQ26 := initialEditorState.update (.selectSavedPolicy "quorum")
  let stQ26One := stQ26.update (.updateInstanceLeaf [0] (.sig "pk1" blobScopeTag))
  let stQ26Dup := stQ26One.update (.updateInstanceLeaf [1] (.sig "pk1" blobScopeTag))
  let stQ26Ok :=
    (stQ26One.update (.updateInstanceLeaf [1] (.sig "pk2" blobScopeTag))).update
      (.updateInstanceLeaf [2] (.sig "pk3" blobScopeTag))
  let stQ26Refused ← applyClientRequestIO stQ26One
    "{\"kind\":\"instActiveSigAuth\",\"path\":\"1\",\"oracleId\":\"pk1\"}"
  let stQ26Picked ← applyClientRequestIO stQ26One
    "{\"kind\":\"instActiveSigAuth\",\"path\":\"1\",\"oracleId\":\"pk2\"}"
  let stQ26NoLock ← applyClientRequestIO stQ26Dup
    "{\"kind\":\"sealSecret\",\"secretName\":\"x\",\"secret\":\"y\"}"
  let htmlQ26 := renderStudioInner stQ26One
  let stVault26 := initialEditorState.update (.selectSavedPolicy "vault_recovery")
  assertCond "Quorum and Vault Recovery use k of n; a group cannot name one authority twice"
    (stQ26.canvas.toPolicy == .threshold 2 [.atom (.sig "pk1" blobScopeTag),
        .atom (.sig "pk2" blobScopeTag), .atom (.sig "pk3" blobScopeTag)] &&
      renderPolicyHeadProse stQ26Ok ==
        "Opens when at least 2 of: Governance Board signs; Security Auditor signs; Price Oracle signs." &&
      (renderPolicyHeadProse stVault26).startsWith "Opens when a chosen private code is proven or (" &&
      stQ26.takenSigners [1] blobScopeTag == [] &&
      stQ26One.takenSigners [1] blobScopeTag == ["pk1"] &&
      stQ26One.takenSigners [0] blobScopeTag == [] &&
      stQ26One.takenSigners [1] "another statement" == [] &&
      stQ26One.repeatedSigner? == none && stQ26Ok.repeatedSigner? == none &&
      stQ26Dup.repeatedSigner? == some "pk1" &&
      stQ26Refused.noticeIsError && stQ26Refused.canvas == stQ26One.canvas &&
      stQ26Refused.selectedFeedPaths == stQ26One.selectedFeedPaths &&
      !stQ26Picked.noticeIsError && stQ26Picked.selectedFeedPaths.contains [1] &&
      stQ26NoLock.noticeIsError && stQ26NoLock.ledger.isEmpty &&
      (htmlQ26.splitOn "class=\"chain-row chain-pick blocked\"").length == 3 &&
      (htmlQ26.splitOn "<span class=\"pick-blocked\">already in this group</span>").length == 3)

  IO.println "=== All End-to-End ConDiS Checks Passed! ==="

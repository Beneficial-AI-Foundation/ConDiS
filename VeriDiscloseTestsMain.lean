/-
Copyright (c) 2026 Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Beneficial AI Foundation
-/

import VeriDisclose.Server.HttpMain

open VeriDisclose
open VeriDisclose.Exec
open VeriDisclose.Wire
open VeriDisclose.UI
open VeriDisclose.Server

private def assertCond (label : String) (cond : Bool) : IO Unit := do
  if cond then
    IO.println s!"  [PASS] {label}"
  else
    throw <| IO.userError s!"  [FAIL] {label}"

/-- Comprehensive end-to-end executable test suite covering SS512 Tate pairings, OS CSPRNG
rejection scalar sampling (`0 .. q - 1`), Lagrange vector-table interpolation
(`interpolateEntriesModQ`), Signer-Free `Record Match` KZG WE, `Knowledge Proof` NIZKs,
`Atomic` vs `Composed` Policy List separation, Named Secrets, and Expandable Live Policy Trees
on the `Ledger`. -/
def main : IO Unit := do
  IO.println "=== VeriDisclose End-to-End Verification & Conformance Suite ==="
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

  -- 4. OS CSPRNG semantic security & Tate pairing bilinearity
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

  -- 5. Blinded Commit-then-Reveal Record Match (KZG WE) with ZERO signers (`oracles = []`!)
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

  -- 6. High-entropy ZK Credential Proof solver + NIZK verifier
  let rootsRecov := solvePolyWitnessModQ 1 97 1337 7187223491
  let rootsPass := solvePolyWitnessModQ 1 1 0 1749539756
  assertCond "ZK Credential solver recovers high-entropy recovery key (w=84729) & passcode (w=41827)"
    (rootsRecov.contains 84729 && rootsPass.contains 41827 &&
      (solvePolyWitnessModQ 1 1 0 1).isEmpty)
  let zkRecov ← execProveR1csIO 1 97 1337 7187223491 84729
  let zkLinear ← execProveR1csIO 0 7 3 38 5
  let zkWrong ← execProveR1csIO 1 97 1337 7187223491 84730
  assertCond "Zero-knowledge credential verifier accepts valid keys and rejects invalid w"
    (execVerifyR1csNizk 1 97 1337 7187223491 zkRecov &&
      execVerifyR1csNizk 0 7 3 38 zkLinear &&
      !execVerifyR1csNizk 1 97 1337 7187223491 zkWrong)

  -- 7. Full Studio Flow: Single-Blob `Commitment Match` & private proofs (ledger-defined instances, 1-click Open & Prove ZK)!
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
      (htmlOneBlobPol.splitOn "Commitment Match").length ≥ 2 &&
      (htmlOneBlobPol.splitOn ">Commitments (").length ≥ 2 &&
      (htmlOneBlobPol.splitOn "Save Instance").length == 1 &&
      (htmlOneBlobPol.splitOn ">My Bid = 777</text>").length ≥ 2 &&
      (htmlSecComm.splitOn ">My Bid").length ≥ 2 &&
      stAfterBidSeal.livePolicySummary == "Security Audit ≠ 0" &&
      (htmlLedOpened.splitOn "✓ Opened: 777").length ≥ 2 &&
      bidUnlocked.unlockedProof?.isSome &&
      bidUnlocked.verified &&
      bezoutUnlocked.unlockedProof?.isSome &&
      bezoutUnlocked.verified)

  -- Symmetrical private proofs: register polynomial constraint on Ledger, lock secret on the fly, & 1-click Prove ZK!
  let customSecretW := 91234
  let customTargetY := evalPolyModQ [1337, 97, 1] customSecretW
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
  let zkCustomProof ← execProveR1csIO 1 97 1337 customTargetY customSecretW
  let stZkProven := stZkSealed.update (.emitWorldEventsNow [.snarkPos 1 97 1337 customTargetY zkCustomProof])
  let htmlZkProven := renderFullStudioPage stZkProven
  let zkVaultEntry := (stZkProven.ledger.find? (·.secretName == "FounderZK Vault")).getD default
  assertCond "Private proofs: registering keeps P(w)=y public without storing w, and Prove unlocks the secret"
    (stZkPol.zkConstraints.any (fun t ↦ t.title == "Founder Passcode" && t.sampleY == customTargetY) &&
      (htmlZkLock.splitOn ">Private proofs (").length ≥ 2 &&
      (htmlZkLock.splitOn "ZK Constraints Chain").length == 1 &&
      (htmlZkLock.splitOn "Founder Passcode").length ≥ 2 &&
      stZkSealed.activeTab == 2 &&
      zkVaultEntry.unlockedProof?.isSome &&
      zkVaultEntry.verified &&
      (htmlZkProven.splitOn "<h2>Private proofs</h2>").length ≥ 2 &&
      (htmlZkProven.splitOn "ZK Constraints Chain").length == 1 &&
      (htmlZkProven.splitOn "✓ Proven").length ≥ 2)

  let stCustom := ([
    UIAction.createNewPolicy "Oracle + Proof Gate",
    UIAction.setGateKind [] .andGate,
    UIAction.updateLeaf [0] (.kzg "rec6" 3 44),
    UIAction.updateLeaf [1] (.snark 0 7 3 38),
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

  -- Expand the Policy Tree on Ledger & step Time Arrow with arising witnesses
  let stExpanded := (stSealed.update (.toggleLedgerPolicy sealedBid)).update (.stepWorld [
    .kzgEvent "rec6" 3 44,
    .snarkPos 0 7 3 38 zkLinear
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
      (htmlLedger.splitOn "<h2>Secrets</h2>").length ≥ 2 &&
      (htmlLedger.splitOn "<h2>Commitments</h2>").length ≥ 2 &&
      (htmlLedger.splitOn "<h2>Private proofs</h2>").length ≥ 2 &&
      (htmlLedger.splitOn "<h2>Public witnesses</h2>").length ≥ 2 &&
      (htmlLedger.splitOn "Chain</h2>").length == 1 &&
      (htmlLedger.splitOn "ZK Constraints Chain").length == 1 &&
      (htmlLedger.splitOn "Policy Tree · Oracle + Proof Gate").length ≥ 2)

  -- 8. Realistic Public Witness Predicates & On-the-Fly Template Editing on `Lock Secret`
  let hTag42 := sha256TagMod1000 42
  let powSols := solvePubWitnessBounded .powNonce 7
  assertCond "Public Witness evaluates Factor(2021), SHA256(343), DiscreteLog(48694), and PoW(#7)"
    (hTag42 == 343 &&
      evalPubWitnessPred .factor 2021 43 &&
      !evalPubWitnessPred .factor 2021 2021 &&
      evalPubWitnessPred .hashMod 343 42 &&
      evalPubWitnessPred .discreteLog 48694 19 &&
      !powSols.isEmpty &&
      execIsPubWitnessUnsatisfiable .factor 97 &&
      execIsPubWitnessUnsatisfiable .discreteLog 0 &&
      execIsPubWitnessUnsatisfiable .powNonce 0)

  -- Edit `pub_witness` template on the fly twice (Factor(2021) & DiscreteLog(48694)) and lock directly!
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

  -- Step 1: reveal w=43 for Factor(2021) ONLY -> Factor Bounty unlocks, DLP Escape stays locked!
  let stTick1 := stAfter2.update (.stepWorld [.pubWitnessPos .factor 2021 43])
  let facEntry := (stTick1.ledger.find? (·.secretName == "Factor Bounty")).getD default
  let dlogEntry1 := (stTick1.ledger.find? (·.secretName == "DLP Escape")).getD default
  assertCond "Two secrets locked from on-the-fly template edits evolve independently; Factor(2021) unlocks with w=43"
    (facEntry.unlockedProof?.isSome && facEntry.verified &&
      dlogEntry1.unlockedProof?.isNone &&
      stTick1.revealedWitnesses.contains (.pubWitness .factor 2021, 43))

  -- Step 2: reveal w=19 for 5^w≡48694 -> second secret unlocks and Ledger displays [revealed w=19]!
  let stTick2 := stTick1.update (.stepWorld [.pubWitnessPos .discreteLog 48694 19])
  let dlogEntry2 := (stTick2.ledger.find? (·.secretName == "DLP Escape")).getD default
  let htmlTick2 := renderFullStudioPage stTick2
  assertCond "Second secret unlocks on Discrete Log witness and its Ledger row reads `solved 19`"
    (dlogEntry2.unlockedProof?.isSome && dlogEntry2.verified &&
      (htmlTick2.splitOn "solved 19").length ≥ 2)

  -- Concrete live template view vs. Edit Structure schematic view + zero pre-reveal KZG leakage + blank target inputs
  let stLiveSwap := initialEditorState.update (.selectSavedPolicy "htlc_swap")
  let htmlLiveSwap := renderFullStudioPage stLiveSwap
  let stStructSwap := stLiveSwap.update .toggleStructureMode
  let htmlStructSwap := renderFullStudioPage stStructSwap
  let stPureComm := initialEditorState.update (.selectSavedPolicy "data_check")
  let htmlPureComm := renderFullStudioPage stPureComm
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
  let stPureDms := initialEditorState.update (.selectSavedPolicy "dead_man_switch")
  let htmlPureDms := renderFullStudioPage stPureDms
  assertCond "Lock Secret leaves target inputs blank until edited, derives Public Witnesses & Private Proofs cleanly, and leaks zero values"
    ((htmlLiveSwap.splitOn "Swap code").length ≥ 2 &&
      (htmlLiveSwap.splitOn ">Public witnesses (").length ≥ 2 &&
      (htmlLiveSwap.splitOn "inst-pwtgt-").length == 1 &&
      (htmlStructSwap.splitOn ">a code or answer</text>").length ≥ 2 &&
      (htmlStructSwap.splitOn ">after a delay</text>").length ≥ 2 &&
      (htmlPureComm.splitOn "Trial = ?").length ≥ 2 &&
      (htmlSwitchExam.splitOn "Contest = ?").length ≥ 2 &&
      (htmlSwitchExam.splitOn "value=\"42\"").length == 1 &&
      (htmlTypedExam.splitOn "Contest = 42").length ≥ 2 &&
      (htmlTypedExam.splitOn "value=\"42\"").length ≥ 2 &&
      (htmlPureZk.splitOn "inst-y-0").length == 1 &&
      (htmlPurePw.splitOn ">Public witnesses (").length ≥ 2 &&
      (htmlPurePw.splitOn "Alice DLog").length ≥ 2 &&
      evalPubWitnessPred .discreteLog newPwTpl.target 137 &&
      !(newZkTpl.a2 == 1 && newZkTpl.a1 == 97 && newZkTpl.a0 == 1337) &&
      evalPolyModQ [newZkTpl.a0 % ss512Q, newZkTpl.a1 % ss512Q, newZkTpl.a2 % ss512Q]
        (54321 % ss512Q) == newZkTpl.sampleY &&
      (htmlPureComm.splitOn "Saved Instances:").length == 1 &&
      (htmlPureComm.splitOn "Elapsed Time").length ≥ 2 &&
      (htmlPureComm.splitOn "Relative Time").length ≥ 2 &&
      (htmlPureDms.splitOn "AFTER +6h").length ≥ 2 &&
      (htmlSelBezout.splitOn "[sealed]").length == 1 &&
      (htmlSelBezout.splitOn "Sealed").length == 1 &&
      (htmlSelBezout.splitOn "+ New commitment").length ≥ 2 &&
      (htmlSelBezout.splitOn "2-pt Bézout").length ≥ 2 &&
      (htmlSelBezout.splitOn "(now:").length == 1)

  -- 9. Dynamic Absolute Time (`Now + 1m`, `Now + 24h`, `Now + 1w`, `Now + 1mo` resolved at lock time)
  let emptyWorld1 := initialEditorState.update (.stepWorld [])
  let emptyWorld2 := emptyWorld1.update (.stepWorld [])
  let blockedNotTime := CanvasNode.wrapNodeOp .notGate (.leaf (.time 1440))
  let blockedNotAfter :=
    CanvasNode.wrapNodeOp .notGate (.gate (.afterGate 360) [.leaf (.sig "pk1" "ok")])
  assertCond "1-minute UTC schedule roundtrips & beacon emits rounds 1..2 obliviously (even on empty ledger)"
    (formatBeaconUtc 0 == "2026-11-24 09:00 UTC" &&
      formatBeaconUtc 1 == "2026-11-24 09:01 UTC" &&
      formatBeaconUtc 1440 == "2026-11-25 09:00 UTC" &&
      formatDuration 1 == "1m" &&
      formatDuration 1440 == "24h" &&
      formatDuration 10080 == "1w" &&
      formatDuration 43200 == "1mo" &&
      utcToBeaconRound 2026 11 25 9 0 == 1440 &&
      emptyWorld2.ledger.isEmpty &&
      emptyWorld2.bulletin.any (fun a ↦ a.lit == { atom := .time 1, expected := true }) &&
      emptyWorld2.bulletin.any (fun a ↦ a.lit == { atom := .time 2, expected := true }) &&
      blockedNotTime == .leaf (.time 1440) &&
      blockedNotAfter == .gate (.afterGate 360) [.leaf (.sig "pk1" "ok")])

  -- Dynamic `Now + 1m` edited on the fly: resolves relative to `currentTime` at each lock!
  let stDyn1Pre := ([
    UIAction.selectSavedPolicy "timelock",
    UIAction.setElapsedDuration 1,
    UIAction.setSecretNameDraft "Flash Secret #1",
    UIAction.setSecretDraft "FLASH-1M-FIRST"
  ]).foldl EditorState.update initialEditorState
  let cDyn1 ← sampleDepositCoinsIO stDyn1Pre.canvas.toPolicy.toNNF
  let stDyn1Locked := stDyn1Pre.update (.sealSecret cDyn1)
  let stDyn1After1m := stDyn1Locked.update (.stepWorld [])
  let stAt1441 := stDyn1After1m.update (.stepWorldBy 1440 [])
  let stDyn2Pre := ([
    UIAction.setTab 1,
    UIAction.setSecretNameDraft "Flash Secret #2",
    UIAction.setSecretDraft "FLASH-1M-SECOND"
  ]).foldl EditorState.update stAt1441
  let cDyn2 ← sampleDepositCoinsIO stDyn2Pre.canvas.toPolicy.toNNF
  let stDyn2Locked := stDyn2Pre.update (.sealSecret cDyn2)
  let dyn2At1441 := (stDyn2Locked.ledger.find? (·.secretName == "Flash Secret #2")).getD default
  let stDyn2After1m := stDyn2Locked.update (.stepWorld [])
  let dyn2At1442 := (stDyn2After1m.ledger.find? (·.secretName == "Flash Secret #2")).getD default
  assertCond "On-the-fly `Now + 1m` resolves to r#1 at t=0 and dynamically to r#1442 when locked again at t=1441"
    ((stDyn1After1m.ledger.headD default).unlockedProof?.isSome &&
      dyn2At1441.blob.policy == .atom (.time 1442) &&
      dyn2At1441.unlockedProof?.isNone &&
      dyn2At1442.unlockedProof?.isSome &&
      dyn2At1442.verified)

  -- 10. Separate Atomic `Elapsed Time` (`Now + Δ`) vs Composed `Relative Time` (`AFTER +Δ (Event)`)!
  let stAbsPol := initialEditorState.update (.selectSavedPolicy "timelock")
  let htmlAbsPol := renderFullStudioPage stAbsPol
  let stRelBase := initialEditorState.update (.selectSavedPolicy "relative_time")
  let htmlSigTrigPol := renderFullStudioPage stRelBase
  let stRelPol := ([
    UIAction.setElapsedDuration 360,
    UIAction.setElapsedTriggerAtom (.kzg "audit" 0 0) true
  ]).foldl EditorState.update stRelBase
  let htmlRelPol := renderFullStudioPage stRelPol
  let stRelPre := ([
    UIAction.setSecretNameDraft "Exploit Advisory Key",
    UIAction.setSecretDraft "RESPONSIBLE-DISCLOSURE-6H"
  ]).foldl EditorState.update stRelPol
  let cRel ← sampleDepositCoinsIO stRelPre.canvas.toPolicy.toNNF
  let stRelLocked := stRelPre.update (.sealSecret cRel)
  -- Security Audit ≠ 0 revealed via 2-pt Bézout KZG opening at Round #1 (+1m), so +6h (360m) requires Round #361!
  let stRelR1 := stRelLocked.update (.stepWorld [.kzgEvent "audit" 0 0])
  let stRelR360 := stRelR1.update (.stepWorldBy 359 [])
  let entryAtR360 := (stRelR360.ledger.find? (·.secretName == "Exploit Advisory Key")).getD default
  let stRelR361 := stRelR360.update (.stepWorld [])
  let entryAtR361 := (stRelR361.ledger.find? (·.secretName == "Exploit Advisory Key")).getD default
  assertCond "Atomic Elapsed Time has zero Add Event clutter; Composed Relative Time unlocks +6h after KZG opening"
    ((htmlAbsPol.splitOn ">Set</button>").length == 1 &&
      (htmlAbsPol.splitOn "Save Instance").length == 1 &&
      (htmlAbsPol.splitOn "+ Add Event").length == 1 &&
      (htmlAbsPol.splitOn "After Event").length == 1 &&
      (htmlAbsPol.splitOn "Now +").length ≥ 2 &&
      (htmlSigTrigPol.splitOn "After event +").length ≥ 2 &&
      (htmlSigTrigPol.splitOn "After Event").length ≥ 2 &&
      (htmlSigTrigPol.splitOn "Governance Board (pk₁)").length ≥ 2 &&
      (htmlSigTrigPol.splitOn "Security Auditor (pk₂)").length ≥ 2 &&
      (htmlSigTrigPol.splitOn "Price Oracle (pk₃)").length ≥ 2 &&
      (htmlSigTrigPol.splitOn "elapsed-sig-pol-preset").length == 1 &&
      (htmlSigTrigPol.splitOn "Signs:").length == 1 &&
      (htmlSigTrigPol.splitOn "Custom topic...").length == 1 &&
      (htmlRelPol.splitOn "After Event").length ≥ 2 &&
      (htmlRelPol.splitOn "title=\"Remove event\"").length == 1 &&
      stRelPre.livePolicySummary == "+6h after Security Audit ≠ 0" &&
      stRelR360.currentTime == 360 &&
      entryAtR360.unlockedProof?.isNone &&
      stRelR361.currentTime == 361 &&
      entryAtR361.unlockedProof?.isSome &&
      entryAtR361.verified)

  -- 11. Compound Relative Time (`AFTER +6h (pk₁ ∧ pk₂)` edited via structure mode → unlocks at max(r₁,r₂)+360)
  let stGovPre := ([
    UIAction.createNewPolicy "DAO Timelock",
    UIAction.setGateKind [] .andGate,
    UIAction.updateLeaf [0] (.sig "pk1" blobScopeTag),
    UIAction.updateLeaf [1] (.sig "pk2" blobScopeTag),
    UIAction.wrapNode [] (.afterGate 360),
    UIAction.toggleStructureMode,
    UIAction.setSecretNameDraft "DAO Execution Key",
    UIAction.setSecretDraft "DAO-TIMELOCK-EXEC-OK"
  ]).foldl EditorState.update initialEditorState
  let cGov ← sampleDepositCoinsIO stGovPre.canvas.toPolicy.toNNF
  let stGov0 := stGovPre.update (.sealSecret cGov)
  let govBid := ((stGov0.ledger.find? (·.secretName == "DAO Execution Key")).getD default).blob.blobId
  -- pk1 signs govBid at r#1, pk2 signs govBid at r#3 => max(1,3) = 3 => +6h (360m) unlocks at r#363 (locked at r#362)
  let stGovR3 := ([
    UIAction.stepWorld [.sigEvent "pk1" govBid true],
    UIAction.stepWorld [],
    UIAction.stepWorld [.sigEvent "pk2" govBid true]
  ]).foldl EditorState.update stGov0
  let stGovR362 := stGovR3.update (.stepWorldBy 359 [])
  let govAtR362 := (stGovR362.ledger.find? (·.secretName == "DAO Execution Key")).getD default
  let stGovR363 := stGovR362.update (.stepWorld [])
  let govAtR363 := (stGovR363.ledger.find? (·.secretName == "DAO Execution Key")).getD default
  assertCond "Compound Relative Time `AFTER +6h (pk₁ ∧ pk₂)` (r#1 & r#3) stays locked at r#362 and unlocks at r#363"
    (stGovR362.currentTime == 362 &&
      govAtR362.unlockedProof?.isNone &&
      stGovR363.currentTime == 363 &&
      govAtR363.unlockedProof?.isSome &&
      govAtR363.verified)

  -- 12. Per-Secret `blobId` Signature Binding (`@blob`) + Key-Only `SIGN` → `Secret` Lock Box!
  let stSigLive := initialEditorState.update (.selectSavedPolicy "single_sig")
  let htmlBoardSig := renderFullStudioPage stSigLive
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
  -- Authority pk₁ signs ONLY Vault Alpha's blobId -> Vault Alpha unlocks, Vault Beta stays locked!
  let stAfterAlphaSig := stBothSealed.update (.stepWorld [.sigEvent "pk1" bidAlpha true])
  let entryAlpha1 := (stAfterAlphaSig.ledger.find? (·.secretName == "Vault Alpha")).getD default
  let entryBeta1 := (stAfterAlphaSig.ledger.find? (·.secretName == "Vault Beta")).getD default
  let stAfterBetaSig := stAfterAlphaSig.update (.stepWorld [.sigEvent "pk1" bidBeta true])
  let entryBeta2 := (stAfterBetaSig.ledger.find? (·.secretName == "Vault Beta")).getD default
  assertCond "Single Signature on-the-fly, key-only SIGN → Secret lock box SVG, and per-secret replay isolation"
    ((htmlStructSig.splitOn ">any authority</text>").length ≥ 2 &&
      (htmlBoardSig.splitOn "<title>Secret</title>").length ≥ 2 &&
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
  assertCond "Wire codec roundtrips Public Witness & Relative Time (`Policy.after`) blobs & policies losslessly"
    (decodePolicyFrames (encodePolicyFrames stInst2Pre.canvas.toPolicy) ==
        some stInst2Pre.canvas.toPolicy &&
      decodePolicyFrames (encodePolicyFrames stGovPre.canvas.toPolicy) ==
        some stGovPre.canvas.toPolicy &&
      decodeBlobFrames (encodeBlobFrames govAtR363.blob) == some govAtR363.blob &&
      decodeBlobFrames (encodeBlobFrames dlogEntry2.blob) == some dlogEntry2.blob)

  -- 12. HTTP layer (`applyClientRequestIO`): statements are named by chain entry id or by the
  -- secret's own literal, never by number; a refused action leaves a notice and changes nothing.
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

  let dlpBlobId :=
    ((stAfter2.ledger.find? (·.secretName == "DLP Escape")).getD default).blob.blobId
  let stHttpLit ← applyClientRequestIO stAfter2
    s!"\{\"kind\":\"actOnSecretLit\",\"blobId\":\"{dlpBlobId}\",\"lit\":0}"
  let dlpAfterLit := (stHttpLit.ledger.find? (·.secretName == "DLP Escape")).getD default
  let facAfterLit := (stHttpLit.ledger.find? (·.secretName == "Factor Bounty")).getD default
  assertCond "HTTP: a button on a secret acts on that secret's own condition and no other"
    (dlpAfterLit.unlockedProof?.isSome && dlpAfterLit.verified &&
      facAfterLit.unlockedProof?.isNone)

  let htmlLedgerIds := renderFullStudioPage (initialEditorState.update (.setTab 2))
  let htmlZkIds := renderFullStudioPage stHttp1
  assertCond "Pages name statements by entry id; statement numbers stay out of the handlers"
    ((htmlLedgerIds.splitOn "zkId:'rabin_pass'").length ≥ 2 &&
      (htmlLedgerIds.splitOn "submitProve('rabin_pass'").length ≥ 2 &&
      (htmlLedgerIds.splitOn "submitReveal('pw_factor'").length ≥ 2 &&
      (htmlLedgerIds.splitOn s!"y:{rabinTpl.sampleY}").length == 1 &&
      (htmlLedgerIds.splitOn "target:2021").length == 1 &&
      (htmlZkIds.splitOn "value=\"rabin_pass\" selected").length ≥ 2 &&
      (htmlZkIds.splitOn s!"value=\"{rabinTpl.a2},{rabinTpl.a1},{rabinTpl.a0},").length == 1)

  -- 13. Claim codes are a real hash lock (`PubPredKind.hashLock`). The reference values below were
  -- computed outside Lean (Python `hashlib`), so they check SHA-256, the domain prefix and the
  -- witness encoding together.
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
        zkStatementY phrTpl.a2 phrTpl.a1 phrTpl.a0 (phraseToZkScalar "zebra-orchid-secret") &&
      stPhr1.canvas == .leaf (.snark phrTpl.a2 phrTpl.a1 phrTpl.a0 phrTpl.sampleY) &&
      (htmlPhr1.splitOn "zebra-orchid-secret").length == 1 &&
      stPhr3.noticeIsError && stPhr3.bulletin.length == stPhr2.bulletin.length &&
      stPhr3b.noticeIsError && stPhr3b.bulletin.length == stPhr2.bulletin.length &&
      phraseVault.unlockedProof?.isSome && phraseVault.verified &&
      (htmlPhr4.splitOn "zebra-orchid-secret").length == 1 &&
      (htmlPhr4.splitOn "✓ Proven").length ≥ 2)

  -- Starter entries come from public demo secrets. The reference value was computed outside Lean.
  let recoveryRef : Nat :=
    37718807447041145595167171426572144089237424600043090583143399695555568927395
  let provenLit := fun (t : WitnessPolyTemplate) ↦
    ({ atom := .snark t.a2 t.a1 t.a0 t.sampleY, expected := true } : SignedLit)
  let stDemo0 := initialEditorState.update (.setTab 2)
  let stDemo1 ← applyClientRequestIO stDemo0
    "{\"kind\":\"proveZkConstraint\",\"zkId\":\"salted_cred\",\"secretText\":\"tulip-harbor-42\"}"
  let stDemo2 ← applyClientRequestIO stDemo1
    "{\"kind\":\"simulateZkHolder\",\"zkId\":\"rabin_pass\"}"
  let stDemo3 ← applyClientRequestIO stDemo2
    "{\"kind\":\"triggerPubWitnessNow\",\"pwId\":\"pw_code\"}"
  assertCond "Starters: the demo phrase proves (reference value), Simulate holder needs no phrase, the demo code reveals"
    (recoveryCredential.sampleY == recoveryRef &&
      defaultZkAtom == .snark 1 97 1337 recoveryRef &&
      stDemo1.bulletin.any (fun a ↦ a.lit == provenLit recoveryCredential) &&
      !stDemo1.bulletin.any (fun a ↦ a.lit == provenLit rabinTpl) &&
      stDemo2.bulletin.any (fun a ↦ a.lit == provenLit rabinTpl) &&
      stDemo3.revealedWitnesses.contains (defaultPwAtom, claimCodeToNat demoSwapCode))

  -- NOT over a claim code could never be met (nothing can prove a hash lock wrong): the structure
  -- toolbar does not offer it, and locking such a policy is refused.
  let stNot0 := initialEditorState.update (.selectSavedPolicy "pub_witness")
  let htmlNotBar := renderFullStudioPage (stNot0.update .toggleStructureMode)
  let htmlSigBar := renderFullStudioPage
    ((initialEditorState.update (.selectSavedPolicy "single_sig")).update .toggleStructureMode)
  let stNot1 ← applyClientRequestIO stNot0
    "{\"kind\":\"wrapNode\",\"path\":\"root\",\"gate\":\"not\"}"
  let stNot2 ← applyClientRequestIO stNot1
    "{\"kind\":\"sealSecret\",\"secretName\":\"Never\",\"secret\":\"x\"}"
  assertCond "NOT over a claim code is not offered, and locking a policy that needs one is refused"
    ((htmlSigBar.splitOn "gate:'not'").length ≥ 2 &&
      (htmlNotBar.splitOn "gate:'not'").length == 1 &&
      stNot1.canvas == .gate .notGate [.leaf defaultPwAtom] &&
      stNot2.noticeIsError && stNot2.ledger.isEmpty)

  -- The seeded swap secret opens from the button on its own row, with the starter's demo code.
  let seedAct ← buildSeedDemoActionIO initialEditorState
  let stSeed := initialEditorState.update seedAct
  let swapSeedBlob :=
    ((stSeed.ledger.find? (·.secretName == "Atomic Swap Key")).getD default).blob.blobId
  let stSeed1 ← applyClientRequestIO stSeed
    s!"\{\"kind\":\"actOnSecretLit\",\"blobId\":\"{swapSeedBlob}\",\"lit\":0}"
  let swapSeed := (stSeed1.ledger.find? (·.secretName == "Atomic Swap Key")).getD default
  assertCond "The seeded swap secret opens from its own Reveal button with the starter's demo code"
    (swapSeed.policyName == "Swap Claim Code" &&
      swapSeed.unlockedProof?.isSome && swapSeed.verified)

  -- 14. Plain view. Outside the math view (between the `<!--math-->` markers) and the Details
  -- drawer, no page shows a formula, a hex tag or a round number.
  let plainBody := fun (st : EditorState) ↦
    let main := ((renderStudioInner st).splitOn "<details class=\"tech-drawer\"").headD ""
    String.join <| (main.splitOn "<!--math-->").map fun part ↦
      match part.splitOn "<!--/math-->" with
      | _ :: rest@(_ :: _) => String.intercalate "<!--/math-->" rest
      | other => String.join other
  let jargon := ["w²", "SHA-256(", "mod 65537", "0x", "P(w)", "R(x, w)", "KZG", "NIZK",
    "Bézout", "Round #", "r#", "σ_", "Δ", "≡", "∧", "(mod q)"]
  let offenders := fun (text : String) ↦ jargon.filter fun j ↦ (text.splitOn j).length != 1
  let lockPages := starterPolicies.map fun sp ↦
    initialEditorState.update (.selectSavedPolicy sp.id)
  let structPages := lockPages.map (·.update .toggleStructureMode)
  -- A busy Ledger: seeded secrets, one event of every kind, a clock step, all policies opened.
  let seedBusy ← buildSeedDemoActionIO initialEditorState
  let stBusy0 := initialEditorState.update seedBusy
  let stBusy1 ← applyClientRequestIO stBusy0
    "{\"kind\":\"simulateZkHolder\",\"zkId\":\"salted_cred\"}"
  let stBusy2 ← applyClientRequestIO stBusy1
    "{\"kind\":\"triggerPubWitnessNow\",\"pwId\":\"pw_code\"}"
  let stBusy3 := (stBusy2.update (.openCommitment "audit" none)).update
    (.openCommitment "offer" none)
  let stBusy4 := stBusy3.update (.stepWorldBy 720 [])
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

  -- The math view keeps the exact data: full statement, full lock, commitment, round number.
  let htmlBusy := renderStudioInner stBusy5
  assertCond "Math view: the exact statement, lock, commitment and round number are all in the page"
    ((htmlBusy.splitOn s!"w²+97w+1337 = {recoveryRef} (mod q)").length ≥ 2 &&
      (htmlBusy.splitOn ("SHA-256(“ConDiS.ClaimCode.v1|” ‖ code) = " ++
        "0x2dbabc5688ef2559fdcc94cfd464d31e41e7749c0adede7850781fcc4693d2e2")).length ≥ 2 &&
      (htmlBusy.splitOn "<span class=\"math\">Round #720</span>").length ≥ 2 &&
      (htmlBusy.splitOn "blinded KZG commitment").length ≥ 2 &&
      (htmlBusy.splitOn "id=\"math-toggle\"").length ≥ 2 &&
      ((renderFullStudioPage stBusy5).splitOn "function toggleMath").length ≥ 2)

  -- 15. Secrets-first Ledger. Each locked secret says in words what it waits for and carries a
  -- control for every condition that is still pending. A control names its secret and the index of
  -- the condition; the server works the step out again, so the page and the action cannot disagree.
  let stSeedLedger := stSeed.update (.setTab 2)
  let htmlSeedLedger := renderStudioInner stSeedLedger
  assertCond "Ledger: each seeded secret says in words what it waits for"
    ((htmlSeedLedger.splitOn
        "<b>Opens when</b> Buyout Offer is opened and equals 250.").length ≥ 2 &&
      (htmlSeedLedger.splitOn "<b>Opens when</b> Recovery Credential is proven.").length ≥ 2 &&
      (htmlSeedLedger.splitOn "<b>Opens when</b> Swap Claim Code is revealed.").length ≥ 2 &&
      (htmlSeedLedger.splitOn
        "<b>Opens when</b> Security Audit is opened and differs from 0, then 6h pass.").length ≥ 2)

  let seedBlobOf := fun (name : String) ↦
    ((stSeed.ledger.find? (·.secretName == name)).getD default).blob.blobId
  let secretNamed := fun (st : EditorState) (name : String) ↦
    (st.ledger.find? (·.secretName == name)).getD default
  let actOnLit := fun (bid : String) (i : Nat) (extra : String) ↦
    s!"\{\"kind\":\"actOnSecretLit\",\"blobId\":\"{bid}\",\"lit\":{i}{extra}}"
  let recovBlob := seedBlobOf "Emergency Recovery Key"
  let embargoBlob := seedBlobOf "Exploit Embargo Key"
  let offerBlob := seedBlobOf "Asset Transfer Key"
  -- Commitment, then the waiting period it starts: Open, then Advance by exactly what is left.
  let stEmbargo1 ← applyClientRequestIO stSeedLedger (actOnLit embargoBlob 0 "")
  let htmlEmbargo1 := renderStudioInner stEmbargo1
  let stEmbargo2 ← applyClientRequestIO stEmbargo1 (actOnLit embargoBlob 0 "")
  let stOffer1 ← applyClientRequestIO stSeedLedger (actOnLit offerBlob 0 "")
  -- Private proof on the secret's own row: a wrong phrase is refused, the phrase or the simulated
  -- holder proves.
  let stRecovBad ← applyClientRequestIO stSeedLedger
    (actOnLit recovBlob 0 ",\"secretText\":\"not-the-phrase\"")
  let stRecovOk ← applyClientRequestIO stRecovBad
    (actOnLit recovBlob 0 ",\"secretText\":\"tulip-harbor-42\"")
  let stRecovSim ← applyClientRequestIO stSeedLedger (actOnLit recovBlob 0 ",\"simulate\":true")
  let htmlPuzzleLedger := renderStudioInner (stAfter2.update (.setTab 2))
  assertCond "Ledger: a locked secret carries a control for each pending condition, and it works"
    ((htmlSeedLedger.splitOn ">Open Buyout Offer</button>").length ≥ 2 &&
      (htmlSeedLedger.splitOn ">Open Security Audit</button>").length ≥ 2 &&
      (htmlSeedLedger.splitOn
        s!"'step-{recovBlob}-0', false)\">Prove Recovery Credential</button>").length ≥ 2 &&
      (htmlSeedLedger.splitOn
        s!"'step-{recovBlob}-0', true)\">Simulate holder</button>").length ≥ 2 &&
      (htmlSeedLedger.splitOn
        s!"id=\"step-{recovBlob}-0\" class=\"input-sm\" type=\"text\" autocomplete=\"off\" placeholder=\"demo: tulip-harbor-42\"").length ≥ 2 &&
      (htmlSeedLedger.splitOn ">Reveal Swap Claim Code</button>").length ≥ 2 &&
      (htmlSeedLedger.splitOn "placeholder=\"demo: swap-alpha\"").length ≥ 3 &&
      (htmlPuzzleLedger.splitOn ">Solve Factoring Bounty</button>").length ≥ 2 &&
      (secretNamed stOffer1 "Asset Transfer Key").unlockedProof?.isSome &&
      (secretNamed stEmbargo1 "Exploit Embargo Key").unlockedProof?.isNone &&
      (htmlEmbargo1.splitOn ">Advance 6h</button>").length ≥ 2 &&
      (htmlEmbargo1.splitOn ">Open Security Audit</button>").length == 1 &&
      stEmbargo2.currentTime == stEmbargo1.currentTime + 360 &&
      (secretNamed stEmbargo2 "Exploit Embargo Key").unlockedProof?.isSome &&
      stEmbargo2.worldLog.any (· == "Exploit Embargo Key unlocked.") &&
      stRecovBad.noticeIsError &&
      (secretNamed stRecovBad "Emergency Recovery Key").unlockedProof?.isNone &&
      (secretNamed stRecovOk "Emergency Recovery Key").unlockedProof?.isSome &&
      (secretNamed stRecovSim "Emergency Recovery Key").unlockedProof?.isSome)

  -- Escrow with Timeout needs a decline, which only the secret's own row offers: Decline as the
  -- oracle, then advance to the deadline.
  let stEsc0 := initialEditorState.update (.selectSavedPolicy "escrow_timeout")
  let stEsc1 ← applyClientRequestIO stEsc0
    "{\"kind\":\"sealSecret\",\"secretName\":\"Escrow Key\",\"secret\":\"ESCROW-PAYLOAD\"}"
  let escEntry := secretNamed stEsc1 "Escrow Key"
  let escBlob := escEntry.blob.blobId
  let escLits := distinctSignedLits escEntry.blob.policy.toNNF.leafLiterals
  let declineIdx := (escLits.findIdx? (fun l ↦ !l.expected)).getD 99
  let deadlineIdx :=
    (escLits.findIdx? (fun l ↦ match l.atom with | .time _ => true | _ => false)).getD 99
  let htmlEsc1 := renderStudioInner stEsc1
  let stEsc2 ← applyClientRequestIO stEsc1 (actOnLit escBlob declineIdx "")
  let htmlEsc2 := renderStudioInner stEsc2
  let stEsc3 ← applyClientRequestIO stEsc2 (actOnLit escBlob deadlineIdx "")
  let htmlEsc3 := renderStudioInner stEsc3
  assertCond "Ledger: Escrow with Timeout opens from its own row: Decline as the oracle, then advance a day"
    (stEsc1.ledger.length == 1 && escLits.length == 4 &&
      (htmlEsc1.splitOn ("<b>Opens when</b> (Governance Board signs and Security Auditor signs) " ++
        "or (the clock reaches ")).length ≥ 2 &&
      (htmlEsc1.splitOn " and Price Oracle declines).").length ≥ 2 &&
      (htmlEsc1.splitOn ">Sign as Governance Board</button>").length ≥ 2 &&
      (htmlEsc1.splitOn ">Sign as Security Auditor</button>").length ≥ 2 &&
      (htmlEsc1.splitOn ">Decline as Price Oracle</button>").length ≥ 2 &&
      (htmlEsc1.splitOn ">Advance 1d</button>").length ≥ 2 &&
      (secretNamed stEsc2 "Escrow Key").unlockedProof?.isNone &&
      stEsc2.worldLog.any (· == "Price Oracle declined for Escrow Key.") &&
      (htmlEsc2.splitOn ">Decline as Price Oracle</button>").length == 1 &&
      (htmlEsc2.splitOn ">Advance 1d</button>").length ≥ 2 &&
      stEsc3.currentTime == stEsc1.currentTime + 1440 &&
      (secretNamed stEsc3 "Escrow Key").unlockedProof?.isSome &&
      (secretNamed stEsc3 "Escrow Key").verified &&
      stEsc3.worldLog.any (· == "Escrow Key unlocked.") &&
      (htmlEsc3.splitOn "secret-steps").length == 1)

  -- The clock only moves time: no authority signs or declines behind the user's back. The
  -- simulated world acts only when asked, and then the clock stays where it is.
  let stEscClock ← applyClientRequestIO stEsc1 "{\"kind\":\"stepWorld\",\"steps\":600}"
  let stEscActs ← applyClientRequestIO stEsc1 "{\"kind\":\"worldActs\"}"
  let noSignatures := fun (st : EditorState) ↦
    st.bulletin.all fun a ↦ match a.lit.atom with | .sig _ _ => false | _ => true
  -- Secret numbers follow the order of locking and stay put as newer secrets are added above.
  let numberedName := fun (html : String) (n : Nat) ↦
    match html.splitOn s!"\">#{n}</span>" with
    | _ :: after :: _ => (after.splitOn "</span>").headD ""
    | _ => ""
  assertCond "Ledger: the clock only moves time, the world acts only when asked, secret numbers are stable"
    (stEscClock.currentTime == stEsc1.currentTime + 600 && noSignatures stEscClock &&
      (secretNamed stEscClock "Escrow Key").unlockedProof?.isNone &&
      stEscActs.currentTime == stEsc1.currentTime &&
      (htmlEsc1.splitOn "kind:'worldActs'").length ≥ 2 &&
      (htmlEsc1.splitOn ">Rewind</button>").length ≥ 2 &&
      ((numberedName htmlPuzzleLedger 1).splitOn ">Factor Bounty").length ≥ 2 &&
      ((numberedName htmlPuzzleLedger 2).splitOn ">DLP Escape").length ≥ 2)

  -- A secret whose condition was settled the wrong way says so instead of waiting forever. Here
  -- the waiting period can never start: the audit opens as exactly the value it had to differ from.
  let auditValue :=
    ((initialEditorState.kzgEntries.find? (·.id == "audit")).map
      (fun e ↦ evalPolyModQ e.proverCoeffs 0)).getD 0
  let pLost : Policy := .after 360 (.not (.atom (.kzg "audit" 0 auditValue)))
  let cLost ← sampleDepositCoinsIO pLost.toNNF
  let stLost0 :=
    (initialEditorState.update
      (.seedDemoSecrets [("Lost Embargo", "Embargo", pLost, "never-shown-payload", cLost)])).update
      (.setTab 2)
  let htmlLost0 := renderStudioInner stLost0
  let stLost1 := stLost0.update (.openCommitment "audit" none)
  let htmlLost1 := renderStudioInner stLost1
  assertCond "Ledger: a secret that can no longer open says so and offers no step"
    (stLost0.ledger.length == 1 &&
      (htmlLost0.splitOn ">Open Security Audit</button>").length ≥ 2 &&
      (htmlLost0.splitOn "That can no longer happen.").length == 1 &&
      (secretNamed stLost1 "Lost Embargo").unlockedProof?.isNone &&
      (htmlLost1.splitOn (s!"It needed: Security Audit is opened and differs from {auditValue}, " ++
        "then 6h pass. That can no longer happen.")).length ≥ 2 &&
      (htmlLost1.splitOn ">Cannot open</span>").length ≥ 2 &&
      (htmlLost1.splitOn "secret-steps").length == 1 &&
      (htmlLost1.splitOn "never-shown-payload").length == 1)

  -- 16. Public record: one list of everything posted, in the order it was posted. It is derived
  -- from the bulletin, the timestamp receipts and the ledger; the HTTP layer only stamps where a
  -- secret or a new entry was posted.
  let stRec0 ← applyClientRequestIO initialEditorState "{\"kind\":\"seedDemo\"}"
  let offerBlobRec := (secretNamed stRec0 "Asset Transfer Key").blob.blobId
  let stRec1 ← applyClientRequestIO stRec0 (actOnLit offerBlobRec 0 "")
  let stRec2 ← applyClientRequestIO stRec1
    "{\"kind\":\"selectSavedPolicy\",\"policyId\":\"escrow_timeout\"}"
  let stRec3 ← applyClientRequestIO stRec2
    "{\"kind\":\"sealSecret\",\"secretName\":\"Escrow Key\",\"secret\":\"ESCROW-PAYLOAD\"}"
  let escRec := secretNamed stRec3 "Escrow Key"
  let declineIdxRec :=
    ((distinctSignedLits escRec.blob.policy.toNNF.leafLiterals).findIdx?
      (fun l ↦ !l.expected)).getD 99
  let stRec4 ← applyClientRequestIO stRec3 (actOnLit escRec.blob.blobId declineIdxRec "")
  let record4 := publicRecord stRec4
  let recTitles := record4.map (·.title)
  let posOf := fun (t : String) ↦ (recTitles.findIdx? (· == t)).getD 999
  let recordNoStamps := publicRecord stSeed
  assertCond s!"Public record: entries follow the order of posting {recTitles}"
    (recTitles.head? == some "World starts" &&
      posOf "Asset Transfer Key locked" < posOf "Buyout Offer opened: 250" &&
      posOf "Buyout Offer opened: 250" < posOf "Asset Transfer Key unlocked" &&
      posOf "Asset Transfer Key unlocked" < posOf "Escrow Key locked" &&
      posOf "Escrow Key locked" < posOf "Price Oracle declined for Escrow Key" &&
      posOf "Price Oracle declined for Escrow Key" < 999 &&
      (recTitles.filter (· == "Buyout Offer opened: 250")).length == 1 &&
      record4.map (·.anchor) == (List.range record4.length).map (fun i ↦ s!"rec-{i}") &&
      stRec4.postedAt.length == 5 &&
      stRec4.postedAt.all (fun st ↦ st.round == 0) &&
      -- Without stamps (state built by `update` alone) secrets sit right after the start.
      recordNoStamps.map (·.title) ==
        ["World starts", "Exploit Embargo Key locked", "Atomic Swap Key locked",
         "Emergency Recovery Key locked", "Asset Transfer Key locked"])

  -- The strip lists the newest entry first (it is laid out right to left), and every row points
  -- at its own entries: what is private in words, what is public as links into the record.
  let stRec5 ← applyClientRequestIO stRec4
    "{\"kind\":\"simulateZkHolder\",\"zkId\":\"salted_cred\"}"
  let htmlRec := renderStudioInner stRec5
  let provenItem := ((publicRecord stRec5).find? (·.title == "Recovery Credential proven")).getD default
  let beforeStartBlock :=
    (htmlRec.splitOn "<div class=\"rec-title\">World starts</div>").headD ""
  assertCond "Public record: the strip is drawn under the clock and rows link to their entries"
    (stRec5.activeTab == 2 &&
      (htmlRec.splitOn "id=\"record-strip\"").length == 2 &&
      (htmlRec.splitOn "Public record</span>").length == 2 &&
      (htmlRec.splitOn "world-ticker").length == 1 &&
      (beforeStartBlock.splitOn
        "<div class=\"rec-title\">Price Oracle declined for Escrow Key</div>").length == 2 &&
      (beforeStartBlock.splitOn
        "<div class=\"rec-title\">Recovery Credential proven</div>").length == 2 &&
      provenItem.subject == zkPostingKey "salted_cred" && !provenItem.anchor.isEmpty &&
      (htmlRec.splitOn s!"onclick=\"showRecord('{provenItem.anchor}')\"").length ≥ 2 &&
      (htmlRec.splitOn "<span>Posted at the start</span>").length ≥ 12 &&
      (htmlRec.splitOn "<span>Proven</span>").length ≥ 2 &&
      (htmlRec.splitOn "<span>Price Oracle declined</span>").length == 2 &&
      (htmlRec.splitOn
        "<span class=\"pp-label\">Private</span><span class=\"pp-text\">the phrase, always</span>").length == 4 &&
      (htmlRec.splitOn "nothing now, the secret is public").length == 3 &&
      ((renderFullStudioPage stRec5).splitOn "function showRecord").length == 2)

  -- An entry registered during the session is posted where it happened, and counted apart from
  -- what was there at the start. After Rewind everything that remains was there from the start.
  let stReg0 ← applyClientRequestIO (initialEditorState.update (.setTab 2))
    ("{\"kind\":\"registerPubWitness\",\"title\":\"Buyer Claim Code\"," ++
      "\"secretText\":\"blue-heron-17\",\"mode\":\"ledger\"}")
  let recordReg := publicRecord stReg0
  let stReg1 ← applyClientRequestIO stReg0 "{\"kind\":\"replayWorld\"}"
  let recordRewound := publicRecord stReg1
  assertCond "Public record: a new entry is posted where it happened; Rewind puts everything at the start"
    (stReg0.pubWitnessEntries.length == 4 && stReg0.postedAt.length == 1 &&
      recordReg.map (·.title) == ["World starts", "Buyer Claim Code posted"] &&
      (recordReg.headD default).detail ==
        "5 commitments, 3 private proofs and 3 public witnesses are posted" &&
      (recordReg.getLastD default).detail == "lock for a claim code" &&
      (recordReg.getLastD default).isPosting &&
      stReg1.postedAt.isEmpty && stReg1.pubWitnessEntries.length == 4 &&
      recordRewound.map (·.title) == ["World starts"] &&
      (recordRewound.headD default).detail ==
        "5 commitments, 3 private proofs and 4 public witnesses are posted")

  IO.println "=== All 49 End-to-End VeriDisclose Checks Passed! ==="

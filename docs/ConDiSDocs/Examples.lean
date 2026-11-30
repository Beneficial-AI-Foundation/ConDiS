import ConDiSDocs.Common
import ConDiS.UI.Model

/-! Two policies from the Studio library and their conditions for disclosure. -/

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open Verso.Code.External
open Informal

#doc (Manual) "Worked policies" =>

# Quorum

:::defTitle "example-quorum" "Two of three signatures"
:::

::::definition "example-quorum" (lean := "ConDiS.UI.starterPolicies") (uses := "def-signature, def-threshold, thm-reconstruction, thm-share-privacy")
Let $`S_i` be a positive {bpref "def-signature"}[signature] on the deposited secret's
identifier by authority $`i`. Quorum is the {bpref "def-threshold"}[threshold]
$`2` of $`(S_1,S_2,S_3)`. With no signatures or just one, the value is unknown if the
remaining authorities have supplied no evidence. Any two positive signatures make it true.

For a root scalar $`s`, draw a uniform scalar $`a`. The three leaves protect
$`s+a,s+2a,s+3a`. For example, if the first and third signatures are available, the
two points $`(1,s+a)` and $`(3,s+3a)` determine the constant term $`s` by
{bpref "thm-interpolation"}[interpolation at zero]. In the ideal sharing model, the
distribution of any one visible share is independent of $`s` by
{bpref "thm-share-privacy"}[share privacy].

```anchor starterQuorum (project := ".") (module := ConDiS.UI.Model)
  { id := "quorum"
    title := "Quorum"
    policy := .threshold 2 [
      .atom (.sig "pk1" blobScopeTag),
      .atom (.sig "pk2" blobScopeTag),
      .atom (.sig "pk3" blobScopeTag)
    ] },
```
::::

# Vault Recovery

:::defTitle "example-vault-recovery" "A private credential or delayed trustee approval"
:::

::::definition "example-vault-recovery" (lean := "ConDiS.UI.starterPolicies, ConDiS.UI.defaultZkAtom") (uses := "example-quorum, def-private-proof, def-time, def-and, def-or")
Let $`C` be the {bpref "def-private-proof"}[private proof] of the Recovery Credential, and
$`T` the {bpref "def-time"}[beacon condition] for 86,400 seconds after locking. With the
three signature conditions of {bpref "example-quorum"}[Quorum], the policy is

$$`C\ \lor\ \bigl(T\ \land\ \mathsf{Threshold}_2(S_1,S_2,S_3)\bigr).`

The {bpref "def-or"}[disjunction] gives both branches the same root scalar $`s`. A verified
credential attestation therefore suffices on its own. In the recovery branch, the
{bpref "def-and"}[conjunction] draws a uniform scalar $`r`, gives $`r` to the time leaf,
and gives $`s-r` to the trustees' threshold. Any two trustee signatures recover $`s-r`.
The beacon evidence releases $`r`, so both results together recover $`s`.

For example, without the credential, two trustee signatures before the release time leave
the time share unavailable. At the release time, the same signatures and the beacon
attestation satisfy the recovery branch. With only one trustee signature, the beacon
attestation still leaves the threshold one signature short.

```anchor starterVaultRecovery (project := ".") (module := ConDiS.UI.Model)
  { id := "vault_recovery"
    title := "Vault Recovery"
    policy := .or [
      .atom defaultZkAtom,
      .and [
        .atom (.time 86400),
        .threshold 2 [
          .atom (.sig "pk1" blobScopeTag),
          .atom (.sig "pk2" blobScopeTag),
          .atom (.sig "pk3" blobScopeTag)
        ]
      ]
    ] }
```
::::

import ConDiSDocs.Common
import ConDiS.UI.Model

/-! Two of the app's starter policies, and how their secret is shared. -/

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open Verso.Code.External
open Informal

#doc (Manual) "Starter policies" =>

# Quorum

:::defTitle "example-quorum" "Two of three signatures"
:::

::::definition "example-quorum" (lean := "ConDiS.UI.starterPolicies") (uses := "def-signature, def-threshold, thm-reconstruction, thm-share-privacy")
$$`Q=2\text{ of }(S_1,S_2,S_3),`

where $`S_i` is the {bpref "def-signature"}[Signature] of authority $`i` on the secret's blob.
The {bpref "def-threshold"}[shares] of $`s` are $`y_i=s+ia` for a uniform $`a`. Two
signatures recover $`s`, for example $`s=2y_1-y_2`. One share alone is
{bpref "thm-share-privacy"}[independent of $`s`].

:::leanPillCaption "starterPolicies (Quorum)"
```anchor starterQuorum (project := ".") (module := ConDiS.UI.Model)
  { id := "quorum"
    title := "Quorum"
    policy := .threshold 2 [
      .atom (.sig "pk1" blobScopeTag),
      .atom (.sig "pk2" blobScopeTag),
      .atom (.sig "pk3" blobScopeTag)
    ] },
```
:::
::::

# Vault Recovery

:::defTitle "example-vault-recovery" "A private proof, or a wait and two of three signatures"
:::

:::::::definition "example-vault-recovery" (lean := "ConDiS.UI.starterPolicies, ConDiS.UI.defaultZkAtom") (uses := "example-quorum, def-private-proof, def-time, def-and, def-or")
$$`C\ \text{or}\ (T\ \text{and}\ Q),`

where $`C` is the {bpref "def-private-proof"}[Private Proof] of the entry Recovery Credential,
$`T` the {bpref "def-time"}[Time] condition for 24 hours after locking, and $`Q` the
{bpref "example-quorum"}[Quorum]. Both children of the {bpref "def-or"}[or-gate] receive the
shared scalar $`s`.

::::::gameGrid
:::::gameCell "\\textsf{Private Proof}" (kind := "compact")
The checker's signature on the literal of $`C` decrypts $`s`, at any time.
:::::
:::::gameCell "\\textsf{Time and Quorum}" (kind := "compact")
The {bpref "def-and"}[and-gate] splits $`s` into a uniform share $`r` for $`T` and the share
$`s-r` for $`Q`. The time source's signature decrypts $`r`, and two of the three signatures
recover $`s-r`.
:::::
::::::

:::leanPillCaption "starterPolicies (Vault Recovery)"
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
:::
:::::::

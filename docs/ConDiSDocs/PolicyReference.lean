import ConDiSDocs.Conditions
import ConDiSDocs.Combiners
import ConDiSDocs.Examples

/-! Part 2, policies: conditions, gates, starter policies, and the cryptography under them. -/

open Verso.Genre Manual
open Informal

#doc (Manual) "Policies and cryptography" =>
%%%
tag := "policy-reference"
%%%

Results about the parts of a policy.

:::table +header (align := left)
*
  * Section
  * Result
  * Entries
*
  * Conditions
  * The evidence that opens a leaf verifies, and decrypts the share of that leaf.
  * {bpref "def-signature"}[Signature], {bpref "def-time"}[Time],
    {bpref "def-kzg"}[Commitment], {bpref "def-private-proof"}[Private Proof],
    {bpref "def-public-proof"}[Public Proof]
*
  * Gates
  * Shares reconstruct the secret when the policy is met, and are independent of it
    otherwise.
  * {bpref "def-and"}[and], {bpref "def-or"}[or], {bpref "def-threshold"}[k of n],
    {bpref "def-not"}[not], {bpref "def-after"}[time gate]
*
  * Starter policies
  * Two policies of the app, worked out.
  * {bpref "example-quorum"}[Quorum], {bpref "example-vault-recovery"}[Vault Recovery]
:::

{include 0 ConDiSDocs.Conditions}

{include 0 ConDiSDocs.Combiners}

{include 0 ConDiSDocs.Examples}

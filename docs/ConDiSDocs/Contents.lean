import ConDiSDocs.Guarantees
import ConDiSDocs.PolicyReference
import ConDiSDocs.References

/-! The ConDiS manual, in two parts: the app as a whole, then policies and their cryptography.
The references follow them. -/

open Verso.Genre Manual
open Informal

#doc (Manual) "ConDiS: conditional disclosure of secrets" =>
%%%
shortTitle := "ConDiS"
%%%

ConDiS locks a secret under a policy. The secret opens when the policy's conditions are met.
This manual states what Lean proves about it.

{include 0 ConDiSDocs.Guarantees}

{include 0 ConDiSDocs.PolicyReference}

{include 0 ConDiSDocs.References}

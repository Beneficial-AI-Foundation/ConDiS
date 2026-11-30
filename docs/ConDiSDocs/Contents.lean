import ConDiSDocs.Guarantees
import ConDiSDocs.PolicyReference

/-! The ConDiS cryptography manual. -/

open Verso.Genre Manual

#doc (Manual) "Conditional secret disclosure" =>
%%%
shortTitle := "ConDiS"
authors := ["Beneficial AI Foundation"]
%%%

ConDiS seals a secret under a policy. A recipient presents evidence for the policy's conditions
to recover the secret and its commitment opening.

{include 0 ConDiSDocs.Guarantees}

{include 0 ConDiSDocs.PolicyReference}

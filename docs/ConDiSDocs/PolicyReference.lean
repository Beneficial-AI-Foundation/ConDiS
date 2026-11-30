import ConDiSDocs.Conditions
import ConDiSDocs.Combiners
import ConDiSDocs.Examples

/-! Policy conditions, combiners, and worked examples from the Studio library. -/

open Verso.Genre Manual

#doc (Manual) "Conditions and combiners" =>
%%%
tag := "policy-reference"
%%%

A condition specifies the evidence that unlocks a leaf. A combiner determines which collections
of leaves suffice to recover the shared scalar.

{include 0 ConDiSDocs.Conditions}

{include 0 ConDiSDocs.Combiners}

{include 0 ConDiSDocs.Examples}

Require Import
  EnrichedPreorder.Notations
  EnrichedPreorder.Ordinary.Prosets.Proset
  EnrichedPreorder.Ordinary.Prosets.Monoidal
  EnrichedPreorder.Enriched.Prosets.Proset.

#[local] Open Scope ordinary_proset_scope.

Module LeftModule.

  Record LeftModule@{v a}
    {V : MonProset@{v}}
    (A : EnrichedProset@{v a} V)
    : Type@{max(v,a)} :=
    { ob :> A -> V
    ; hom : forall x y, (x ⊑{A} y)%ep ⊗{V} ob y ⊑ ob x
    }.

End LeftModule.
Export LeftModule (LeftModule).
Export (coercions) LeftModule.

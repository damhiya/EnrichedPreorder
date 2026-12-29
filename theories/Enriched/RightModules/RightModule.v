Require Import
  EnrichedPreorder.Notations
  EnrichedPreorder.Ordinary.Prosets.Proset
  EnrichedPreorder.Ordinary.Prosets.Monoidal
  EnrichedPreorder.Enriched.Prosets.Proset.

#[local] Open Scope ordinary_proset_scope.

Module RightModule.

  Record RightModule@{v a}
    {V : MonProset@{v}}
    (A : EnrichedProset@{v a} V)
    : Type@{max(v,a)} :=
    { ob :> A -> V
    ; hom : forall x y, ob x ⊗{V} (x ⊑{A} y)%ep ⊑ ob y
    }.

End RightModule.
Export RightModule (RightModule).
Export (coercions) RightModule.

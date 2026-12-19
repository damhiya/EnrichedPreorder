Require Import
  EnrichedPreorder.Notations
  EnrichedPreorder.Ordinary.Prosets.Proset
  EnrichedPreorder.Ordinary.Prosets.Monoidal
  EnrichedPreorder.Enriched.Prosets.Proset
  EnrichedPreorder.Enriched.RightModules.RightModule.

#[local] Open Scope ordinary_proset_scope.

Definition represents@{v a}
  {V : MonProset@{v}}
  {A : EnrichedProset@{v a} V}
  (F : RightModule A)
  (k : A)
  : Prop
  := forall x, (k ⊑ x)%ep ≡ F x.

Module Representation.

  Record Representation@{v a}
    {V : MonProset@{v}}
    {A : EnrichedProset@{v a} V}
    (F : RightModule A)
    : Type@{a} :=
    { representing : A
    ; represents : represents F representing
    }.

End Representation.
Export Representation (Representation).

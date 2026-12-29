Require Import
  EnrichedPreorder.Notations
  EnrichedPreorder.Ordinary.Prosets.Proset
  EnrichedPreorder.Ordinary.Prosets.Monoidal
  EnrichedPreorder.Enriched.Prosets.Proset
  EnrichedPreorder.Enriched.LeftModules.LeftModule.

#[local] Open Scope ordinary_proset_scope.

Definition represents@{v a}
  {V : MonProset@{v}}
  {A : EnrichedProset@{v a} V}
  (F : LeftModule A)
  (k : A)
  : Prop
  := forall x, (x ⊑ k)%ep ≡ F x.

Module Representation.

  Record Representation@{v a}
    {V : MonProset@{v}}
    {A : EnrichedProset@{v a} V}
    (F : LeftModule A)
    : Type@{a} :=
    { representing : A
    ; represents : represents F representing
    }.

End Representation.
Export Representation (Representation).

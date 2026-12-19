Require Import
  EnrichedPreorder.Notations
  EnrichedPreorder.Ordinary.Prosets.Proset
  EnrichedPreorder.Ordinary.Prosets.Monoidal.

#[local] Open Scope ordinary_proset_scope.

Module EnrichedProset.

  Record EnrichedProset@{v a} (V : MonProset@{v}) : Type@{max(v,a+1)} :=
    { ob :> Type@{a}
    ; hom : ob -> ob -> V
    ; refl : forall x, I{V} ⊑ hom x x
    ; trans : forall x y z, hom x y ⊗{V} hom y z ⊑ hom x z
    } as A.

  #[global] Arguments ob {V} A.
  #[global] Arguments hom {V A} x y.
  #[global] Arguments refl V A x : assert.
  #[global] Arguments trans V A x y z : assert.

End EnrichedProset.
Export EnrichedProset (EnrichedProset).
Export (coercions) EnrichedProset.

Infix "⊑" := EnrichedProset.hom : enriched_proset_scope.
Notation "(⊑)" := EnrichedProset.hom
  (only parsing) : enriched_proset_scope.
Infix "⊑{ A }" := (@EnrichedProset.hom _ A)
  (only parsing) : enriched_proset_scope.
Notation "(⊑{ A } )" := (@EnrichedProset.hom _ A)
  (only parsing) : enriched_proset_scope.

Module EnrichedFunctor.

  Record EnrichedFunctor@{v a b}
    {V : MonProset@{v}}
    (A : EnrichedProset@{v a} V)
    (B : EnrichedProset@{v b} V)
    : Type@{max(a,b)} :=
    { ob :> A -> B
    ; hom : forall x y, (x ⊑ y)%ep ⊑{V} (ob x ⊑ ob y)%ep
    } as f.

  Definition mono@{v a b} {V : MonProset@{v}} := @EnrichedFunctor.hom@{v a b} V.

End EnrichedFunctor.
Export EnrichedFunctor (EnrichedFunctor).
Export (coercions) EnrichedFunctor.

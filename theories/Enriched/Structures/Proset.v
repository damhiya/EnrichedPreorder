Require Import
  EnrichedPreorder.Ordinary.Structures.Proset
  EnrichedPreorder.Ordinary.Structures.Monoidal.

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

Declare Scope enriched_proset_scope.
Delimit Scope enriched_proset_scope with ep.

Infix "⊑" := EnrichedProset.hom
  (at level 70, no associativity) : enriched_proset_scope.
Notation "(⊑)" := EnrichedProset.hom
  (at level 0, only parsing) : enriched_proset_scope.
Infix "⊑{ A }" := (@EnrichedProset.hom _ A)
  (at level 70, no associativity, only parsing) : enriched_proset_scope.
Notation "(⊑{ A } )" := (@EnrichedProset.hom _ A)
  (at level 0, only parsing) : enriched_proset_scope.

Module EnrichedFunctor.

  Record EnrichedFunctor@{v a b}
    {V : MonProset@{v}}
    (A : EnrichedProset@{v a} V)
    (B : EnrichedProset@{v b} V)
    : Type@{max(a,b)} :=
    { func :> A -> B
    ; mono : forall x y, (x ⊑ y)%ep ⊑{V} (func x ⊑ func y)%ep
    } as f.

End EnrichedFunctor.
Export EnrichedFunctor (EnrichedFunctor).
Export (coercions) EnrichedFunctor.

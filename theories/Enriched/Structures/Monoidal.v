Require Import
  EnrichedPreorder.Ordinary.Structures.Proset
  EnrichedPreorder.Ordinary.Structures.Monoidal
  EnrichedPreorder.Ordinary.Structures.SymmetricMonoidal
  EnrichedPreorder.Enriched.Structures.Proset.

#[local] Open Scope ordinary_proset_scope.

Module EnrichedMonStr.

  Record EnrichedMonStr@{v a}
    (V : SymMonProset@{v})
    (A : EnrichedProset@{v a} V)
    : Type@{a} :=
    { prod : A -> A -> A
    ; unit : A
    ; prod_isEnrichedBifunctor : forall x x' y y', (x ⊑{A} x')%ep ⊗{V} (y ⊑{A} y')%ep ⊑ (prod x y ⊑{A} prod x' y')%ep
    ; assoc : forall x y z, I{V} ⊑ (prod (prod x y) z ⊑{A} prod x (prod y z))%ep
    ; assoc_inv : forall x y z, I{V} ⊑ (prod x (prod y z) ⊑{A} prod (prod x y) z)%ep
    ; unit_left : forall x, I{V} ⊑ (prod unit x ⊑{A} x)%ep
    ; unit_left_inv : forall x, I{V} ⊑ (x ⊑{A} prod unit x)%ep
    ; unit_right : forall x, I{V} ⊑ (prod x unit ⊑{A} x)%ep
    ; unit_right_inv : forall x, I{V} ⊑ (x ⊑{A} prod x unit)%ep
    } as M.

  #[global] Arguments prod {V A M} x y.
  #[global] Arguments unit {V A M}.
  #[global] Arguments prod_isEnrichedBifunctor V A M x x' y y' : assert.
  #[global] Arguments assoc V A M x y z : assert.
  #[global] Arguments assoc_inv V A M x y z : assert.
  #[global] Arguments unit_left V A M x : assert.
  #[global] Arguments unit_left_inv V A M x : assert.
  #[global] Arguments unit_right V A M x : assert.
  #[global] Arguments unit_right_inv V A M x : assert.

End EnrichedMonStr.
Export EnrichedMonStr (EnrichedMonStr).

Notation "x ⊗{ M } y" := (@EnrichedMonStr.prod _ _ M x y)
  (at level 65, no associativity, format "x  ⊗{ M }  y")
  : enriched_proset_scope.
Notation "I{ M }" := (@EnrichedMonStr.unit _ _ M)
  (format "I{ M }") : enriched_proset_scope.

Module EnrichedMonProset.

  Record EnrichedMonProset@{v a} (V : SymMonProset@{v}) : Type@{max(v,a+1)} :=
    { EnrichedProset :> EnrichedProset@{v a} V
    ; EnrichedMonStr :> EnrichedMonStr.EnrichedMonStr V EnrichedProset
    } as M.

End EnrichedMonProset.
Export EnrichedMonProset (EnrichedMonProset).
Export (coercions) EnrichedMonProset.

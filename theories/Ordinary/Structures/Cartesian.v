Require Import
  EnrichedPreorder.Notations
  EnrichedPreorder.Ordinary.Structures.Proset.

Open Scope ordinary_proset_scope.

Module CartMonStr.

  Record CartMonStr@{a} (A : Proset@{a}) : Type@{a} :=
    { prod : A -> A -> A
    ; unit : A
    ; unit_intro : forall x, x ⊑ unit
    ; prod_elim1 : forall x y, prod x y ⊑ x
    ; prod_elim2 : forall x y, prod x y ⊑ y
    ; prod_intro : forall x y c, c ⊑ x -> c ⊑ y -> c ⊑ prod x y
    }.

End CartMonStr.
Export CartMonStr (CartMonStr).

Module CocartMonStr.

  Record CocartMonStr@{a} (A : Proset@{a}) : Type@{a} :=
    { sum : A -> A -> A
    ; empty : A
    ; empty_elim : forall x, empty ⊑ x
    ; prod_intro1 : forall x y, x ⊑ sum x y
    ; prod_intro2 : forall x y, y ⊑ sum x y
    ; prod_elim : forall x y c, x ⊑ c -> y ⊑ c -> sum x y ⊑ c
    }.

End CocartMonStr.
Export CocartMonStr (CocartMonStr).

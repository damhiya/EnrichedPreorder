Require Import EnrichedPreorder.Ordinary.Proset.

Open Scope ordinary_proset_scope.

Record CartMonStr@{a} (A : Proset@{a}) : Type@{a} :=
  { CartMonStr_prod : A -> A -> A
  ; CartMonStr_unit : A
  ; CartMonStr_unit_intro : forall x, x ⊑ CartMonStr_unit
  ; CartMonStr_prod_elim1 : forall x y, CartMonStr_prod x y ⊑ x
  ; CartMonStr_prod_elim2 : forall x y, CartMonStr_prod x y ⊑ y
  ; CartMonStr_prod_intro : forall x y c, c ⊑ x -> c ⊑ y -> c ⊑ CartMonStr_prod x y
  }.

Record CocartMonStr@{a} (A : Proset@{a}) : Type@{a} :=
  { CocartMonStr_sum : A -> A -> A
  ; CocartMonStr_empty : A
  ; CocartMonStr_empty_elim : forall x, CocartMonStr_empty ⊑ x
  ; CocartMonStr_prod_intro1 : forall x y, x ⊑ CocartMonStr_sum x y
  ; CocartMonStr_prod_intro2 : forall x y, y ⊑ CocartMonStr_sum x y
  ; CocartMonStr_prod_elim : forall x y c, x ⊑ c -> y ⊑ c -> CocartMonStr_sum x y ⊑ c
  }.

Require Import EnrichedPreorder.Ordinary.Proset.

#[local] Open Scope ordinary_proset_scope.

Module MonStr.

  Record MonStr@{u} (A : Proset@{u}) : Type@{u} :=
    { prod : A -> A -> A
    ; unit : A
    ; prod_isBifunctor : forall x x' y y', x ⊑ x' -> y ⊑ y' -> prod x y ⊑ prod x' y'
    ; assoc : forall x y z, prod (prod x y) z ⊑ prod x (prod y z)
    ; assoc_inv : forall x y z, prod x (prod y z) ⊑ prod (prod x y) z
    ; unit_left : forall x, x ⊑ prod unit x
    ; unit_left_inv : forall x, x ⊑ prod unit x
    ; unit_right : forall x, x ⊑ prod x unit
    ; unit_right_inv : forall x, x ⊑ prod x unit
    } as M.

  #[global] Arguments prod {A M} x y.
  #[global] Arguments unit {A M}.
  #[global] Arguments prod_isBifunctor A M x x' y y' _ _: assert.
  #[global] Arguments assoc A M x y z : assert.
  #[global] Arguments assoc_inv A M x y z : assert.
  #[global] Arguments unit_left A M x : assert.
  #[global] Arguments unit_left_inv A M x : assert.
  #[global] Arguments unit_right A M x : assert.
  #[global] Arguments unit_right_inv A M x : assert.

End MonStr.
Export MonStr (MonStr).

Module MonProset.

  Record MonProset@{u} : Type@{u+1} :=
    { #[global] Proset :> Proset@{u}
    ; MonStr :> MonStr.MonStr Proset
    } as M.

End MonProset.
Export MonProset (MonProset).
Export (coercions) MonProset.

Notation "x ⊗{ M } y" := (@MonStr.prod _ M x y) (at level 65, no associativity, format "x  ⊗{ M }  y") : ordinary_proset_scope.
Notation "I{ M }" := (@MonStr.unit _ M) (format "I{ M }") : ordinary_proset_scope.

Module isSymmetric.

  Class isSymmetric@{u} {A : Proset@{u}} (M : MonStr A) : Prop :=
    { braid : forall x y, x ⊗{M} y ≡ y ⊗{M} x
    }.
  Hint Mode isSymmetric ! ! : typeclass_instances.

End isSymmetric.
Export isSymmetric (isSymmetric).

Module SymMonProset.

  Record SymMonProset@{u} : Type@{u+1} :=
    { MonProset :> MonProset@{u}
    ; isSymmetric :: isSymmetric MonProset
    }.

End SymMonProset.
Export SymMonProset (SymMonProset).
Export (coercions, hints) SymMonProset.

Module LaxMonFunctor.

  Record LaxMonFunctor@{u v} (A : MonProset@{u}) (B : MonProset@{v}) : Type@{u} :=
    { Functor :> Functor A B
    ; unit : I{B} ⊑ Functor I{A}
    ; prod : forall x y, Functor x ⊗{B} Functor y ⊑ Functor (x ⊗{A} y)
    } as f.

End LaxMonFunctor.
Export LaxMonFunctor (LaxMonFunctor).
Export (coercions) LaxMonFunctor.

Lemma interchange@{v}
  {V : MonProset@{v}} {SYM: isSymmetric V}
  (x y z w : V)
  : (x ⊗{V} y) ⊗{V} (z ⊗{V} w) ⊑ (x ⊗{V} z) ⊗{V} (y ⊗{V} w).
Proof.
  eapply Proset.trans.
  { eapply MonStr.assoc. }
  eapply Proset.trans.
  2:{ eapply MonStr.assoc_inv. }
  eapply MonStr.prod_isBifunctor.
  { eapply Proset.refl. }
  eapply Proset.trans.
  { eapply isSymmetric.braid. }
  eapply Proset.trans.
  { eapply MonStr.assoc. }
  eapply MonStr.prod_isBifunctor.
  { eapply Proset.refl. }
  { eapply isSymmetric.braid. }
Qed.

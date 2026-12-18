Require Import
  EnrichedPreorder.Notations
  EnrichedPreorder.Ordinary.Structures.Proset
  EnrichedPreorder.Ordinary.Structures.Monoidal
  EnrichedPreorder.Ordinary.Structures.SymmetricMonoidal.

#[local] Open Scope ordinary_proset_scope.

Module SymMonCloStr.

  Record SymMonCloStr@{u} (A : Proset@{u}) : Type@{u} :=
    { SymMonStr :> SymMonStr A
    ; ihom : A -> A -> A
    ; ihom_adjoint : forall x y z, x ⊗{SymMonStr} y ⊑ z <-> x ⊑ ihom y z
    } as M.

  #[global] Arguments SymMonStr {A} M.
  #[global] Arguments ihom {A} M x y.
  #[global] Arguments ihom_adjoint A M x y z : assert.

  Lemma eval@{u}
    (A : Proset@{u})
    (M : SymMonCloStr A)
    : forall x y, ihom M x y ⊗{M} x ⊑ y.
  Proof.
    intros x y.
    eapply ihom_adjoint.
    eapply Proset.refl.
  Qed.

  Lemma compose@{u}
    (A : Proset@{u})
    (M : SymMonCloStr A)
    : forall x y z, ihom M x y ⊗{M} ihom M y z ⊑ ihom M x z.
  Proof.
    intros x y z.
    eapply Proset.trans. { eapply SymMonStr.braid. }
    eapply ihom_adjoint with (x := ihom _ _ _ ⊗{M} ihom _ _ _).
    eapply Proset.trans. { eapply MonStr.assoc. }
    eapply Proset.trans.
    { eapply MonStr.prod_isBifunctor.
      - eapply Proset.refl.
      - eapply eval.
    }
    eapply eval.
  Qed.

End SymMonCloStr.
Export SymMonCloStr (SymMonCloStr).
Export (coercions) SymMonCloStr.

Notation "[ x , y ]" := (SymMonCloStr.ihom _ _ x y) : ordinary_proset_scope.
Notation "[ x , y ]{ M }" := (SymMonCloStr.ihom _ M x y) : ordinary_proset_scope.

Module SymMonCloProset.

  Record SymMonCloProset@{u} : Type@{u+1} :=
    { Proset :> Proset@{u}
    ; SymMonCloStr :> SymMonCloStr Proset
    }.

  Definition SymMonProset@{u} (M : SymMonCloProset@{u}) : SymMonProset@{u} :=
    {|
      SymMonProset.Proset := M.(Proset);
      SymMonProset.SymMonStr := M.(SymMonCloStr);
    |}.
  Coercion SymMonProset : SymMonCloProset >-> SymMonProset.SymMonProset.

End SymMonCloProset.
Export SymMonCloProset (SymMonCloProset).
Export (coercions) SymMonCloProset.

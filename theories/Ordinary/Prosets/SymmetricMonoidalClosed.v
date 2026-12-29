Require Import
  EnrichedPreorder.Notations
  EnrichedPreorder.Ordinary.Prosets.Proset
  EnrichedPreorder.Ordinary.Prosets.Monoidal
  EnrichedPreorder.Ordinary.Prosets.SymmetricMonoidal.

#[local] Open Scope ordinary_proset_scope.

Module SymMonCloStr.

  Record SymMonCloStr@{u} (A : Proset@{u}) : Type@{u} :=
    { SymMonStr :> SymMonStr A
    ; ihom : A -> A -> A
    ; ihom_represents_left : forall x y z, x ⊑ ihom y z <-> y ⊗{SymMonStr} x ⊑ z
    ; ihom_represents_right : forall x y z, x ⊑ ihom y z <-> x ⊗{SymMonStr} y ⊑ z
    } as M.

  #[global] Arguments SymMonStr {A} M.
  #[global] Arguments ihom {A} M x y.
  #[global] Arguments ihom_represents_left A M x y z : assert.
  #[global] Arguments ihom_represents_right A M x y z : assert.

  Lemma eval_left@{u}
    (A : Proset@{u})
    (M : SymMonCloStr A)
    : forall x y, x ⊗{M} ihom M x y ⊑ y.
  Proof.
    intros x y.
    eapply ihom_represents_left.
    eapply Proset.refl.
  Qed.

  Lemma compose_left@{u}
    (A : Proset@{u})
    (M : SymMonCloStr A)
    : forall x y z, ihom M x y ⊗{M} ihom M y z ⊑ ihom M x z.
  Proof.
    intros x y z.
    eapply ihom_represents_left.
    eapply Proset.trans. { eapply MonStr.assoc_inv. }
    eapply Proset.trans.
    { eapply MonStr.prod_hom.
      - eapply eval_left.
      - eapply Proset.refl.
    }
    eapply eval_left.
  Qed.

  Lemma eval_right@{u}
    (A : Proset@{u})
    (M : SymMonCloStr A)
    : forall x y, ihom M x y ⊗{M} x ⊑ y.
  Proof.
    intros x y.
    eapply ihom_represents_right.
    eapply Proset.refl.
  Qed.

  Lemma compose_right@{u}
    (A : Proset@{u})
    (M : SymMonCloStr A)
    : forall x y z, ihom M y z ⊗{M} ihom M x y ⊑ ihom M x z.
  Proof.
    intros x y z.
    eapply ihom_represents_right.
    eapply Proset.trans. { eapply MonStr.assoc. }
    eapply Proset.trans.
    { eapply MonStr.prod_hom.
      - eapply Proset.refl.
      - eapply eval_right.
    }
    eapply eval_right.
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

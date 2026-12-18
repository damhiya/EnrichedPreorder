Require Import
  EnrichedPreorder.Notations
  EnrichedPreorder.Ordinary.Structures.Proset
  EnrichedPreorder.Ordinary.Structures.Monoidal.

#[local] Open Scope ordinary_proset_scope.

Module SymMonStr.

  Record SymMonStr@{u} (A : Proset@{u}) : Type@{u} :=
    { MonStr :> MonStr A
    ; braid : forall x y, x ⊗{MonStr} y ≡ y ⊗{MonStr} x
    }.

  Lemma interchange@{u}
    (A : Proset@{u})
    (M : SymMonStr A)
    (x y z w : A)
    : (x ⊗{M} y) ⊗{M} (z ⊗{M} w) ⊑ (x ⊗{M} z) ⊗{M} (y ⊗{M} w).
  Proof.
    eapply Proset.trans.
    { eapply MonStr.assoc. }
    eapply Proset.trans.
    2:{ eapply MonStr.assoc_inv. }
    eapply MonStr.prod_isBifunctor.
    { eapply Proset.refl. }
    eapply Proset.trans.
    { eapply SymMonStr.braid. }
    eapply Proset.trans.
    { eapply MonStr.assoc. }
    eapply MonStr.prod_isBifunctor.
    { eapply Proset.refl. }
    { eapply SymMonStr.braid. }
  Qed.

End SymMonStr.
Export SymMonStr (SymMonStr).
Export (coercions) SymMonStr.

Module SymMonProset.

  Record SymMonProset@{u} : Type@{u+1} :=
    { Proset :> Proset@{u}
    ; SymMonStr :> SymMonStr Proset
    }.

  Definition MonProset@{u} (M : SymMonProset@{u}) : MonProset@{u} :=
    {|
      MonProset.Proset := M.(Proset);
      MonProset.MonStr := M.(SymMonStr);
    |}.
  Coercion MonProset : SymMonProset >-> MonProset.MonProset.

End SymMonProset.
Export SymMonProset (SymMonProset).
Export (coercions) SymMonProset.

Require Import
  EnrichedPreorder.Notations
  EnrichedPreorder.Ordinary.Structures.Proset
  EnrichedPreorder.Ordinary.Structures.Monoidal
  EnrichedPreorder.Enriched.Structures.Proset.

Open Scope ordinary_proset_scope.

Program Definition Underlying@{v a}
  {V : MonProset@{v}}
  (A : EnrichedProset@{v a} V)
  : Proset@{a} :=
  {|
    Proset.ob := A.(EnrichedProset.ob);
    Proset.hom := fun x y => I{V} ⊑ (x ⊑ y)%ep;
  |}.
Next Obligation.
  simpl. intros V A x. eapply EnrichedProset.refl.
Qed.
Next Obligation.
  simpl. intros V A x y z H1 H2.
  eapply Proset.trans.
  { eapply MonStr.unit_left_inv with (M := V). }
  eapply Proset.trans.
  { eapply MonStr.prod_isBifunctor; [eapply H1| eapply H2]. }
  eapply EnrichedProset.trans.
Qed.

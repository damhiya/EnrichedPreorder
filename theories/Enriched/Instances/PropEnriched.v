Require Import
  EnrichedPreorder.Ordinary.Structures.Proset
  EnrichedPreorder.Ordinary.Instances.Prop
  EnrichedPreorder.Enriched.Structures.Proset.

Program Definition PropEnriched@{a}
  (A : Proset@{a})
  : EnrichedProset@{_ a} PropMP :=
  {|
    EnrichedProset.ob := A.(Proset.ob);
    EnrichedProset.hom := A.(Proset.hom);
  |}.
Next Obligation.
  simpl. intros A x _. eapply Proset.refl.
Qed.
Next Obligation.
  simpl. intros A x y z [H1 H2]. eauto using Proset.trans.
Qed.

Require Import
  EnrichedPreorder.Notations
  EnrichedPreorder.Ordinary.Structures.Proset
  EnrichedPreorder.Ordinary.Structures.Monoidal
  EnrichedPreorder.Ordinary.Structures.SymmetricMonoidal
  EnrichedPreorder.Enriched.Structures.Proset.

Program Definition Op@{v a}
  {V : SymMonProset@{v}}
  (A : EnrichedProset@{v a} V)
  : EnrichedProset@{v a} V :=
  {|
    EnrichedProset.ob := A.(EnrichedProset.ob);
    EnrichedProset.hom := fun x y => A.(EnrichedProset.hom) y x;
  |}.
Next Obligation.
  simpl. intros V A x. 
  eapply EnrichedProset.refl with (V := V).
Qed.
Next Obligation.
  simpl. intros V A x y z.
  eapply Proset.trans.
  { eapply SymMonStr.braid. }
  eapply EnrichedProset.trans with (V := V).
Qed.

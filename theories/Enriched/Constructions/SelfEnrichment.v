Require Import
  EnrichedPreorder.Notations
  EnrichedPreorder.Ordinary.Structures.Proset
  EnrichedPreorder.Ordinary.Structures.Monoidal
  EnrichedPreorder.Ordinary.Structures.SymmetricMonoidal
  EnrichedPreorder.Ordinary.Structures.SymmetricMonoidalClosed
  EnrichedPreorder.Enriched.Structures.Proset.

Program Definition SelfEnriched@{v}
  (V : SymMonCloProset@{v})
  : EnrichedProset@{v v} V :=
  {|
    EnrichedProset.ob := V.(Proset.ob);
    EnrichedProset.hom := V.(SymMonCloStr.ihom);
  |}.
Next Obligation.
  intros V x.
  eapply SymMonCloStr.ihom_adjoint.
  eapply MonStr.unit_left.
Qed.
Next Obligation.
  intros V x y z.
  eapply SymMonCloStr.compose.
Qed.

Require Import
  EnrichedPreorder.Notations
  EnrichedPreorder.Ordinary.Prosets.Proset
  EnrichedPreorder.Ordinary.Prosets.Monoidal
  EnrichedPreorder.Ordinary.Prosets.SymmetricMonoidal
  EnrichedPreorder.Ordinary.Prosets.SymmetricMonoidalClosed
  EnrichedPreorder.Enriched.Prosets.Proset.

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

#[global] Coercion SelfEnriched : SymMonCloProset >-> EnrichedProset.

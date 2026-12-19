Require Import
  EnrichedPreorder.Notations
  EnrichedPreorder.Ordinary.Prosets.Proset
  EnrichedPreorder.Ordinary.Prosets.Monoidal
  EnrichedPreorder.Ordinary.Prosets.SymmetricMonoidal
  EnrichedPreorder.Ordinary.Prosets.SymmetricMonoidalClosed
  EnrichedPreorder.Enriched.Prosets.Proset
  EnrichedPreorder.Enriched.Constructions.SelfEnriched
  EnrichedPreorder.Enriched.RightModules.RightModule.

Definition Presheaf@{v a}
  {V : SymMonCloProset@{v}}
  (A : EnrichedProset@{v a} V)
  : Type@{max(v,a)} :=
  EnrichedFunctor A V.

Program Definition toRightModule@{v a}
  {V : SymMonCloProset@{v}}
  (A : EnrichedProset@{v a} V)
  (F : Presheaf A)
  : RightModule A :=
  {|
    RightModule.ob := F
  |}.
Next Obligation.
  intros V A F x y.
  eapply Proset.trans. { eapply SymMonStr.braid. }
  eapply SymMonCloStr.ihom_adjoint.
  eapply EnrichedFunctor.mono with (f := F).
Qed.

Coercion toRightModule : Presheaf >-> RightModule.

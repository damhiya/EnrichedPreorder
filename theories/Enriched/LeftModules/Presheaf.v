Require Import
  EnrichedPreorder.Notations
  EnrichedPreorder.Ordinary.Prosets.Proset
  EnrichedPreorder.Ordinary.Prosets.Monoidal
  EnrichedPreorder.Ordinary.Prosets.SymmetricMonoidal
  EnrichedPreorder.Ordinary.Prosets.SymmetricMonoidalClosed
  EnrichedPreorder.Enriched.Prosets.Proset
  EnrichedPreorder.Enriched.Constructions.Opposite
  EnrichedPreorder.Enriched.Constructions.SelfEnriched
  EnrichedPreorder.Enriched.LeftModules.LeftModule.

Definition Presheaf@{v a}
  {V : SymMonCloProset@{v}}
  (A : EnrichedProset@{v a} V)
  : Type@{max(v,a)} :=
  EnrichedFunctor (Op A) V.

Program Definition toLeftModule@{v a}
  {V : SymMonCloProset@{v}}
  (A : EnrichedProset@{v a} V)
  (F : Presheaf A)
  : LeftModule A :=
  {|
    LeftModule.ob := F
  |}.
Next Obligation.
  intros V A F x y.
  eapply SymMonCloStr.ihom_represents_right.
  eapply EnrichedFunctor.mono with (f := F).
Qed.

Coercion toLeftModule : Presheaf >-> LeftModule.

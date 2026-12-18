Require Import
  EnrichedPreorder.Notations
  EnrichedPreorder.Ordinary.Structures.Proset
  EnrichedPreorder.Ordinary.Structures.Monoidal
  EnrichedPreorder.Enriched.Structures.Proset.

Open Scope ordinary_proset_scope.

Program Definition Change@{v1 v2 a}
  {V1 : MonProset@{v1}}
  {V2 : MonProset@{v2}}
  (f : LaxMonFunctor V1 V2)
  (A : EnrichedProset@{v1 a} V1)
  : EnrichedProset@{v2 a} V2 :=
  {|
    EnrichedProset.ob := A.(EnrichedProset.ob);
    EnrichedProset.hom := fun x y => f (x ⊑ y)%ep;
  |}.
Next Obligation.
  simpl. intros V1 V2 f A x.
  eapply Proset.trans.
  { eapply LaxMonFunctor.unit with (f := f). }
  eapply Functor.mono.
  eapply EnrichedProset.refl.
Qed.
Next Obligation.
  simpl. intros V1 V2 f A x y z.
  eapply Proset.trans.
  { eapply LaxMonFunctor.prod. }
  eapply Functor.mono.
  eapply EnrichedProset.trans.
Qed.

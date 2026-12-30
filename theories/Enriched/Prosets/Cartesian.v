Require Import
  EnrichedPreorder.Notations
  EnrichedPreorder.Ordinary.Prosets.Proset
  EnrichedPreorder.Ordinary.Prosets.Monoidal
  EnrichedPreorder.Ordinary.Prosets.Cartesian
  EnrichedPreorder.Ordinary.Prosets.CartesianDoublyMonoidal
  EnrichedPreorder.Enriched.Prosets.Proset
  EnrichedPreorder.Enriched.Constructions.Underlying.

#[local] Open Scope ordinary_proset_scope.

Module EnrichedCartMonStr.

  Record EnrichedCartMonStr@{v a}
    (V : CartDblMonProset@{v})
    (A : EnrichedProset@{v a} V)
    : Type@{a} :=
    { top : A
    ; meet : A -> A -> A
    ; top_represents : forall x, (x ⊑ top)%ep ≡ ⊤{V}
    ; meet_represents : forall x y z,
        (x ⊑ meet y z)%ep ≡ (x ⊑ y)%ep ⊓{V} (x ⊑ z)%ep
    } as C.

  #[global] Arguments top {V A} C.
  #[global] Arguments meet {V A} C x y.
  #[global] Arguments top_represents {V A} C x.
  #[global] Arguments meet_represents {V A} C x y z.

  Section Laws.
    Universes v a.
    Context {V : CartDblMonProset@{v}} {A : EnrichedProset@{v a} V}.
    Context (C : EnrichedCartMonStr@{v a} V A).

    Lemma meet_represents_iff (u : V) (x y z : A) :
      u ⊑ (x ⊑ meet C y z)%ep <->
      u ⊑ (x ⊑ y)%ep /\ u ⊑ (x ⊑ z)%ep.
    Proof.
      destruct (meet_represents C x y z) as [out into].
      eapply iff_trans; [| apply (CartMonStr.meet_represents V V)].
      split; intro h.
      - exact (Proset.trans V _ _ _ h out).
      - exact (Proset.trans V _ _ _ h into).
    Qed.

    Lemma meet_iff (x y z : A) :
      I{V} ⊑ (x ⊑ meet C y z)%ep <->
      I{V} ⊑ (x ⊑ y)%ep /\ I{V} ⊑ (x ⊑ z)%ep.
    Proof. exact (meet_represents_iff I{V} x y z). Qed.

    Lemma top_intro (x : A) : I{V} ⊑ (x ⊑ top C)%ep.
    Proof.
      eapply Proset.trans; [| exact (proj2 (top_represents C x))].
      exact (proj2 (CartMonStr.top_represents _ V _) I).
    Qed.

    Lemma meet_intro (x y z : A) :
      I{V} ⊑ (z ⊑ x)%ep -> I{V} ⊑ (z ⊑ y)%ep ->
      I{V} ⊑ (z ⊑ meet C x y)%ep.
    Proof. intros hx hy. apply meet_iff. now split. Qed.

    Lemma meet_elim1 (x y : A) : I{V} ⊑ (meet C x y ⊑ x)%ep.
    Proof.
      apply (proj1 (meet_iff (meet C x y) x y)).
      apply (EnrichedProset.refl V A).
    Qed.

    Lemma meet_elim2 (x y : A) : I{V} ⊑ (meet C x y ⊑ y)%ep.
    Proof.
      apply (proj1 (meet_iff (meet C x y) x y)).
      apply (EnrichedProset.refl V A).
    Qed.

    Program Definition toCartMonStr : CartMonStr (Underlying A) :=
      {| CartMonStr.top := (top C : Underlying A)
       ; CartMonStr.meet := meet C
      |}.
    Next Obligation.
      intro x. split; intros _.
      - exact I.
      - apply top_intro.
    Qed.
    Next Obligation. exact meet_iff. Qed.

    Lemma meet_hom (x x' y y' : A) :
      (x ⊑ x')%ep ⊓{V} (y ⊑ y')%ep ⊑ (meet C x y ⊑ meet C x' y')%ep.
    Proof.
      pose proof (proj1 (CartMonStr.meet_represents V V _ (x ⊑ x')%ep
        (y ⊑ y')%ep) (Proset.refl V _)) as [hx hy].
      eapply Proset.trans; [apply (MonStr.unit_left_inv V V) |].
      apply meet_represents_iff. split.
      - eapply Proset.trans; [| apply (EnrichedProset.trans V A _ x _)].
        apply MonStr.prod_hom; [apply meet_elim1 | exact hx].
      - eapply Proset.trans; [| apply (EnrichedProset.trans V A _ y _)].
        apply MonStr.prod_hom; [apply meet_elim2 | exact hy].
    Qed.
  End Laws.

End EnrichedCartMonStr.
Export EnrichedCartMonStr (EnrichedCartMonStr).

Notation "x ⊓{ C } y" := (EnrichedCartMonStr.meet C x y)
  : enriched_proset_scope.
Notation "⊤{ C }" := (EnrichedCartMonStr.top C) : enriched_proset_scope.

Module EnrichedCartMonProset.

  Record EnrichedCartMonProset@{v a}
    (V : CartDblMonProset@{v}) : Type@{max(v,a+1)} :=
    { EnrichedProset :> EnrichedProset@{v a} V
    ; EnrichedCartMonStr :>
        EnrichedCartMonStr.EnrichedCartMonStr V EnrichedProset
    } as C.

End EnrichedCartMonProset.
Export EnrichedCartMonProset (EnrichedCartMonProset).
Export (coercions) EnrichedCartMonProset.

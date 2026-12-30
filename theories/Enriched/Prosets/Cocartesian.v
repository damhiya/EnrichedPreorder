Require Import
  EnrichedPreorder.Notations
  EnrichedPreorder.Ordinary.Prosets.Proset
  EnrichedPreorder.Ordinary.Prosets.Monoidal
  EnrichedPreorder.Ordinary.Prosets.Cartesian
  EnrichedPreorder.Ordinary.Prosets.Cocartesian
  EnrichedPreorder.Ordinary.Prosets.CartesianDoublyMonoidal
  EnrichedPreorder.Enriched.Prosets.Proset
  EnrichedPreorder.Enriched.Constructions.Underlying.

#[local] Open Scope ordinary_proset_scope.

Module EnrichedCocartMonStr.

  Record EnrichedCocartMonStr@{v a}
    (V : CartDblMonProset@{v})
    (A : EnrichedProset@{v a} V)
    : Type@{a} :=
    { bot : A
    ; join : A -> A -> A
    ; bot_represents : forall x, (bot ⊑ x)%ep ≡ ⊤{V}
    ; join_represents : forall x y z,
        (join x y ⊑ z)%ep ≡ (x ⊑ z)%ep ⊓{V} (y ⊑ z)%ep
    } as C.

  #[global] Arguments bot {V A} C.
  #[global] Arguments join {V A} C x y.
  #[global] Arguments bot_represents {V A} C x.
  #[global] Arguments join_represents {V A} C x y z.

  Section Laws.
    Universes v a.
    Context {V : CartDblMonProset@{v}} {A : EnrichedProset@{v a} V}.
    Context (C : EnrichedCocartMonStr@{v a} V A).

    Lemma join_represents_iff (u : V) (x y z : A) :
      u ⊑ (join C x y ⊑ z)%ep <->
      u ⊑ (x ⊑ z)%ep /\ u ⊑ (y ⊑ z)%ep.
    Proof.
      destruct (join_represents C x y z) as [out into].
      eapply iff_trans; [| apply (CartMonStr.meet_represents V V)].
      split; intro h.
      - exact (Proset.trans V _ _ _ h out).
      - exact (Proset.trans V _ _ _ h into).
    Qed.

    Lemma join_iff (x y z : A) :
      I{V} ⊑ (join C x y ⊑ z)%ep <->
      I{V} ⊑ (x ⊑ z)%ep /\ I{V} ⊑ (y ⊑ z)%ep.
    Proof. exact (join_represents_iff I{V} x y z). Qed.

    Lemma bot_elim (x : A) : I{V} ⊑ (bot C ⊑ x)%ep.
    Proof.
      eapply Proset.trans; [| exact (proj2 (bot_represents C x))].
      exact (proj2 (CartMonStr.top_represents _ V _) I).
    Qed.

    Lemma join_intro1 (x y : A) : I{V} ⊑ (x ⊑ join C x y)%ep.
    Proof.
      apply (proj1 (join_iff x y (join C x y))).
      apply (EnrichedProset.refl V A).
    Qed.

    Lemma join_intro2 (x y : A) : I{V} ⊑ (y ⊑ join C x y)%ep.
    Proof.
      apply (proj1 (join_iff x y (join C x y))).
      apply (EnrichedProset.refl V A).
    Qed.

    Lemma join_elim (x y z : A) :
      I{V} ⊑ (x ⊑ z)%ep -> I{V} ⊑ (y ⊑ z)%ep ->
      I{V} ⊑ (join C x y ⊑ z)%ep.
    Proof. intros hx hy. apply join_iff. now split. Qed.

    Program Definition toCocartMonStr : CocartMonStr (Underlying A) :=
      {| CocartMonStr.bot := (bot C : Underlying A)
       ; CocartMonStr.join := join C
      |}.
    Next Obligation.
      intro x. split; intros _.
      - exact I.
      - apply bot_elim.
    Qed.
    Next Obligation. exact join_iff. Qed.

    Lemma join_hom (x x' y y' : A) :
      (x ⊑ x')%ep ⊓{V} (y ⊑ y')%ep ⊑ (join C x y ⊑ join C x' y')%ep.
    Proof.
      pose proof (proj1 (CartMonStr.meet_represents V V _ (x ⊑ x')%ep
        (y ⊑ y')%ep) (Proset.refl V _)) as [hx hy].
      eapply Proset.trans; [apply (MonStr.unit_right_inv V V) |].
      apply join_represents_iff. split.
      - eapply Proset.trans; [| apply (EnrichedProset.trans V A _ x' _)].
        apply MonStr.prod_hom; [exact hx | apply join_intro1].
      - eapply Proset.trans; [| apply (EnrichedProset.trans V A _ y' _)].
        apply MonStr.prod_hom; [exact hy | apply join_intro2].
    Qed.
  End Laws.

End EnrichedCocartMonStr.
Export EnrichedCocartMonStr (EnrichedCocartMonStr).

Notation "x ⊔{ C } y" := (EnrichedCocartMonStr.join C x y)
  : enriched_proset_scope.
Notation "⊥{ C }" := (EnrichedCocartMonStr.bot C) : enriched_proset_scope.

Module EnrichedCocartMonProset.

  Record EnrichedCocartMonProset@{v a}
    (V : CartDblMonProset@{v}) : Type@{max(v,a+1)} :=
    { EnrichedProset :> EnrichedProset@{v a} V
    ; EnrichedCocartMonStr :>
        EnrichedCocartMonStr.EnrichedCocartMonStr V EnrichedProset
    } as C.

End EnrichedCocartMonProset.
Export EnrichedCocartMonProset (EnrichedCocartMonProset).
Export (coercions) EnrichedCocartMonProset.

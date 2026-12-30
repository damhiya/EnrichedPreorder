Require Import
  EnrichedPreorder.Notations
  EnrichedPreorder.Ordinary.Prosets.Proset
  EnrichedPreorder.Ordinary.Prosets.Monoidal
  EnrichedPreorder.Ordinary.Prosets.SymmetricMonoidal
  EnrichedPreorder.Ordinary.Prosets.SymmetricMonoidalClosed
  EnrichedPreorder.Ordinary.Prosets.CartesianDoublyMonoidal
  EnrichedPreorder.Ordinary.Prosets.Complete
  EnrichedPreorder.Ordinary.Prosets.Cocomplete
  EnrichedPreorder.Ordinary.Prosets.LargeBicomplete
  EnrichedPreorder.Ordinary.Prosets.CommutativeQuantale
  EnrichedPreorder.Enriched.Prosets.Proset
  EnrichedPreorder.Enriched.Prosets.Cartesian
  EnrichedPreorder.Enriched.Prosets.Cocartesian
  EnrichedPreorder.Enriched.Prosets.Powered
  EnrichedPreorder.Enriched.Prosets.Copowered.

#[local] Open Scope ordinary_proset_scope.

Module EnrichedLargeBicompleteStr.

  Record EnrichedLargeBicompleteStr@{v a}
    (V : CommQuantale@{v})
    (A : EnrichedProset@{v a} V)
    : Type@{max(v,a+1)} :=
    { EnrichedCartMonStr :> EnrichedCartMonStr V A
    ; EnrichedCocartMonStr :> EnrichedCocartMonStr V A
    ; EnrichedPoweredStr :> EnrichedPoweredStr V A
    ; EnrichedCopoweredStr :> EnrichedCopoweredStr V A
    ; weightedMeet : forall (I : Type@{a}), (I -> V) -> (I -> A) -> A
    ; weightedJoin : forall (I : Type@{a}), (I -> V) -> (I -> A) -> A
    ; weightedMeet_represents : forall x I w f,
        (x ⊑ weightedMeet I w f)%ep ≡ (⨅ℓ{V} i : I, [w i, (x ⊑ f i)%ep]{V})
    ; weightedJoin_represents : forall x I w f,
        (weightedJoin I w f ⊑ x)%ep ≡ (⨅ℓ{V} i : I, [w i, (f i ⊑ x)%ep]{V})
    } as C.

  #[global] Arguments EnrichedCartMonStr {V A} C.
  #[global] Arguments EnrichedCocartMonStr {V A} C.
  #[global] Arguments EnrichedPoweredStr {V A} C.
  #[global] Arguments EnrichedCopoweredStr {V A} C.
  #[global] Arguments weightedMeet {V A} C I w f.
  #[global] Arguments weightedJoin {V A} C I w f.
  #[global] Arguments weightedMeet_represents {V A} C x I w f.
  #[global] Arguments weightedJoin_represents {V A} C x I w f.

  Local Lemma ihom_meet_iff@{v i}
    (V : CommQuantale@{v}) (D : CompleteStr@{v i} V)
    {I : Type@{i}} (u : V) (w g : I -> V) :
    u ⊑ (⨅{D} i : I, [w i, g i]{V})
    <-> (forall i, w i ⊑ [u, g i]{V}).
  Proof.
    eapply iff_trans; [apply CompleteStr.meet_represents |].
    split; intros h i;
      apply (SymMonCloStr.ihom_represents_left V V);
      apply (SymMonCloStr.ihom_represents_right V V);
      exact (h i).
  Qed.

  Section Large.
    Universes v a i.
    Context {V : CommQuantale@{v}} {A : EnrichedProset@{v a} V}.
    Context (C : EnrichedLargeBicompleteStr@{v a} V A) (x : A).
    Context (I : Type@{i}) (w : I -> V) (f : I -> A).

    Local Definition imageWeight (y : A) : V :=
      ⨆{LargeBicompleteStr.largeCocompleteStr V}
        j : { i : I | f i = y }, (let (i, _) := j in w i).

    Definition largeWeightedMeet : A :=
      weightedMeet C A imageWeight (fun y => y).

    Definition largeWeightedJoin : A :=
      weightedJoin C A imageWeight (fun y => y).

    Local Lemma reindex_represents (u : V) (g : A -> V) :
      u ≡ (⨅ℓ{V} y : A, [imageWeight y, g y]{V}) ->
      u ≡ (⨅ℓ{V} i : I, [w i, g (f i)]{V}).
    Proof.
      intros [out into]. split.
      - apply (ihom_meet_iff V). intro i.
        pose proof (proj1 (ihom_meet_iff V _ u imageWeight g) out (f i)) as h.
        exact (proj1 (CocompleteStr.join_represents V
          (LargeBicompleteStr.largeCocompleteStr V) _ _ _) h
          (exist _ i eq_refl)).
      - eapply Proset.trans; [| exact into].
        apply (ihom_meet_iff V). intro y.
        unfold imageWeight. apply CocompleteStr.join_represents.
        intros [i e]. destruct e.
        exact (proj1 (ihom_meet_iff V _ _ w (fun k => g (f k)))
          (Proset.refl V _) i).
    Qed.

    Lemma largeWeightedMeet_represents :
      (x ⊑ largeWeightedMeet)%ep ≡
      (⨅ℓ{V} i : I, [w i, (x ⊑ f i)%ep]{V}).
    Proof.
      apply (reindex_represents _ (fun y => (x ⊑ y)%ep)).
      apply weightedMeet_represents.
    Qed.

    Lemma largeWeightedJoin_represents :
      (largeWeightedJoin ⊑ x)%ep ≡
      (⨅ℓ{V} i : I, [w i, (f i ⊑ x)%ep]{V}).
    Proof.
      apply (reindex_represents _ (fun y => (y ⊑ x)%ep)).
      apply weightedJoin_represents.
    Qed.
  End Large.

End EnrichedLargeBicompleteStr.
Export EnrichedLargeBicompleteStr (EnrichedLargeBicompleteStr).
Export (coercions) EnrichedLargeBicompleteStr.

Notation "⨅{ C } i , w ⋔ x" :=
  (EnrichedLargeBicompleteStr.weightedMeet C _ (fun i => w) (fun i => x))
  : enriched_proset_scope.

Notation "⨆{ C } i , w ⋅ x" :=
  (EnrichedLargeBicompleteStr.weightedJoin C _ (fun i => w) (fun i => x))
  : enriched_proset_scope.

Notation "⨅ℓ{ C } i , w ⋔ x" :=
  (EnrichedLargeBicompleteStr.largeWeightedMeet C _ (fun i => w) (fun i => x))
  : enriched_proset_scope.

Notation "⨆ℓ{ C } i , w ⋅ x" :=
  (EnrichedLargeBicompleteStr.largeWeightedJoin C _ (fun i => w) (fun i => x))
  : enriched_proset_scope.

Module EnrichedLargeBicompleteProset.

  Record EnrichedLargeBicompleteProset@{v a}
    (V : CommQuantale@{v}) : Type@{max(v,a+1)} :=
    { EnrichedProset :> EnrichedProset@{v a} V
    ; EnrichedLargeBicompleteStr :>
        EnrichedLargeBicompleteStr.EnrichedLargeBicompleteStr V EnrichedProset
    } as C.

  Definition EnrichedCartMonProset@{v a}
    {V : CommQuantale@{v}} (C : EnrichedLargeBicompleteProset@{v a} V)
    : EnrichedCartMonProset@{v a} V :=
    {| EnrichedCartMonProset.EnrichedProset := _
     ; EnrichedCartMonProset.EnrichedCartMonStr := C
    |}.
  Coercion EnrichedCartMonProset
    : EnrichedLargeBicompleteProset
      >-> EnrichedCartMonProset.EnrichedCartMonProset.

  Definition EnrichedCocartMonProset@{v a}
    {V : CommQuantale@{v}} (C : EnrichedLargeBicompleteProset@{v a} V)
    : EnrichedCocartMonProset@{v a} V :=
    {| EnrichedCocartMonProset.EnrichedProset := _
     ; EnrichedCocartMonProset.EnrichedCocartMonStr := C
    |}.
  Coercion EnrichedCocartMonProset
    : EnrichedLargeBicompleteProset
      >-> EnrichedCocartMonProset.EnrichedCocartMonProset.

  Definition EnrichedPoweredProset@{v a}
    {V : CommQuantale@{v}} (C : EnrichedLargeBicompleteProset@{v a} V)
    : EnrichedPoweredProset@{v a} V :=
    {| EnrichedPoweredProset.EnrichedProset := _
     ; EnrichedPoweredProset.EnrichedPoweredStr := C
    |}.
  Coercion EnrichedPoweredProset
    : EnrichedLargeBicompleteProset
      >-> EnrichedPoweredProset.EnrichedPoweredProset.

  Definition EnrichedCopoweredProset@{v a}
    {V : CommQuantale@{v}} (C : EnrichedLargeBicompleteProset@{v a} V)
    : EnrichedCopoweredProset@{v a} V :=
    {| EnrichedCopoweredProset.EnrichedProset := _
     ; EnrichedCopoweredProset.EnrichedCopoweredStr := C
    |}.
  Coercion EnrichedCopoweredProset
    : EnrichedLargeBicompleteProset
      >-> EnrichedCopoweredProset.EnrichedCopoweredProset.

End EnrichedLargeBicompleteProset.
Export EnrichedLargeBicompleteProset (EnrichedLargeBicompleteProset).
Export (coercions) EnrichedLargeBicompleteProset.

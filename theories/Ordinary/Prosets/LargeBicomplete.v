Require Import
  EnrichedPreorder.Notations
  EnrichedPreorder.Ordinary.Prosets.Proset
  EnrichedPreorder.Ordinary.Prosets.Complete
  EnrichedPreorder.Ordinary.Prosets.Cocomplete.

#[local] Open Scope ordinary_proset_scope.

Module LargeBicompleteStr.

  Record LargeBicompleteStr@{a} (A : Proset@{a}) : Type@{a+1} :=
    { CompleteStr :> CompleteStr@{a a} A
    ; CocompleteStr :> CocompleteStr@{a a} A
    }.

  Definition largeMeet@{a i j | a <= i}
    (A : Proset@{a}) (C : CompleteStr.CompleteStr@{a i} A)
    (I : Type@{j}) (f : I -> A) : A :=
    ⨅{C} (j : { x : A | exists i, f i = x }), (let (x, _) := j in x).

  Lemma largeMeet_represents@{a i j | a <= i}
    (A : Proset@{a}) (C : CompleteStr.CompleteStr@{a i} A)
    (x : A) (I : Type@{j}) (f : I -> A)
    : x ⊑ largeMeet A C I f <-> (forall i, x ⊑ f i).
  Proof.
    unfold largeMeet. split.
    - intros H i.
      exact (proj1 (CompleteStr.meet_represents A C x _ _) H
               (exist _ (f i) (ex_intro _ i eq_refl))).
    - intro H. apply CompleteStr.meet_represents.
      intros [y [i e]]. destruct e. exact (H i).
  Qed.

  Definition largeJoin@{a i j | a <= i}
    (A : Proset@{a}) (C : CocompleteStr.CocompleteStr@{a i} A)
    (I : Type@{j}) (f : I -> A) : A :=
    ⨆{C} (j : { x : A | exists i, f i = x }), (let (x, _) := j in x).

  Lemma largeJoin_represents@{a i j | a <= i}
    (A : Proset@{a}) (C : CocompleteStr.CocompleteStr@{a i} A)
    (x : A) (I : Type@{j}) (f : I -> A)
    : largeJoin A C I f ⊑ x <-> (forall k, f k ⊑ x).
  Proof.
    unfold largeJoin. split.
    - intros H i.
      exact (proj1 (CocompleteStr.join_represents A C x _ _) H
               (exist _ (f i) (ex_intro _ i eq_refl))).
    - intro H. apply CocompleteStr.join_represents.
      intros [y [i e]]. destruct e. exact (H i).
  Qed.

  Definition largeCompleteStr@{a i}
    {A : Proset@{a}}
    (C : LargeBicompleteStr A)
    : CompleteStr.CompleteStr@{a i} A :=
    {|
      CompleteStr.CartMonStr := CompleteStr A C;
      CompleteStr.meet := largeMeet A (CompleteStr A C);
      CompleteStr.meet_represents := largeMeet_represents A (CompleteStr A C);
    |}.

  Definition largeCocompleteStr@{a i}
    {A : Proset@{a}}
    (C : LargeBicompleteStr A)
    : CocompleteStr.CocompleteStr@{a i} A :=
    {|
      CocompleteStr.CocartMonStr := CocompleteStr A C;
      CocompleteStr.join := largeJoin A (CocompleteStr A C);
      CocompleteStr.join_represents := largeJoin_represents A (CocompleteStr A C);
    |}.

End LargeBicompleteStr.
Export LargeBicompleteStr (LargeBicompleteStr).
Export (coercions) LargeBicompleteStr.

Notation "⨅ℓ{ C } i , x" := (⨅{LargeBicompleteStr.largeCompleteStr C} i, x)
  : ordinary_proset_scope.

Notation "⨆ℓ{ C } i , x" := (⨆{LargeBicompleteStr.largeCocompleteStr C} i, x)
  : ordinary_proset_scope.

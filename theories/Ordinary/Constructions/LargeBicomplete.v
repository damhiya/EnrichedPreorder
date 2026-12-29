Require Import
  EnrichedPreorder.Notations
  EnrichedPreorder.Ordinary.Prosets.Proset
  EnrichedPreorder.Ordinary.Prosets.Cartesian
  EnrichedPreorder.Ordinary.Prosets.Cocartesian
  EnrichedPreorder.Ordinary.Prosets.Complete
  EnrichedPreorder.Ordinary.Prosets.Cocomplete
  EnrichedPreorder.Ordinary.Prosets.LargeBicomplete.

#[local] Open Scope ordinary_proset_scope.

Definition joinFromMeet@{a i j | a <= i}
  (A : Proset@{a}) (C : CompleteStr@{a i} A)
  (I : Type@{j}) (f : I -> A) : A :=
  ⨅{C} u : { u : A | forall k, f k ⊑ u }, let (y, _) := u in y.

Lemma joinFromMeet_represents@{a i j | a <= i}
  (A : Proset@{a}) (C : CompleteStr@{a i} A)
  (x : A) (I : Type@{j}) (f : I -> A)
  : joinFromMeet A C I f ⊑ x <-> (forall k, f k ⊑ x).
Proof.
  split.
  - intros H k.
    eapply Proset.trans. 2: exact H.
    unfold joinFromMeet.
    apply CompleteStr.meet_represents.
    intros [u Hu]. exact (Hu k).
  - intro H.
    exact (proj1 (CompleteStr.meet_represents A C _ _ _)
             (Proset.refl A (joinFromMeet A C I f)) (exist _ x H)).
Qed.

Definition meetFromJoin@{a i j | a <= i}
  (A : Proset@{a}) (C : CocompleteStr@{a i} A)
  (I : Type@{j}) (f : I -> A) : A :=
  ⨆{C} l : { l : A | forall k, l ⊑ f k }, let (y, _) := l in y.

Lemma meetFromJoin_represents@{a i j | a <= i}
  (A : Proset@{a}) (C : CocompleteStr@{a i} A)
  (x : A) (I : Type@{j}) (f : I -> A)
  : x ⊑ meetFromJoin A C I f <-> (forall k, x ⊑ f k).
Proof.
  split.
  - intros H k.
    eapply Proset.trans. 1: exact H.
    unfold meetFromJoin.
    apply CocompleteStr.join_represents.
    intros [l Hl]. exact (Hl k).
  - intro H.
    exact (proj1 (CocompleteStr.join_represents A C _ _ _)
             (Proset.refl A (meetFromJoin A C I f)) (exist _ x H)).
Qed.

Program Definition fromCompleteStr@{a i | a <= i}
  (A : Proset@{a})
  (C : CompleteStr@{a i} A)
  : LargeBicompleteStr A :=
  {| LargeBicompleteStr.CompleteStr :=
       {| CompleteStr.CartMonStr := C
        ; CompleteStr.meet := fun I f => CompleteStr.meet A C I f
        ; CompleteStr.meet_represents :=
            fun x I f => CompleteStr.meet_represents A C x I f
       |}
   ; LargeBicompleteStr.CocompleteStr :=
       {| CocompleteStr.CocartMonStr :=
            {| CocartMonStr.bot :=
                 joinFromMeet A C Empty_set (fun e => match e with end)
             ; CocartMonStr.join := fun x y =>
                 joinFromMeet A C bool (fun b => if b then x else y)
            |}
        ; CocompleteStr.join := joinFromMeet A C
        ; CocompleteStr.join_represents := joinFromMeet_represents A C
       |}
  |}.
Next Obligation.
  intros A C x. split.
  - intros _. exact I.
  - intros _. apply joinFromMeet_represents. intros [].
Qed.
Next Obligation.
  intros A C x y z. split.
  - intro H.
    pose proof (proj1 (joinFromMeet_represents A C z _ _) H) as Hxy.
    exact (conj (Hxy true) (Hxy false)).
  - intros [Hx Hy]. apply joinFromMeet_represents. intros []; assumption.
Qed.

Program Definition fromCocompleteStr@{a i | a <= i}
  (A : Proset@{a})
  (C : CocompleteStr@{a i} A)
  : LargeBicompleteStr A :=
  {| LargeBicompleteStr.CompleteStr :=
       {| CompleteStr.CartMonStr :=
            {| CartMonStr.top :=
                 meetFromJoin A C Empty_set (fun e => match e with end)
             ; CartMonStr.meet := fun x y =>
                 meetFromJoin A C bool (fun b => if b then x else y)
            |}
        ; CompleteStr.meet := meetFromJoin A C
        ; CompleteStr.meet_represents := meetFromJoin_represents A C
       |}
   ; LargeBicompleteStr.CocompleteStr :=
       {| CocompleteStr.CocartMonStr := C
        ; CocompleteStr.join := fun I f => CocompleteStr.join A C I f
        ; CocompleteStr.join_represents :=
            fun x I f => CocompleteStr.join_represents A C x I f
       |}
  |}.
Next Obligation.
  intros A C x. split.
  - intros _. exact I.
  - intros _. apply meetFromJoin_represents. intros [].
Qed.
Next Obligation.
  intros A C z x y. split.
  - intro H.
    pose proof (proj1 (meetFromJoin_represents A C z _ _) H) as Hxy.
    exact (conj (Hxy true) (Hxy false)).
  - intros [Hx Hy]. apply meetFromJoin_represents. intros []; assumption.
Qed.

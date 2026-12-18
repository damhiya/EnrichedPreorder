Require Import
  EnrichedPreorder.Notations
  EnrichedPreorder.Ordinary.Structures.Proset.

Open Scope ordinary_proset_scope.

Module CompleteStr.

  Record CompleteStr@{a i} (A : Proset@{a}) : Type@{a} :=
    { meet : forall (I : Type@{i}), (I -> A) -> A
    ; join : forall (I : Type@{i}), (I -> A) -> A
    ; bot : A
    ; top : A
    ; meet_elim : forall I f i, meet I f ⊑ f i
    ; meet_intro : forall I f c, (forall i, c ⊑ f i) -> c ⊑ meet I f
    ; join_elim : forall I f i, f i ⊑ join I f
    ; join_intro : forall I f c, (forall i, f i ⊑ c) -> join I f ⊑ c
    ; bot_elim : forall c, bot ⊑ c
    ; top_intro : forall c, c ⊑ top
    }.

End CompleteStr.
Export CompleteStr (CompleteStr).

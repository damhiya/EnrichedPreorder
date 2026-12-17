Require Import EnrichedPreorder.Ordinary.Proset.

Open Scope ordinary_proset_scope.

Record CompleteStr@{a i} (A : Proset@{a}) : Type@{a} :=
  { CompleteStr_meet : forall (I : Type@{i}), (I -> A) -> A
  ; CompleteStr_join : forall (I : Type@{i}), (I -> A) -> A
  ; CompleteStr_bot : A
  ; CompleteStr_top : A
  ; CompleteStr_meet_elim : forall I f i, CompleteStr_meet I f ⊑ f i
  ; CompleteStr_meet_intro : forall I f c, (forall i, c ⊑ f i) -> c ⊑ CompleteStr_meet I f
  ; CompleteStr_join_elim : forall I f i, f i ⊑ CompleteStr_join I f
  ; CompleteStr_join_intro : forall I f c, (forall i, f i ⊑ c) -> CompleteStr_join I f ⊑ c
  ; CompleteStr_bot_elim : forall c, CompleteStr_bot ⊑ c
  ; CompleteStr_top_intro : forall c, c ⊑ CompleteStr_top
  }.

Require Import
  EnrichedPreorder.Notations
  EnrichedPreorder.Ordinary.Prosets.Proset
  EnrichedPreorder.Ordinary.Prosets.Cartesian.

#[local] Open Scope ordinary_proset_scope.

Module CompleteStr.

  Record CompleteStr@{a i} (A : Proset@{a}) : Type@{max(a,i+1)} :=
    { CartMonStr :> CartMonStr A
    ; meet : forall (I : Type@{i}), (I -> A) -> A
    ; meet_represents : forall x I f, x ⊑ meet I f <-> (forall i, x ⊑ f i)
    }.

End CompleteStr.
Export CompleteStr (CompleteStr).
Export (coercions) CompleteStr.

Notation "⨅{ C } i , x" := (CompleteStr.meet _ C _ (fun i => x))
  : ordinary_proset_scope.

Module CompleteProset.

  Record CompleteProset@{a i} : Type@{max(a+1,i+1)} :=
    { Proset :> Proset@{a}
    ; CompleteStr :> CompleteStr@{a i} Proset
    }.

  Definition CartMonProset@{a i} (A : CompleteProset@{a i})
    : CartMonProset@{a} :=
    {| CartMonProset.Proset := A.(Proset)
     ; CartMonProset.CartMonStr := A.(CompleteStr)
    |}.
  Coercion CartMonProset : CompleteProset >-> CartMonProset.CartMonProset.

End CompleteProset.
Export CompleteProset (CompleteProset).
Export (coercions) CompleteProset.

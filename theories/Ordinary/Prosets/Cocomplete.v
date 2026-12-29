Require Import
  EnrichedPreorder.Notations
  EnrichedPreorder.Ordinary.Prosets.Proset
  EnrichedPreorder.Ordinary.Prosets.Cocartesian.

#[local] Open Scope ordinary_proset_scope.

Module CocompleteStr.

  Record CocompleteStr@{a i} (A : Proset@{a}) : Type@{max(a,i+1)} :=
    { CocartMonStr :> CocartMonStr A
    ; join : forall (I : Type@{i}), (I -> A) -> A
    ; join_represents : forall x I f, join I f ⊑ x <-> (forall i, f i ⊑ x)
    }.

End CocompleteStr.
Export CocompleteStr (CocompleteStr).
Export (coercions) CocompleteStr.

Notation "⨆{ C } i , x" := (CocompleteStr.join _ C _ (fun i => x))
  : ordinary_proset_scope.

Module CocompleteProset.

  Record CocompleteProset@{a i} : Type@{max(a+1,i+1)} :=
    { Proset :> Proset@{a}
    ; CocompleteStr :> CocompleteStr@{a i} Proset
    }.

  Definition CocartMonProset@{a i} (A : CocompleteProset@{a i})
    : CocartMonProset@{a} :=
    {| CocartMonProset.Proset := A.(Proset)
     ; CocartMonProset.CocartMonStr := A.(CocompleteStr)
    |}.
  Coercion CocartMonProset
    : CocompleteProset >-> CocartMonProset.CocartMonProset.

End CocompleteProset.
Export CocompleteProset (CocompleteProset).
Export (coercions) CocompleteProset.

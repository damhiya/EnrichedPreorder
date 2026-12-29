Require Import
  EnrichedPreorder.Notations
  EnrichedPreorder.Ordinary.Prosets.Proset
  EnrichedPreorder.Ordinary.Prosets.Monoidal
  EnrichedPreorder.Ordinary.Prosets.SymmetricMonoidal
  EnrichedPreorder.Ordinary.Prosets.SymmetricMonoidalClosed
  EnrichedPreorder.Enriched.Prosets.Proset.

#[local] Open Scope ordinary_proset_scope.

Module EnrichedCopoweredStr.

  Record EnrichedCopoweredStr@{v a}
    (V : SymMonCloProset@{v})
    (A : EnrichedProset@{v a} V)
    : Type@{max(v,a)} :=
    { copower : V -> A -> A
    ; copower_represents : forall u x y,
        (copower u x ⊑ y)%ep ≡ [u, (x ⊑ y)%ep]{V}
    } as C.

  #[global] Arguments copower {V A} C u x.
  #[global] Arguments copower_represents {V A} C u x y.

End EnrichedCopoweredStr.
Export EnrichedCopoweredStr (EnrichedCopoweredStr).

Notation "u ⋅{ C } x" := (EnrichedCopoweredStr.copower C u x)
  : enriched_proset_scope.

Module EnrichedCopoweredProset.

  Record EnrichedCopoweredProset@{v a}
    (V : SymMonCloProset@{v}) : Type@{max(v,a+1)} :=
    { EnrichedProset :> EnrichedProset@{v a} V
    ; EnrichedCopoweredStr :>
        EnrichedCopoweredStr.EnrichedCopoweredStr V EnrichedProset
    } as C.

End EnrichedCopoweredProset.
Export EnrichedCopoweredProset (EnrichedCopoweredProset).
Export (coercions) EnrichedCopoweredProset.

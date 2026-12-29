Require Import
  EnrichedPreorder.Notations
  EnrichedPreorder.Ordinary.Prosets.Proset
  EnrichedPreorder.Ordinary.Prosets.Monoidal
  EnrichedPreorder.Ordinary.Prosets.SymmetricMonoidal
  EnrichedPreorder.Ordinary.Prosets.SymmetricMonoidalClosed
  EnrichedPreorder.Enriched.Prosets.Proset.

#[local] Open Scope ordinary_proset_scope.

Module EnrichedPoweredStr.

  Record EnrichedPoweredStr@{v a}
    (V : SymMonCloProset@{v})
    (A : EnrichedProset@{v a} V)
    : Type@{max(v,a)} :=
    { power : V -> A -> A
    ; power_represents : forall u x y,
        (x ⊑ power u y)%ep ≡ [u, (x ⊑ y)%ep]{V}
    } as P.

  #[global] Arguments power {V A} P u x.
  #[global] Arguments power_represents {V A} P u x y.

End EnrichedPoweredStr.
Export EnrichedPoweredStr (EnrichedPoweredStr).

Notation "u ⋔{ P } x" := (EnrichedPoweredStr.power P u x)
  : enriched_proset_scope.

Module EnrichedPoweredProset.

  Record EnrichedPoweredProset@{v a}
    (V : SymMonCloProset@{v}) : Type@{max(v,a+1)} :=
    { EnrichedProset :> EnrichedProset@{v a} V
    ; EnrichedPoweredStr :>
        EnrichedPoweredStr.EnrichedPoweredStr V EnrichedProset
    } as P.

End EnrichedPoweredProset.
Export EnrichedPoweredProset (EnrichedPoweredProset).
Export (coercions) EnrichedPoweredProset.

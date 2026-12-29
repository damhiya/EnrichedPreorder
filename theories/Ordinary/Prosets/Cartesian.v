Require Import
  EnrichedPreorder.Notations
  EnrichedPreorder.Ordinary.Prosets.Proset.

#[local] Open Scope ordinary_proset_scope.

Module CartMonStr.

  Record CartMonStr@{a} (A : Proset@{a}) : Type@{a} :=
    { top : A
    ; meet : A -> A -> A
    ; top_represents : forall x, x ⊑ top <-> True
    ; meet_represents : forall x y z, x ⊑ meet y z <-> (x ⊑ y) /\ (x ⊑ z)
    }.

End CartMonStr.
Export CartMonStr (CartMonStr).

Notation "x ⊓{ C } y" := (CartMonStr.meet _ C x y) : ordinary_proset_scope.
Notation "⊤{ C }" := (CartMonStr.top _ C) : ordinary_proset_scope.

Module CartMonProset.

  Record CartMonProset@{u} : Type@{u+1} :=
    { Proset :> Proset@{u}
    ; CartMonStr :> CartMonStr Proset
    }.

End CartMonProset.
Export CartMonProset (CartMonProset).
Export (coercions) CartMonProset.

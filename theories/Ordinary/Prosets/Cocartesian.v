Require Import
  EnrichedPreorder.Notations
  EnrichedPreorder.Ordinary.Prosets.Proset.

#[local] Open Scope ordinary_proset_scope.

Module CocartMonStr.

  Record CocartMonStr@{a} (A : Proset@{a}) : Type@{a} :=
    { bot : A
    ; join : A -> A -> A
    ; bot_represents : forall x, bot ⊑ x <-> True
    ; join_represents : forall x y z, join x y ⊑ z <-> (x ⊑ z) /\ (y ⊑ z)
    }.

End CocartMonStr.
Export CocartMonStr (CocartMonStr).

Notation "x ⊔{ C } y" := (CocartMonStr.join _ C x y) : ordinary_proset_scope.
Notation "⊥{ C }" := (CocartMonStr.bot _ C) : ordinary_proset_scope.

Module CocartMonProset.

  Record CocartMonProset@{u} : Type@{u+1} :=
    { Proset :> Proset@{u}
    ; CocartMonStr :> CocartMonStr Proset
    }.

End CocartMonProset.
Export CocartMonProset (CocartMonProset).
Export (coercions) CocartMonProset.

Require Import EnrichedPreorder.Notations.

(* We do not use Reflexive/Transitive typeclass from the corelib
   in order to avoid universe level constraint. *)
Module Proset.

  Record Proset@{u} : Type@{u+1} :=
    { ob :> Type@{u}
    ; hom : ob -> ob -> Prop
    ; iso : ob -> ob -> Prop :=
        fun x y => hom x y /\ hom y x
    ; refl : forall x, hom x x
    ; trans : forall x y z, hom x y -> hom y z -> hom x z
    } as A.

  #[global] Arguments ob A : assert.
  #[global] Arguments hom {A} x y.
  #[global] Arguments iso {A} x y.
  #[global] Arguments refl A x : assert.
  #[global] Arguments trans A x y z _ _ : assert.

End Proset.

Export Proset(Proset).
Export (coercions) Proset.

#[local] Open Scope ordinary_proset_scope.

Infix "⊑" := Proset.hom : ordinary_proset_scope.
Notation "(⊑)" := Proset.hom (only parsing) : ordinary_proset_scope.
Infix "⊑{ A }" := (@Proset.hom A) (only parsing) : ordinary_proset_scope.
Notation "(⊑{ A } )" := (@Proset.hom A) (only parsing) : ordinary_proset_scope.

Infix "≡" := Proset.iso : ordinary_proset_scope.
Notation "(≡)" := Proset.iso (only parsing) : ordinary_proset_scope.
Infix "≡{ A }" := (@Proset.iso A) (only parsing) : ordinary_proset_scope.
Notation "(≡{ A } )" := (@Proset.iso A) (only parsing) : ordinary_proset_scope.

Module Functor.

  Record Functor@{u v} (A : Proset@{u}) (B : Proset@{v}) : Type@{max(u,v)} :=
    { ob :> A -> B
    ; hom : forall x x', x ⊑ x' -> ob x ⊑ ob x'
    } as f.

  Definition mono@{u v} := Functor.hom@{u v}.

End Functor.
Export Functor (Functor).
Export (coercions) Functor.

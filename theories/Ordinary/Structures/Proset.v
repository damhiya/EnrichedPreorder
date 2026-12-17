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

Declare Scope ordinary_proset_scope.
Delimit Scope ordinary_proset_scope with op.

#[local] Open Scope ordinary_proset_scope.

Infix "⊑" := Proset.hom (at level 70, no associativity) : ordinary_proset_scope.
Notation "(⊑)" := Proset.hom (at level 0, only parsing) : ordinary_proset_scope.
Infix "⊑{ A }" := (@Proset.hom A) (at level 70, no associativity, only parsing) : ordinary_proset_scope.
Notation"(⊑{ A } )" := (@Proset.hom A) (at level 0, only parsing) : ordinary_proset_scope.

Infix "≡" := Proset.iso (at level 70, no associativity) : ordinary_proset_scope.
Notation "(≡)" := Proset.iso (at level 0, only parsing) : ordinary_proset_scope.
Infix "≡{ A }" := (@Proset.iso A) (at level 70, no associativity, only parsing) : ordinary_proset_scope.
Notation"(≡{ A } )" := (@Proset.iso A) (at level 0, only parsing) : ordinary_proset_scope.

Module Functor.

  Record Functor@{u v} (A : Proset@{u}) (B : Proset@{v}) : Type@{max(u,v)} :=
    { func :> A -> B
    ; mono : forall x x', x ⊑ x' -> func x ⊑ func x'
    } as f.

End Functor.
Export Functor (Functor).
Export (coercions) Functor.

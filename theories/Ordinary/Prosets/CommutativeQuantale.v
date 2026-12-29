Require Import
  EnrichedPreorder.Ordinary.Prosets.Proset
  EnrichedPreorder.Ordinary.Prosets.Monoidal
  EnrichedPreorder.Ordinary.Prosets.SymmetricMonoidal
  EnrichedPreorder.Ordinary.Prosets.SymmetricMonoidalClosed
  EnrichedPreorder.Ordinary.Prosets.CartesianDoublyMonoidal
  EnrichedPreorder.Ordinary.Prosets.Cocartesian
  EnrichedPreorder.Ordinary.Prosets.Complete
  EnrichedPreorder.Ordinary.Prosets.Cocomplete
  EnrichedPreorder.Ordinary.Prosets.LargeBicomplete.

Module CommQuantaleStr.

  Record CommQuantaleStr@{a} (A : Proset@{a}) : Type@{a+1} :=
    { LargeBicompleteStr :> LargeBicompleteStr A
    ; SymMonCloStr :> SymMonCloStr A
    }.

  (* Use the given finite operations without introducing an index universe. *)
  Definition CartDblMonStr@{a} (A : Proset@{a}) (Q : CommQuantaleStr A)
    : CartDblMonStr A :=
    {| CartDblMonStr.MonStr := Q
     ; CartDblMonStr.CartMonStr := LargeBicompleteStr.CompleteStr A Q
    |}.
  Coercion CartDblMonStr : CommQuantaleStr >-> CartDblMonStr.CartDblMonStr.

  Definition CocartMonStr@{a} (A : Proset@{a}) (Q : CommQuantaleStr A)
    : CocartMonStr A :=
    LargeBicompleteStr.CocompleteStr A Q.
  Coercion CocartMonStr : CommQuantaleStr >-> CocartMonStr.CocartMonStr.

End CommQuantaleStr.
Export CommQuantaleStr (CommQuantaleStr).
Export (coercions) CommQuantaleStr.

Module CommQuantale.

  Record CommQuantale@{a} : Type@{a+1} :=
    { Proset :> Proset@{a}
    ; CommQuantaleStr :> CommQuantaleStr Proset
    }.

  Definition SymMonCloProset@{a} (Q : CommQuantale@{a})
    : SymMonCloProset@{a} :=
    {| SymMonCloProset.Proset := Q.(Proset)
     ; SymMonCloProset.SymMonCloStr := Q.(CommQuantaleStr)
    |}.
  Coercion SymMonCloProset : CommQuantale >-> SymMonCloProset.SymMonCloProset.

  Definition CartDblMonProset@{a} (Q : CommQuantale@{a})
    : CartDblMonProset@{a} :=
    {| CartDblMonProset.Proset := Q.(Proset)
     ; CartDblMonProset.CartDblMonStr := Q.(CommQuantaleStr)
    |}.
  Coercion CartDblMonProset
    : CommQuantale >-> CartDblMonProset.CartDblMonProset.

  Definition CocartMonProset@{a} (Q : CommQuantale@{a})
    : CocartMonProset@{a} :=
    {| CocartMonProset.Proset := Q.(Proset)
     ; CocartMonProset.CocartMonStr := Q.(CommQuantaleStr)
    |}.
  Coercion CocartMonProset : CommQuantale >-> CocartMonProset.CocartMonProset.

End CommQuantale.
Export CommQuantale (CommQuantale).
Export (coercions) CommQuantale.

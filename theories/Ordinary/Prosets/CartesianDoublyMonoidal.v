Require Import
  EnrichedPreorder.Notations
  EnrichedPreorder.Ordinary.Prosets.Proset
  EnrichedPreorder.Ordinary.Prosets.Monoidal
  EnrichedPreorder.Ordinary.Prosets.Cartesian.

#[local] Open Scope ordinary_proset_scope.

Module CartDblMonStr.

  Record CartDblMonStr@{u} (A : Proset@{u}) : Type@{u} :=
    { MonStr :> MonStr A
    ; CartMonStr :> CartMonStr A
    }.

  Lemma interchange@{u}
    (A : Proset@{u})
    (M : CartDblMonStr A)
    (x y z w : A)
    : (x ⊓{M} y) ⊗{M} (z ⊓{M} w) ⊑ (x ⊗{M} z) ⊓{M} (y ⊗{M} w).
  Proof.
    pose proof (proj1 (CartMonStr.meet_represents A M _ x y)
                  (Proset.refl A _)) as [hx hy].
    pose proof (proj1 (CartMonStr.meet_represents A M _ z w)
                  (Proset.refl A _)) as [hz hw].
    apply CartMonStr.meet_represents. split.
    - apply MonStr.prod_hom; [exact hx | exact hz].
    - apply MonStr.prod_hom; [exact hy | exact hw].
  Qed.

End CartDblMonStr.
Export CartDblMonStr (CartDblMonStr).
Export (coercions) CartDblMonStr.

Module CartDblMonProset.

  Record CartDblMonProset@{u} : Type@{u+1} :=
    { Proset :> Proset@{u}
    ; CartDblMonStr :> CartDblMonStr Proset
    }.

  Definition MonProset@{u} (A : CartDblMonProset@{u}) : MonProset@{u} :=
    {| MonProset.Proset := A.(Proset)
     ; MonProset.MonStr := A.(CartDblMonStr)
    |}.
  Coercion MonProset : CartDblMonProset >-> MonProset.MonProset.

  Definition CartMonProset@{u} (A : CartDblMonProset@{u}) : CartMonProset@{u} :=
    {| CartMonProset.Proset := A.(Proset)
     ; CartMonProset.CartMonStr := A.(CartDblMonStr)
    |}.
  Coercion CartMonProset : CartDblMonProset >-> CartMonProset.CartMonProset.

End CartDblMonProset.
Export CartDblMonProset (CartDblMonProset).
Export (coercions) CartDblMonProset.

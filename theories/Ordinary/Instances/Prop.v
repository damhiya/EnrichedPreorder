Require Import
  EnrichedPreorder.Ordinary.Prosets.Proset
  EnrichedPreorder.Ordinary.Prosets.Monoidal
  EnrichedPreorder.Ordinary.Prosets.SymmetricMonoidal.

#[universes(polymorphic=no)]
Program Canonical PropP : Proset :=
  {|
    Proset.ob := Prop;
    Proset.hom := fun x y => x -> y;
  |}.
Next Obligation. firstorder. Qed.
Next Obligation. firstorder. Qed.

Program Canonical PropMS : MonStr PropP :=
  {|
    MonStr.prod := fun x y => x /\ y;
    MonStr.unit := True;
  |}.
Next Obligation. firstorder. Qed.
Next Obligation. firstorder. Qed.
Next Obligation. firstorder. Qed.
Next Obligation. firstorder. Qed.
Next Obligation. firstorder. Qed.
Next Obligation. firstorder. Qed.
Next Obligation. firstorder. Qed.

Canonical PropMP : MonProset :=
  {|
    MonProset.Proset := PropP;
    MonProset.MonStr := PropMS;
  |}.

Program Canonical PropSMS : SymMonStr PropP :=
  {|
    SymMonStr.MonStr := PropMS
  |}.
Next Obligation. firstorder. Qed.

Canonical PropSMP : SymMonProset :=
  {|
    SymMonProset.Proset := PropP;
    SymMonProset.SymMonStr := PropSMS;
  |}.

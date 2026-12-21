import CubicalSignatureNativeRaisedStructuralComparisons

namespace NatCubical.Glue.Sections.SignatureNativeRaisedProbeAmalgam

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeRelativeKanSmallness (raised)
open SignatureNativeRaisedTableSupport (raiseObject raiseMove)
open SignatureNativePrefixRecursiveCellTower (Object Move)
open SignatureNativePrefixLoopPairLifting (Mono)

universe u

noncomputable section

variable {A : Context.{u}} {I : Type (u+1)} {Y : Object (raised A)}
  (pieces : I → Object A) (views : ∀ i, Move (raiseObject (pieces i)) Y)

private abbrev Names (d : Nat) := Σ i : I, (pieces i).total.At d

private def image {d : Nat} (point : Names pieces d) : Y.total.At d :=
  (views point.1).val.apply ⟨point.2⟩

private def representedRestriction {d e : Nat} (point : Names pieces d) (sub : CubeSub d e) : Names pieces e :=
  ⟨point.1, (pieces point.1).total.restrict point.2 sub⟩

private theorem image_restrict {d e : Nat} (point : Names pieces d) (sub : CubeSub d e) :
    Y.total.restrict (image pieces views point) sub = image pieces views (representedRestriction pieces point sub) :=
  (views point.1).val.natural ⟨point.2⟩ sub

private abbrev Same {d : Nat} (before after : Names pieces d) : Prop :=
  image pieces views before = image pieces views after

/-- The old image of all presenting probes. Its cubes are named by
original cubes, and the quotient identifies precisely equal named
images in the actual upper carrier. -/
def total : Context.{u} where
  At d := Quot (Same pieces views (d := d))
  restrict point sub := Quot.lift (fun x => Quot.mk _ (representedRestriction pieces x sub))
    (fun before after same => Quot.sound ((image_restrict pieces views before sub).symm.trans
      ((congrArg (fun value => Y.total.restrict value sub) same).trans (image_restrict pieces views after sub)))) point
  identity point := by
    induction point using Quot.ind with
    | mk name =>
      exact congrArg (fun x => Quot.mk _ (Sigma.mk name.1 x)) ((pieces name.1).total.identity name.2)
  compose point first next := by
    induction point using Quot.ind with
    | mk name =>
      exact congrArg (fun x => Quot.mk _ (Sigma.mk name.1 x)) ((pieces name.1).total.compose name.2 first next)
  congruent := by
    intro d e point first next same
    induction point using Quot.ind with
    | mk name =>
      exact congrArg (fun x => Quot.mk _ (Sigma.mk name.1 x)) ((pieces name.1).total.congruent name.2 same)

private def intoUpper : Map (total pieces views) Y.total where
  apply point := Quot.lift (image pieces views) (fun _ _ same => same) point
  natural point sub := by
    induction point using Quot.ind with
    | mk name => exact image_restrict pieces views name sub

private abbrev downBase : Map (raised A) A := ⟨ULift.down, fun _ _ => rfl⟩

def object : Object A :=
  ⟨total pieces views, (intoUpper pieces views).thenMap (Y.project.thenMap downBase)⟩

/-- Map the actual old quotient into the upper carrier. It is
monic in every cubical rank. -/
def embed : Move (raiseObject (object pieces views)) Y :=
  ⟨⟨fun point => (intoUpper pieces views).apply point.down, fun point sub => (intoUpper pieces views).natural point.down sub⟩,
    Map.equal_of_apply_eq fun _ => rfl⟩

theorem embed_mono : Mono (embed pieces views).val := by
  intro d first next same
  apply congrArg ULift.up
  obtain ⟨first⟩ := first
  obtain ⟨next⟩ := next
  induction first using Quot.ind with
  | mk earlier =>
    induction next using Quot.ind with
    | mk later => exact Quot.sound same

/-- Each old source maps into the old common image before promotion. -/
def insert (i : I) : Move (pieces i) (object pieces views) :=
  ⟨⟨fun point => Quot.mk _ ⟨i, point⟩, fun _ _ => rfl⟩,
    Map.equal_of_apply_eq fun point => congrArg (fun m => (m.apply ⟨point⟩).down) (views i).property⟩

theorem factor (i : I) : (raiseMove (insert pieces views i)).thenDo (embed pieces views) = views i := rfl

end
end NatCubical.Glue.Sections.SignatureNativeRaisedProbeAmalgam

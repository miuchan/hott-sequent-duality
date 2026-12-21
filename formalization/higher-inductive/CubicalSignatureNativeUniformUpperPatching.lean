import CubicalSignatureBrownDenominatorComparison
import CubicalPresheafSigmaKan

namespace NatCubical.Glue.Sections.SignatureNativeUniformUpperPatching

open BoundSides (CubeSub)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)

universe u w

noncomputable section

variable {E : Presheaf.{u}} {A : Presheaf.{u}} (cover : Map E A)

/-- The exterior region of a box where an actual upper value is
    prescribed. Its support can depend on the whole box. -/
structure RequestFace where
  extent : ∀ {d}, Box cover d → Extent d
  allows : ∀ {d} (box : Box cover d), Cofibrations.original.allows (extent box)
  pull : ∀ {d e} (box : Box cover d) (sub : CubeSub d e),
    (extent box).pull sub = extent (box.pull sub)

variable {cover} (face : RequestFace cover)

/-- An exact upper restriction, with the original sides on overlap
    and the same original upper target at every exterior probe. -/
structure UpperChoice where
  named : ∀ {d} (box : Box cover d), Cofibrations.original.allows box.extent → Partial E (face.extent box)
  over : ∀ {d e} (box : Box cover d) (allows : Cofibrations.original.allows box.extent)
    (sub : CubeSub d e) (active : (face.extent box).holds sub),
    cover.apply ((named box allows).value sub active) = A.restrict box.upper sub
  overlaps : ∀ {d e} (box : Box cover d) (allows : Cofibrations.original.allows box.extent)
    (sub : CubeSub d e) (active : (face.extent box).holds sub) (original : box.extent.holds sub),
    (named box allows).value sub active = (box.side.endpoint true).value sub original
  pull : ∀ {d e} (box : Box cover d) (allows : Cofibrations.original.allows box.extent) (sub : CubeSub d e),
    HEq ((named box allows).pull sub) (named (box.pull sub) (Cofibrations.original.pull allows sub))

variable (choice : UpperChoice face) {d : Nat} (box : Box cover d)
  (allows : Cofibrations.original.allows box.extent)

private local instance {n e : Nat} (extent : Extent n) (sub : CubeSub n e) : Decidable (extent.holds sub) :=
  Classical.propDecidable _

private abbrev region := (face.extent box).union box.extent

private def boundary : Partial E (region face box) :=
  (choice.named box allows).union (box.side.endpoint true) (choice.overlaps box allows)

private theorem boundary_over : CubeLifting.OnCube cover box.upper (boundary face choice box allows) := by
  intro e sub active
  rcases active with named | original
  · rw [boundary, Partial.union_left]
    exact choice.over box allows sub named
  · rw [boundary, Partial.union_right]
    change cover.apply (E.restrict (box.side.value sub original) (CubeSub.close true)) = A.restrict box.upper sub
    rw [← cover.natural, box.sideAt]
    exact (Box.end_restrict box.parameter sub true).symm

include allows in
private theorem region_allowed : Cofibrations.original.allows (region face box) :=
  Cofibrations.original.union (face.allows box) allows

private theorem partial_read {d e : Nat} {left right : Extent d} {one : Partial E left} {two : Partial E right}
    (same : HEq one two) (regions : left = right) (sub : CubeSub d e) (first : left.holds sub) (next : right.holds sub) :
    one.value sub first = two.value sub next := by
  cases regions
  cases same
  rfl

private theorem region_pull {e : Nat} (sub : CubeSub d e) :
    (region face box).pull sub = region face (box.pull sub) := by
  apply Extent.ext_holds
  intro f next
  change ((face.extent box).pull sub).holds next ∨ box.extent.holds (sub.thenDo next) ↔
    (face.extent (box.pull sub)).holds next ∨ box.extent.holds (sub.thenDo next)
  rw [face.pull]

private theorem boundary_pull {e : Nat} (sub : CubeSub d e) :
    HEq ((boundary face choice box allows).pull sub)
      (boundary face choice (box.pull sub) (Cofibrations.original.pull allows sub)) := by
  apply Partial.values_heq (region_pull face box sub)
  intro f next before after
  rcases before with named | original
  · have later : (face.extent (box.pull sub)).holds next :=
      (face.pull box sub) ▸ (show ((face.extent box).pull sub).holds next from named)
    change (boundary face choice box allows).value (sub.thenDo next) (.inl named) = _
    rw [boundary, Partial.union_left]
    have read := partial_read (choice.pull box allows sub) (face.pull box sub) next
      (show ((face.extent box).pull sub).holds next from named) later
    exact read.trans (Partial.union_left _ _ _ next later).symm
  · change (boundary face choice box allows).value (sub.thenDo next) (.inr original) = _
    have later : (box.pull sub).extent.holds next := original
    have beforeRead := Partial.union_right (choice.named box allows) (box.side.endpoint true)
      (choice.overlaps box allows) (sub.thenDo next) original
    have afterRead := Partial.union_right (choice.named (box.pull sub) (Cofibrations.original.pull allows sub))
      ((box.pull sub).side.endpoint true)
      (choice.overlaps (box.pull sub) (Cofibrations.original.pull allows sub)) next later
    exact beforeRead.trans afterRead.symm

private def upper (uniform : UniformFillers (over := cover) Cofibrations.original) :
    CubeLifting.Fill cover box.upper (boundary face choice box allows) :=
  uniform.lifts _ (region_allowed face box allows) box.upper _ (boundary_over face choice box allows)

private theorem lifted_eq (uniform : UniformFillers (over := cover) Cofibrations.original)
    {n : Nat} {first next : A.At n} {old new : Extent n} {pre : Partial E old} {post : Partial E new}
    (goal : first = next) (regions : old = new) (walls : HEq pre post)
    (oldAllowed : Cofibrations.original.allows old) (newAllowed : Cofibrations.original.allows new)
    (before : CubeLifting.OnCube cover first pre) (after : CubeLifting.OnCube cover next post) :
    (uniform.lifts old oldAllowed first pre before).value = (uniform.lifts new newAllowed next post after).value := by
  cases goal
  cases regions
  cases walls
  rfl

private theorem uniform_pull (uniform : UniformFillers (over := cover) Cofibrations.original)
    {e : Nat} (sub : CubeSub d e) :
    E.restrict (upper face choice box allows uniform).value sub =
      (upper face choice (box.pull sub) (Cofibrations.original.pull allows sub) uniform).value := by
  let pulled := (boundary face choice box allows).pull sub
  let expected := boundary face choice (box.pull sub) (Cofibrations.original.pull allows sub)
  let fit : CubeLifting.OnCube cover (A.restrict box.upper sub) pulled := fun next active =>
    ((boundary_over face choice box allows) (sub.thenDo next) active).trans (A.compose box.upper sub next).symm
  refine (uniform.natural (region_allowed face box allows) box.upper (boundary face choice box allows)
    (boundary_over face choice box allows) sub fit).trans ?_
  exact lifted_eq uniform (Box.end_restrict box.parameter sub true) (region_pull face box sub)
    (boundary_pull face choice box allows sub) (Cofibrations.original.pull (region_allowed face box allows) sub)
    (region_allowed face (box.pull sub) (Cofibrations.original.pull allows sub)) fit
    (boundary_over face choice (box.pull sub) (Cofibrations.original.pull allows sub))

/-- Choose exact upper lifts by one uniform filling on the union of the
    prescribed request face and the original upper side. -/
def chosen (uniform : UniformFillers (over := cover) Cofibrations.original) :
    Kan Cofibrations.original cover where
  compose box allowed := (upper face choice box allowed uniform).value
  atUpper box allowed := (upper face choice box allowed uniform).over
  natural box allowed sub := uniform_pull face choice box allowed uniform sub
  full box allowed active := by
    let result := upper face choice box allowed uniform
    exact (E.identity result.value).symm.trans
      ((result.agrees CubeSub.identity (.inr active)).trans (Partial.union_right _ _ _ _ active))

/-- The new chosen upper operation sees the prescribed lift on every
    eligible exterior probe. -/
theorem chosen_reads (uniform : UniformFillers (over := cover) Cofibrations.original)
    {e : Nat} (sub : CubeSub d e) (active : (face.extent box).holds sub) :
    E.restrict ((chosen face choice uniform).compose box allows) sub = (choice.named box allows).value sub active :=
  ((upper face choice box allows uniform).agrees sub (.inl active)).trans (Partial.union_left _ _ _ sub active)

/-- A box in the full prescribed region takes its prescribed value. -/
theorem chosen_here (uniform : UniformFillers (over := cover) Cofibrations.original)
    (here : (face.extent box).holds CubeSub.identity) :
    (chosen face choice uniform).compose box allows = (choice.named box allows).value CubeSub.identity here :=
  (E.identity _).symm.trans (chosen_reads face choice box allows uniform CubeSub.identity here)

variable {B : Presheaf.{w}} {index : Map A B} (old : Kan Cofibrations.original index)
  (uniform : UniformFillers (over := cover) Cofibrations.original)

/-- The patched choice on the uniform cover preserves the exact old
    ambient Kan operation after composing with the old projection. -/
theorem preserves_old :
    (DependentSum.projectsFirst index cover).Preserves
      (DependentSum.composedKan old (chosen face choice uniform)) old :=
  DependentSum.projectsFirst_preserves old (chosen face choice uniform)

/-- Apply a prescribed lift directly to an ambient composition request
    after retaining its original chosen index fill. -/
theorem composed_here {d : Nat} (box : Box (cover.thenMap index) d)
    (allowed : Cofibrations.original.allows box.extent)
    (here : (face.extent (DependentSum.secondBox old box allowed)).holds CubeSub.identity) :
    (DependentSum.composedKan old (chosen face choice uniform)).compose box allowed =
      (choice.named (DependentSum.secondBox old box allowed) allowed).value CubeSub.identity here :=
  chosen_here face choice (DependentSum.secondBox old box allowed) allowed uniform here

end
end NatCubical.Glue.Sections.SignatureNativeUniformUpperPatching

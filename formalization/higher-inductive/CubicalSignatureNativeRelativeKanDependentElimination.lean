import CubicalSignatureNativeRelativeKanCompletion

namespace NatCubical.Glue.Sections.SignatureNativeRelativeKanDependentElimination

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeRelativeKanBoxArity (boxes line)
open SignatureNativeRelativeKanBoxAlgebras (Choices algebra readChoices algebra_read)
open SignatureNativeRelativeKanBoxSignature (signature)
open SignatureNativeRelativeKanCompletion (free chosen seedUnit lift lift_seed lift_section)
open SignatureNativePrefixRecursiveCellTower (Object Move Algebra Preserves)
open SignatureNativePathInputRule (evaluateCube evaluateCube_map)

universe u

noncomputable section

variable {A T : Context.{u}} {R : Object A} (projection : Map T R.total)

def total : Object A := ⟨T, projection.thenMap R.project⟩

def down : Move (total projection) R := ⟨projection, rfl⟩

variable (chosen : Choices R)

private abbrev baseBox {d : Nat} (box : (boxes (total projection)).At d) : (boxes R).At d :=
  (SignatureNativeRelativeKanBoxArity.map (down projection)).apply box

/-- The whole selected base filler is the parameter line for lifting
    the exact original box into the displayed motive. -/
def motiveBox {d : Nat} (box : (boxes (total projection)).At d) : Box projection d where
  parameter := chosen.fill.apply (baseBox projection box)
  extent := box.val.extent
  cap := box.val.cap
  side := box.val.side
  capAt := (chosen.lower (baseBox projection box)).symm
  sideAt sub visible := (chosen.side (baseBox projection box) sub visible).symm
  lower sub visible := box.val.lower sub visible

theorem motiveBox_pull {d e : Nat} (box : (boxes (total projection)).At d) (sub : CubeSub d e) :
    (motiveBox projection chosen box).pull sub = motiveBox projection chosen ((boxes (total projection)).restrict box sub) :=
  Box.ext_components ((chosen.fill.natural (baseBox projection box) sub).trans
    (congrArg chosen.fill.apply ((SignatureNativeRelativeKanBoxArity.map (down projection)).natural box sub)))
    rfl rfl (fun _ _ _ => rfl)

variable (kan : Kan Cofibrations.original projection)

/-- A chosen relative Kan motive gets whole fillers whose projections
    are literally the specified whole fillers of the base algebra. -/
def totalChoices : Choices (total projection) where
  fill := ⟨fun box => kan.cchmFilling.fill (motiveBox projection chosen box) box.property,
    fun box sub => (kan.cchmFilling.natural (motiveBox projection chosen box) box.property sub).trans
      (kan.cchmFilling.fill_equal (motiveBox_pull projection chosen box sub) _ _)⟩
  over := Map.equal_of_apply_eq fun box =>
    (congrArg R.project.apply (kan.cchmFilling.atParameter (motiveBox projection chosen box) box.property)).trans
      (congrArg (fun map => map.apply (baseBox projection box)) chosen.over)
  lower box := kan.cchmFilling.lower (motiveBox projection chosen box) box.property
  side box sub active := kan.cchmFilling.onSide (motiveBox projection chosen box) box.property sub active

theorem total_fill_projects {d : Nat} (box : (boxes (total projection)).At d) :
    projection.apply ((totalChoices projection chosen kan).fill.apply box) = chosen.fill.apply (baseBox projection box) :=
  kan.cchmFilling.atParameter (motiveBox projection chosen box) box.property

variable {chosen} (model : Algebra (signature A))
  (projection : Map T model.carrier.total) (motive : Kan Cofibrations.original projection)

abbrev modelTotal := algebra (totalChoices projection (readChoices model) motive)

theorem projection_preserves : Preserves (signature A) (modelTotal model projection motive) model (down projection) := by
  apply Map.equal_of_apply_eq
  intro d point
  have atClock := (evaluateCube_map projection ((totalChoices projection (readChoices model) motive).fill.apply point.1) point.2.down).trans
    (congrArg (fun value => evaluateCube model.carrier.total value point.2.down)
      (total_fill_projects projection (readChoices model) motive point.1))
  exact atClock.trans (congrArg (fun map => map.apply
    (((signature A).input.map (down projection)).val.apply point)) (algebra_read model))

section Free

variable (seed : Object A) {T : Context.{u}}
  (projection : Map T (free seed).carrier.total) (motive : Kan Cofibrations.original projection)
  (initial : Move seed (total projection))
  (onSeed : initial.val.thenMap projection = (seedUnit seed).val)

/-- An ordinary relative Kan motive over the completed object needs
    only its prescribed seed section. The chosen whole fillers of the
    completion determine the strict dependent lift. -/
def eliminate : Move (free seed).carrier (total projection) :=
  lift seed (target := modelTotal (free seed) projection motive) initial

theorem eliminate_seed : (seedUnit seed).val.thenMap (eliminate seed projection motive initial).val = initial.val :=
  lift_seed seed (target := modelTotal (free seed) projection motive) initial

include onSeed in
theorem eliminate_section : (eliminate seed projection motive initial).val.thenMap projection = Map.identityMap _ :=
  congrArg Subtype.val (lift_section seed (target := modelTotal (free seed) projection motive) initial (down projection)
    (projection_preserves (free seed) projection motive) onSeed)

end Free
end
end NatCubical.Glue.Sections.SignatureNativeRelativeKanDependentElimination

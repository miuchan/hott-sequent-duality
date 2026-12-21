import CubicalSignatureNativeOrdinalAttachmentMapping
import CubicalSignatureNativePrefixAttachmentTestMaps

namespace NatCubical.Glue.Sections.SignatureNativeOrdinalMatchingSpaces

open BoundSides (CubeSub)
open PrincipalMatching (DirectedStages OrdinalShape)
open SignatureIdentityCompiler (Context)
open SignatureAlgebraMapCubes (forget)
open SignatureNativePrefixDirectedSlice (Cocone)
open SignatureNativePrefixRecursiveCellTower (Signature Stage)
open SignatureNativePrefixRecursiveCellTower.Directed (History)
open SignatureNativeDirectedMappingFamilies (Cube compatibleMapping product_ext readProduct nameProduct
  nameProduct_stage readProduct_name nameProduct_read pullParameter_name pullParameter_read)
open SignatureNativePrefixRelativeMapSpaces (Space restrict)
open SignatureNativeGuardedCellCorners (precompose)
open SignatureNativeOrdinalAttachmentMapping (CutCube cutMapping)
open SignatureNativePrefixTestArities (Tests)
open SignatureNativePrefixTestEndpointCorner (TestLifting)
open SignatureNativePrefixAttachmentTestMaps (CartesianUnion restriction_fibration)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

variable {A E : Context.{u}} {I : DirectedStages.{u}} {theory : Signature A}
  (past : History theory I) (overE : Map E A)

/-- A matching cube consists of the actual older slice maps. The
    original transitions and original projections must agree strictly. -/
structure OlderCubes (d : Nat) where
  maps : (compatibleMapping past.after.chain E).At d
  over : ∀ a, (maps.maps a).thenMap overE = (forget (past.stages a).after.total d).thenMap (past.stages a).after.project

namespace OlderCubes

variable {past overE} {d : Nat} (data : OlderCubes past overE d)

theorem ext {first next : OlderCubes past overE d} (maps : first.maps = next.maps) : first = next := by
  cases first
  cases next
  cases maps
  rfl

def stage (a : I.Stage) : (Space (past.stages a).after.project overE).At d :=
  ⟨data.maps.maps a, data.over a⟩

theorem advance {a b : I.Stage} (step : I.reaches a b) :
    (restrict (past.stages a).after.project overE (past.stages b).after.project
      (past.advance step).after.val (past.advance step).after.property).apply (data.stage b) = data.stage a :=
  Subtype.ext (data.maps.compatible step)

def pull {e : Nat} (sub : CubeSub d e) : OlderCubes past overE e where
  maps := (compatibleMapping past.after.chain E).restrict data.maps sub
  over a := ((Space (past.stages a).after.project overE).restrict (data.stage a) sub).property

def read (cube : (Space past.accumulated.project overE).At d) : OlderCubes past overE d where
  maps := readProduct cube.val
  over a := ((restrict (past.stages a).after.project overE past.accumulated.project (past.after.leg a).val
    (past.after.leg a).property).apply cube).property

def name : (Space past.accumulated.project overE).At d where
  val := nameProduct data.maps
  property := by
    apply product_ext past.after.chain (representable d)
    intro a
    exact (congrArg (fun move => move.thenMap overE) (nameProduct_stage data.maps a)).trans
      ((data.over a).trans (congrArg (forget (past.stages a).after.total d).thenMap (past.after.leg a).property).symm)

theorem name_stage (a : I.Stage) :
    (restrict (past.stages a).after.project overE past.accumulated.project (past.after.leg a).val
      (past.after.leg a).property).apply data.name = data.stage a :=
  Subtype.ext (nameProduct_stage data.maps a)

theorem read_name : read data.name = data := ext (readProduct_name data.maps)

theorem name_read (cube : (Space past.accumulated.project overE).At d) : (read cube).name = cube :=
  Subtype.ext (nameProduct_read cube.val)

end OlderCubes

def olderSpace : Context.{u} where
  At := OlderCubes past overE
  restrict data sub := data.pull sub
  identity data := OlderCubes.ext ((compatibleMapping past.after.chain E).identity data.maps)
  compose data first next := OlderCubes.ext ((compatibleMapping past.after.chain E).compose data.maps first next)
  congruent := by
    intro d e data first next same
    exact OlderCubes.ext ((compatibleMapping past.after.chain E).congruent data.maps same)

/-- The strict relative matching space is the space of whole maps
    from the actual accumulator over its original slice base. -/
def olderIso : Iso (Space past.accumulated.project overE) (olderSpace past overE) where
  forward := ⟨OlderCubes.read, fun cube sub => OlderCubes.ext (pullParameter_read (cubeMap sub) cube.val)⟩
  backward := ⟨OlderCubes.name, fun data sub => Subtype.ext (pullParameter_name (cubeMap sub) data.maps).symm⟩
  backward_forward := OlderCubes.name_read
  forward_backward := OlderCubes.read_name

def restrictCut : Map (Space past.attach.after.project overE) (Space past.accumulated.project overE) :=
  restrict past.accumulated.project overE past.attach.after.project past.attach.inclusion.val past.attach.inclusion.property

def matchingMap : Map (Space past.attach.after.project overE) (olderSpace past overE) :=
  (restrictCut past overE).thenMap (olderIso past overE).forward

theorem matchingMap_stage {d : Nat} (cube : (Space past.attach.after.project overE).At d) (a : I.Stage) :
    ((matchingMap past overE).apply cube).stage a =
      (restrict (past.stages a).after.project overE past.attach.after.project (past.includeStage a).after.val
        (past.includeStage a).after.property).apply cube := rfl

section Tests

variable {test : Tests.{u}} (lifting : TestLifting test) (cartesian : CartesianUnion test)
  (fibrant : test.relative overE)

include lifting cartesian fibrant

theorem restrictCut_fibration : test.relative (restrictCut past overE) :=
  restriction_fibration past.accumulated.project past.attach.after.project overE past.attach.inclusion.val
    past.attach.inclusion.property lifting cartesian past.attach.preserves fibrant

/-- The actual new-cut matching map is a test fibration. This concerns
    each matching arrow separately. -/
theorem matchingMap_fibration : test.relative (matchingMap past overE) := by
  let chart := olderIso past overE
  have cancel : chart.forward.thenMap chart.backward = Map.identityMap _ :=
    Map.equal_of_apply_eq chart.backward_forward
  apply (lifting.relative_iff _).mpr
  intro K L border mono weak given goal fits
  have rawFits : given.thenMap (restrictCut past overE) = border.thenMap (goal.thenMap chart.backward) :=
    (congrArg (given.thenMap (restrictCut past overE)).thenMap cancel).symm.trans
      (congrArg (fun arrow => arrow.thenMap chart.backward) fits)
  obtain ⟨chosen, onBorder, onGoal⟩ := (lifting.relative_iff _).mp
    (restrictCut_fibration past overE lifting cartesian fibrant) border mono weak given (goal.thenMap chart.backward) rawFits
  exact ⟨chosen, onBorder, (congrArg (fun arrow => arrow.thenMap chart.forward) onGoal).trans
    (Map.equal_of_apply_eq fun point => chart.forward_backward (goal.apply point))⟩

end Tests

section RelativeCut

private abbrev input := theory.input.obj past.accumulated

/-- The two constituents of an actual relative cut cube keep the
    original projections to the same base. Their guard and retained
    input equations are the independent raw cut equations. -/
structure RelativeCut (d : Nat) where
  raw : CutCube (E := E) past d
  earlierOver : ∀ a, (raw.earlier.maps a).thenMap overE =
    (forget (past.stages a).after.total d).thenMap (past.stages a).after.project
  freshOver : raw.fresh.thenMap overE = (forget (input past).total d).thenMap (input past).project

namespace RelativeCut

variable {past overE} {d : Nat} (data : RelativeCut past overE d)

theorem ext {one other : RelativeCut past overE d} (same : one.raw = other.raw) : one = other := by
  cases one
  cases other
  cases same
  rfl

def earlier : (olderSpace past overE).At d := ⟨data.raw.earlier, data.earlierOver⟩

def fresh : (Space (input past).project overE).At d := ⟨data.raw.fresh, data.freshOver⟩

private theorem raw_ext {T : Context.{u}} {left right : Cube past.attach.after.total T d}
    (old : (precompose past.attach.inclusion.val T).apply left = (precompose past.attach.inclusion.val T).apply right)
    (new : (precompose past.attach.operation.val T).apply left = (precompose past.attach.operation.val T).apply right) :
    left = right := by
  have compared : CutCube.read left = CutCube.read right :=
    CutCube.ext (congrArg readProduct old) new
  exact (CutCube.name_read left).symm.trans ((congrArg CutCube.name compared).trans (CutCube.name_read right))

/-- Name the entire relative cell map. Strict projection is checked
    on the original old carrier and the full newly interpreted input. -/
def name : (Space past.attach.after.project overE).At d where
  val := data.raw.name
  property := by
    apply raw_ext
    · exact (congrArg (fun move => move.thenMap overE) data.raw.name_earlier).trans
        (data.earlier.name.property.trans
          (congrArg (forget past.accumulated.total d).thenMap past.attach.inclusion.property).symm)
    · exact (congrArg (fun move => move.thenMap overE) data.raw.name_fresh).trans
        (data.freshOver.trans (congrArg (forget (input past).total d).thenMap past.attach.operation.property).symm)

def read (cube : (Space past.attach.after.project overE).At d) : RelativeCut past overE d where
  raw := CutCube.read cube.val
  earlierOver := ((matchingMap past overE).apply cube).over
  freshOver := ((restrict (input past).project overE past.attach.after.project past.attach.operation.val
    past.attach.operation.property).apply cube).property

theorem name_earlier : (matchingMap past overE).apply data.name = data.earlier :=
  OlderCubes.ext ((congrArg readProduct data.raw.name_earlier).trans (readProduct_name data.earlier.maps))

theorem name_fresh :
    (restrict (input past).project overE past.attach.after.project past.attach.operation.val
      past.attach.operation.property).apply data.name = data.fresh :=
  Subtype.ext data.raw.name_fresh

theorem read_name : read data.name = data := ext data.raw.read_name

theorem name_read (cube : (Space past.attach.after.project overE).At d) : (read cube).name = cube :=
  Subtype.ext (CutCube.name_read cube.val)

def pull {e : Nat} (sub : CubeSub d e) : RelativeCut past overE e where
  raw := data.raw.restrict sub
  earlierOver := ((olderSpace past overE).restrict data.earlier sub).over
  freshOver := ((Space (input past).project overE).restrict data.fresh sub).property

end RelativeCut

def relativeCutSpace : Context.{u} where
  At := RelativeCut past overE
  restrict data sub := data.pull sub
  identity data := RelativeCut.ext ((cutMapping past).identity data.raw)
  compose data first next := RelativeCut.ext ((cutMapping past).compose data.raw first next)
  congruent := by
    intro d e data first next same
    exact RelativeCut.ext ((cutMapping past).congruent data.raw same)

/-- Relative map cubes are precisely the guarded independent cut
    data with the old and new projections fixed over the given base. -/
def relativeCutIso : Iso (Space past.attach.after.project overE) (relativeCutSpace past overE) where
  forward := ⟨RelativeCut.read, fun _ _ => RelativeCut.ext (CutCube.ext rfl rfl)⟩
  backward := ⟨RelativeCut.name, fun data sub => Subtype.ext (data.raw.name_restrict sub).symm⟩
  backward_forward := RelativeCut.name_read
  forward_backward := RelativeCut.read_name

def earlierProjection : Map (relativeCutSpace past overE) (olderSpace past overE) :=
  ⟨RelativeCut.earlier, fun _ _ => rfl⟩

theorem relativeCutIso_earlier :
    (relativeCutIso past overE).forward.thenMap (earlierProjection past overE) = matchingMap past overE := rfl

end RelativeCut
end
end NatCubical.Glue.Sections.SignatureNativeOrdinalMatchingSpaces

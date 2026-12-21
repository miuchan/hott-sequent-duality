import CubicalSignatureNativeSmallAttachmentCompletion
import CubicalSignatureNativeSmallKanDisplay

namespace NatCubical.Glue.Sections.SignatureNativeRelativeAttachmentCharts

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow)
open SignatureNativeSmallAttachmentCompletion (completed displayed)
open SignatureNativePrefixRecursiveCellTower (Object)
open SignatureNativeRelativeKanCompletion (free seedUnit chosenKan)
open SignatureNativeRelativeKanSmallness (Small completed_small nativeChart nativeChart_over)
open SignatureNativeRelativeKanForward (forward forward_seed forward_id forward_comp forward_congr)
open SignatureNativeSmallKanDisplay (model iso)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {B : Context.{u}} {P : Prefix B} {arity : Shape P.paths} (attached : Attachment arity)

/-- Complete a named attachment over a richer actual target, keeping
    its original old-model arity as the outer displayed projection. -/
structure Frame where
  old : P.models.Obj
  relativeBase : Context.{u}
  parameter : Map relativeBase (arity.space old)
  seed : Object relativeBase
  name : Map (attached.total old) seed.total
  over : name.thenMap (seed.project.thenMap parameter) = attached.project old

namespace Frame

variable {attached} (frame : Frame attached)

abbrev total := (free frame.seed).carrier.total
abbrev project := (free frame.seed).carrier.project.thenMap frame.parameter
abbrev unit := (seedUnit frame.seed).val
abbrev nameMoved := frame.name.thenMap frame.unit

theorem nameMoved_over : frame.nameMoved.thenMap frame.project = attached.project frame.old :=
  (congrArg (fun (map : Map frame.seed.total frame.relativeBase) => frame.name.thenMap (map.thenMap frame.parameter))
    (seedUnit frame.seed).property).trans frame.over

def ordinary (native : Model attached) : Frame attached :=
  ⟨native.old, arity.space native.old, Map.identityMap _, (displayed native).carrier, native.name.value, Map.equal_of_apply_eq native.name.over⟩

end Frame

variable {attached}

/-- The native display is an exact small presentation of the completed
    relative carrier, including its original outer parameter. -/
structure Display (frame : Frame attached) where
  family : Fibrant.{u+1,u} (arity.space frame.old)
  chart : Iso family.family.total frame.total
  over : chart.forward.thenMap frame.project = family.family.projection

namespace Display

variable {frame : Frame attached} (display : Display frame)

theorem backward_over : display.chart.backward.thenMap display.family.family.projection = frame.project :=
  Map.equal_of_apply_eq fun point =>
    (congrArg (fun map => map.apply (display.chart.backward.apply point)) display.over).symm.trans
      (congrArg frame.project.apply (display.chart.forward_backward point))

def native : Model attached where
  display := ⟨frame.old, display.family⟩
  name := ⟨frame.nameMoved.thenMap display.chart.backward, fun point =>
    (congrArg (fun map => map.apply (frame.nameMoved.apply point)) display.backward_over).trans
      (congrArg (fun map => map.apply point) frame.nameMoved_over)⟩

theorem native_reads : display.native.name.value.thenMap display.chart.forward = frame.nameMoved :=
  Map.equal_of_apply_eq fun point => display.chart.forward_backward (frame.nameMoved.apply point)

def into : Map frame.seed.total display.native.total := frame.unit.thenMap display.chart.backward

theorem into_reads : display.into.thenMap display.chart.forward = frame.unit :=
  Map.equal_of_apply_eq fun point => display.chart.forward_backward (frame.unit.apply point)

theorem into_over : display.into.thenMap display.native.project = frame.seed.project.thenMap frame.parameter :=
  (congrArg frame.unit.thenMap display.backward_over).trans
    (congrArg (fun map => map.thenMap frame.parameter) (seedUnit frame.seed).property)

def ofSmall (parameterKan : Kan Cofibrations.original frame.parameter)
    (smallBase : Small.{u} frame.relativeBase) (smallSeed : Small.{u} frame.seed.total) : Display frame :=
  let small := completed_small frame.seed smallBase smallSeed
  let kan := DependentSum.composedKan parameterKan (chosenKan frame.seed)
  ⟨model frame.project small kan, iso frame.project small,
    Map.equal_of_apply_eq (SignatureNativeSmallKanDisplay.decode frame.project small).over⟩

def ordinary (native : Model attached) (smallBase : ∀ X : P.models.Obj, Small.{u} (arity.space X))
    (small : Small.{u} native.total) : Display (Frame.ordinary native) :=
  ⟨(completed smallBase (displayed native) small).family,
    nativeChart (displayed native).carrier (smallBase native.old) small,
    nativeChart_over (displayed native).carrier (smallBase native.old) small⟩

theorem ordinary_native (native : Model attached) (smallBase : ∀ X : P.models.Obj, Small.{u} (arity.space X))
    (small : Small.{u} native.total) : (ordinary native smallBase small).native = completed smallBase (displayed native) small := rfl

end Display

variable {first next last : Frame attached}

/-- A map of relative completion frames tracks both actual base maps
    and the whole original name before completion. -/
structure Move (first next : Frame attached) where
  old : P.models.Hom first.old next.old
  relative : Map first.relativeBase next.relativeBase
  profile : relative.thenMap next.parameter = first.parameter.thenMap (arity.change old)
  seed : FamilyMap first.seed.project next.seed.project relative
  reads : first.name.thenMap seed.value = (attached.map old).value.thenMap next.name

namespace Move

variable (move : Move first next)

def id (frame : Frame attached) : Move frame frame where
  old := P.models.id frame.old
  relative := Map.identityMap _
  profile := (congrArg frame.parameter.thenMap (arity.change_id frame.old)).symm
  seed := FamilyMap.identityFamily frame.seed.project
  reads := (congrArg (fun map => map.thenMap frame.name) (attached.map_id frame.old)).symm

def thenDo (later : Move next last) : Move first last where
  old := P.models.thenDo move.old later.old
  relative := move.relative.thenMap later.relative
  profile := (congrArg move.relative.thenMap later.profile).trans
    ((congrArg (fun map => map.thenMap (arity.change later.old)) move.profile).trans
      (congrArg first.parameter.thenMap (arity.change_comp move.old later.old)).symm)
  seed := move.seed.thenFamily later.seed
  reads := (congrArg (fun map => map.thenMap later.seed.value) move.reads).trans
    ((congrArg (attached.map move.old).value.thenMap later.reads).trans
      (congrArg (fun map => map.thenMap last.name) (attached.map_comp move.old later.old)).symm)

abbrev completedMap := forward move.seed

theorem completed_over : move.completedMap.value.thenMap next.project = first.project.thenMap (arity.change move.old) := by
  have named : move.completedMap.value.thenMap (free next.seed).carrier.project = (free first.seed).carrier.project.thenMap move.relative :=
    Map.equal_of_apply_eq move.completedMap.over
  exact (congrArg (fun (map : Map first.total next.relativeBase) => map.thenMap next.parameter) named).trans
    (congrArg (free first.seed).carrier.project.thenMap move.profile)

theorem completed_reads : first.nameMoved.thenMap move.completedMap.value = (attached.map move.old).value.thenMap next.nameMoved :=
  (congrArg first.name.thenMap (forward_seed move.seed)).trans
    (congrArg (fun map => map.thenMap next.unit) move.reads)

def native (before : Display first) (after : Display next) : Arrow before.native after.native where
  display := ⟨move.old, ⟨before.chart.forward.thenMap (move.completedMap.value.thenMap after.chart.backward), fun point =>
    (congrArg (fun map => map.apply (move.completedMap.value.apply (before.chart.forward.apply point))) after.backward_over).trans
      ((congrArg (fun map => map.apply (before.chart.forward.apply point)) move.completed_over).trans
        (congrArg (arity.change move.old).apply (congrArg (fun map => map.apply point) before.over)))⟩⟩
  reads := (congrArg (fun map => map.thenMap (move.completedMap.value.thenMap after.chart.backward)) before.native_reads).trans
    (congrArg (fun map => map.thenMap after.chart.backward) move.completed_reads)

theorem native_reads (before : Display first) (after : Display next) :
    (move.native before after).value.thenMap after.chart.forward = before.chart.forward.thenMap move.completedMap.value :=
  Map.equal_of_apply_eq fun point => after.chart.forward_backward (move.completedMap.value.apply (before.chart.forward.apply point))

theorem native_into (before : Display first) (after : Display next) :
    before.into.thenMap (move.native before after).value = move.seed.value.thenMap after.into :=
  (congrArg (fun (map : Map first.seed.total first.total) => map.thenMap (move.completedMap.value.thenMap after.chart.backward))
    before.into_reads).trans (congrArg (fun map => map.thenMap after.chart.backward) (forward_seed move.seed))

theorem native_id (display : Display first) : (id first).native display display = Arrow.id display.native :=
  Arrow.ext rfl (Map.equal_of_apply_eq fun point =>
    (congrArg (fun (map : Map first.total first.total) => display.chart.backward.apply (map.apply (display.chart.forward.apply point)))
      (congrArg FamilyMap.value (forward_id first.seed))).trans (display.chart.backward_forward point))

theorem native_comp (later : Move next last) (before : Display first) (middle : Display next) (after : Display last) :
    (move.thenDo later).native before after = (move.native before middle).thenDo (later.native middle after) :=
  Arrow.ext rfl (Map.equal_of_apply_eq fun point =>
    (congrArg (fun (map : Map first.total last.total) => after.chart.backward.apply (map.apply (before.chart.forward.apply point)))
      (congrArg FamilyMap.value (forward_comp move.seed later.seed))).trans
      (congrArg (fun cube => after.chart.backward.apply (later.completedMap.value.apply cube))
        (middle.chart.forward_backward (move.completedMap.value.apply (before.chart.forward.apply point))).symm))

theorem native_congr {other : Move first next} (before : Display first) (after : Display next)
    (old : move.old = other.old) (relative : move.relative = other.relative) (value : move.seed.value = other.seed.value) :
    move.native before after = other.native before after :=
  Arrow.ext old (congrArg (fun (map : Map first.total next.total) => before.chart.forward.thenMap (map.thenMap after.chart.backward))
    (forward_congr relative move.seed other.seed value))

end Move
end
end NatCubical.Glue.Sections.SignatureNativeRelativeAttachmentCharts

import CubicalSignatureNativeGuardedCellCorners
import CubicalSignatureNativePrefixSignedClockSystems
import CubicalPresheafPiSectionComparison

namespace NatCubical.Glue.Sections.SignatureNativeRelativeClockSections

open BoundSides (CubeSub)
open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Context)
open SignatureNativePathInputRule (Clock clockGuard)
open SignatureNativePrefixSignedClockSystems (single single_holds)
open SignatureNativeClockEndpoints (readSign readSign_end)
open SignatureNativeCodeLinePullbacks (Cylinder)
open SignatureNativeGuardedCellFilling (faceContext inclusion pullFace extend extend_over extend_on_face
  extendLine extendLine_projects extendLine_end extendPath_on_face pathRequest)
open SignatureNativeGuardedCellCorners (glue glue_left glue_right)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open BrownMappingPaths (paths constant endpoint)
open BrownMappingPathFibration (RelativeEnds relativeEnds relativeEndsMap)
open CubicalMaps (Iso)
open DependentProduct (ArgumentSection matchingArgument)

universe u

noncomputable section
set_option maxHeartbeats 1000000

abbrev Face (R : Context.{u}) := CofibrantParameterFace Cofibrations.original R

section Faces

variable {R E : Context.{u}} {cof : Cofibrations} (projection : Map E R) (face : CofibrantParameterFace cof R)

/-- A natural prescribed value on an actual face, over the
    same matching request. -/
structure Patch where
  pick : Map (faceContext face) E
  over : pick.thenMap projection = inclusion face

namespace Patch

variable {projection face} (patch : Patch projection face)

theorem reads {d : Nat} (point : (faceContext face).At d) :
    projection.apply (patch.pick.apply point) = point.val :=
  congrArg (fun map => map.apply point) patch.over

/-- Interpret a named patch through a literal chart of its face. -/
def ofNames {G : Context.{u}} (chart : Iso G (faceContext face)) (named : Map G E)
    (agrees : named.thenMap projection = chart.forward.thenMap (inclusion face)) : Patch projection face where
  pick := chart.backward.thenMap named
  over := (congrArg (fun m => chart.backward.thenMap m) agrees).trans (Map.equal_of_apply_eq fun point =>
    congrArg (inclusion face).apply (chart.forward_backward point))

theorem ofNames_read {G : Context.{u}} (chart : Iso G (faceContext face)) (named : Map G E)
    (agrees : named.thenMap projection = chart.forward.thenMap (inclusion face)) :
    chart.forward.thenMap (ofNames chart named agrees).pick = named :=
  Map.equal_of_apply_eq fun point => congrArg named.apply (chart.backward_forward point)

variable {next : CofibrantParameterFace cof R} (other : Patch projection next)

def Agrees : Prop :=
  ∀ {d} (point : R.At d) (seen : face.Holds point) (also : next.Holds point),
    patch.pick.apply ⟨point, seen⟩ = other.pick.apply ⟨point, also⟩

def merge (same : patch.Agrees other) : Patch projection (face.union next) where
  pick := glue face next patch.pick other.pick same
  over := Map.equal_of_apply_eq fun point => by
    rcases point.property with first | second
    · exact (congrArg projection.apply (glue_left face next patch.pick other.pick same point first)).trans
        (patch.reads ⟨point.val, first⟩)
    · exact (congrArg projection.apply (glue_right face next patch.pick other.pick same point second)).trans
        (other.reads ⟨point.val, second⟩)

theorem merge_left (same : patch.Agrees other) {d : Nat} (point : R.At d)
    (seen : face.Holds point) :
    (patch.merge other same).pick.apply ⟨point, Or.inl seen⟩ = patch.pick.apply ⟨point, seen⟩ :=
  glue_left face next patch.pick other.pick same _ seen

theorem merge_right (same : patch.Agrees other) {d : Nat} (point : R.At d)
    (seen : next.Holds point) :
    (patch.merge other same).pick.apply ⟨point, Or.inr seen⟩ = other.pick.apply ⟨point, seen⟩ :=
  glue_right face next patch.pick other.pick same _ seen

end Patch

variable (clock : Map R Clock.{u})

/-- The actual signed faces are pulled back from the literal interval. -/
def signedFace (side : Bool) : Face R :=
  pullFace (single side) clock

theorem signed_disjoint {d : Nat} (point : R.At d) :
    (signedFace clock false).Holds point → (signedFace clock true).Holds point → False := by
  intro lower upper
  have left := (single_holds false (clock.apply point)).mp lower
  have right := (single_holds true (clock.apply point)).mp upper
  have absurd := congrArg readSign (left.symm.trans right)
  rw [readSign_end, readSign_end] at absurd
  exact Bool.noConfusion absurd

variable {projection} {clock}

/-- The two signed values and an originally cofibrant stationary graph,
    with their literal cross-face compatibility. -/
structure Prescribed (projection : Map E R) (clock : Map R Clock.{u}) (graph : Face R) where
  signed : ∀ side, Patch projection (signedFace clock side)
  stationary : Patch projection graph
  compatible : ∀ side, (signed side).Agrees stationary

namespace Prescribed

variable {graph : Face R} (given : Prescribed projection clock graph)

private abbrev signedUnion := (signedFace clock false).union (signedFace clock true)

abbrev boundary (_ : Prescribed projection clock graph) : Face R :=
  (signedUnion (clock := clock)).union graph

private theorem signed_agree : (given.signed false).Agrees (given.signed true) :=
  fun point lower upper => (signed_disjoint clock point lower upper).elim

private abbrev signedPatch := (given.signed false).merge (given.signed true) given.signed_agree

private theorem graph_agree : given.signedPatch.Agrees given.stationary := by
  intro d point both onGraph
  rcases both with lower | upper
  · exact ((given.signed false).merge_left (given.signed true) given.signed_agree point lower).trans
      (given.compatible false point lower onGraph)
  · exact ((given.signed false).merge_right (given.signed true) given.signed_agree point upper).trans
      (given.compatible true point upper onGraph)

def assembled : Patch projection given.boundary :=
  given.signedPatch.merge given.stationary given.graph_agree

private theorem signedSeen (side : Bool) {d : Nat} {point : R.At d} (seen : (signedFace clock side).Holds point) :
    given.boundary.Holds point :=
  match side with
  | false => Or.inl (Or.inl seen)
  | true => Or.inl (Or.inr seen)

theorem assembled_signed (side : Bool) {d : Nat} (point : R.At d) (seen : (signedFace clock side).Holds point) :
    given.assembled.pick.apply ⟨point, given.signedSeen side seen⟩ = (given.signed side).pick.apply ⟨point, seen⟩ := by
  cases side
  · exact (given.signedPatch.merge_left given.stationary given.graph_agree point (Or.inl seen)).trans
      ((given.signed false).merge_left (given.signed true) given.signed_agree point seen)
  · exact (given.signedPatch.merge_left given.stationary given.graph_agree point (Or.inr seen)).trans
      ((given.signed false).merge_right (given.signed true) given.signed_agree point seen)

theorem assembled_graph {d : Nat} (point : R.At d) (seen : graph.Holds point) :
    given.assembled.pick.apply ⟨point, Or.inr seen⟩ = given.stationary.pick.apply ⟨point, seen⟩ :=
  given.signedPatch.merge_right given.stationary given.graph_agree point seen

private theorem request :
    given.assembled.pick.thenMap projection = (inclusion given.boundary).thenMap (Map.identityMap R) :=
  given.assembled.over

variable (uniform : UniformFillers (over := projection) Cofibrations.original)

/-- Extend the compatible actual boundary using the chosen original
    uniform lift at each generalized request. -/
def sectionMap : Map R E :=
  extend given.boundary uniform (Map.identityMap R) given.assembled.pick given.request

theorem section_over : (given.sectionMap uniform).thenMap projection = Map.identityMap R :=
  extend_over given.boundary uniform _ _ given.request

theorem section_on_union :
    (inclusion given.boundary).thenMap (given.sectionMap uniform) = given.assembled.pick :=
  extend_on_face given.boundary uniform _ _ given.request

theorem section_signed (side : Bool) :
    (inclusion (signedFace clock side)).thenMap (given.sectionMap uniform) = (given.signed side).pick :=
  Map.equal_of_apply_eq fun point =>
    (congrArg (fun map => map.apply ⟨point.val, given.signedSeen side point.property⟩)
      (given.section_on_union uniform)).trans (given.assembled_signed side point.val point.property)

theorem section_graph : (inclusion graph).thenMap (given.sectionMap uniform) = given.stationary.pick :=
  Map.equal_of_apply_eq fun point =>
    (congrArg (fun map => map.apply ⟨point.val, Or.inr point.property⟩)
      (given.section_on_union uniform)).trans (given.assembled_graph point.val point.property)

/-- Any section with the same literal source, target and prescribed boundary. -/
structure ChosenExtension (prescription : Prescribed projection clock graph) where
  pick : Map R E
  over : pick.thenMap projection = Map.identityMap R
  onBoundary : (inclusion prescription.boundary).thenMap pick = prescription.assembled.pick

def uniformExtension : ChosenExtension (given) :=
  ⟨given.sectionMap uniform, given.section_over uniform, given.section_on_union uniform⟩

/-- The literal constant line on the original request space. -/
def stationaryLine (R : Context.{u}) : NamedLine R R where
  value := (constant R).apply
  natural := (constant R).natural
  endpoint _ := Map.identityMap R
  end_at point side := congrArg (fun map => map.apply point) (BrownMappingPaths.constant_endpoint R side)

variable (first next : ChosenExtension (given))

private def ends (side : Bool) : Map R E := if side then next.pick else first.pick

private theorem ends_fit (side : Bool) :
    (ends given first next side).thenMap projection = (stationaryLine R).endpoint side := by
  cases side
  · exact first.over
  · exact next.over

private def heldPath : Map (faceContext given.boundary) (paths E) := given.assembled.pick.thenMap (constant E)

private theorem held_fit :
    (given.heldPath).thenMap (relativeEndsMap projection) =
      (inclusion given.boundary).thenMap
        (pathRequest projection (stationaryLine R) (ends given first next) (ends_fit given first next)) := by
  apply Map.equal_of_apply_eq
  intro d point
  apply RelativeEnds.ext projection
  · exact (projection.natural (given.assembled.pick.apply point) CubeSub.weaken).symm.trans
      (congrArg (fun q => R.restrict q CubeSub.weaken) (given.assembled.reads point))
  · funext side
    have reads := congrArg (fun map => map.apply (given.assembled.pick.apply point))
      (BrownMappingPaths.constant_endpoint E side)
    cases side
    · exact reads.trans (congrArg (fun map => map.apply point) first.onBoundary).symm
    · exact reads.trans (congrArg (fun map => map.apply point) next.onBoundary).symm

/-- Two selected extensions are joined by a natural relative path holding
    the two signed faces and the original stationary graph fixed. -/
def compare : NamedLine R E :=
  extendLine projection (stationaryLine R) (ends given first next) (ends_fit given first next)
    given.boundary uniform given.heldPath (held_fit given first next)

theorem compare_projects :
    (given.compare uniform first next).map projection = stationaryLine R :=
  extendLine_projects projection _ _ _ given.boundary uniform _ (held_fit given first next)

theorem compare_lower : (given.compare uniform first next).endpoint false = first.pick := rfl

theorem compare_upper : (given.compare uniform first next).endpoint true = next.pick := rfl

theorem compare_on_union :
    (inclusion given.boundary).thenMap
      (⟨(given.compare uniform first next).value, (given.compare uniform first next).natural⟩ : Map R (paths E)) =
      given.assembled.pick.thenMap (constant E) :=
  extendPath_on_face projection _ _ _ given.boundary uniform _ (held_fit given first next)

end Prescribed

end Faces

section Arguments

variable {A C E V : Context.{u}} {source : Map E A} {target : Map V C} {base : Map A C}
  (comparison : FamilyMap source target base)
  (clock : Map (target.pullback base) Clock.{u}) {graph : Face (target.pullback base)}
  (given : Prescribed (matchingArgument comparison) clock graph)
  (uniform : UniformFillers (over := matchingArgument comparison) Cofibrations.original)

/-- A chosen original uniform filler constructs a clock argument
    section with both signed reads and the stationary graph fixed. -/
def argumentSection : ArgumentSection comparison :=
  ⟨given.sectionMap uniform, given.section_over uniform⟩

theorem argumentSection_signed (side : Bool) :
    (inclusion (signedFace clock side)).thenMap (argumentSection comparison clock given uniform).choose =
      (given.signed side).pick :=
  given.section_signed uniform side

theorem argumentSection_graph :
    (inclusion graph).thenMap (argumentSection comparison clock given uniform).choose =
      given.stationary.pick :=
  given.section_graph uniform

end Arguments

end
end NatCubical.Glue.Sections.SignatureNativeRelativeClockSections

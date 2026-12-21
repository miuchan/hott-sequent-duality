import CubicalSignatureNativeGeneratedRawArities
import CubicalSignatureNativeRawAritySmallSupport
import CubicalSignatureNativeCompiledAttachmentTower
import CubicalSignatureNativePrefixRecursiveBeforeColimit

namespace NatCubical.Glue.Sections.SignatureNativeGeneratedCompiledTower

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixGuardedEndpoints (Rule)
open SignatureNativePrefixResolutionDescent (Guard Cover enter)
open SignatureNativePrefixRecursiveCellTower (Object Move Endofunctor)
open SignatureNativePrefixRecursiveCellTower.Ordinal
open SignatureNativePrefixRecursiveFixedGuards (Parameter guard)
open SignatureNativeGeneratedRawArities (Generated)
open SignatureNativeRawAritySmallSupport (Supported canonical_bounds)
open SignatureNativeCompiledAttachmentTower (FirstStageChart rawSeed rawCell rawGuard rawBoundary rawInclusion)
open SignatureNativeGuardRelativeAlgebraMaps (GuardedAction)
open SignatureNativeRecursiveAlgebraMapSpaces (StrictMaps)
open PrincipalMatching (SortCategory OrdinalShape)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u v x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {D : Shape P} {entry : Endpoint D} {motion : Motions entry}
  (rule : Rule entry motion) (X : C.Obj) {F : Endofunctor (D.space X)}
  (parameter : Parameter F rule.profile)

abbrev original := rawSeed (entry := entry) X

/-- A compiled arity is compared at the actual seed, over both its
    declared result and its original external parameter. -/
structure ArityChart where
  cells : Iso (rawCell rule X).total (F.obj (original (entry := entry) X)).total
  result : cells.forward.thenMap (F.obj (original (entry := entry) X)).project = (rawCell rule X).project
  profile : cells.forward.thenMap (parameter.map (original (entry := entry) X)) = rule.parameter.map X

variable (charts : ArityChart rule X parameter)

/-- Derive the actual guard comparison from preservation of its
    parameter. No independently selected guard isomorphism is needed. -/
def guardIso : Iso (rawGuard rule X).total ((guard F parameter rule.face).obj (original (entry := entry) X)).total where
  forward := ⟨fun point => ⟨charts.cells.forward.apply point.val, by
    have active : rule.face.Holds ((rule.parameter.map X).apply point.val) := point.property
    have named := congrArg (fun map => map.apply point.val) charts.profile
    exact (congrArg (fun value => rule.face.Holds value) named).mpr active⟩,
    fun point sub => Subtype.ext (charts.cells.forward.natural point.val sub)⟩
  backward := ⟨fun point => ⟨charts.cells.backward.apply point.val, by
    have same := (congrArg (fun map => map.apply (charts.cells.backward.apply point.val)) charts.profile).symm.trans
      (congrArg (parameter.map (original (entry := entry) X)).apply (charts.cells.forward_backward point.val))
    exact (congrArg (fun value => rule.face.Holds value) same).mpr point.property⟩,
    fun point sub => Subtype.ext (charts.cells.backward.natural point.val sub)⟩
  backward_forward point := Subtype.ext (charts.cells.backward_forward point.val)
  forward_backward point := Subtype.ext (charts.cells.forward_backward point.val)

section Faces

variable (boundary : ∀ T, Move ((guard F parameter rule.face).obj T) T)
  {I : Type v} {faces : I → Guard rule.profile} (cover : Cover rule.face faces)

/-- The raw seed comparison can be checked on each original covered
    face rather than supplied as a new whole-boundary equation. -/
theorem boundary_of_faces
    (reads : ∀ i, ((enter rule.parameter cover i).map X).thenMap (rawBoundary rule X).val =
      ((enter rule.parameter cover i).map X).thenMap ((guardIso rule X parameter charts).forward.thenMap
        (boundary (original (entry := entry) X)).val)) :
    (rawBoundary rule X).val = (guardIso rule X parameter charts).forward.thenMap (boundary (original (entry := entry) X)).val := by
  apply Map.equal_of_apply_eq
  intro d point
  obtain ⟨i, active⟩ := (cover.visible ((rule.parameter.map X).apply point.val)).mp point.property
  exact congrArg (fun map => map.apply ⟨point.val, active⟩) (reads i)

end Faces

section Generated

variable (arity : Generated F)
  (boundary : ∀ T, Move ((guard F parameter rule.face).obj T) T)
  (natural : ∀ {T U} (f : Move T U),
    ((guard F parameter rule.face).map f).val.thenMap (boundary U).val = (boundary T).val.thenMap f.val)

abbrev theory := SignatureNativePrefixRecursiveFixedGuards.signature F parameter rule.face boundary natural arity.mono

/-- Preserve the original result and both attaching legs. The guard
    comparison is generated from the profile-preserving arity chart. -/
def firstChart
    (reads : (rawBoundary rule X).val = (guardIso rule X parameter charts).forward.thenMap (boundary (original (entry := entry) X)).val) :
    FirstStageChart rule X (theory rule X parameter arity boundary natural) where
  cells := charts.cells
  guards := guardIso rule X parameter charts
  result := charts.result
  onGuard := rfl
  onBoundary := reads

variable (reads : (rawBoundary rule X).val = (guardIso rule X parameter charts).forward.thenMap (boundary (original (entry := entry) X)).val)
  {O : OrdinalShape.{u}} (start : O.Index) (noLast : ∀ i, ∃ j, O.before i j)

abbrev history := FromStage.history (O := O) (theory rule X parameter arity boundary natural)
  (firstChart rule X parameter charts arity boundary natural reads).stage start

/-- Both raw continuity conditions on the actual compiled history are
    generated recursively from the same bounded arity expression. -/
def completion (bounds : arity.Bounds (O.directed start)) :
    (history rule X parameter charts arity boundary natural reads start).Complete := by
  let system := (history rule X parameter charts arity boundary natural reads start).before
  have pointwise : system.cocone.Pointwise :=
    ⟨system.chain.represented, fun _ _ same => (system.chain.inclusion_equal_iff _ _).mp same⟩
  exact FromStage.completion _ _ start noLast (arity.preserves bounds system.cocone pointwise)
    ((arity.restrict parameter rule.face).preserves bounds system.cocone pointwise)

/-- The derived completion has the full relative mapping comparison on
    the original compiled attachment, in every cubical rank. -/
def mappingIso (bounds : arity.Bounds (O.directed start)) (least : ∀ i, O.atOrBefore start i)
    (action : GuardedAction (theory rule X parameter arity boundary natural))
    (target : SignatureNativePrefixRecursiveCellTower.Algebra (theory rule X parameter arity boundary natural)) :
    Iso (StrictMaps action.input (completion rule X parameter charts arity boundary natural reads start noLast bounds).algebra target)
      ((firstChart rule X parameter charts arity boundary natural reads).AttachmentCubes action target) :=
  (firstChart rule X parameter charts arity boundary natural reads).completionIso action target least
    (completion rule X parameter charts arity boundary natural reads start noLast bounds)

/-- Use the actual request coding to choose the ordinal. The raw
    completion then requires no independently supplied stage bounds. -/
def supportedCompletion {Support : Type u} (supported : Supported Support arity) :=
  completion rule X parameter charts arity boundary natural reads (PrincipalMatching.SupportOrdinal.start Support)
    (PrincipalMatching.SupportOrdinal.later (Support := Support)) (canonical_bounds arity supported)

end Generated

end
end NatCubical.Glue.Sections.SignatureNativeGeneratedCompiledTower

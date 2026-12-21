import CubicalSignatureNativeGuardResolutionEndpoints
import CubicalSignatureNativeGuardResolutionAdjunction
import CubicalSignatureNativePrefixResolutionDescent

namespace NatCubical.Glue.Sections.SignatureNativeCoveredGuardResolutions

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism external)
open SignatureNativePrefixRuleCompilation (guardShape guardInclusion)
open SignatureNativePrefixSharedResolutions (Resolution combine projection projection_argument)
open SignatureNativePrefixExactExpressions (Generated)
open SignatureNativeResolutionLocalization (Roof)
open SignatureNativeGuardResolutionExtension (extend guarded restrictArgument evaluateGuard evaluate_over)
open SignatureNativeGuardResolutionAdjunction (guardAlong guardAlong_inclusion)
open SignatureNativeResolutionLocalization (Uniform shapes includeMaps)
open SignatureNativePrefixResolutionDescent (Guard Cover Overlap enter)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions total)
open SignatureNativePrefixGuardedEndpoints (Rule compileBoundary boundary_reads)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open GuardedCarrierReflection
open RoofLocalization (Functor)

universe u x y

noncomputable section

variable {B K : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S D : Shape P} {entry : Endpoint D} {motion : Motions entry}
  (parameter : Morphism S (external P K)) {n : Nat} (faces : Fin n → Guard K)
  (written : ∀ i, Roof (guardShape S parameter (faces i)) (total entry motion))

abbrev faceResolution (i : Fin n) := extend parameter (faces i) (written i).resolution

def entries : List (Resolution S) := List.ofFn (faceResolution parameter faces written)

/-- A finite written cover shares one full input over the original
arguments, with all of its face-local resolutions retained. -/
def joint : Resolution S := combine (entries parameter faces written)

private def generatedCombine (source : Generated P S) : (inputs : List (Resolution S)) →
    (∀ localInput ∈ inputs, Generated P localInput.arity) → Generated P (combine inputs).arity
  | [], _ => source
  | first :: rest, derived =>
    .compatible first.toArgument (combine rest).toArgument
      (derived first (List.mem_cons_self ..))
      (generatedCombine source rest (fun localInput member => derived localInput (List.mem_cons_of_mem _ member))) source

def generated (source : Generated P S) (localInput : ∀ i, Generated P (written i).resolution.arity) :
    Generated P (joint parameter faces written).arity :=
  generatedCombine source (entries parameter faces written) fun resolution member => by
    let found := List.mem_ofFn.mp member
    let i := Classical.choose found
    have exactResolution : faceResolution parameter faces written i = resolution := Classical.choose_spec found
    exact exactResolution ▸ SignatureNativeGuardResolutionSites.generated parameter (faces i)
      (written i).resolution source (localInput i)

private def position (i : Fin n) : Fin (entries parameter faces written).length :=
  i.cast (List.length_ofFn (f := faceResolution parameter faces written)).symm

private theorem at_position (i : Fin n) : (entries parameter faces written).get (position parameter faces written i) =
    faceResolution parameter faces written i := by
  rw [List.get_eq_getElem]
  change (List.ofFn (faceResolution parameter faces written))[i.val]'_ = _
  exact List.getElem_ofFn _

private def retag {V : Shape P} {first next : Resolution S} (same : first = next)
    (read : Morphism V first.arity) : Morphism V next.arity := same ▸ read

private theorem retag_over {V : Shape P} {first next : Resolution S} (same : first = next)
    (read : Morphism V first.arity) : (retag same read).thenMap next.toArgument = read.thenMap first.toArgument := by
  cases same
  rfl

def toFace (i : Fin n) : Morphism (joint parameter faces written).arity (faceResolution parameter faces written i).arity :=
  retag (at_position parameter faces written i) (projection (entries parameter faces written) (position parameter faces written i))

theorem face_over (i : Fin n) : (toFace parameter faces written i).thenMap (faceResolution parameter faces written i).toArgument =
    (joint parameter faces written).toArgument :=
  (retag_over (at_position parameter faces written i) (projection (entries parameter faces written) (position parameter faces written i))).trans
    (projection_argument (entries parameter faces written) (position parameter faces written i))

abbrev profile := (joint parameter faces written).toArgument.thenMap parameter

private abbrev guardOf (i : Fin n) := guardShape (joint parameter faces written).arity (profile parameter faces written) (faces i)

private theorem profiles (i : Fin n) : (toFace parameter faces written i).thenMap
    ((faceResolution parameter faces written i).toArgument.thenMap parameter) = profile parameter faces written :=
  congrArg (fun read => read.thenMap parameter) (face_over parameter faces written i)

def restrictedFace (i : Fin n) : Morphism (guardOf parameter faces written i) (guarded parameter (faces i) (written i).resolution) where
  map X := ⟨fun point => ⟨((toFace parameter faces written i).map X).apply point.val, by
    have same := congrArg (fun map => (map.map X).apply point.val) (profiles parameter faces written i)
    exact (congrArg (fun value => (faces i).Holds value) same).mpr point.property⟩,
    fun point sub => Subtype.ext (((toFace parameter faces written i).map X).natural point.val sub)⟩
  natural f := Map.equal_of_apply_eq fun point =>
    Subtype.ext (congrArg (fun map => map.apply point.val) ((toFace parameter faces written i).natural f))
  preserves f := Map.equal_of_apply_eq fun point =>
    Subtype.ext (congrArg (fun map => map.apply point.val) ((toFace parameter faces written i).preserves f))

/-- Each original boundary roof reads on its own guard in the joint input. -/
def faceValue (i : Fin n) : Morphism (guardOf parameter faces written i) (total entry motion) :=
  ((restrictedFace parameter faces written i).thenMap (evaluateGuard parameter (faces i) (written i).resolution)).thenMap (written i).read

private theorem guarded_face_over (i : Fin n) :
    (((restrictedFace parameter faces written i).thenMap (restrictArgument parameter (faces i) (written i).resolution)).thenMap
      (guardInclusion S parameter (faces i))) =
    (guardInclusion (joint parameter faces written).arity (profile parameter faces written) (faces i)).thenMap
      (joint parameter faces written).toArgument :=
  Morphism.ext (funext fun X => Map.equal_of_apply_eq fun point =>
    congrArg (fun map => (map.map X).apply point.val) (face_over parameter faces written i))

private abbrev originalFace (i : Fin n) := guardAlong parameter (profile parameter faces written) (faces i)
  (joint parameter faces written).toArgument rfl

private def faceUniform (i : Fin n) (X : C.Obj) :
    UniformFillers (over := (originalFace parameter faces written i).map X) Cofibrations.original := by
  let arg := ((joint parameter faces written).toArgument.map X)
  let guard := ((guardInclusion S parameter (faces i)).map X)
  let change := (originalFace parameter faces written i).map X
  let into : Map ((guardOf parameter faces written i).space X) (arg.pullback guard) :=
    ⟨fun point => ⟨(change.apply point, point.val), rfl⟩,
      fun point sub => Subtype.ext (Prod.ext (change.natural point sub) rfl)⟩
  let back : Map (arg.pullback guard) ((guardOf parameter faces written i).space X) :=
    ⟨fun point => ⟨point.val.2, (congrArg (fun value => (faces i).Holds ((parameter.map X).apply value))
      point.property).mpr point.val.1.property⟩, fun _ _ => Subtype.ext rfl⟩
  exact UniformFillers.retract (larger := arg.pullbackProjection guard) {
    intoDomain := into
    backDomain := back
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare _ := rfl
    backSquare point := Subtype.ext point.property
    domainCancel _ := rfl
    baseCancel _ := rfl }
    (((joint parameter faces written).uniform X).pullback guard)

/-- The reading on an original face is still a resolution of that face,
with the pulled-back uniform lifts of the joint input. -/
def faceRoof (i : Fin n) : Roof (guardShape S parameter (faces i)) (total entry motion) :=
  ⟨⟨guardOf parameter faces written i, originalFace parameter faces written i, faceUniform parameter faces written i⟩,
    faceValue parameter faces written i⟩

private theorem compare_face (i : Fin n) :
    (restrictedFace parameter faces written i).thenMap
      ((evaluateGuard parameter (faces i) (written i).resolution).thenMap (written i).resolution.toArgument) =
      originalFace parameter faces written i := by
  refine (congrArg (restrictedFace parameter faces written i).thenMap (evaluate_over parameter (faces i) (written i).resolution)).trans ?_
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d point
  apply Subtype.ext
  exact congrArg (fun map => (map.map X).apply point.val) (face_over parameter faces written i)

/-- Adding the other faces' choices does not change the original local
class of any face. The refinement retains the complete guarded value. -/
theorem localized_face (i : Fin n) : (faceRoof parameter faces written i).localizedMap = (written i).localizedMap :=
  Roof.refine_reads (includeMaps P) (Localization.inverts (D := shapes P) Uniform) (faceRoof parameter faces written i) (written i)
    ((restrictedFace parameter faces written i).thenMap (evaluateGuard parameter (faces i) (written i).resolution))
    (compare_face parameter faces written i) rfl

variable (index : Morphism S D)
  (typed : ∀ i, (written i).read.thenMap (SignatureNativePrefixEndpointTotals.projection entry motion) =
    ((written i).resolution.toArgument.thenMap (guardInclusion S parameter (faces i))).thenMap index)

include typed in
theorem face_typed (i : Fin n) :
    (faceValue parameter faces written i).thenMap (SignatureNativePrefixEndpointTotals.projection entry motion) =
    (guardInclusion (joint parameter faces written).arity (profile parameter faces written) (faces i)).thenMap
      ((joint parameter faces written).toArgument.thenMap index) :=
  (congrArg ((restrictedFace parameter faces written i).thenMap (evaluateGuard parameter (faces i) (written i).resolution)).thenMap
    (typed i)).trans ((congrArg (fun map =>
      (((restrictedFace parameter faces written i).thenMap map).thenMap (guardInclusion S parameter (faces i))).thenMap index)
        (evaluate_over parameter (faces i) (written i).resolution)).trans
      (congrArg (fun map => map.thenMap index) (guarded_face_over parameter faces written i)))

variable {whole : Guard K} (cover : Cover whole faces)
  (overlap : Overlap (profile parameter faces written) (faceValue parameter faces written))

/-- Once the reads agree on the original overlaps of the common input,
the verified constructor compiler glues them at the same computed index. -/
def compile : Rule entry motion :=
  compileBoundary (profile parameter faces written) ((joint parameter faces written).toArgument.thenMap index) cover
    (faceValue parameter faces written) overlap (face_typed parameter faces written index typed)

theorem compile_reads (i : Fin n) :
    (enter (profile parameter faces written) cover i).thenMap (compile parameter faces written index typed cover overlap).boundary =
    faceValue parameter faces written i :=
  boundary_reads (profile parameter faces written) ((joint parameter faces written).toArgument.thenMap index) cover
    (faceValue parameter faces written) overlap (face_typed parameter faces written index typed) i

theorem compile_localized_reads (i : Fin n) :
    (⟨(faceRoof parameter faces written i).resolution,
      (enter (profile parameter faces written) cover i).thenMap (compile parameter faces written index typed cover overlap).boundary⟩ :
      Roof (guardShape S parameter (faces i)) (total entry motion)).localizedMap = (written i).localizedMap :=
  (congrArg (fun read => (⟨(faceRoof parameter faces written i).resolution, read⟩ :
    Roof (guardShape S parameter (faces i)) (total entry motion)).localizedMap)
      (compile_reads parameter faces written index typed cover overlap i)).trans (localized_face parameter faces written i)

end
end NatCubical.Glue.Sections.SignatureNativeCoveredGuardResolutions

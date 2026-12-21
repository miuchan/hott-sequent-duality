import CubicalSignatureNativeRawDependentMemberJGuard
import CubicalSignatureNativePrefixCheckedEndpointBoundaries

namespace NatCubical.Glue.Sections.SignatureNativeRawDependentMemberJGuardTarget

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixDecodedMemberSites (includeTotal includeTotal_over)
open SignatureNativePrefixEndpointTotals (Motions total projection)
open SignatureNativePrefixCheckedBoundaries (onFace)
open SignatureNativePrefixCheckedEndpointBoundaries (Target)
open SignatureNativePrefixRuleCompilation (guardInclusion)
open SignatureNativeRawDependentMemberJ (evaluate_section selectedValue evaluates_at_model selected_reads)
open SignatureNativeRawDependentMemberJFrontend (Checked)
open SignatureNativeRawDependentMemberJGuard (resultFamily resultMotion)
open SignatureNativeResolutionLocalization (Roof localized includeMaps)
open SignatureNativeLocalizedFillerEvaluation (evaluateLocalized)
open SignatureNativeGuardResolutionExtension (nameGuard)
open SignatureBasedSourceReindex (kernelMember kernel_output memberCoordinates)
open SignatureLexicalChartReindex (observeMember)
open SignatureKaposiKovacsDisplayedPathOverChange (ambient_universal)
open SignaturePositiveApplicationRecheck (observed_conversion)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection

universe u

noncomputable section
set_option maxHeartbeats 2000000

section Transport

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {A D : Endpoint S}
  {first : Motions A} {last : Motions D} (same : A = D) (paths : HEq first last)

private def retag : Morphism (total A first) (total D last) := by
  cases same
  cases paths
  exact Morphism.id _

private theorem retag_over : (retag same paths).thenMap (projection D last) = projection A first := by
  cases same
  cases paths
  exact Morphism.ext (funext fun _ => rfl)

private theorem retag_observes (X : P.models.Obj) :
    ((retag same paths).map X).thenMap (Russell.classifyTotal (D.family X)).value =
      (Russell.classifyTotal (A.family X)).value := by
  cases same
  cases paths
  rfl

end Transport

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry} {declared domain first motive method last proof : RawTerm}
  (target : Target entry host site declared) (face : CofibrantParameterFace Cofibrations.original scope.base)
  {type : CodeRead host (onFace site face) domain}
  (checked : Checked (first := first) (motive := motive) (source := method) (last := last) (proof := proof) type)

abbrev atIndex := (guardInclusion site.input site.parameter face).thenMap target.index

abbrev expected := reindex entry (atIndex target face)

abbrev expectedMotion := reindexMotions entry (atIndex target face) motion

abbrev originalCode := checked.call.premises.data.atArguments checked.call.result.arguments.identity

/-- Register a written J at its declared result family, retaining the
    original conversion and the entire native motion at the guard. -/
structure Registered : Type where
  family : resultFamily checked = expected target face
  paths : HEq (resultMotion checked) (expectedMotion (motion := motion) target face)
  converts : host.identity.converts (originalCode face checked) target.code.name

variable (registered : Registered (motion := motion) target face checked)

private def forward : Morphism (total (resultFamily checked) (resultMotion checked)) (total entry motion) :=
  (retag registered.family registered.paths).thenMap (includeTotal entry motion (atIndex target face))

private theorem forward_over : (forward target face checked registered).thenMap (projection entry motion) =
    (projection (resultFamily checked) (resultMotion checked)).thenMap (atIndex target face) := by
  let change := retag registered.family registered.paths
  calc
    _ = change.thenMap ((includeTotal entry motion (atIndex target face)).thenMap (projection entry motion)) :=
      Morphism.ext (funext fun _ => rfl)
    _ = change.thenMap ((projection (expected target face) (expectedMotion (motion := motion) target face)).thenMap
        (atIndex target face)) :=
      congrArg change.thenMap (includeTotal_over entry motion (atIndex target face))
    _ = _ := (Morphism.ext (funext fun _ => rfl)).trans
      (congrArg (fun map => map.thenMap (atIndex target face)) (retag_over registered.family registered.paths))

/-- Postcompose the actual checked guard-local computation with the
    Cartesian inclusion of the written native target. -/
def roof : Roof (onFace site face).input (total entry motion) :=
  ⟨checked.evaluate.resolution, checked.evaluate.read.thenMap (forward target face checked registered)⟩

theorem roof_over : (roof target face checked registered).read.thenMap (projection entry motion) =
    ((roof target face checked registered).resolution.toArgument.thenMap (guardInclusion site.input site.parameter face)).thenMap
      target.index := by
  let before := checked.evaluate.read
  have original := evaluate_section type checked.start checked.call checked.motive.1 checked.motive.2
    checked.method checked.methodSection checked.represented
  exact (Morphism.ext (funext fun _ => rfl)).trans
    ((congrArg before.thenMap (forward_over target face checked registered)).trans
      ((Morphism.ext (funext fun _ => rfl)).trans
        ((congrArg (fun map => map.thenMap (atIndex target face)) original).trans (Morphism.ext (funext fun _ => rfl)))))

def rule := SignatureNativeGuardResolutionEndpoints.rule site.parameter face (roof target face checked registered)
  target.index (roof_over target face checked registered)

theorem rule_reads :
    (nameGuard site.parameter face (roof target face checked registered).resolution).thenMap
        (rule target face checked registered).boundary = (roof target face checked registered).read :=
  SignatureNativeGuardResolutionEndpoints.boundary_reads site.parameter face (roof target face checked registered)
    target.index (roof_over target face checked registered)

def register : Option (Registered (motion := motion) target face checked) := by
  classical
  exact if family : resultFamily checked = expected target face then
    if paths : HEq (resultMotion checked) (expectedMotion (motion := motion) target face) then
      if converts : host.identity.converts (originalCode face checked) target.code.name then
        some ⟨family, paths, converts⟩
      else none
    else none
  else none

theorem register_replays : register (motion := motion) target face checked = some registered := by
  classical
  simp only [register, dite_eq_left registered.family, dite_eq_left registered.paths, dite_eq_left registered.converts]

theorem register_exact : (register (motion := motion) target face checked).isSome ↔
    Nonempty (Registered (motion := motion) target face checked) := by
  constructor
  · intro found
    obtain ⟨value, _⟩ := Option.isSome_iff_exists.mp found
    exact ⟨value⟩
  · rintro ⟨value⟩
    rw [register_replays target face checked value]
    rfl

/-- Compose the original written J reader at the reached face with the
    declared boundary check, preserving the whole accepted computation. -/
def compile (source : Option (Checked (first := first) (motive := motive) (source := method) (last := last) (proof := proof) type)) :
    Option (Σ found : Checked (first := first) (motive := motive) (source := method) (last := last) (proof := proof) type,
      Registered (motion := motion) target face found) :=
  source.bind fun found => (register target face found).map fun boundary => ⟨found, boundary⟩

theorem compile_replays {source : Option (Checked (first := first) (motive := motive)
    (source := method) (last := last) (proof := proof) type)} (accepted : source = some checked) :
    compile (motion := motion) target face source = some ⟨checked, registered⟩ := by
  simp only [compile, accepted, Option.bind_some, register_replays target face checked registered, Option.map_some]

variable (X : P.models.Obj)

private theorem forward_observes : ((forward target face checked registered).map X).thenMap
      (Russell.classifyTotal (entry.family X)).value = (Russell.classifyTotal ((resultFamily checked).family X)).value :=
  (congrArg ((retag registered.family registered.paths).map X).thenMap
    (ambient_universal (entry.family X) ((expected target face).family X) ((atIndex target face).map X) rfl)).trans
      (retag_observes registered.family registered.paths X)

abbrev selected := (selectedValue type checked.start checked.call checked.motive.1 checked.motive.2
  checked.method checked.methodSection checked.represented X).thenMap ((forward target face checked registered).map X)

theorem selected_evaluates :
    (evaluateLocalized X).map (roof target face checked registered).localizedMap =
      Carrier.graph (selected target face checked registered X) := by
  let evaluator := evaluateLocalized (P := P.paths) X
  let send := forward target face checked registered
  have recognized := evaluates_at_model type checked.start checked.call checked.motive.1 checked.motive.2
    checked.method checked.methodSection checked.represented X
  exact (congrArg evaluator.map (Roof.localized_postcompose checked.evaluate send).symm).trans
    ((evaluator.map_comp checked.evaluate.localizedMap ((includeMaps P.paths).map send)).trans
      (congrArg (fun item => Carrier.thenDo item (Carrier.graph (send.map X))) recognized))

/-- The stored native result gives the original host-converted member
    at the declared guard, on the same generalized cubical probe. -/
theorem selected_observes {member : SignatureSurface.MemberAt target.code.name}
    (named : host.identity.member (kernelMember checked.call.result) = some member) :
    ((onFace site face).chart X).thenMap (observeMember member) =
      (selected target face checked registered X).thenMap (Russell.classifyTotal (entry.family X)).value := by
  have recognized := selected_reads type checked.start checked.call checked.motive.1 checked.motive.2
    checked.method checked.methodSection checked.represented X
  rw [kernel_output] at recognized
  let value := selectedValue type checked.start checked.call checked.motive.1 checked.motive.2
    checked.method checked.methodSection checked.represented X
  exact (congrArg ((onFace site face).chart X).thenMap (observed_conversion host.identity named)).trans
    ((Option.some.inj recognized).trans (congrArg value.thenMap (forward_observes target face checked registered X).symm))

theorem selected_converted : ∃ member : SignatureSurface.MemberAt target.code.name,
    host.identity.member (kernelMember checked.call.result) = some member ∧
    ((onFace site face).chart X).thenMap (observeMember member) =
      (selected target face checked registered X).thenMap (Russell.classifyTotal (entry.family X)).value := by
  obtain ⟨member, found⟩ := (host.identity.member_exists (kernelMember checked.call.result)).mpr registered.converts
  exact ⟨member, found, selected_observes target face checked registered X found⟩

end
end NatCubical.Glue.Sections.SignatureNativeRawDependentMemberJGuardTarget

import CubicalSignatureNativeRawDependentMemberMethod
import CubicalSignatureNativeRawMemberSlotTransport

namespace NatCubical.Glue.Sections.SignatureNativeRawMotiveMethodComparison

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead Endpoint)
open SignatureNativePrefixBasedMotiveSite (opened binder refl chart_reflexivity)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativeRawMemberSlotTransport (MemberRead)
open SignatureNativeRawDependentMemberMethod (methodEndpoint methodPaths prepared_reads)
open SignatureNativePrefixEndpointTotals (Motions projection)
open SignatureNativePrefixCodeLineEndpointSubstitution (includeFamily)
open SignatureNativePrefixResolvedMemberJ (methodAt methodAt_index)
open SignatureKaposiKovacsDisplayedPathOverChange (ambient_universal)
open SignatureNativePrefixCheckedEndpointBoundaries (ValueRead)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths (applyPaths)
open SignatureLexicalChartReindex (observeMember)

universe u

noncomputable section
set_option maxHeartbeats 1300000

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {domain first motive source : RawTerm} (type : CodeRead host site domain) (start : Endpoint type first)
  (chosen : BasedRead host scope (binder type start) motive source) (body : Meaning host (opened type start) motive)
  (stored : MemberRead host site source)

include chosen in
/-- The raw kernel's actual method acceptance identifies the original
    stored member's lexical code with the motive at reflexivity. -/
theorem method_code : stored.sectionRead.value.code = (binder type start).refl.thenMap body.code.name := by
  let value := stored.sectionRead.value
  have accepted := (SignatureSurface.Binding.motive_succeeds host.identity (binder type start) chosen.code chosen.method).mp
    ⟨_, chosen.prepared⟩
  have erases := chosen.methodAt
  rw [value.checked, Option.bind_some, value.erased] at erases
  rw [← Option.some.inj erases] at accepted
  exact (host.identity.sound accepted).trans (congrArg (fun next => (binder type start).refl.thenMap next.name)
    (Option.some.inj (chosen.codeAt.symm.trans body.checked)))

private theorem stored_name (X : P.models.Obj) :
    (stored.type.endpoint.family X).classify = (site.chart X).thenMap stored.sectionRead.value.code := by
  let value := stored.sectionRead.value
  let family := stored.type.endpoint.family X
  apply Map.equal_of_apply_eq
  intro d probe
  let native := (value.native.map X).apply probe
  let point := (site.chart X).apply probe
  let lexical := value.member.term.name.apply point
  have indexed : family.family.projection.apply native = probe :=
    congrArg (fun map => (map.map X).apply probe) stored.sectionRead.sectionAt
  have seen := congrArg (fun map => Russell.decoded.projection.apply (map.apply probe)) (value.observes X)
  exact (congrArg family.classify.apply indexed.symm).trans
    (((Russell.classifyTotal family).over native).symm.trans
      (seen.symm.trans (((Russell.decoded.reindexFamilyMap value.code).over lexical).trans
        (congrArg value.code.apply (value.member.atParameter point)))))

include chosen in
/-- The method's stored and reflexively specialized fibrant families
    agree at each model, including their actual Kan operations. -/
theorem method_family (X : P.models.Obj) :
    stored.type.endpoint.family X = (methodEndpoint type start body).family X := by
  have recognized : (stored.type.endpoint.family X).classify =
      (site.chart X).thenMap ((binder type start).refl.thenMap body.code.name) :=
    (stored_name stored X).trans (congrArg (site.chart X).thenMap (method_code type start chosen body stored))
  have pulled : (methodEndpoint type start body).family X =
      Russell.decodeFibrant ((site.chart X).thenMap ((binder type start).refl.thenMap body.code.name)) := by
    change (body.endpoint.family X).reindex ((refl type start).map X) = _
    refine (congrArg (fun family => family.reindex ((refl type start).map X)) (body.decodes X)).trans ?_
    exact (Russell.decodeFibrant_reindex _ _).trans
      (congrArg Russell.decodeFibrant (congrArg (fun map => map.thenMap body.code.name) (chart_reflexivity type start X)))
  exact (Russell.decodeFibrant_classify _).symm.trans ((congrArg Russell.decodeFibrant recognized).trans pulled.symm)

private def retag {A : Context.{u}} {before after : Fibrant.{u+1,u} A} (same : before = after) :
    Map before.family.total after.family.total := same ▸ Map.identityMap before.family.total

private theorem retag_base {A : Context.{u}} {before after : Fibrant.{u+1,u} A} (same : before = after) :
    (retag same).thenMap after.family.projection = before.family.projection := by
  cases same
  rfl

private theorem retag_name {A : Context.{u}} {before after : Fibrant.{u+1,u} A} (same : before = after) :
    (retag same).thenMap (Russell.classifyTotal after).value = (Russell.classifyTotal before).value := by
  cases same
  rfl

variable (X : P.models.Obj)

/-- Move the stored method in the identified fibrant family at a model,
    then retain the original argument via the reflexivity inclusion. -/
def method_value : Map (site.input.space X) (body.endpoint.family X).family.total :=
  ((stored.sectionRead.value.native.map X).thenMap (retag (method_family type start chosen body stored X))).thenMap
    (includeFamily body.endpoint (refl type start) X).value

/-- The stored member is exactly the method used by the original
    kernel on every generalized cubical probe, including the payload. -/
theorem method_value_exact : method_value type start chosen body stored X = methodAt type start chosen body X := by
  let prior := stored.sectionRead.value
  let pulled := methodEndpoint type start body
  let same := method_family type start chosen body stored X
  let compare := retag same
  let includeValue := includeFamily body.endpoint (refl type start) X
  let native := prior.native.map X
  have pulledName : includeValue.value.thenMap (Russell.classifyTotal (body.endpoint.family X)).value =
      (Russell.classifyTotal (pulled.family X)).value :=
    ambient_universal (body.endpoint.family X) (pulled.family X) ((refl type start).map X) rfl
  have named : (method_value type start chosen body stored X).thenMap (Russell.classifyTotal (body.endpoint.family X)).value =
      (methodAt type start chosen body X).thenMap (Russell.classifyTotal (body.endpoint.family X)).value :=
    (congrArg (native.thenMap compare).thenMap pulledName).trans
      ((congrArg native.thenMap (retag_name same)).trans
        ((prior.observes X).symm.trans (prepared_reads type start chosen body prior X).symm))
  apply Map.equal_of_apply_eq
  intro d point
  apply (Russell.classifyLift (body.endpoint.family X)).ext
  · exact (includeValue.over (compare.apply (native.apply point))).trans
      ((congrArg ((refl type start).map X).apply ((congrArg (fun map => map.apply (native.apply point)) (retag_base same)).trans
        (congrArg (fun map => (map.map X).apply point) stored.sectionRead.sectionAt))).trans
        (congrArg (fun map => map.apply point) (methodAt_index type start chosen body X)).symm)
  · exact congrArg (fun map => map.apply point) named

section WholeSection

private abbrev specializedMap (X : P.models.Obj) := (stored.sectionRead.value.native.map X).thenMap
  (retag (method_family type start chosen body stored X))

private theorem specialized_index (X : P.models.Obj) :
    (specializedMap type start chosen body stored X).thenMap ((methodEndpoint type start body).family X).family.projection =
      Map.identityMap (site.input.space X) :=
  (congrArg (stored.sectionRead.value.native.map X).thenMap (retag_base (method_family type start chosen body stored X))).trans
    (congrArg (fun move => move.map X) stored.sectionRead.sectionAt)

variable (motion : Motions body.endpoint)

private abbrev specialized := methodEndpoint type start body
private abbrev specializedPaths := methodPaths type start body motion

/-- Only the two universal observations of the actual stored section
    need to agree. No equality of actions on other fibre values is used. -/
structure ObservationAlignment : Prop where
  arrow : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y),
    ((specializedMap type start chosen body stored X).thenMap ((specialized type start body).change f).value).thenMap
        (Russell.classifyTotal ((specialized type start body).family Y)).value =
      ((site.input.change f).thenMap (specializedMap type start chosen body stored Y)).thenMap
        (Russell.classifyTotal ((specialized type start body).family Y)).value
  whole : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y),
    ((specializedMap type start chosen body stored (P.paths f).apex).thenMap ((specializedPaths type start body motion).value f)).thenMap
        (applyPaths (Russell.classifyTotal ((specialized type start body).family Y)).value) =
      ((site.input.motion f).thenMap (applyPaths (specializedMap type start chosen body stored Y))).thenMap
        (applyPaths (Russell.classifyTotal ((specialized type start body).family Y)).value)

private theorem arrow_index {X Y : P.models.Obj} (f : P.models.Hom X Y) :
    ((specializedMap type start chosen body stored X).thenMap ((specialized type start body).change f).value).thenMap
        ((specialized type start body).family Y).family.projection =
      ((site.input.change f).thenMap (specializedMap type start chosen body stored Y)).thenMap
        ((specialized type start body).family Y).family.projection := by
  apply Map.equal_of_apply_eq
  intro d probe
  let family := specialized type start body
  let localMap := specializedMap type start chosen body stored
  exact ((family.change f).over ((localMap X).apply probe)).trans
    ((congrArg (site.input.change f).apply
      (congrArg (fun map => map.apply probe) (specialized_index type start chosen body stored X))).trans
      (congrArg (fun map => map.apply ((site.input.change f).apply probe))
        (specialized_index type start chosen body stored Y)).symm)

private theorem whole_index {X Y : P.models.Obj} (f : P.models.Hom X Y) :
    ((specializedMap type start chosen body stored (P.paths f).apex).thenMap ((specializedPaths type start body motion).value f)).thenMap
        (applyPaths ((specialized type start body).family Y).family.projection) =
      ((site.input.motion f).thenMap (applyPaths (specializedMap type start chosen body stored Y))).thenMap
        (applyPaths ((specialized type start body).family Y).family.projection) := by
  apply Map.equal_of_apply_eq
  intro d probe
  let localMap := specializedMap type start chosen body stored
  let here := (P.paths f).apex
  exact (congrArg (fun map => map.apply ((localMap here).apply probe)) ((specializedPaths type start body motion).projects f)).trans
    ((congrArg (site.input.motion f).apply
      (congrArg (fun map => map.apply probe) (specialized_index type start chosen body stored here))).trans
      (congrArg (fun map => map.apply ((site.input.motion f).apply probe))
        (specialized_index type start chosen body stored Y)).symm)

variable (aligned : ObservationAlignment type start chosen body stored motion)

private def specializedSection : Morphism site.input
    (SignatureNativePrefixEndpointTotals.total (specialized type start body) (specializedPaths type start body motion)) where
  map := specializedMap type start chosen body stored
  natural {X Y} f := by
    apply Map.equal_of_apply_eq
    intro d probe
    apply (Russell.classifyLift ((specialized type start body).family Y)).ext
    · exact congrArg (fun map => map.apply probe) (arrow_index type start chosen body stored f)
    · exact congrArg (fun map => map.apply probe) (aligned.arrow f)
  preserves {_ Y} f := by
    apply Map.equal_of_apply_eq
    intro d probe
    apply (Russell.classifyLift ((specialized type start body).family Y)).ext
    · exact congrArg (fun map => map.apply probe) (whole_index type start chosen body stored motion f)
    · exact congrArg (fun map => map.apply probe) (aligned.whole f)

/-- These two observations characterize when the existing transported
    method maps form a strict section of the actual motive. -/
theorem observationAlignment_iff : ObservationAlignment type start chosen body stored motion ↔
    ∃ sectionMap : Morphism site.input (SignatureNativePrefixEndpointTotals.total (specialized type start body)
      (specializedPaths type start body motion)),
      ∀ X, sectionMap.map X = specializedMap type start chosen body stored X := by
  constructor
  · intro aligned
    exact ⟨specializedSection type start chosen body stored motion aligned, fun _ => rfl⟩
  · rintro ⟨sectionMap, agrees⟩
    constructor
    · intro X Y f
      rw [← agrees X, ← agrees Y]
      exact congrArg (fun map => map.thenMap (Russell.classifyTotal ((specialized type start body).family Y)).value)
        (sectionMap.natural f)
    · intro X Y f
      rw [← agrees (P.paths f).apex, ← agrees Y]
      exact congrArg (fun map => map.thenMap (applyPaths (Russell.classifyTotal ((specialized type start body).family Y)).value))
        (sectionMap.preserves f)

/-- Recover a strict method for the actual dependent motive whenever
    its stored observations pass the arrow and whole-path tests. -/
def readAtReflexivity : {read : ValueRead (specializedPaths type start body motion) host site source //
    read.index = Morphism.id site.input} := by
  let read := stored.sectionRead.value
  let transported : ValueRead (specializedPaths type start body motion) host site source :=
    ⟨read.lexical, read.checked, read.code, read.member, read.erased, specializedSection type start chosen body stored motion aligned,
      fun X => (read.observes X).trans
        (congrArg (read.native.map X).thenMap (retag_name (method_family type start chosen body stored X)).symm)⟩
  exact ⟨transported, Morphism.ext (funext (specialized_index type start chosen body stored))⟩

def checkAtReflexivity : Option {read : ValueRead (specializedPaths type start body motion) host site source //
    read.index = Morphism.id site.input} := by
  classical
  exact if aligned : ObservationAlignment type start chosen body stored motion then
    some (readAtReflexivity type start chosen body stored motion aligned)
  else none

theorem checkAtReflexivity_replays : checkAtReflexivity type start chosen body stored motion =
    some (readAtReflexivity type start chosen body stored motion aligned) := by
  classical
  simp only [checkAtReflexivity, dite_eq_left aligned]

theorem checkAtReflexivity_exact : (checkAtReflexivity type start chosen body stored motion).isSome ↔
    ObservationAlignment type start chosen body stored motion := by
  classical
  simp only [checkAtReflexivity]
  split <;> simp_all

/-- When each specialized fibre determines its cube from the base, an
    accepted source method inherits strict compatibility automatically. -/
theorem observationAlignment_of_thin
    (thin : ∀ (X : P.models.Obj) (d : Nat),
      Function.Injective (((specialized type start body).family X).family.projection.apply (d := d))) :
    ObservationAlignment type start chosen body stored motion where
  arrow {_ Y} f := Map.equal_of_apply_eq fun {d} probe =>
    congrArg (Russell.classifyTotal ((specialized type start body).family Y)).value.apply
      (thin Y d (congrArg (fun map => map.apply probe) (arrow_index type start chosen body stored f)))
  whole {_ Y} f := Map.equal_of_apply_eq fun {d} probe =>
    congrArg (Russell.classifyTotal ((specialized type start body).family Y)).value.apply
      (thin Y (d + 1) (congrArg (fun map => map.apply probe) (whole_index type start chosen body stored motion f)))

end WholeSection

end
end NatCubical.Glue.Sections.SignatureNativeRawMotiveMethodComparison

import CubicalSignatureNativeSequentialArgumentSpine
import CubicalSignatureNativePrefixDecodedMemberSites
import CubicalSignatureNativeInstalledDecodedSpines

namespace NatCubical.Glue.Sections.SignatureNativeUniformPayloadRechart

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixEndpointTotals (Motions total projection)
open SignatureNativePrefixDecodedMemberSites (includeTotal includeTotal_over)
open SignatureNativePrefixSharedResolutions (Resolution)
open SignatureNativeResolutionLocalization (Roof)
open SignatureNativeCommonArgumentSpine (LocalPayload checkMorphism checkMorphism_map rechartLocal
  rechartLocal_section rechartLocal_observes)
open SignatureNativeLocalizedPointSelection (Selection)
open SignatureNativeSequentialArgumentSpine (Refinement)
open SignatureKaposiKovacsDisplayedPathOverChange (ambient_universal)
open SignatureNativeCodeLineGeometry (classify_reindex)
open SignatureNativeInstalledDecodedSpines (LexicalMember lexicalMember lexicalMember_replays)
open SignatureLexicalChartReindex (observeMember)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths (applyPaths)

universe u

noncomputable section
set_option maxHeartbeats 1600000

variable {B : Context.{u}} {P : Prefix B} {A D : Shape P.paths}

abbrev observation {T : Shape P.paths} (value : LocalPayload T) (X : P.models.Obj) :=
  (value.value.map X).thenMap (Russell.classifyTotal (value.family.family X)).value

private theorem include_observes {R : Shape P.paths} (target : Endpoint D) (motion : Motions target)
    (along : Morphism R D) (X : P.models.Obj) :
    ((includeTotal target motion along).map X).thenMap (Russell.classifyTotal (target.family X)).value =
      (Russell.classifyTotal ((reindex target along).family X)).value :=
  ambient_universal (target.family X) ((reindex target along).family X) (along.map X) rfl

section Descending

variable (resolved : Resolution A)

private theorem cancel {X : P.models.Obj} {T : Context.{u}} {first next : Map (A.space X) T}
    (same : (resolved.toArgument.map X).thenMap first = (resolved.toArgument.map X).thenMap next) : first = next := by
  apply Map.equal_of_apply_eq
  intro d point
  let fibre := (resolved.uniform X).contractedFibres
  let lift := fibre.centre.apply point
  exact (congrArg first.apply (fibre.sectionAt point).symm).trans
    ((congrArg (fun map => map.apply lift) same).trans (congrArg next.apply (fibre.sectionAt point)))

variable (maps : ∀ X, Map (A.space X) (D.space X))

/-- A uniform resolution reflects both shape-morphism laws for a family
of maps already prescribed over its original argument. -/
def descend (value : Morphism resolved.arity D)
    (reads : ∀ X, value.map X = (resolved.toArgument.map X).thenMap (maps X)) : Morphism A D where
  map := maps
  natural {X Y} f := cancel resolved (X := X) (by
    calc
      _ = (value.map X).thenMap (D.change f) := congrArg (fun map => map.thenMap (D.change f)) (reads X).symm
      _ = (resolved.arity.change f).thenMap (value.map Y) := value.natural f
      _ = ((resolved.arity.change f).thenMap (resolved.toArgument.map Y)).thenMap (maps Y) :=
        congrArg (resolved.arity.change f).thenMap (reads Y)
      _ = _ := congrArg (fun map => map.thenMap (maps Y)) (resolved.toArgument.natural f).symm)
  preserves {_ Y} f := cancel resolved (X := (P.paths f).apex) (by
    calc
      _ = (value.map (P.paths f).apex).thenMap (D.motion f) :=
        congrArg (fun map => map.thenMap (D.motion f)) (reads (P.paths f).apex).symm
      _ = (resolved.arity.motion f).thenMap (applyPaths (value.map Y)) := value.preserves f
      _ = ((resolved.arity.motion f).thenMap (applyPaths (resolved.toArgument.map Y))).thenMap (applyPaths (maps Y)) :=
        congrArg (fun map => (resolved.arity.motion f).thenMap (applyPaths map)) (reads Y)
      _ = _ := congrArg (fun map => map.thenMap (applyPaths (maps Y))) (resolved.toArgument.preserves f).symm)

private theorem check_exact {T U : Shape P.paths} (value : Morphism T U) : checkMorphism value.map = some value := by
  classical
  unfold checkMorphism
  rw [dite_eq_left ⟨value.natural, value.preserves⟩]

theorem strict_iff :
    (checkMorphism (source := resolved.arity) (target := D)
      (fun X => (resolved.toArgument.map X).thenMap (maps X))).isSome ↔
    (checkMorphism (source := A) (target := D) maps).isSome := by
  rw [Option.isSome_iff_exists, Option.isSome_iff_exists]
  constructor
  · rintro ⟨value, found⟩
    let strict := descend resolved maps value (congrFun (checkMorphism_map found))
    exact ⟨strict, check_exact strict⟩
  · rintro ⟨value, found⟩
    let strict := resolved.toArgument.thenMap value
    have mapsRead : strict.map = fun X => (resolved.toArgument.map X).thenMap (maps X) :=
      funext fun X => congrArg (resolved.toArgument.map X).thenMap (congrFun (checkMorphism_map found) X)
    exact ⟨strict, (congrArg checkMorphism mapsRead).symm.trans (check_exact strict)⟩

end Descending

section ExactRechart

variable (argument : LocalPayload A) (target : Endpoint A) (motion : Motions target)

private def castValue (X : P.models.Obj) {family : Fibrant.{u+1,u} (A.space X)} (same : argument.family.family X = family) :
    Map (A.space X) family.family.total :=
  (argument.value.map X).thenMap (same ▸ Map.identityMap _)

private theorem castValue_over (X : P.models.Obj) {family : Fibrant.{u+1,u} (A.space X)} (same : argument.family.family X = family) :
    (castValue argument X same).thenMap family.family.projection = Map.identityMap _ := by
  cases same
  exact congrArg (fun (map : Morphism A A) => map.map X) argument.over

private theorem castValue_observes (X : P.models.Obj) {family : Fibrant.{u+1,u} (A.space X)} (same : argument.family.family X = family) :
    (castValue argument X same).thenMap (Russell.classifyTotal family).value = observation argument X := by
  cases same
  rfl

private theorem rechart_eq (agrees : ∀ X, argument.family.family X = target.family X) :
    rechartLocal argument target motion = checkMorphism (source := A) (target := total target motion)
      (fun X => castValue argument X (agrees X)) := by
  classical
  unfold rechartLocal
  rw [dite_eq_left agrees]
  rfl

private theorem rechart_families {value : Morphism A (total target motion)}
    (found : rechartLocal argument target motion = some value) :
    ∀ X, argument.family.family X = target.family X := by
  unfold rechartLocal at found
  split at found
  · assumption
  · cases found

private theorem complete_rechart (agrees : ∀ X, argument.family.family X = target.family X)
    (value : Morphism A (total target motion))
    (over : value.thenMap (projection target motion) = Morphism.id A)
    (reads : ∀ X, (value.map X).thenMap (Russell.classifyTotal (target.family X)).value = observation argument X) :
    rechartLocal argument target motion = some value := by
  have mapsMatch : value.map = fun X => castValue argument X (agrees X) := by
    funext X
    apply Map.equal_of_apply_eq
    intro d point
    apply (Russell.classifyLift (target.family X)).ext
    · exact (congrArg (fun map => (map.map X).apply point) over).trans
        (congrArg (fun map => map.apply point) (castValue_over argument X (agrees X))).symm
    · exact congrArg (fun map => map.apply point) ((reads X).trans (castValue_observes argument X (agrees X)).symm)
  rw [rechart_eq argument target motion agrees, ← mapsMatch]
  exact check_exact value

variable (resolved : Resolution A)

private abbrev pullArgument := argument.pull resolved.toArgument
private abbrev pullTarget := reindex target resolved.toArgument
private abbrev pullMotion := reindexMotions target resolved.toArgument motion

/-- Transporting an exact rechart along a uniform resolution reflects
success, including the whole model-motion check. A new resolved value can
still be recharted when its selected kernel observation agrees. -/
theorem pull_rechart_exact :
    (rechartLocal (pullArgument argument resolved) (pullTarget target resolved) (pullMotion target motion resolved)).isSome ↔
      (rechartLocal argument target motion).isSome := by
  rw [Option.isSome_iff_exists, Option.isSome_iff_exists]
  constructor
  · rintro ⟨value, found⟩
    have pullsAgree := rechart_families _ _ _ found
    have agrees (X : P.models.Obj) : argument.family.family X = target.family X := by
      have names := (classify_reindex (argument.family.family X) (resolved.toArgument.map X)).symm.trans
        ((congrArg Fibrant.classify (pullsAgree X)).trans (classify_reindex (target.family X) (resolved.toArgument.map X)))
      exact (Russell.decodeFibrant_classify _).symm.trans
        ((congrArg Russell.decodeFibrant (cancel resolved names)).trans (Russell.decodeFibrant_classify _))
    let read := value.thenMap (includeTotal target motion resolved.toArgument)
    have readAt : read.thenMap (projection target motion) = resolved.toArgument :=
      (congrArg value.thenMap (includeTotal_over target motion resolved.toArgument)).trans
        (congrArg (fun map => map.thenMap resolved.toArgument) (rechartLocal_section _ found))
    have readObserves (X : P.models.Obj) : (read.map X).thenMap (Russell.classifyTotal (target.family X)).value =
        (resolved.toArgument.map X).thenMap (observation argument X) :=
      (congrArg (value.map X).thenMap (include_observes target motion resolved.toArgument X)).trans
        ((rechartLocal_observes _ found X).trans (argument.pull_observes resolved.toArgument X))
    have factors (X : P.models.Obj) : read.map X =
        (resolved.toArgument.map X).thenMap (castValue argument X (agrees X)) := by
      apply Map.equal_of_apply_eq
      intro d point
      apply (Russell.classifyLift (target.family X)).ext
      · exact (congrArg (fun map => (map.map X).apply point) readAt).trans
          (congrArg (fun map => map.apply ((resolved.toArgument.map X).apply point))
            (castValue_over argument X (agrees X))).symm
      · exact congrArg (fun map => map.apply point) ((readObserves X).trans
          (congrArg (resolved.toArgument.map X).thenMap (castValue_observes argument X (agrees X))).symm)
    let original := descend resolved (fun X => castValue argument X (agrees X)) read factors
    exact ⟨original, (rechart_eq argument target motion agrees).trans (check_exact original)⟩
  · rintro ⟨value, found⟩
    let pulled := (⟨target, motion, value, rechartLocal_section argument found⟩ : LocalPayload A).pull resolved.toArgument
    refine ⟨pulled.value, complete_rechart _ _ _ (fun X => ?_) pulled.value pulled.over (fun X => ?_)⟩
    · exact congrArg (fun family => Fibrant.reindex family (resolved.toArgument.map X)) (rechart_families _ _ _ found X)
    · have reads := LocalPayload.pull_observes (⟨target, motion, value, rechartLocal_section argument found⟩ : LocalPayload A)
        resolved.toArgument X
      exact reads.trans ((congrArg (resolved.toArgument.map X).thenMap (rechartLocal_observes argument found X)).trans
        (argument.pull_observes resolved.toArgument X).symm)

end ExactRechart

section Rechart

variable {scope : Scope.{u}} {site : Site P.paths scope}
  {prior : Selection site} (next : Refinement prior) (index : Morphism prior.resolution.arity D)
  (target : Endpoint D) (motion : Motions target)

private abbrev through := next.resolution.toArgument.thenMap index

abbrev targetDisplay := reindex target (through next index)
abbrev targetMotion := reindexMotions target (through next index) motion

/-- The later section is strict on its actual resolution. Only its
selected observation is prescribed by the original kernel read. -/
structure Read (named : ∀ X, Map (site.input.space X) Russell.decoded.total) where
  value : Morphism next.resolution.arity (total (targetDisplay next index target) (targetMotion next index target motion))
  over : value.thenMap (projection (targetDisplay next index target) (targetMotion next index target motion)) = Morphism.id _
  observes : ∀ X, (next.select X).thenMap ((value.map X).thenMap
    (Russell.classifyTotal ((targetDisplay next index target).family X)).value) = named X

variable {next index target motion} {named : ∀ X, Map (site.input.space X) Russell.decoded.total}

namespace Read

variable (checked : Read next index target motion named)

def payload : LocalPayload next.resolution.arity := ⟨_, _, checked.value, checked.over⟩

theorem atTarget : checked.payload.family = targetDisplay next index target := rfl

theorem atMotion : HEq checked.payload.motion (targetMotion next index target motion) := HEq.rfl

/-- Reinsert the section into the target's original total and retain
the actual composed denominator of the previous and next choices. -/
def roof : Roof site.input (total target motion) :=
  ⟨next.selection.resolution, checked.value.thenMap (includeTotal target motion (through next index))⟩

theorem roof_over : checked.roof.read.thenMap (projection target motion) = through next index :=
  (congrArg checked.value.thenMap (includeTotal_over target motion (through next index))).trans
    (congrArg (fun map => map.thenMap (through next index)) checked.over)

theorem roof_observes (X : P.models.Obj) : (next.select X).thenMap
    ((checked.roof.read.map X).thenMap (Russell.classifyTotal (target.family X)).value) = named X :=
  (congrArg (fun map => (next.select X).thenMap ((checked.value.map X).thenMap map))
    (include_observes target motion (through next index) X)).trans (checked.observes X)

end Read

def ofRecharted (value : LocalPayload next.resolution.arity)
    {read : Morphism next.resolution.arity (total (targetDisplay next index target) (targetMotion next index target motion))}
    (found : rechartLocal value (targetDisplay next index target) (targetMotion next index target motion) = some read)
    (observes : ∀ X, (next.select X).thenMap (observation value X) = named X) : Read next index target motion named where
  value := read
  over := rechartLocal_section value found
  observes X := (congrArg (next.select X).thenMap (rechartLocal_observes value found X)).trans (observes X)

variable (next index target motion named)

/-- Rechart the actual later value and check the exact original selected
observation on the composed uniform resolution. -/
def read (value : LocalPayload next.resolution.arity) : Option (Read next index target motion named) := by
  classical
  exact (rechartLocal value (targetDisplay next index target) (targetMotion next index target motion)).attach.bind fun chart =>
    if observes : ∀ X, (next.select X).thenMap (observation value X) = named X then
      some (ofRecharted value chart.property observes)
    else none

theorem read_replays (value : LocalPayload next.resolution.arity)
    {charted : Morphism next.resolution.arity (total (targetDisplay next index target) (targetMotion next index target motion))}
    (found : rechartLocal value (targetDisplay next index target) (targetMotion next index target motion) = some charted)
    (observes : ∀ X, (next.select X).thenMap (observation value X) = named X) :
    read next index target motion named value = some (ofRecharted value found observes) := by
  classical
  simp only [read, Option.attach_eq_some _ ⟨charted, found⟩, Option.bind_some, dite_eq_left observes]

/-- Pulling an already consumed section preserves its original selected
observation through any later refinement and rechart. -/
theorem read_previous_replays (previous : LocalPayload prior.resolution.arity)
    {charted : Morphism next.resolution.arity (total (targetDisplay next index target) (targetMotion next index target motion))}
    (found : rechartLocal (next.pullLocalPayload previous) (targetDisplay next index target)
      (targetMotion next index target motion) = some charted)
    (observes : ∀ X, (prior.select X).thenMap (observation previous X) = named X) :
    read next index target motion named (next.pullLocalPayload previous) = some (ofRecharted
      (next.pullLocalPayload previous) found fun X => (next.pullLocalPayload_reads previous X).trans (observes X)) :=
  read_replays next index target motion named _ found fun X => (next.pullLocalPayload_reads previous X).trans (observes X)

variable {host : Host.{u}} {source : RawTerm}

abbrev lexicalObservation (lexical : LexicalMember host scope source) (X : P.models.Obj) :=
  (site.chart X).thenMap (observeMember lexical.member)

/-- Read an actual written and checked member on the successive uniform
resolution, retaining the inferred member and its complete lexical value. -/
def readMember (host : Host.{u}) (source : RawTerm) (value : LocalPayload next.resolution.arity) :
    Option ((lexical : LexicalMember host scope source) × Read next index target motion (lexicalObservation (site := site) lexical)) :=
  (lexicalMember host scope source).bind fun lexical =>
    (read next index target motion (lexicalObservation lexical) value).map (⟨lexical, ·⟩)

theorem readMember_replays (value : LocalPayload next.resolution.arity) (lexical : LexicalMember host scope source)
    {charted : Morphism next.resolution.arity (total (targetDisplay next index target) (targetMotion next index target motion))}
    (found : rechartLocal value (targetDisplay next index target) (targetMotion next index target motion) = some charted)
    (observes : ∀ X, (next.select X).thenMap (observation value X) = lexicalObservation (site := site) lexical X) :
    readMember next index target motion host source value = some ⟨lexical, ofRecharted value found observes⟩ := by
  rw [readMember, lexicalMember_replays lexical, Option.bind_some,
    read_replays next index target motion (lexicalObservation lexical) value found observes, Option.map_some]

end Rechart

end
end NatCubical.Glue.Sections.SignatureNativeUniformPayloadRechart

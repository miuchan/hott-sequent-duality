import CubicalSignatureNativePrefixResolvedCodeJ
import CubicalSignatureNativeCheckedJLine
import CubicalSignatureNativePrefixCheckedEndpointBoundaries
import CubicalSignatureKaposiKovacsBasedSourceReindex
import CubicalSignatureNativeRecursiveReplayExample

namespace NatCubical.Glue.Sections.SignatureNativePrefixRawCodeElimination

open BoundSides (CubeSub)
open ConstructorIdentityIntegration (NamedLine betaBoundary)
open SignatureIdentityCompiler (Context Binder)
open SignatureLexicalTypeClosure (Value)
open SignatureSurface (Term MemberAt SectionAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead readBased codeBeta_replay)
open SignatureNativePrefixCodeJSource (Elimination readCodeJ)
open SignatureBasedSourceReindex (kernel_output universeRead)
open SignatureKaposiKovacsBasedSourceReindex (codeBeta_inverts)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExternalBindings (externalMap)
open SignatureNativeArityMotionPaths (motion_constant)
open SignatureNativePrefixExpressions (Morphism external)
open SignatureNativePrefixArityLimits (pathShape endpointMorphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixCheckedEndpointBoundaries (ValueRead)
open SignatureKaposiKovacsDisplayedPathOverChange (classify_decoded)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths constant)

universe u

noncomputable section

section Beta

variable {host : Host.{u}} {scope : Scope.{u}} {start motive method : RawTerm}

/-- The original checked source at a universe-code beta root. -/
structure Computation (host : Host.{u}) (scope : Scope.{u}) (start motive method : RawTerm) where
  point : Term scope.total russellUniverse.{u}
  pointAt : RawTerm.code host scope start = some point
  based : BasedRead host scope (.codes point.name) motive method

/-- Recover the actual written point, opened motive and selected prepared
    method. Both readers are the original native readers. -/
def readCodeBeta (host : Host.{u}) (scope : Scope.{u}) (start motive method : RawTerm) :
    Option (Computation host scope start motive method) := do
  let point ← (RawTerm.code host scope start).attach
  let based ← readBased host scope (.codes point.val.name) motive method
  return ⟨point.val, point.property, based⟩

namespace Computation

variable (read : Computation host scope start motive method)

abbrev code := read.based.data.betaCode
abbrev member : MemberAt read.code :=
  cast (congrArg SectionAt read.based.data.betaCode_decodes.symm)
    ⟨⟨read.based.data.computation, .computation read.based.data read.based.body read.based.converted⟩,
      read.based.data.computation_at⟩

abbrev output : Value scope.total := .core (SignatureSurface.Binding.beta read.based.data read.based.body read.based.converted)

theorem checks : RawTerm.elaborate host scope (.codeBeta start motive method) = some read.output :=
  codeBeta_replay read.pointAt read.based

theorem erased : read.output.eraseCore = some (.member read.code read.member) :=
  rfl

theorem replays : readCodeBeta host scope start motive method = some read := by
  unfold readCodeBeta
  rw [Option.attach_eq_some _ ⟨read.point, read.pointAt⟩]
  change (readBased host scope (.codes read.point.name) motive method).bind _ = _
  rw [read.based.replay]
  exact congrArg some (by cases read; rfl)

/-- Keep the whole reversed computation, named in the original Russell
    decoder. Its two signs are the eliminated value and the selected method. -/
def line : NamedLine scope.total Russell.decoded.total :=
  (betaBoundary read.based.data read.based.body read.based.converted).map (universeRead read.based.data.code)

theorem line_face (side : Bool) : read.line.endpoint side =
    (if side then read.based.data.method else
      read.based.data.elimination (SignatureIdentityCompiler.Arguments.reflexivity (.codes read.point.name))).thenMap
        (universeRead read.based.data.code) := by
  cases side <;> rfl

end Computation

theorem codeBeta_exact {value : Value scope.total} :
    RawTerm.elaborate host scope (.codeBeta start motive method) = some value ↔
      ∃ read : Computation host scope start motive method,
        readCodeBeta host scope start motive method = some read ∧ read.output = value := by
  constructor
  · intro accepted
    obtain ⟨point, atPoint, based, output⟩ := codeBeta_inverts host accepted
    let read : Computation host scope start motive method := ⟨point, atPoint, based⟩
    exact ⟨read, read.replays, output.symm⟩
  · rintro ⟨read, _, rfl⟩
    exact read.checks

end Beta

section Fixed

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}

/-- An evaluated original lexical scope that is fixed under model motion. -/
structure FixedChart (site : Site P.paths scope) where
  lexical : Morphism site.input (external P.paths scope.total)
  names : ∀ X, lexical.map X = site.chart X

def fixedFamily (P : Prefix B) (code : Map scope.total russellUniverse.{u}) :
    Endpoint (external P.paths scope.total) where
  family _ := Russell.decodeFibrant code
  change _ := FamilyMap.identityFamily (Russell.decodeFibrant code).family.projection
  map_id _ := rfl
  map_comp _ _ := rfl

def fixedMotion (P : Prefix B) (code : Map scope.total russellUniverse.{u}) : Motions (fixedFamily P code) where
  value _ := constant (Russell.decodeFibrant code).family.total
  projects _ := Map.equal_of_apply_eq fun point =>
    ((Russell.decodeFibrant code).family.projection.natural point CubeSub.weaken).symm
  lower _ := BrownMappingPaths.constant_endpoint _ false
  upper _ := BrownMappingPaths.constant_endpoint _ true
  graph _ := rfl

/-- The original lexical scope itself, viewed as a stationary evaluated
    arity with its actual external parameter projection. -/
def fixedSite (P : Prefix B) (scope : Scope.{u}) : Site P.paths scope where
  input := external P.paths scope.total
  generated := .fixed scope.total
  parameter := externalMap (P := P.paths) scope.parameters
  chart _ := Map.identityMap _
  over _ := rfl

def fixedChart (P : Prefix B) (scope : Scope.{u}) : FixedChart (fixedSite P scope) :=
  ⟨Morphism.id _, fun _ => rfl⟩

variable (chart : FixedChart site)

private def fixedRead {source : RawTerm} (value : Value scope.total)
    (checked : RawTerm.elaborate host scope source = some value)
    {code : Map scope.total russellUniverse.{u}} (member : MemberAt code)
    (erased : value.eraseCore = some (.member code member)) :
    ValueRead (fixedMotion P code) host site source where
  lexical := value
  checked := checked
  code := code
  member := member
  erased := erased
  native := chart.lexical.thenMap (externalMap (P := P.paths) member.term.name)
  observes X := (congrArg (fun map => map.thenMap (SignatureLexicalChartReindex.observeMember member))
    (chart.names X).symm).trans
    (congrArg (fun map => ((chart.lexical.map X).thenMap member.term.name).thenMap map) (classify_decoded code).symm)

private def liftLine {T : Context.{u}} (line : NamedLine scope.total T) :
    Morphism (external P.paths scope.total) (pathShape (external P.paths T)) where
  map _ := ⟨line.value, line.natural⟩
  natural _ := rfl
  preserves _ := (congrArg (⟨line.value, line.natural⟩ : Map scope.total (paths T)).thenMap
    (motion_constant (Map.identityMap T))).trans (Map.equal_of_apply_eq fun point => line.natural point CubeSub.weaken)

def wholeLine {T : Context.{u}} (line : NamedLine scope.total T) :
    Morphism site.input (pathShape (external P.paths T)) :=
  chart.lexical.thenMap (liftLine (P := P) line)

theorem wholeLine_reads {T : Context.{u}} (line : NamedLine scope.total T) (X : P.models.Obj)
    {d : Nat} (point : (site.input.space X).At d) :
    ((wholeLine chart line).map X).apply point = line.value ((site.chart X).apply point) :=
  congrArg (fun map : Map (site.input.space X) scope.total => line.value (map.apply point)) (chart.names X)

theorem wholeLine_face {T : Context.{u}} (line : NamedLine scope.total T) (side : Bool) :
    (wholeLine chart line).thenMap (endpointMorphism (external P.paths T) side) =
      chart.lexical.thenMap (externalMap (P := P.paths) (line.endpoint side)) :=
  Morphism.ext (funext fun X => Map.equal_of_apply_eq fun point => line.end_at ((chart.lexical.map X).apply point) side)

variable {start motive method endpoint proof : RawTerm}

abbrev jCode (found : Elimination host scope start motive method endpoint proof) :=
  SignatureNativeCheckedJLine.Kernel.emittedCode found.fixed.result

abbrev jMember (found : Elimination host scope start motive method endpoint proof) :=
  SignatureNativeCheckedJLine.Kernel.emitted found.fixed.result

theorem jErased (found : Elimination host scope start motive method endpoint proof) :
    found.output.eraseCore = some (.member (jCode found) (jMember found)) := by
  change some found.call.result.output = _
  rw [← found.fixed.same, kernel_output]

/-- The strict read is obtained from the original successful root and its
    exact native member in the evaluated fixed chart. -/
def externalJ (found : Elimination host scope start motive method endpoint proof) :
    ValueRead (fixedMotion P (jCode found)) host site (.codeJ start motive method endpoint proof) :=
  fixedRead chart found.output found.checks (jMember found) (jErased found)

def externalBeta (found : Computation host scope start motive method) :
    ValueRead (fixedMotion P found.code) host site (.codeBeta start motive method) :=
  fixedRead chart found.output found.checks found.member found.erased

abbrev wholeJ (found : Elimination host scope start motive method endpoint proof) :=
  wholeLine chart (SignatureNativeCheckedJLine.Read.ofCode found).line

abbrev wholeBeta (found : Computation host scope start motive method) :=
  wholeLine chart found.line

end Fixed

section Moving

open SignatureNativePrefixBasedCodeMotiveSite (Universe Center CallPath opened refl chart chart_reflexivity actual actual_chart)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixResolvedCodeJ
  (Method motiveTotal resolved jValue jValue_over full readMotive chosen_family selectedAt selectedCall
    selected_observation selected_whole)
open SignatureNativePrefixEndpointTotals (total projection)
open SignatureKaposiKovacsDisplayedPathOverChange (ambient_universal)
open BrownMappingPaths (applyPaths)

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {U : Universe P} {start motive method endpoint proof : RawTerm}
  (found : Elimination host scope start motive method endpoint proof)
  (center : Center host site U start found.first)
  (meaning : Meaning host (opened center) motive) (motion : Motions meaning.endpoint)
  (preparation : Method found center meaning motion) (path : CallPath found center)

private abbrev resolvedShape := resolved found center meaning motion preparation
private abbrev select (X : P.models.Obj) := selectedCall found center meaning motion X preparation path

/-- The objectwise selected original fill is already natural under every
    exterior substitution. To make it a strict evaluated operation, check its
    two additional squares over arbitrary native model morphisms. -/
structure KernelSelection where
  natural : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y),
    (select found center meaning motion preparation path X).thenMap
        ((resolvedShape found center meaning motion preparation).change f) =
      (site.input.change f).thenMap (select found center meaning motion preparation path Y)
  preserves : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y),
    (select found center meaning motion preparation path (P.paths f).apex).thenMap
        ((resolvedShape found center meaning motion preparation).motion f) =
      (site.input.motion f).thenMap (applyPaths (select found center meaning motion preparation path Y))

variable (canSelect : KernelSelection found center meaning motion preparation path)

/-- Name exactly the chosen kernel fill, retaining the actual full motion. -/
def choose : Morphism site.input (resolvedShape found center meaning motion preparation) where
  map := select found center meaning motion preparation path
  natural := canSelect.natural
  preserves := canSelect.preserves

def nativeJ : Morphism site.input (motiveTotal found center meaning motion) :=
  (choose found center meaning motion preparation path canSelect).thenMap
    (jValue found center meaning motion preparation)

def nativeWholeJ : Morphism site.input (pathShape (motiveTotal found center meaning motion)) :=
  (choose found center meaning motion preparation path canSelect).thenMap
    (full found center meaning motion preparation)

theorem nativeJ_index : (nativeJ found center meaning motion preparation path canSelect).thenMap
    (projection meaning.endpoint motion) = actual found center path := by
  refine (congrArg (choose found center meaning motion preparation path canSelect).thenMap
    (jValue_over found center meaning motion preparation)).trans ?_
  apply Morphism.ext
  funext X
  exact SignatureNativePrefixResolvedCodeJ.selectedCall_over found center meaning motion X preparation path

private theorem motive_classifies (X : P.models.Obj) :
    (readMotive found center meaning X).value.thenMap (universeRead found.fixed.premises.data.code) =
      (Russell.classifyTotal (meaning.endpoint.family X)).value :=
  (congrArg (readMotive found center meaning X).value.thenMap
    (classify_decoded found.fixed.premises.data.code).symm).trans
      (ambient_universal _ _ _ (chosen_family found center meaning X))

/-- Read the prepared method from the ordinary recursive child read. An
    exact reflexivity index suffices; the original host preparation then
    determines the whole lexical member in the opened family. -/
def methodOfRead (methodRead : ValueRead motion host site method) (atRefl : methodRead.index = refl center) :
    Method found center meaning motion where
  value := methodRead.native
  over := atRefl
  reads X := by
    let data := found.fixed.premises.data
    have method := Option.bind_eq_some_iff.mpr ⟨methodRead.lexical, methodRead.checked, methodRead.erased⟩
    have exactMethod := Option.some.inj (found.fixed.premises.methodAt.symm.trans method)
    have observed := SignatureNativePrefixMemberJSource.BasedRead.lexical_method_chart found.fixed.premises exactMethod
    apply Map.equal_of_apply_eq
    intro d point
    apply (Russell.classifyLift data.family).ext
    · let native := (methodRead.native.map X).apply point
      have target := congrArg (fun map => (map.map X).apply point) atRefl
      have reflex := congrArg (fun map => map.apply point) (chart_reflexivity center X)
      exact ((readMotive found center meaning X).over native).trans
        ((congrArg (chart center X).apply target).trans
          (reflex.trans (data.method_at ((site.chart X).apply point)).symm))
    · have chartNames := (congrArg ((methodRead.native.map X).thenMap
          (readMotive found center meaning X).value).thenMap (classify_decoded data.code)).trans
        (congrArg (methodRead.native.map X).thenMap (motive_classifies found center meaning X))
      have names := chartNames.trans ((methodRead.observes X).symm.trans
        ((congrArg (site.chart X).thenMap observed).trans
          (congrArg ((site.chart X).thenMap data.method).thenMap (classify_decoded data.code).symm)))
      exact congrArg (fun map => map.apply point) names

/-- The native result is computed by taking the upper face of the selected
    whole fill. The emitted code and term are the original host output. -/
def resolvedJ : ValueRead motion host site (.codeJ start motive method endpoint proof) where
  lexical := found.output
  checked := found.checks
  code := jCode found
  member := jMember found
  erased := jErased found
  native := nativeJ found center meaning motion preparation path canSelect
  observes X := by
    have selected := selected_observation found center meaning motion X preparation path
    rw [← found.fixed.same, kernel_output] at selected
    exact (Option.some.inj selected).trans
      (congrArg ((nativeJ found center meaning motion preparation path canSelect).map X).thenMap
        (motive_classifies found center meaning X))

/-- Project the actual entire chosen filler to its original lexical motive,
    using the exact selected simultaneous proof and endpoint at the call. -/
theorem wholeJ_selected (X : P.models.Obj) {d : Nat} (point : (site.input.space X).At d) :
    (readMotive found center meaning X).value.apply
        (((nativeWholeJ found center meaning motion preparation path canSelect).map X).apply point) =
      found.fixed.premises.data.decoded.motive.filler
        (found.fixed.result.arguments.identity.apply ((site.chart X).apply point)) := by
  let evaluated := ((actual found center path).map X).apply point
  have selected := selected_whole found center meaning motion X preparation evaluated
  have arguments := (congrArg (fun map => map.apply point) (actual_chart found center path X)).trans
    (congrArg (fun args => args.identity.apply ((site.chart X).apply point)) found.selected_arguments.symm)
  exact selected.trans (congrArg found.fixed.premises.data.decoded.motive.filler arguments)

end Moving

section Dispatch

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}

set_option genSizeOf false in
/-- The unmodified host trace at one of the two universe-code elimination roots. -/
inductive Trace (host : Host.{u}) (scope : Scope.{u}) : RawTerm → Type (u+2) where
  | j {start motive method endpoint proof : RawTerm} : Elimination host scope start motive method endpoint proof →
      Trace host scope (.codeJ start motive method endpoint proof)
  | beta {start motive method : RawTerm} : Computation host scope start motive method →
      Trace host scope (.codeBeta start motive method)

/-- Dispatch by the written root and keep the original selected kernel packet. -/
def read (host : Host.{u}) (scope : Scope.{u}) : (source : RawTerm) → Option (Trace host scope source)
  | .codeJ start motive method endpoint proof => (readCodeJ host scope start motive method endpoint proof).map Trace.j
  | .codeBeta start motive method => (readCodeBeta host scope start motive method).map Trace.beta
  | _ => none

namespace Trace

variable {source : RawTerm}

def code : Trace host scope source → Map scope.total russellUniverse.{u}
  | .j found => jCode found
  | .beta found => found.code

def value : Trace host scope source → Value scope.total
  | .j found => found.output
  | .beta found => found.output

def line : Trace host scope source → NamedLine scope.total Russell.decoded.total
  | .j found => (SignatureNativeCheckedJLine.Read.ofCode found).line
  | .beta found => found.line

theorem checks (trace : Trace host scope source) : RawTerm.elaborate host scope source = some trace.value := by
  cases trace with
  | j found => exact found.checks
  | beta found => exact found.checks

theorem selected (trace : Trace host scope source) : read host scope source = some trace := by
  cases trace with
  | j found => exact congrArg (Option.map Trace.j) found.replays
  | beta found => exact congrArg (Option.map Trace.beta) found.replays

def externalRead (chart : FixedChart site) (trace : Trace host scope source) :
    ValueRead (fixedMotion P trace.code) host site source :=
  match trace with
  | .j found => externalJ chart found
  | .beta found => externalBeta chart found

/-- The same dispatch packet supplies the whole strictly evaluated line. -/
def whole (chart : FixedChart site) (trace : Trace host scope source) :
    Morphism site.input (pathShape (external P.paths Russell.decoded.total)) :=
  wholeLine chart trace.line

end Trace

end Dispatch

section CheckedExample

open SignatureNativeRecursiveReplayExample (finish host result resultCode motive method proof boundary sourceResult)

private abbrev startPrefix := Prefix.native finish.base
private abbrev atCall := fixedSite startPrefix finish
private abbrev evaluate := fixedChart startPrefix finish

private def j : Trace host finish boundary :=
  .j ⟨resultCode, sourceResult, SignatureNativeRecursiveReplayExample.call⟩

private def beta : Trace host finish (.codeBeta result motive method) :=
  .beta ⟨resultCode, sourceResult, SignatureNativeRecursiveReplayExample.based⟩

/-- Both raw entry points recover the previously accepted original native
    packets and evaluate them on an actual model arity. -/
theorem j_replays : read host finish boundary = some j := j.selected

theorem beta_replays : read host finish (.codeBeta result motive method) = some beta := beta.selected

def jReading : ValueRead (fixedMotion startPrefix j.code) host atCall boundary :=
  j.externalRead evaluate

def betaReading :
    ValueRead (fixedMotion startPrefix beta.code) host atCall (.codeBeta result motive method) :=
  beta.externalRead evaluate

end CheckedExample

end
end NatCubical.Glue.Sections.SignatureNativePrefixRawCodeElimination

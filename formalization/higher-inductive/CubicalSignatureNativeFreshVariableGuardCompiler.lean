import CubicalSignatureNativeAcceptedGuardedFreeModels
import CubicalSignatureNativeWrittenApplicationCharts
import CubicalSignatureNativeForwardedBinderChartExample
import CubicalSignatureNativePrefixSignedClockSystems

namespace NatCubical.Glue.Sections.SignatureNativeFreshVariableGuardCompiler

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixCheckedEndpointBoundaries (Target Clause Evidence Available ValueRead)
open SignatureNativePrefixResolutionDescent (Guard)
open SignatureNativePrefixRuleCompilation (guardInclusion)
open SignatureNativeRawGuardedBoundaryFrontend (WrittenFace AtFace FaceResolver checkFace checkFace_replays checkFaces)
open SignatureNativeAcceptedGuardedFreeModels (Accepted written)
open SignatureNativeLexicalCechDescent (Checked)
open SignatureNativeRawValueReads (Realization)
open SignatureNativeWrittenBinderCharts (SiteChart)
open SignatureNativeCompiledAttachmentTower (rawSeed)
open SignatureKaposiKovacsDisplayedReflexiveMethodSource.MethodSource (instDecidableEqRawTerm)

universe u

noncomputable section

attribute [local instance] instDecidableEqRawTerm

variable {B : Context.{u}} {P : Prefix B} {D : Shape P.paths} {entry : Endpoint D} {motion : Motions entry}
  {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope} {declared : RawTerm}
  (target : Target entry host site declared) {slot : Nat}
  (value : ValueRead motion host site (.variable slot)) (atIndex : value.index = target.index)

/-- Restrict the actual whole checked member to the original face.
    Its source lookup and code are retained literally. -/
abbrev restricted (guard : Guard scope.base) : AtFace (motion := motion) target ⟨guard, .variable slot⟩ where
  read := {
    lexical := value.lexical
    checked := value.checked
    code := value.code
    member := value.member
    erased := value.erased
    native := (guardInclusion site.input site.parameter guard).thenMap value.native
    observes X := congrArg ((guardInclusion site.input site.parameter guard).map X).thenMap (value.observes X) }
  index := congrArg (guardInclusion site.input site.parameter guard).thenMap atIndex

def lookup : FaceResolver (motion := motion) target := fun source =>
  if same : source.value = .variable slot then
    some (show AtFace (motion := motion) target source from by
      rcases source with ⟨face, written⟩
      cases same
      exact restricted target value atIndex face)
  else none

private theorem looks_up (guard : Guard scope.base) :
    lookup target value atIndex ⟨guard, .variable slot⟩ = some (restricted target value atIndex guard) := by
  simp only [lookup, ↓reduceDIte]

private def corners (left right : Clause target motion) : Option (Evidence left right) := none

variable (admitted : host.identity.converts value.code target.code.name)

include admitted in
private theorem faces_checked (guards : List (Guard scope.base)) :
    (checkFaces target (lookup target value atIndex) (written slot guards)).isSome := by
  induction guards with
  | nil => rfl
  | cons guard rest already =>
    obtain ⟨tail, tail_eq⟩ := Option.isSome_iff_exists.mp already
    change (checkFaces target (lookup target value atIndex) (⟨guard, .variable slot⟩ :: written slot rest)).isSome
    simp only [checkFaces, looks_up, Option.bind_eq_bind, Option.bind_some,
      checkFace_replays target _ (restricted target value atIndex guard) admitted, tail_eq]
    rfl

include admitted in
/-- Every original face and intersection is accepted for a shared
    unannotated variable whose actual result code passes the host conversion. -/
theorem accepts (guards : List (Guard scope.base)) :
    (SignatureNativeRawGuardedBoundaryFrontend.compile target (lookup target value atIndex) (corners target)
      (written slot guards)).isSome := by
  obtain ⟨found, found_eq⟩ := Option.isSome_iff_exists.mp (faces_checked target value atIndex admitted guards)
  apply (SignatureNativeRawGuardedBoundaryFrontend.compile_exact target (lookup target value atIndex)
    (corners target) (written slot guards)).mpr
  refine ⟨found, found_eq, List.pairwise_iff_getElem.mpr (fun i j before after _ => ?_)⟩
  have spelling (i : Fin found.val.length) : (found.val.get i).written = .variable slot := by
    have read := found.property.get i
    simpa only [written, List.get_eq_getElem, List.getElem_map] using read.2
  exact Or.inl ((spelling ⟨i, before⟩).trans (spelling ⟨j, after⟩).symm)

def accepted (guards : List (Guard scope.base)) : Accepted target (lookup target value atIndex) (corners target) slot guards :=
  let result := Option.isSome_iff_exists.mp (accepts target value atIndex admitted guards)
  ⟨Classical.choose result, Classical.choose_spec result⟩

variable (exactCode : value.code = target.code.name)

private def lexicalChecked {code : Map scope.total russellUniverse.{u}} (same : value.code = code) :
    Checked host scope (.variable slot) code where
  value := value.lexical
  checked := value.checked
  member := same ▸ value.member
  erased := by cases same; exact value.erased

variable (X : P.models.Obj) (arity : SiteChart site target.index (rawSeed (entry := entry) X))
  (interpreted : Realization X value arity.comparison.cells.forward)

/-- Compile the source faces using the single original guard-term
    certificate and the generated arity of its checked site. -/
def checkedRule (guards : List (Guard scope.base)) :=
  (accepted target value atIndex admitted guards).checkedRule (lexicalChecked value exactCode)
    X arity value interpreted

section Forwarded

open SignatureSurface (Term)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsDeclarativeFormations (CodeView code_read_exact)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixTermExpressions (Member)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativeForwardedBinderChartExample (externalRead terminalRead initialChart checkedChart)
open SignatureNativeWrittenBinderCharts (positiveSite externalChart)
open SignatureNativeWrittenApplicationCharts (nativeRead fresh)
open SignatureNativeRawAritySmallSupport (Supported)

variable {codeSlot : Nat} (before : CodeRead host site (.variable codeSlot))
  (domain : Fibrant.{u+1,u} scope.base) {token : Nat} (domainChecked : host.external.type scope.base token = some domain)

private abbrev openedCode := externalRead before domain
private abbrev reached := positiveSite (openedCode before domain)
private abbrev reachedResult := terminalRead before domain

/-- The terminal decoded result is the original shifted written code
    read after opening the actual external and positive binders. -/
def reachedTarget : Target (native P.paths).endpoint host (reached before domain) (.variable (codeSlot+1)) where
  code := (reachedResult before domain).code
  checked := (reachedResult before domain).checked
  index := (reachedResult before domain).index
  names := (reachedResult before domain).agrees

abbrev valueAt := nativeRead (Member.fresh (openedCode before domain))

theorem actual_index : (valueAt before domain).index = (reachedTarget before domain).index := by
  apply Morphism.ext
  funext model
  apply Map.equal_of_apply_eq
  intro d point
  exact (congrArg (fun map => map.apply point.val.2) ((native P.paths).backward_over model)).trans point.property

private theorem view_erased {S : Context.{u}} {actual : Value S} {code : Term S russellUniverse.{u}}
    (view : CodeView actual code) : actual.eraseCore = some (.code code) := by cases view <;> rfl

/-- The shifted result variable and the raw checked guard expression
    have the exact same weakened Russell code. -/
theorem actual_code : (valueAt before domain).code = (reachedTarget before domain).code.name := by
  let code := openedCode before domain
  let openedScope := scope.underExternal domain
  let forget := (Russell.decodeFibrant code.code.name).family.projection
  obtain ⟨actual, found, view⟩ := (code_read_exact host openedScope).mp code.checked
  obtain ⟨moved, erased, named⟩ := Value.eraseCore_weaken_code forget (view_erased view)
  change openedScope.locals[codeSlot]? = some actual at found
  have retained : (openedScope.decoded code.code).locals[codeSlot+1]? = some (actual.weaken forget) := by
    change (openedScope.locals.map (Value.weaken forget))[codeSlot]? = _
    rw [List.getElem?_map, found]
    rfl
  have checked : RawTerm.code host (openedScope.decoded code.code) (.variable (codeSlot+1)) = some moved := by
    change ((openedScope.decoded code.code).locals[codeSlot+1]?).bind Host.asCode = _
    rw [retained]
    unfold Host.asCode
    change ((actual.weaken forget).eraseCore.bind _) = _
    rw [erased]
    rfl
  have unique := Option.some.inj (checked.symm.trans (reachedResult before domain).checked)
  exact named.symm.trans (congrArg Term.name unique)

variable (model : P.models.Obj) (self : host.identity.converts (valueAt before domain).code (valueAt before domain).code)

private abbrev openedChart := externalChart (initialChart before model) domain

abbrev arityAt := (checkedChart before domain domainChecked model).result

private def interpretedAt : Realization model (valueAt before domain)
    (arityAt before domain domainChecked model).comparison.cells.forward :=
  fresh model (openedCode before domain) (openedChart before domain model)

private abbrev acceptedAt (guards : List (Guard (scope.underExternal domain).base)) :=
  accepted (reachedTarget before domain) (valueAt before domain) (actual_index before domain)
    (actual_code before domain ▸ self) guards

/-- The actual fresh variable, the actual checked binder chart, and
    the actual finite face checker yield the indexed source certificate. -/
def constructorAt (guards : List (Guard (scope.underExternal domain).base)) :=
  checkedRule (reachedTarget before domain) (valueAt before domain) (actual_index before domain)
    (actual_code before domain ▸ self) (actual_code before domain) model
    (arityAt before domain domainChecked model) (interpretedAt before domain domainChecked model) guards

/-- The actual opened raw arity uses only fixed external parameters,
    compatibility, and the variable recursive carrier. -/
theorem supportedAt {Support : Type u} (guards : List (Guard (scope.underExternal domain).base)) :
    Supported Support (constructorAt before domain domainChecked model self guards).recipe :=
  ⟨⟨True.intro, True.intro, True.intro⟩, True.intro, True.intro⟩

section Signed

open SignatureNativePathInputRule (Clock)
open SignatureNativeGuardedCellFilling (pullFace)
open SignatureNativePrefixSignedClockSystems (single single_holds)
open SignatureNativePrefixTestArities (Tests)
open RelativeMapHomotopy (endPosition)

variable (time : Map scope.base Clock.{u})

abbrev Label := ULift.{u+1} Bool

/-- Both original guards are checked on the actual clock retained by
    the opened external parameter. -/
def signedGuard (label : Label.{u}) : Guard (scope.underExternal domain).base :=
  pullFace (single label.down) (domain.family.projection.thenMap time)

private abbrev signedGuards (label : Label.{u}) := [signedGuard domain time label]

abbrev signedRules (label : Label.{u}) :=
  constructorAt before domain domainChecked model self (signedGuards domain time label)

def signedFace (label : Label.{u}) : (signedRules before domain domainChecked model self time label).labels :=
  ⟨0, by
    change 0 < (acceptedAt before domain self (signedGuards domain time label)).result.checked.length
    rw [(acceptedAt before domain self (signedGuards domain time label)).result.origins.length]
    change 0 < 1
    decide⟩

theorem signed_original (label : Label.{u}) :
    (((signedRules before domain domainChecked model self time label).presentation.clauses
      (signedFace before domain domainChecked model self time label)).face = signedGuard domain time label) ∧
    (((signedRules before domain domainChecked model self time label).presentation.clauses
      (signedFace before domain domainChecked model self time label)).written = .variable 0) := by
  let result := acceptedAt before domain self (signedGuards domain time label)
  let face := signedFace before domain domainChecked model self time label
  have reads := result.original face
  change (result.clauses face).face = signedGuard domain time label ∧ (result.clauses face).written = .variable 0
  exact reads

theorem signed_active (label : Label.{u}) {d : Nat} (tick : (scope.underExternal domain).base.At d) :
    ((signedRules before domain domainChecked model self time label).presentation.clauses
      (signedFace before domain domainChecked model self time label)).face.Holds tick ↔
      ((domain.family.projection.thenMap time).apply tick).down = endPosition label.down := by
  rw [(signed_original before domain domainChecked model self time label).1]
  exact single_holds label.down ((domain.family.projection.thenMap time).apply tick)

private theorem supportSigned (label : Label.{u}) :
    Supported (ULift.{u} Unit) (signedRules before domain domainChecked model self time label).recipe :=
  supportedAt before domain domainChecked model self (signedGuards domain time label)

/-- The two original signed rules obtained from the actual raw opening
    and its fresh variable have a single marked initial model. -/
def signedInitial (test : Tests.{u}) :=
  SignatureNativeIndexedWrittenFreeModels.initial (signedRules before domain domainChecked model self time)
    (supportSigned before domain domainChecked model self time) test

open SignatureNativePrefixResolutionDescent (enter)
open SignatureNativeIndexedCompiledTower (originalCell)
open SignatureNativeCompiledAttachmentTower (rawInclusion)

/-- At each original signed label the completed attachment reads the
    original checked fresh variable of the accepted raw binder. -/
theorem signedReads (label : Label.{u}) :
    let sources := signedRules before domain domainChecked model self time
    let rules := SignatureNativeIndexedWrittenFreeModels.rules sources
    let free := SignatureNativeIndexedWrittenFreeModels.free sources (supportSigned before domain domainChecked model self time)
    let face := signedFace before domain domainChecked model self time label
    (((enter (sources label).site.parameter (sources label).presentation.cover face).map model).thenMap
      (rawInclusion (rules label) model).val).thenMap ((originalCell rules model label).val.thenMap free.attachment.val) =
      (((sources label).presentation.clauses face).read.native.map model).thenMap free.seed.val :=
  SignatureNativeIndexedWrittenFreeModels.reads_face (signedRules before domain domainChecked model self time)
    (supportSigned before domain domainChecked model self time) label
    (signedFace before domain domainChecked model self time label)

end Signed
end Forwarded
end
end NatCubical.Glue.Sections.SignatureNativeFreshVariableGuardCompiler

import CubicalSignatureNativeIdentityApplicationGuard

namespace NatCubical.Glue.Sections.SignatureNativeNestedRetainedGuard

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureSurface (Term MemberAt)
open SignatureLexicalTypeClosure (Value)
open SignatureNativeBoundaryApplications (Section)
open SignatureNativeIdentityApplicationGuard (identityBody retainedScope function_checked evaluation evaluatedCode evaluatedMember
  evaluated_erase evaluated_code evaluated_observation siteWithFunction retainedCode retainedOperand retainedArity)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixTermExpressions (Member Substitution nativeObservation)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativePrefixCheckedEndpointBoundaries (Target CutChart ValueRead)
open SignatureNativePrefixResolutionDescent (Guard enter)
open SignatureNativePrefixCheckedEndpointBoundaries (cover)
open SignatureNativePrefixRuleCompilation (guardInclusion)
open SignatureNativeCompiledAttachmentTower (rawSeed)
open SignatureNativeWrittenBinderCharts (SiteChart positiveChart nativeCarrierChart)
open SignatureNativeWrittenApplicationCharts (nativeRead fresh)
open SignatureNativeRawValueReads (Realization)
open SignatureNativeIndexedGeneratedTower (GeneratedRule)
open SignatureNativeRawAritySmallSupport (Supported)
open SignatureLargeApplication (decodedArgument decodedArgument_at)
open SignatureKaposiKovacsDisplayedReflexiveMethodSource.MethodSource (instDecidableEqRawTerm)

universe u

noncomputable section

attribute [local instance] instDecidableEqRawTerm

section Lexical

variable {scope : Scope.{u}} (code : Term scope.total russellUniverse.{u})

/-- The actual retained implementation can be applied again to any
    original accepted operand, including another unannotated application. -/
theorem application_checked (host : Host.{u}) {source : RawTerm} {actual : Value scope.total}
    {actualCode : Map scope.total russellUniverse.{u}} {member : MemberAt actualCode} (selected : MemberAt code.name)
    (operandRead : RawTerm.elaborate host (retainedScope code) source = some actual)
    (erased : actual.eraseCore = some (.member actualCode member))
    (converted : host.identity.member member = some selected) :
    RawTerm.elaborate host (retainedScope code) (.positiveApply (.variable 0) source) =
      some (evaluation code selected) := by
  let body := identityBody code
  let function := (body.abstractPositive).value (Map.identityMap _)
  apply (RawTerm.positive_apply_iff host _ _ _ _).mpr
  refine ⟨function, actual, function_checked code host, operandRead, ?_⟩
  exact (Value.positiveApply_product_iff host.identity (Map.identityMap _) code _
    (Term.named body.abstractPositive.name) body.abstractPositive.over actual (evaluation code selected)).mpr
    ⟨_, member, selected, erased, converted, rfl⟩

end Lexical

section NativeRead

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope} {host : Host.{u}} {source : RawTerm}

private abbrev display := native P.paths

/-- Convert a written result in the original packed display into the
    native member expected by the next checked application. -/
def readMember (read : ValueRead (display (P := P)).motions host site source) : Member host site source where
  lexical := read.lexical
  checked := read.checked
  code := read.code
  member := read.member
  erased := read.erased
  native := read.native.thenMap (display (P := P)).unpack
  reads X := by
    have inverse := congrArg (fun move => move.map X) (display (P := P)).unpack_pack
    exact (read.observes X).trans (congrArg (fun map => (read.native.map X).thenMap
      (map.thenMap (Russell.classifyTotal ((display (P := P)).family X)).value)) inverse.symm)

theorem readMember_index (read : ValueRead (display (P := P)).motions host site source) :
    (readMember read).index = read.index :=
  congrArg read.native.thenMap (display (P := P)).unpack_projection

theorem reread_native (read : ValueRead (display (P := P)).motions host site source) :
    (nativeRead (readMember read)).native = read.native := by
  apply Morphism.ext
  funext model
  exact congrArg (read.native.map model).thenMap
    (congrArg (fun move => move.map model) (display (P := P)).unpack_pack)

theorem nativeRead_index (member : Member host site source) : (nativeRead member).index = member.index :=
  Morphism.ext (funext fun X => congrArg (member.native.map X).thenMap ((display (P := P)).backward_over X))

end NativeRead

section Retained

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope} {host : Host.{u}}
  {codeSlot : Nat} (domain : CodeRead host site (.variable codeSlot)) (X : P.models.Obj)
  (arity : SiteChart site domain.index (rawSeed (entry := (display (P := P)).endpoint) X))

private abbrev current := retainedCode domain
private abbrev chart := retainedArity domain X arity

/-- A checked operand keeps the whole original syntax at this site.
    This same certificate is returned by each nested positive cut. -/
structure Operand (source : RawTerm) where
  read : Member host (siteWithFunction domain) source
  code : read.code = domain.code.name
  index : ∀ Y, read.index.map Y = domain.index.map Y
  raw : Realization X (nativeRead read) (chart domain X arity).comparison.cells.forward

namespace Operand

variable {domain X arity} {source : RawTerm}
  (operand : Operand domain X arity source) (self : host.identity.converts domain.code.name domain.code.name)

private abbrev selected : MemberAt domain.code.name := operand.code ▸ operand.read.member

include self in
private theorem converted : host.identity.member operand.read.member = some operand.selected :=
  (host.identity.member_eq_some _ _).mpr ⟨operand.code.symm ▸ self, rfl⟩

include self in
private theorem selectedAt : host.atMember (current domain).code operand.read.lexical = some operand.selected := by
  unfold Host.atMember
  rw [operand.read.erased]
  exact operand.converted self

private abbrev body := nativeRead (Member.fresh (current domain))

include self in
private theorem accepted : RawTerm.elaborate host (retainedScope domain.code) (.positiveApply (.variable 0) source) =
    some (evaluation domain.code operand.selected) :=
  application_checked domain.code host operand.selected operand.read.checked operand.read.erased (operand.converted self)

private def cutChart : CutChart (Substitution.positive (current domain) operand.read (operand.selectedAt self) operand.index)
    (body (domain := domain)) (evaluation domain.code operand.selected) :=
  ⟨evaluatedCode domain.code operand.selected, evaluatedMember domain.code operand.selected,
    evaluated_erase domain.code operand.selected, evaluated_observation domain.code operand.selected⟩

abbrev value := SignatureNativeAcceptedPositiveGuard.value (current domain) operand.read (operand.selectedAt self) operand.index
  (function_checked domain.code host) (body (domain := domain)) (operand.accepted self) (operand.cutChart self)

private def interpreted : Realization X (operand.value self) (chart domain X arity).comparison.cells.forward :=
  SignatureNativeAcceptedPositiveGuard.interpreted (current domain) operand.read (operand.selectedAt self) operand.index
    (function_checked domain.code host) (body (domain := domain)) (operand.accepted self) (operand.cutChart self) X
    (chart domain X arity) operand.raw (fresh X (current domain) (chart domain X arity))

private theorem result_index : (operand.value self).index = (current domain).index := by
  apply Morphism.ext
  funext model
  apply Map.equal_of_apply_eq
  intro d point
  let cut := Substitution.positiveArgument (current domain) operand.read operand.index
  let pair := (cut.map model).apply point
  have represented := congrArg (fun map => map.apply pair.val.2) ((display (P := P)).backward_over model)
  have earlier := congrArg (fun map => map.apply point)
    (Substitution.positiveArgument_prior (current domain) operand.read operand.index model)
  exact represented.trans (pair.property.trans (congrArg (domain.index.map model).apply earlier))

/-- Compile a further original application by taking the whole previous
    checked application as its operand, without erasing its syntax. -/
def step : Operand domain X arity (.positiveApply (.variable 0) source) where
  read := readMember (operand.value self)
  code := evaluated_code domain.code operand.selected
  index Y := congrArg (fun map => map.map Y) ((readMember_index (operand.value self)).trans (operand.result_index self))
  raw := ⟨(operand.interpreted self).expression, (operand.interpreted self).agrees.trans
    ((congrArg (fun map => map.map X) (reread_native (operand.value self))).symm)⟩

end Operand

variable {domain X arity} {argumentSlot : Nat} (root : Member host site (.variable argumentSlot))
  (code : root.code = domain.code.name) (index : ∀ Y, root.index.map Y = domain.index.map Y)
  (realization : Realization X (nativeRead root) arity.comparison.cells.forward)

/-- A previously checked argument is retained at its actual shifted slot. -/
def start : Operand domain X arity (.variable (argumentSlot+1)) :=
  ⟨retainedOperand domain root, code, index, ⟨realization.expression, realization.agrees⟩⟩

section Compilation

variable {argumentSlot : Nat} (base : Operand domain X arity (.variable (argumentSlot+1)))
  (self : host.identity.converts domain.code.name domain.code.name)

/-- Read the original sequence of positive cuts instead of receiving
    the lexical or raw output of any inner application. Each argument
    is compiled recursively before running the original retained cut. -/
def compile : (source : RawTerm) → Option (Operand domain X arity source)
  | .positiveApply (.variable 0) written => (compile written).map fun operand => operand.step self
  | .variable slot => if same : slot = argumentSlot + 1 then some (same.symm ▸ base) else none
  | _ => none

/-- The literal raw spelling of a chain of applications of the retained
    function to the actual original shifted operand. -/
def spine (slot : Nat) : Nat → RawTerm
  | 0 => .variable (slot+1)
  | n+1 => .positiveApply (.variable 0) (spine slot n)

/-- Every finite written spine has a derived lexical and raw reading. -/
def spineOperand : ∀ n, Operand domain X arity (spine argumentSlot n)
  | 0 => base
  | n+1 => (spineOperand n).step self

theorem compile_spine (n : Nat) : compile base self (spine argumentSlot n) = some (spineOperand base self n) := by
  induction n with
  | zero => simp only [spine, compile]; rfl
  | succ n accepted => simp only [spine, compile, accepted, Option.map_some, spineOperand]

end Compilation

section Guarded

variable {source : RawTerm} (actual : Operand domain X arity source)
  (self : host.identity.converts domain.code.name domain.code.name)
  (guards : List (Guard scope.base))


private theorem index_exact : (nativeRead actual.read).index = (SignatureNativeIdentityApplicationGuard.target domain).index :=
  (nativeRead_index actual.read).trans (Morphism.ext (funext actual.index))

include self in
private theorem admitted : host.identity.converts (nativeRead actual.read).code (SignatureNativeIdentityApplicationGuard.target domain).code.name :=
  actual.code.symm ▸ self

abbrev compiled := SignatureNativeAcceptedExpressionGuards.compiled (SignatureNativeIdentityApplicationGuard.target domain) (nativeRead actual.read)
  (index_exact actual) (admitted actual self) guards

abbrev rule := (compiled actual self guards).native

/-- Pass the recursively obtained native expression to the actual
    guard compiler at its original result site. -/
def generated : GeneratedRule (rule actual self guards) X :=
  SignatureNativeAcceptedExpressionGuards.generated (SignatureNativeIdentityApplicationGuard.target domain) (nativeRead actual.read)
    (index_exact actual) (admitted actual self) guards X (chart domain X arity) actual.raw

theorem supported {Support : Type u} (support : Supported Support arity.generated) :
    Supported Support (generated actual self guards).arity :=
  support

theorem reads_value (i : Fin (compiled actual self guards).checked.length) :
    (enter (siteWithFunction domain).parameter (cover (compiled actual self guards).checked) i).thenMap
      (rule actual self guards).boundary =
      (guardInclusion (siteWithFunction domain).input (siteWithFunction domain).parameter
        ((compiled actual self guards).checked.get i).face).thenMap (nativeRead actual.read).native :=
  SignatureNativeAcceptedExpressionGuards.reads_value (SignatureNativeIdentityApplicationGuard.target domain) (nativeRead actual.read)
    (index_exact actual) (admitted actual self) guards i

end Guarded
end Retained
end
end NatCubical.Glue.Sections.SignatureNativeNestedRetainedGuard

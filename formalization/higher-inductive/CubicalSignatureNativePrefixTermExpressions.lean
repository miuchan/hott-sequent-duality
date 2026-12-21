import CubicalSignatureNativeMixedRecipeCompiler
import CubicalSignaturePositiveApplicationRecheck
import CubicalSignatureKaposiKovacsDeclarativeApplications
import CubicalSignatureNativePrefixRetainedApplications
import CubicalSignatureLexicalReflexivityRecheck

namespace NatCubical.Glue.Sections.SignatureNativePrefixTermExpressions

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureKaposiKovacsDeclarativeApplications (PositiveCut ExternalCut)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism indices totals projection)
open SignatureNativePrefixArityLimits (lift lift_left lift_right)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativeDependentSortDisplays (fibrant classify pack pack_projection)
open SignatureLexicalChartReindex (observeMember eraseCore_weaken_member)
open SignaturePositiveApplicationRecheck (observed_conversion)
open SignatureNativePrefixExternalBindings (externalMap externalProjection newParameter oldInput)
open SignatureKaposiKovacsSyntax.ExternalTheory (pullArgument pulledArgument_over)
open SignatureExternalProducts (Argument)
open SignatureNativePrefixRetainedApplications (decodedVariableCode decodedVariable decoded_variable_reads decoded_variable_observed)
open SignatureNativePrefixArityLimits (pathShape constantMorphism endpointMorphism)
open SignatureLexicalReflexivityRecheck (memberIdentity memberReflexivity member_cube)
open BoundSides (CubeSub)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}

def nativeObservation (X : P.models.Obj) : Map (P.carrier.obj X).total.family.total Russell.decoded.total :=
  (pack (P.carrier.obj X)).thenMap (Russell.classifyTotal (fibrant (P.carrier.obj X))).value

theorem nativeObservation_code (X : P.models.Obj) :
    (nativeObservation (P := P) X).thenMap Russell.decoded.projection =
      (P.carrier.obj X).projection.value.thenMap (classify (P.carrier.obj X)) := by
  apply Map.equal_of_apply_eq
  intro d value
  exact ((Russell.classifyTotal (fibrant (P.carrier.obj X))).over ((pack (P.carrier.obj X)).apply value)).trans
    (congrArg (classify (P.carrier.obj X)).apply (congrArg (fun map => map.apply value) (pack_projection (P.carrier.obj X))))

/-- A member keeps the original raw read and the exact whole Russell
    observation of its native morphism. Its index is derived by projection. -/
structure Member (host : Host.{u}) (site : Site P.paths scope) (written : RawTerm) where
  lexical : Value scope.total
  checked : RawTerm.elaborate host scope written = some lexical
  code : Map scope.total russellUniverse.{u}
  member : MemberAt code
  erased : lexical.eraseCore = some (.member code member)
  native : Morphism site.input (totals P.paths)
  reads : ∀ X, (site.chart X).thenMap (observeMember member) = (native.map X).thenMap (nativeObservation X)

namespace Member

variable {written : RawTerm} (value : Member host site written)

abbrev index : Morphism site.input (indices P.paths) := value.native.thenMap (projection P.paths)

theorem reads_code (X : P.models.Obj) : (site.chart X).thenMap value.code =
    (value.index.map X).thenMap (classify (P.carrier.obj X)) := by
  have observedCode : (observeMember value.member).thenMap Russell.decoded.projection = value.code := by
    apply Map.equal_of_apply_eq
    intro d parameter
    exact ((Russell.decoded.reindexFamilyMap value.code).over (value.member.term.name.apply parameter)).trans
      (congrArg value.code.apply (value.member.atParameter parameter))
  exact (congrArg (site.chart X).thenMap observedCode).symm.trans
    ((congrArg (fun map => map.thenMap Russell.decoded.projection) (value.reads X)).trans
      (congrArg (value.native.map X).thenMap (nativeObservation_code (P := P) X)))

variable {domain : RawTerm} (read : CodeRead host site domain)
  {converted : MemberAt read.code.name} (selected : host.atMember read.code value.lexical = some converted)

include selected in
theorem converted_reads (X : P.models.Obj) : (site.chart X).thenMap (observeMember converted) =
    (value.native.map X).thenMap (nativeObservation X) := by
  have changed : host.identity.member value.member = some converted := by
    unfold Host.atMember at selected
    rw [value.erased] at selected
    exact selected
  exact (congrArg (site.chart X).thenMap (observed_conversion host.identity changed)).trans (value.reads X)

def endpoint (indexExact : ∀ X, value.index.map X = read.index.map X) :
    SignatureNativePrefixSourceIdentity.Endpoint read written :=
  ⟨value.lexical, value.checked, converted, selected, value.native, indexExact, value.converted_reads read selected⟩

end Member

/-- A substitution keeps the full natural motion and the original lexical
    chart. The old and new external zones need not coincide. -/
structure Substitution {target : Scope.{u}} (start : Site P.paths scope) (into : Site P.paths target) where
  arity : Morphism start.input into.input
  lexical : Map scope.total target.total
  chart : ∀ X, (start.chart X).thenMap lexical = (arity.map X).thenMap (into.chart X)

namespace Substitution

variable {target : Scope.{u}} {into : Site P.paths target}

def id (site : Site P.paths scope) : Substitution site site :=
  ⟨Morphism.id site.input, Map.identityMap scope.total, fun _ => rfl⟩

def thenMap {next : Scope.{u}} {atNext : Site P.paths next} (first : Substitution site into)
    (second : Substitution into atNext) : Substitution site atNext where
  arity := first.arity.thenMap second.arity
  lexical := first.lexical.thenMap second.lexical
  chart X := (congrArg (fun map => map.thenMap second.lexical) (first.chart X)).trans
    (congrArg (first.arity.map X).thenMap (second.chart X))

end Substitution

/-- A kernel cut and an opened body can use different lexical expressions.
    Their comparison is in the universal decoded chart and is independent of
    the chosen native model. -/
structure CutResult {target : Scope.{u}} {into : Site P.paths target} {written : RawTerm}
    (sub : Substitution site into) (body : Member host into written) (result : Value scope.total) where
  code : Map scope.total russellUniverse.{u}
  member : MemberAt code
  erased : result.eraseCore = some (.member code member)
  reads : observeMember member = sub.lexical.thenMap (observeMember body.member)

namespace CutResult

variable {target : Scope.{u}} {into : Site P.paths target} {written : RawTerm}
  (sub : Substitution site into) (body : Member host into written)

def weakened : CutResult sub body (body.lexical.weaken sub.lexical) :=
  let lowered := eraseCore_weaken_member sub.lexical body.erased
  let code := Classical.choose lowered
  let observed := Classical.choose_spec lowered
  ⟨code, Classical.choose observed, (Classical.choose_spec observed).1, (Classical.choose_spec observed).2.observed⟩

variable {result : Value scope.total} (reached : CutResult sub body result)

def compile {source : RawTerm} (checked : RawTerm.elaborate host scope source = some result) : Member host site source where
  lexical := result
  checked := checked
  code := reached.code
  member := reached.member
  erased := reached.erased
  native := sub.arity.thenMap body.native
  reads X := (congrArg (site.chart X).thenMap reached.reads).trans
    ((congrArg (fun move => move.thenMap (observeMember body.member)) (sub.chart X)).trans
      (congrArg (sub.arity.map X).thenMap (body.reads X)))

end CutResult

namespace Member

variable {target : Scope.{u}} {into : Site P.paths target} {written next : RawTerm}
  (body : Member host into written) (sub : Substitution site into)

/-- Substitute by the selected native arity map. The actual checker must
    return the weakening of the body at the named lexical substitution. -/
def substitute (checked : RawTerm.elaborate host scope next = some (body.lexical.weaken sub.lexical)) : Member host site next :=
  (CutResult.weakened sub body).compile sub body checked

theorem substitute_native (checked : RawTerm.elaborate host scope next = some (body.lexical.weaken sub.lexical)) :
    (body.substitute sub checked).native = sub.arity.thenMap body.native := rfl

def shiftVariable (slot : Nat) (body : Member host into (.variable slot)) (weakens : ScopeWeakening target scope)
    (agrees : weakens.map = sub.lexical) : Member host site (.variable (slot + weakens.offset)) :=
  body.substitute sub (by
    change scope.locals[slot + weakens.offset]? = _
    have found : target.locals[slot]? = some body.lexical := body.checked
    rw [weakens.locals, found, agrees]
    rfl)

end Member

namespace Member

variable {domain : RawTerm} (read : CodeRead host site domain)

/-- Read the actual newly bound member through its lexical slot zero and
    the second projection of the original native pullback. -/
def fresh : Member host (site.positiveBinder read.code read.index read.agrees) (.variable 0) where
  lexical := .core (.member (decodedVariableCode read.code) (decodedVariable read.code))
  checked := decoded_variable_reads read.code host
  code := decodedVariableCode read.code
  member := decodedVariable read.code
  erased := rfl
  native := site.selectedMember read.index
  reads X := (congrArg ((site.positiveBinder read.code read.index read.agrees).chart X).thenMap
    (decoded_variable_observed read.code)).trans (site.positive_chart_payload read.code read.index read.agrees X)

end Member

namespace Substitution

section Positive

variable {domain term : RawTerm} (read : CodeRead host site domain) (argument : Member host site term)
  {converted : MemberAt read.code.name} (selected : host.atMember read.code argument.lexical = some converted)
  (indexExact : ∀ X, argument.index.map X = read.index.map X)

private abbrev chosenPositive := site.positiveBinder read.code read.index read.agrees

def positiveArgument : Morphism site.input (chosenPositive read).input :=
  lift read.index (projection P.paths) (Morphism.id site.input) argument.native fun X => (indexExact X).symm

theorem positiveArgument_prior (X : P.models.Obj) :
    ((positiveArgument read argument indexExact).map X).thenMap ((site.selectedOld read.index).map X) =
      Map.identityMap (site.input.space X) :=
  lift_left read.index (projection P.paths) (Morphism.id site.input) argument.native (fun X => (indexExact X).symm) X

theorem positiveArgument_member (X : P.models.Obj) :
    ((positiveArgument read argument indexExact).map X).thenMap ((site.selectedMember read.index).map X) =
      argument.native.map X :=
  lift_right read.index (projection P.paths) (Morphism.id site.input) argument.native (fun X => (indexExact X).symm) X

/-- This substitution is built from the recursively compiled native member.
    Both projections read the actual selected lexical argument. -/
def positive : Substitution site (chosenPositive read) where
  arity := positiveArgument read argument indexExact
  lexical := converted.term.name
  chart X := by
    let evaluated := (positiveArgument read argument indexExact).map X
    have base := (congrArg evaluated.thenMap (site.positive_chart_old read.code read.index read.agrees X)).trans
      (congrArg (fun move => move.thenMap (site.chart X)) (positiveArgument_prior read argument indexExact X))
    have payload := (congrArg evaluated.thenMap (site.positive_chart_payload read.code read.index read.agrees X)).trans
      (congrArg (fun move => move.thenMap (nativeObservation (P := P) X))
        (positiveArgument_member read argument indexExact X))
    apply Map.equal_of_apply_eq
    intro d parameter
    apply (Russell.decoded.reindexLift read.code.name).ext
    · exact (converted.atParameter ((site.chart X).apply parameter)).trans
        (congrArg (fun map => map.apply parameter) base).symm
    · exact (congrArg (fun map => map.apply parameter) (argument.converted_reads read selected X)).trans
        (congrArg (fun map => map.apply parameter) payload).symm

end Positive

section External

variable (site) {domain : Fibrant.{u+1,u} scope.base} (argument : Argument domain)

private abbrev externalValue := site.parameter.thenMap (externalMap (P := P.paths) argument.term.name)

private theorem externalOver (X : P.models.Obj) :
    (site.parameter.map X) = ((externalValue site argument).map X).thenMap domain.family.projection :=
  Map.equal_of_apply_eq fun parameter => (argument.over ((site.parameter.map X).apply parameter)).symm

def externalArgument : Morphism site.input (site.externalBinder domain).input :=
  lift site.parameter (externalProjection domain) (Morphism.id site.input) (externalValue site argument)
    (externalOver site argument)

theorem externalArgument_prior (X : P.models.Obj) :
    ((externalArgument site argument).map X).thenMap ((oldInput site.parameter domain).map X) =
      Map.identityMap (site.input.space X) :=
  lift_left site.parameter (externalProjection domain) (Morphism.id site.input) (externalValue site argument)
    (externalOver site argument) X

theorem externalArgument_value (X : P.models.Obj) :
    ((externalArgument site argument).map X).thenMap ((newParameter site.parameter domain).map X) =
      (site.parameter.map X).thenMap argument.term.name :=
  lift_right site.parameter (externalProjection domain) (Morphism.id site.input) (externalValue site argument)
    (externalOver site argument) X

/-- The external branch uses the actual argument at the original base.
    The selected variable and complete path motion follow by pullback. -/
def external : Substitution site (site.externalBinder domain) where
  arity := externalArgument site argument
  lexical := (pullArgument scope.parameters argument).term.name
  chart X := by
    let evaluated := (externalArgument site argument).map X
    have base := (congrArg evaluated.thenMap (site.external_chart_old domain X)).trans
      (congrArg (fun move => move.thenMap (site.chart X)) (externalArgument_prior site argument X))
    apply Map.equal_of_apply_eq
    intro d parameter
    let here := (site.chart X).apply parameter
    apply (domain.family.reindexLift scope.parameters).ext
    · exact ((pullArgument scope.parameters argument).over here).trans
        (congrArg (fun map => map.apply parameter) base).symm
    · have branch : ((site.externalBinder domain).chart X).thenMap (scope.underExternal domain).parameters =
          (newParameter site.parameter domain).map X := (site.externalBinder domain).over X
      have retained := (congrArg evaluated.thenMap branch).trans (externalArgument_value site argument X)
      exact (congrArg (fun map => map.apply here) (pulledArgument_over scope.parameters argument)).trans
        ((congrArg (fun move => argument.term.name.apply (move.apply parameter)) (site.over X)).trans
          (congrArg (fun map => map.apply parameter) retained).symm)

end External

end Substitution


section Application

variable {function written bodySource : RawTerm} {fn outcome : Value scope.total}

def applyPositive {domain : RawTerm} (read : CodeRead host site domain)
    (argument : Member host site written) {converted : MemberAt read.code.name}
    (chosen : host.atMember read.code argument.lexical = some converted)
    (indexExact : ∀ X, argument.index.map X = read.index.map X)
    (body : Member host (site.positiveBinder read.code read.index read.agrees) bodySource)
    (functionRead : RawTerm.elaborate host scope function = some fn)
    (cut : PositiveCut host.identity fn argument.lexical outcome)
    (observed : CutResult (Substitution.positive read argument chosen indexExact) body outcome) :
    Member host site (.positiveApply function written) :=
  observed.compile _ _ ((RawTerm.positive_apply_iff host scope function written outcome).mpr
    ⟨fn, argument.lexical, functionRead, argument.checked, PositiveCut.exact.mp cut⟩)

def applyExternal {token : Nat} {domain : Fibrant.{u+1,u} scope.base} (argument : Argument domain)
    (_hostRead : host.external.term scope.base token = some ⟨domain, argument⟩)
    (body : Member host (site.externalBinder domain) bodySource)
    (functionRead : RawTerm.elaborate host scope function = some fn)
    (cut : ExternalCut host scope fn token outcome)
    (observed : CutResult (Substitution.external site argument) body outcome) :
    Member host site (.externalApply function token) :=
  observed.compile _ _ (by
    rw [RawTerm.elaborate, functionRead]
    exact ExternalCut.exact.mp cut)

end Application

section Reflexivity

variable {domain term : RawTerm} (read : CodeRead host site domain) (value : Member host site term)
  {converted : MemberAt read.code.name} (selected : host.atMember read.code value.lexical = some converted)

/-- The same ordinary source point supplies the whole native reflexivity
    path. Its inner dimension is weakened before any exterior motion. -/
def reflexivity : Morphism site.input (pathShape (totals P.paths)) :=
  value.native.thenMap (constantMorphism (totals P.paths))

include selected in
theorem reflexivity_checked : RawTerm.elaborate host scope (.memberRefl domain term) =
    some (.core (.member (memberIdentity read.code.name converted).code (memberReflexivity read.code.name converted))) := by
  apply (SignatureKaposiKovacsDeclarativeFormations.memberRefl_exact host scope).mpr
  refine ⟨read.code, converted, read.checked, ?_, rfl⟩
  rw [value.checked]
  exact selected

theorem reflexivity_face (X : P.models.Obj) (side : Bool) :
    ((reflexivity value).map X).thenMap ((endpointMorphism (totals P.paths) side).map X) = value.native.map X :=
  Map.equal_of_apply_eq fun point => restrict_weaken_close _ ((value.native.map X).apply point) side

include selected in
/-- The full lexical proof cube agrees with the native constant cube in
    the same universal decoded carrier, at every probe. -/
theorem reflexivity_observes (X : P.models.Obj) {d : Nat} (point : (site.input.space X).At d) :
    ((Russell.decoded.reindexFamilyMap read.code.name).value).apply
      (((memberIdentity read.code.name converted).proofDecode.apply
        ((memberReflexivity read.code.name converted).term.name.apply ((site.chart X).apply point))).2.value) =
      (nativeObservation (P := P) X).apply (((reflexivity value).map X).apply point) := by
  let names := (Russell.decoded.reindexFamilyMap read.code.name).value
  let atSite := (site.chart X).apply point
  let center := converted.term.name.apply atSite
  have same := congrArg (fun map => map.apply point) (value.converted_reads read selected X)
  rw [member_cube]
  exact (names.natural center CubeSub.weaken).symm.trans
    ((congrArg (fun named => Russell.decoded.total.restrict named CubeSub.weaken) same).trans
      ((nativeObservation X).natural ((value.native.map X).apply point) CubeSub.weaken))

end Reflexivity

/-- Tree of represented native value expressions. The argument of a positive
    application and each opened function body are derived recursively. -/
inductive Expression (host : Host.{u}) (P : Prefix B) :
    {scope : Scope.{u}} → {site : Site P.paths scope} → {written : RawTerm} →
    Member host site written → Type (u+3) where
  | local {scope : Scope.{u}} {site : Site P.paths scope} {slot : Nat}
      (member : Member host site (.variable slot)) : Expression host P member
  | positive {scope : Scope.{u}} {site : Site P.paths scope} {domain function argument bodySource : RawTerm}
      {fn outcome : Value scope.total} (read : CodeRead host site domain)
      (member : Member host site argument) {converted : MemberAt read.code.name}
      (chosen : host.atMember read.code member.lexical = some converted)
      (indexExact : ∀ X, member.index.map X = read.index.map X)
      (body : Member host (site.positiveBinder read.code read.index read.agrees) bodySource)
      (functionRead : RawTerm.elaborate host scope function = some fn)
      (cut : PositiveCut host.identity fn member.lexical outcome)
      (agrees : CutResult (Substitution.positive read member chosen indexExact) body outcome) :
      Expression host P member → Expression host P body →
        Expression host P (applyPositive read member chosen indexExact body functionRead cut agrees)
  | external {scope : Scope.{u}} {site : Site P.paths scope} {function bodySource : RawTerm} {token : Nat}
      {fn outcome : Value scope.total} {domain : Fibrant.{u+1,u} scope.base} (argument : Argument domain)
      (hostRead : host.external.term scope.base token = some ⟨domain, argument⟩)
      (body : Member host (site.externalBinder domain) bodySource)
      (functionRead : RawTerm.elaborate host scope function = some fn)
      (cut : ExternalCut host scope fn token outcome)
      (agrees : CutResult (Substitution.external site argument) body outcome) :
      Expression host P body → Expression host P (applyExternal argument hostRead body functionRead cut agrees)

namespace Expression

/-- Recursive evaluation returns the full original native morphism,
    with strict agreement with the lexical chart carried by `Member`. -/
structure Evaluated {source : RawTerm} (value : Member host site source) where
  morphism : Morphism site.input (totals P.paths)
  same : morphism = value.native

private def Evaluated.positive {domain function written bodySource : RawTerm} {fn outcome : Value scope.total}
    (read : CodeRead host site domain) (argument : Member host site written) {converted : MemberAt read.code.name}
    (chosen : host.atMember read.code argument.lexical = some converted)
    (indexExact : ∀ X, argument.index.map X = read.index.map X)
    (body : Member host (site.positiveBinder read.code read.index read.agrees) bodySource)
    (functionRead : RawTerm.elaborate host scope function = some fn)
    (cut : PositiveCut host.identity fn argument.lexical outcome)
    (observed : CutResult (Substitution.positive read argument chosen indexExact) body outcome)
    (atArgument : Evaluated argument) (atBody : Evaluated body) :
    Evaluated (applyPositive read argument chosen indexExact body functionRead cut observed) := by
  let value := atArgument.morphism
  have index : ∀ X, (value.map X).thenMap ((projection P.paths).map X) = read.index.map X :=
    fun X => (congrArg (fun move => (move.map X).thenMap ((projection P.paths).map X)) atArgument.same).trans (indexExact X)
  refine ⟨(lift read.index (projection P.paths) (Morphism.id site.input) value
    (fun X => (index X).symm)).thenMap atBody.morphism, ?_⟩
  rw [atBody.same]
  rcases atArgument with ⟨argumentMap, equal⟩
  cases equal
  rfl

def evaluate : {scope : Scope.{u}} → {site : Site P.paths scope} → {source : RawTerm} →
    {value : Member host site source} → Expression host P value → Evaluated value
  | _, _, _, _, .local member => ⟨member.native, rfl⟩
  | _, _, _, _, .positive read argument chosen indexExact body functionRead cut observed child branch =>
      Evaluated.positive read argument chosen indexExact body functionRead cut observed (evaluate child) (evaluate branch)
  | _, _, _, _, .external argument _ body _ _ _ branch =>
      ⟨(Substitution.external _ argument).arity.thenMap (evaluate branch).morphism,
        congrArg (Substitution.external _ argument).arity.thenMap (evaluate branch).same⟩

def morphism {source : RawTerm} {value : Member host site source} (tree : Expression host P value) :
    Morphism site.input (totals P.paths) := tree.evaluate.morphism

theorem whole_read {source : RawTerm} {value : Member host site source} (tree : Expression host P value)
    (X : P.models.Obj) :
    (site.chart X).thenMap (observeMember value.member) = (tree.morphism.map X).thenMap (nativeObservation X) :=
  (value.reads X).trans (congrArg (fun move : Morphism site.input (totals P.paths) =>
    (move.map X).thenMap (nativeObservation (P := P) X)) tree.evaluate.same.symm)

end Expression

end
end NatCubical.Glue.Sections.SignatureNativePrefixTermExpressions

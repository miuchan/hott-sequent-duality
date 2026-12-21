import CubicalSignatureNativePrefixRecipeCompiler
import CubicalSignatureKaposiKovacsDeclarativeApplications
import CubicalSignatureKaposiKovacsDisplayedLocalCodes
import CubicalSignatureLexicalChartReindex

namespace NatCubical.Glue.Sections.SignatureNativePrefixRetainedApplications

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureSurface (Term MemberAt)
open SignatureNativeCompiledTelescope (Prefix Declaration Telescope)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape Morphism indices totals external weaken weakenMap)
open SignatureNativePrefixExactExpressions (Generated weakenGenerated)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}}

/-- Keep a lexical site across a new guarded declaration. The same
    checked source scope is interpreted on the actual older model. -/
def weakenSite (decl : Declaration P) (site : Site P.paths scope) : Site decl.next.paths scope where
  input := weaken decl.rule decl.evaluation site.input
  generated := weakenGenerated decl.rule decl.evaluation site.generated
  parameter := weakenMap decl.rule decl.evaluation site.parameter
  chart X := site.chart X.old
  over X := site.over X.old

/-- Restrict a lexical site along an expression naming its actual
    argument. This keeps the raw scope and projects the existing chart. -/
def restrictSite (site : Site P.paths scope) {S : Shape P.paths} (generated : Generated P.paths S)
    (argument : Morphism S site.input) : Site P.paths scope where
  input := S
  generated := generated
  parameter := argument.thenMap site.parameter
  chart X := (argument.map X).thenMap (site.chart X)
  over X := congrArg (argument.map X).thenMap (site.over X)

variable {extended : Scope.{u}}

/-- A source projection names a prior lexical argument and commutes
    with its chart through every native model and complete motion. -/
structure SourceProjection (before : Site P.paths scope) (after : Site P.paths extended) where
  input : Morphism after.input before.input
  lexical : Map extended.total scope.total
  chart : ∀ X, (after.chart X).thenMap lexical = (input.map X).thenMap (before.chart X)

namespace SourceProjection

variable (site : Site P.paths scope)

def externalBinder (domain : Fibrant.{u+1,u} scope.base) :
    SourceProjection site (site.externalBinder domain) where
  input := SignatureNativePrefixExternalBindings.oldInput site.parameter domain
  lexical := (domain.reindex scope.parameters).family.projection
  chart := site.external_chart_old domain

def positiveBinder (code : Term scope.total russellUniverse.{u})
    (index : Morphism site.input (indices P.paths))
    (agrees : ∀ X, (site.chart X).thenMap code.name =
      (index.map X).thenMap (SignatureNativeDependentSortDisplays.classify (P.carrier.obj X))) :
    SourceProjection site (site.positiveBinder code index agrees) where
  input := site.selectedOld index
  lexical := (Russell.decodeFibrant code.name).family.projection
  chart := site.positive_chart_old code index agrees

variable {prior : Scope.{u}} {older : Site P.paths prior} {before : Site P.paths scope} {after : Site P.paths extended}

def thenProject (current : SourceProjection before after) (previous : SourceProjection older before) :
    SourceProjection older after where
  input := current.input.thenMap previous.input
  lexical := current.lexical.thenMap previous.lexical
  chart X := (congrArg (fun chart => chart.thenMap previous.lexical) (current.chart X)).trans
    (congrArg (current.input.map X).thenMap (previous.chart X))

def weaken (decl : Declaration P) (project : SourceProjection before after) :
    SourceProjection (weakenSite decl before) (weakenSite decl after) where
  input := weakenMap decl.rule decl.evaluation project.input
  lexical := project.lexical
  chart X := project.chart X.old

end SourceProjection

/-- Keep an installed constructor at its original generated argument
    arity, including its computed result index and native whole value. -/
structure Retained (P : Prefix B) where
  input : Shape P.paths
  generated : Generated P.paths input
  index : Morphism input (indices P.paths)
  value : Morphism input (totals P.paths)
  over : ∀ X, (value.map X).thenMap (P.carrier.obj X).projection.value = index.map X

namespace Retained

def ofDeclaration (decl : Declaration P) : Retained decl.next where
  input := weaken decl.rule decl.evaluation decl.input
  generated := decl.retainedInput
  index := weakenMap decl.rule decl.evaluation decl.index
  value := decl.value
  over X := X.over

def weaken (decl : Declaration P) (old : Retained P) : Retained decl.next where
  input := SignatureNativePrefixExpressions.weaken decl.rule decl.evaluation old.input
  generated := weakenGenerated decl.rule decl.evaluation old.generated
  index := weakenMap decl.rule decl.evaluation old.index
  value := weakenMap decl.rule decl.evaluation old.value
  over X := old.over X.old

end Retained

/-- A call is an actual typed substitution into the retained arity.
    The result is determined by the installed constructor at that input. -/
structure Applied (old : Retained P) (site : Site P.paths scope) where
  arguments : Morphism site.input old.input

namespace Applied

variable {old : Retained P} {site : Site P.paths scope} (call : Applied old site)

def value : Morphism site.input (totals P.paths) := call.arguments.thenMap old.value

def index : Morphism site.input (indices P.paths) := call.arguments.thenMap old.index

theorem over (X : P.models.Obj) :
    (call.value.map X).thenMap (P.carrier.obj X).projection.value = call.index.map X :=
  congrArg (call.arguments.map X).thenMap (old.over X)

def project {next : Site P.paths extended} (binding : SourceProjection site next) : Applied old next :=
  ⟨binding.input.thenMap call.arguments⟩

theorem project_reads {next : Site P.paths extended} (binding : SourceProjection site next) (X : P.models.Obj) :
    ((call.project binding).value.map X) = (binding.input.map X).thenMap (call.value.map X) :=
  Map.equal_of_apply_eq fun _ => rfl

def weaken (decl : Declaration P) : Applied (old.weaken decl) (weakenSite decl site) :=
  ⟨weakenMap decl.rule decl.evaluation call.arguments⟩

end Applied

section Telescope

variable {Q : Prefix B}

/-- Keep the source chart through each actual successor of a compiled telescope. -/
def siteThrough : ∀ {P Q : Prefix B}, Telescope P Q → Site P.paths scope → Site Q.paths scope
  | _, _, .empty _, site => site
  | _, _, .step decl rest, site => siteThrough rest (weakenSite decl site)

def retainedThrough : ∀ {P Q : Prefix B}, Telescope P Q → Retained P → Retained Q
  | _, _, .empty _, old => old
  | _, _, .step decl rest, old => retainedThrough rest (old.weaken decl)

def appliedThrough :
    ∀ {P Q : Prefix B} (trace : Telescope P Q) {old : Retained P} {site : Site P.paths scope},
      Applied old site → Applied (retainedThrough trace old) (siteThrough trace site)
  | _, _, .empty _, _, _, call => call
  | _, _, .step decl rest, _, _, call => appliedThrough rest (call.weaken decl)

end Telescope
section Source

open SignatureLexicalTypeClosure (Value)
open SignatureLexicalChartReindex (observeMember eraseCore_weaken_member)
open SignatureNativeDependentSortDisplays (fibrant pack pack_projection classify)
open SignatureKaposiKovacsDeclarativeApplications (PositiveCut ExternalCut)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)

namespace Applied

variable {old : Retained P} {site : Site P.paths scope} (call : Applied old site)

/-- Read an actual constructor value in the universal decoded family,
    keeping its output at the computed native result index. -/
def observed (X : P.models.Obj) : Map (site.input.space X) Russell.decoded.total :=
  (call.value.map X).thenMap ((pack (P.carrier.obj X)).thenMap (Russell.classifyTotal (fibrant (P.carrier.obj X))).value)

theorem observed_code (X : P.models.Obj) :
    (call.observed X).thenMap Russell.decoded.projection =
      (call.index.map X).thenMap (classify (P.carrier.obj X)) :=
  Map.equal_of_apply_eq fun point =>
    let here := P.carrier.obj X
    let native := (call.value.map X).apply point
    ((Russell.classifyTotal (fibrant here)).over ((pack here).apply native)).trans
      (congrArg (classify here).apply
        ((congrArg (fun map => map.apply native) (pack_projection here)).trans
          (congrArg (fun map => map.apply point) (call.over X))))

end Applied

variable {old : Retained P} {site : Site P.paths scope}

/-- A source witness keeps the actual raw value and identifies its full
    decoded observation with the constructor applied at the retained arity. -/
structure Reading (call : Applied old site) (host : Host.{u}) (written : RawTerm) (lexical : Value scope.total) where
  checked : RawTerm.elaborate host scope written = some lexical
  code : Map scope.total russellUniverse.{u}
  member : MemberAt code
  erased : lexical.eraseCore = some (.member code member)
  observed : ∀ X, (site.chart X).thenMap (observeMember member) = call.observed X

namespace Reading

variable {call : Applied old site} {host : Host.{u}} {written : RawTerm} {lexical : Value scope.total}
  (found : Reading call host written lexical)

theorem code_exact (X : P.models.Obj) :
    (site.chart X).thenMap found.code =
      (call.index.map X).thenMap (classify (P.carrier.obj X)) := by
  have named : (observeMember found.member).thenMap Russell.decoded.projection = found.code :=
    Map.equal_of_apply_eq fun point =>
      ((Russell.decoded.reindexFamilyMap found.code).over (found.member.term.name.apply point)).trans
        (congrArg found.code.apply (found.member.atParameter point))
  exact (congrArg (site.chart X).thenMap named).symm.trans
    ((congrArg (fun move => move.thenMap Russell.decoded.projection) (found.observed X)).trans (call.observed_code X))

/-- Later declarations do not change the source term or its chosen applied value. -/
def weaken (decl : Declaration P) : Reading (call.weaken decl) host written lexical where
  checked := found.checked
  code := found.code
  member := found.member
  erased := found.erased
  observed X := found.observed X.old

variable {next : Site P.paths extended} (binding : SourceProjection site next)
  {later : RawTerm}

/-- Re-read a checked lexical weakening in the actual projected chart.
    The term checker must return the exact weakening of the original value. -/
def project (checked : RawTerm.elaborate host extended later = some (Value.weaken binding.lexical lexical)) :
    Reading (call.project binding) host later (Value.weaken binding.lexical lexical) :=
  Classical.choice (show Nonempty (Reading (call.project binding) host later (Value.weaken binding.lexical lexical)) from by
    obtain ⟨code, member, erased, same⟩ := eraseCore_weaken_member binding.lexical found.erased
    refine ⟨⟨checked, code, member, erased, ?_⟩⟩
    intro X
    exact (congrArg (next.chart X).thenMap same.observed).trans
      ((congrArg (fun move => move.thenMap (observeMember found.member)) (binding.chart X)).trans
        (congrArg (binding.input.map X).thenMap (found.observed X))))

def projectVariable {slot : Nat} (value : Reading call host (.variable slot) lexical)
    (weakens : ScopeWeakening scope extended) (same : weakens.map = binding.lexical) :
    Reading (call.project binding) host (.variable (slot + weakens.offset)) (Value.weaken binding.lexical lexical) :=
  value.project binding (by
    change extended.locals[slot + weakens.offset]? = _
    have original : scope.locals[slot]? = some lexical := value.checked
    rw [weakens.locals, original, same]
    rfl)

/-- Under an external binder the old source slot is retained. -/
def externalVariable {slot : Nat} (value : Reading call host (.variable slot) lexical)
    (domain : Fibrant.{u+1,u} scope.base) :
    Reading (call.project (SourceProjection.externalBinder site domain)) host (.variable slot)
      (Value.weaken (SourceProjection.externalBinder site domain).lexical lexical) :=
  value.projectVariable (SourceProjection.externalBinder site domain) (ScopeWeakening.external scope domain) rfl

/-- Under a positive binder the old source slot shifts by the one new
    decoded local. The selected prior constructor's value still projects. -/
def positiveVariable {slot : Nat} (value : Reading call host (.variable slot) lexical)
    (code : Term scope.total russellUniverse.{u})
    (index : Morphism site.input (indices P.paths))
    (agrees : ∀ X, (site.chart X).thenMap code.name =
      (index.map X).thenMap (classify (P.carrier.obj X))) :
    Reading (call.project (SourceProjection.positiveBinder site code index agrees)) host (.variable (slot + 1))
      (Value.weaken (SourceProjection.positiveBinder site code index agrees).lexical lexical) :=
  value.projectVariable (SourceProjection.positiveBinder site code index agrees) (ScopeWeakening.decoded scope code) rfl

end Reading

variable {call : Applied old site} {host : Host.{u}} {outcome : Value scope.total}
  {code : Map scope.total russellUniverse.{u}} {member : MemberAt code}
  (erased : outcome.eraseCore = some (.member code member))
  (observed : ∀ X, (site.chart X).thenMap (observeMember member) = call.observed X)

/-- A checked positive cut supplies the actual lexical result of the
    retained constructor application, without a prior whole-term read. -/
def readingOfPositive {function argument : RawTerm} {fn value : Value scope.total}
    (functionRead : RawTerm.elaborate host scope function = some fn)
    (argumentRead : RawTerm.elaborate host scope argument = some value)
    (cut : PositiveCut host.identity fn value outcome) :
    Reading call host (.positiveApply function argument) outcome :=
  ⟨(RawTerm.positive_apply_iff host scope _ _ _).mpr
    ⟨fn, value, functionRead, argumentRead, PositiveCut.exact.mp cut⟩, code, member, erased, observed⟩

/-- An external cut retains the actual external token read at the current
    lexical base and the already checked result of that cut. -/
def readingOfExternal {function : RawTerm} {token : Nat} {fn : Value scope.total}
    (functionRead : RawTerm.elaborate host scope function = some fn)
    (cut : ExternalCut host scope fn token outcome) :
    Reading call host (.externalApply function token) outcome :=
  ⟨by rw [RawTerm.elaborate, functionRead]; exact ExternalCut.exact.mp cut, code, member, erased, observed⟩

section DecodedVariable

variable (code : Term scope.total russellUniverse.{u})

abbrev decodedVariableCode : Map (scope.decoded code).total russellUniverse.{u} :=
  (Russell.decodeFibrant code.name).family.projection.thenMap code.name

def decodedVariable : MemberAt (decodedVariableCode code) :=
  let domain := (Russell.decodeFibrant code.name).family
  SignatureLexical.member domain.projection code.name (Map.identityMap domain.total) (fun _ => rfl)

theorem decoded_variable_reads (host : Host.{u}) :
    RawTerm.elaborate host (scope.decoded code) (.variable 0) =
      some (.core (.member (decodedVariableCode code) (decodedVariable code))) := rfl

theorem decoded_variable_observed :
    observeMember (decodedVariable code) = (Russell.decoded.reindexFamilyMap code.name).value :=
  SignatureLexicalChartReindex.observe_lift (Russell.decodeFibrant code.name).family.projection code.name
    (Map.identityMap (Russell.decodeFibrant code.name).family.total) (fun _ => rfl)

end DecodedVariable

namespace Applied

variable {call : Applied old site} (code : Term scope.total russellUniverse.{u})
  (fits : ∀ X, (site.chart X).thenMap code.name =
    (call.index.map X).thenMap (classify (P.carrier.obj X)))

private abbrev bindingFamily := (Russell.decodeFibrant code.name).family

include fits in
private theorem selected_at (X : P.models.Obj) {d : Nat} (point : (site.input.space X).At d) :
    Russell.decoded.projection.apply ((call.observed X).apply point) = code.name.apply ((site.chart X).apply point) :=
  congrArg (fun move => move.apply point) ((call.observed_code X).trans (fits X).symm)

private abbrev selectedPoint (X : P.models.Obj) {d : Nat} (point : (site.input.space X).At d) :=
  (Russell.decoded.reindexLift code.name).lift ((site.chart X).apply point) ((call.observed X).apply point)
    (selected_at code fits X point)

private theorem selected_parameter (X : P.models.Obj) {d : Nat} (point : (site.input.space X).At d) :
    (bindingFamily code).projection.apply (selectedPoint code fits X point) = (site.chart X).apply point :=
  (Russell.decoded.reindexLift code.name).lift_parameter _ _ _

private theorem selected_value (X : P.models.Obj) {d : Nat} (point : (site.input.space X).At d) :
    (Russell.decoded.reindexFamilyMap code.name).value.apply (selectedPoint code fits X point) =
      (call.observed X).apply point :=
  (Russell.decoded.reindexLift code.name).lift_value _ _ _

private def selectedChart (X : P.models.Obj) : Map (site.input.space X) (scope.decoded code).total where
  apply point := selectedPoint code fits X point
  natural point sub := by
    let picked := selectedPoint code fits X point
    apply (Russell.decoded.reindexLift code.name).ext
    · exact (((bindingFamily code).projection.natural picked sub).symm.trans
        ((congrArg (fun value => scope.total.restrict value sub) (selected_parameter code fits X point)).trans
          ((site.chart X).natural point sub))).trans (selected_parameter code fits X _).symm
    · exact (((Russell.decoded.reindexFamilyMap code.name).value.natural picked sub).symm.trans
        ((congrArg (fun value => Russell.decoded.total.restrict value sub) (selected_value code fits X point)).trans
          ((call.observed X).natural point sub))).trans (selected_value code fits X _).symm

/-- Bind the value of the selected earlier application as an actual
    decoded lexical local, over the original native input. -/
def selectedSite : Site P.paths (scope.decoded code) where
  input := site.input
  generated := site.generated
  parameter := site.parameter
  chart := selectedChart code fits
  over X := (congrArg (fun move => move.thenMap scope.parameters)
    (Map.equal_of_apply_eq (selected_parameter code fits X))).trans (site.over X)

def selectedCall : Applied old (selectedSite code fits) := ⟨call.arguments⟩

theorem selectedSite_old (X : P.models.Obj) :
    ((selectedSite code fits).chart X).thenMap (bindingFamily code).projection = site.chart X :=
  Map.equal_of_apply_eq (selected_parameter code fits X)

theorem selectedSite_observed (X : P.models.Obj) :
    ((selectedSite code fits).chart X).thenMap (Russell.decoded.reindexFamilyMap code.name).value = call.observed X :=
  Map.equal_of_apply_eq (selected_value code fits X)

/-- The fresh slot is read by the actual raw checker and observes the
    chosen constructor's full native value at its original arguments. -/
def selectedVariable (host : Host.{u}) :
    Reading (selectedCall code fits) host (.variable 0) (.core (SignatureLargeFormations.genericArgument code)) where
  checked := decoded_variable_reads code host
  code := decodedVariableCode code
  member := decodedVariable code
  erased := rfl
  observed X :=
    (congrArg ((selectedSite code fits).chart X).thenMap (decoded_variable_observed code)).trans
      (selectedSite_observed code fits X)

end Applied

/-- Reuse the exact checked reading through the actual later declarations. -/
def readingThrough {host : Host.{u}} {written : RawTerm} {lexical : Value scope.total} :
    ∀ {P Q : Prefix B} (trace : Telescope P Q) {old : Retained P} {site : Site P.paths scope}
      {call : Applied old site}, Reading call host written lexical →
      Reading (appliedThrough trace call) host written lexical
  | _, _, .empty _, _, _, _, found => found
  | _, _, .step decl rest, _, _, _, found => readingThrough rest (found.weaken decl)

end Source


end
end NatCubical.Glue.Sections.SignatureNativePrefixRetainedApplications

import CubicalSignatureNativePrefixBasedCodeMotiveSite
import CubicalSignatureNativePrefixShapePullbacks

namespace NatCubical.Glue.Sections.SignatureNativeSupportedBasedCodeMotive

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context Binder)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape Morphism external)
open SignatureNativePrefixArityLimits (constantMorphism endpointMorphism pathShape pathMorphism)
open SignatureNativePrefixBasedContext (based argument whole reflexivity contraction name)
open SignatureNativePrefixFillerArities (fillers request lower)
open SignatureNativePrefixShapePullbacks (compatibility_pullback path_pullback)
open SignatureNativePrefixCodeJSource (Elimination)
open BasedIdentity (PointedFamily)

universe u

noncomputable section
set_option maxHeartbeats 1500000

variable {B : Context.{u}} {P : Prefix B}

/-- A checked lexical chart over an arity with its actual regular
matching support. Filler arities can carry these charts directly. -/
structure Site (P : Prefix B) (scope : Scope.{u}) where
  input : Shape P.paths
  supported : P.Supported input
  parameter : Morphism input (external P.paths scope.base)
  chart : ∀ X, Map (input.space X) scope.total
  over : ∀ X, (chart X).thenMap scope.parameters = parameter.map X

namespace Site

variable {scope : Scope.{u}}

def ofGenerated (old : SignatureNativePrefixLexicalSites.Site P.paths scope) : Site P scope :=
  ⟨old.input, P.generated_supported old.generated, old.parameter, old.chart, old.over⟩

/-- Follow a strict native projection while retaining the original
two-zone chart and its actual external parameter. -/
def reindex (old : Site P scope) {A : Shape P.paths} (supported : P.Supported A)
    (prior : Morphism A old.input) : Site P scope :=
  ⟨A, supported, prior.thenMap old.parameter, fun X => (prior.map X).thenMap (old.chart X),
    fun X => congrArg (prior.map X).thenMap (old.over X)⟩

end Site

/-- A supported native universe arity supplies its actual Russell
observation at every model and generalized cube. -/
structure Universe (P : Prefix B) where
  arity : Shape P.paths
  supported : P.Supported arity
  observe : ∀ X, Map (arity.space X) russellUniverse.{u}

namespace Universe

def ofGenerated (old : SignatureNativePrefixBasedCodeMotiveSite.Universe P) : Universe P :=
  ⟨old.arity, P.generated_supported old.generated, old.observe⟩

end Universe

variable {scope : Scope.{u}}

structure Center (site : Site P scope) (U : Universe P) (code : Term scope.total russellUniverse.{u}) where
  native : Morphism site.input U.arity
  observes : ∀ X, (native.map X).thenMap (U.observe X) = (site.chart X).thenMap code.name

namespace Center

def ofGenerated {host : Host.{u}} {site : SignatureNativePrefixLexicalSites.Site P.paths scope}
    {U : SignatureNativePrefixBasedCodeMotiveSite.Universe P} {source : RawTerm} {code : Term scope.total russellUniverse.{u}}
    (old : SignatureNativePrefixBasedCodeMotiveSite.Center host site U source code) :
    Center (Site.ofGenerated site) (Universe.ofGenerated U) code :=
  ⟨old.native, old.observes⟩

def reindex {site : Site P scope} {U : Universe P} {code : Term scope.total russellUniverse.{u}}
    (old : Center site U code) {A : Shape P.paths} (supported : P.Supported A) (before : Morphism A site.input) :
    Center (site.reindex supported before) U code where
  native := before.thenMap old.native
  observes X := congrArg (before.map X).thenMap (old.observes X)

end Center

private def unit : Context.{u} where
  At _ := PUnit
  restrict _ _ := PUnit.unit
  identity _ := rfl
  compose _ _ _ := rfl
  congruent := by intros; rfl

private abbrev final := external P.paths unit.{u}

private def dismiss (S : Shape P.paths) : Morphism S (final (P := P)) where
  map _ := ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩
  natural _ := Map.equal_of_apply_eq fun _ => rfl
  preserves _ := Map.equal_of_apply_eq fun _ => rfl

variable {site : Site P scope} {U : Universe P} {code : Term scope.total russellUniverse.{u}} (center : Center site U code)

private abbrev over := dismiss U.arity
private abbrev index := dismiss site.input

private theorem fixedIndex : center.native.thenMap (over (U := U)) = index (site := site) :=
  Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => rfl)

abbrev arity := based over index center.native (fixedIndex center)
abbrev prior := argument over index center.native (fixedIndex center)
abbrev line := whole over index center.native (fixedIndex center)
abbrev reached := (line center).thenMap (endpointMorphism U.arity true)
abbrev refl := reflexivity over index center.native (fixedIndex center)
abbrev contract := contraction over index center.native (fixedIndex center)
abbrev binder := Binder.codes code.name

private abbrev indexLine := (index (site := site)).thenMap (constantMorphism (final (P := P)))

private theorem input_cap : center.native.thenMap (over (U := U)) =
    (indexLine (site := site)).thenMap (endpointMorphism (final (P := P)) false) :=
  (fixedIndex center).trans (Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => rfl))

/-- The based arity is the actual pullback of the relative lower map,
and its support follows from the two original supported shapes. -/
def aritySupported : P.Supported (arity center) :=
  fun a b fib =>
    let cone := (P.pullback a b fib).1.cone
    let terminalSupport := P.generated_supported (.fixed unit) a b fib
    let codesSupport := U.supported a b fib
    let lowerSupport := compatibility_pullback cone (over (U := U)) (endpointMorphism (final (P := P)) false)
      codesSupport (path_pullback cone terminalSupport) terminalSupport
    show SignatureNativePrefixShapePullbacks.AtPullback (fillers over center.native indexLine (input_cap center)) cone from
      compatibility_pullback cone (request over center.native indexLine (input_cap center)) (lower over)
        (site.supported a b fib) (path_pullback cone codesSupport) lowerSupport

theorem refl_prior : (refl center).thenMap (prior center) = Morphism.id site.input :=
  SignatureNativePrefixBasedContext.reflexivity_argument _ _ _ _

theorem refl_whole : (refl center).thenMap (line center) = center.native.thenMap (constantMorphism U.arity) :=
  SignatureNativePrefixBasedContext.reflexivity_whole _ _ _ _

theorem contract_prior : (contract center).thenMap (pathMorphism (prior center)) =
    (prior center).thenMap (constantMorphism site.input) :=
  SignatureNativePrefixBasedContext.contraction_argument _ _ _ _

theorem contract_false : (contract center).thenMap (endpointMorphism (arity center) false) =
    (prior center).thenMap (refl center) :=
  SignatureNativePrefixBasedContext.contraction_false _ _ _ _

theorem contract_true : (contract center).thenMap (endpointMorphism (arity center) true) = Morphism.id _ :=
  SignatureNativePrefixBasedContext.contraction_true _ _ _ _

variable (X : P.models.Obj)

private theorem names_start {d : Nat} (probe : ((arity center).space X).At d) :
    russellUniverse.restrict ((U.observe X).apply probe.val.2) (CubeSub.close false) =
      code.name.apply ((site.chart X).apply probe.val.1) :=
  ((U.observe X).natural probe.val.2 (CubeSub.close false)).trans
    ((congrArg (U.observe X).apply (congrArg (fun projection => projection.val.1) probe.property)).trans
      (congrArg (fun map => map.apply probe.val.1) (center.observes X)))

/-- The actual complete code path and its old parameter determine the
lexical chart of the two motive binders. -/
def chart : Map ((arity center).space X) (binder (code := code)).scope where
  apply probe := PointedFamily.constantPath code.name ((site.chart X).apply probe.val.1)
    ((U.observe X).apply probe.val.2) (names_start center X probe)
  natural probe sub := PointedFamily.Based.equal ((site.chart X).natural probe.val.1 sub)
    (Sigma.ext (restrict_weaken_lift scope.total ((site.chart X).apply probe.val.1) sub |>.trans
      (congrArg (fun point => scope.total.restrict point CubeSub.weaken) ((site.chart X).natural probe.val.1 sub)))
      (heq_of_eq ((U.observe X).natural probe.val.2 sub.lift)))

def opened : Site P (scope.underMotive (binder (code := code))) where
  input := arity center
  supported := aritySupported center
  parameter := (prior center).thenMap site.parameter
  chart := chart center
  over X := congrArg ((prior center).map X).thenMap (site.over X)

theorem chart_prior : (chart center X).thenMap (binder (code := code)).forget =
    ((prior center).map X).thenMap (site.chart X) := rfl

theorem chart_whole {d : Nat} (probe : ((arity center).space X).At d) :
    ((chart center X).apply probe).path.2 = (U.observe X).apply (((line center).map X).apply probe) := rfl

theorem chart_reached {d : Nat} (probe : ((arity center).space X).At d) :
    ((binder (code := code)).endpoint.apply ((chart center X).apply probe)).2 =
      (U.observe X).apply (((reached center).map X).apply probe) :=
  (U.observe X).natural probe.val.2 (CubeSub.close true)

theorem chart_reflexivity : ((refl center).map X).thenMap (chart center X) =
    (site.chart X).thenMap (binder (code := code)).refl := by
  apply Map.equal_of_apply_eq
  intro d point
  refine PointedFamily.Based.equal rfl (Sigma.ext rfl (heq_of_eq ?_))
  exact ((U.observe X).natural ((center.native.map X).apply point) CubeSub.weaken).symm.trans
    (congrArg (fun value => russellUniverse.restrict value CubeSub.weaken)
      (congrArg (fun map => map.apply point) (center.observes X)))

theorem chart_contraction {d : Nat} (probe : ((arity center).space X).At d) :
    (chart center X).apply (((contract center).map X).apply probe) =
      (binder (code := code)).pointed.contraction ((chart center X).apply probe) := by
  let earlier := (site.chart X).apply probe.val.1
  have param := ((site.chart X).natural probe.val.1 CubeSub.weaken).symm
  refine PointedFamily.Based.equal param (Sigma.ext ?_ ?_)
  · exact (congrArg (fun base => scope.total.restrict base CubeSub.weaken) param).trans
      ((scope.total.compose earlier CubeSub.weaken CubeSub.weaken).trans
        (scope.total.compose earlier CubeSub.weaken (Connection.diagonal d)).symm)
  · exact heq_of_eq ((U.observe X).natural probe.val.2 (Connection.diagonal d)).symm

/-- The strict whole path has its prescribed native lower face on the
entire resolved arity. Lexical observation may be available at selected probes. -/
structure NativePath where
  value : Morphism site.input (pathShape U.arity)
  starts : value.thenMap (endpointMorphism U.arity false) = center.native

def NativePath.reindex (path : NativePath center) {A : Shape P.paths}
    (supported : P.Supported A) (before : Morphism A site.input) : NativePath (center.reindex supported before) where
  value := before.thenMap path.value
  starts := congrArg before.thenMap path.starts

variable (native : NativePath center)

def actualAt : Morphism site.input (arity center) :=
  name over index center.native (fixedIndex center) (Morphism.id site.input) native.value native.starts
    (Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => rfl))

theorem actualAt_prior : (actualAt center native).thenMap (prior center) = Morphism.id site.input :=
  Morphism.ext (funext fun _ => rfl)

theorem actualAt_whole : (actualAt center native).thenMap (line center) = native.value :=
  Morphism.ext (funext fun _ => rfl)

section Call

variable {host : Host.{u}} {start motive method endpoint proof : RawTerm}
  (found : Elimination host scope start motive method endpoint proof) (center : Center site U found.first)

theorem actualAt_chart (path : NativePath center) (X : P.models.Obj) {d : Nat} (point : (site.input.space X).At d)
    (observes : (U.observe X).apply ((path.value.map X).apply point) = found.selected.line.value ((site.chart X).apply point)) :
    (chart center X).apply (((actualAt center path).map X).apply point) =
      found.selected.arguments.identity.apply ((site.chart X).apply point) := by
  let parameter := (site.chart X).apply point
  let selected := found.selected.arguments.identity.apply parameter
  have same := found.selected.arguments.parameter_at parameter
  refine PointedFamily.Based.equal same.symm (Sigma.ext ?_ ?_)
  · exact (congrArg (fun base => scope.total.restrict base CubeSub.weaken) same.symm).trans selected.along.symm
  · exact heq_of_eq (observes.trans (found.selected.arguments_whole parameter).symm)

/-- A later checked proof can be interpreted by a strict full path on
the earlier resolved arity. The kernel's lexical read is checked there. -/
structure CallPath where
  value : Morphism site.input (pathShape U.arity)
  starts : value.thenMap (endpointMorphism U.arity false) = center.native
  observation : ∀ X {d : Nat} (point : (site.input.space X).At d),
    (U.observe X).apply ((value.map X).apply point) = found.selected.line.value ((site.chart X).apply point)

variable (path : CallPath found center)

def actual : Morphism site.input (arity center) :=
  actualAt center ⟨path.value, path.starts⟩

theorem actual_prior : (actual found center path).thenMap (prior center) = Morphism.id site.input :=
  Morphism.ext (funext fun _ => rfl)

theorem actual_whole : (actual found center path).thenMap (line center) = path.value :=
  Morphism.ext (funext fun _ => rfl)

theorem actual_chart (X : P.models.Obj) :
    ((actual found center path).map X).thenMap (chart center X) =
      (site.chart X).thenMap found.selected.arguments.identity := by
  exact Map.equal_of_apply_eq fun point => actualAt_chart found center ⟨path.value, path.starts⟩ X point (path.observation X point)

end Call

end
end NatCubical.Glue.Sections.SignatureNativeSupportedBasedCodeMotive

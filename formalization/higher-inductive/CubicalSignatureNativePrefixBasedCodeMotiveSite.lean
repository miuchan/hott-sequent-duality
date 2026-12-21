import CubicalSignatureNativePrefixBasedMotiveSite
import CubicalSignatureNativePrefixCodeJSource

namespace NatCubical.Glue.Sections.SignatureNativePrefixBasedCodeMotiveSite

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context Binder)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape Morphism external)
open SignatureNativePrefixExactExpressions (Generated)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixTermExpressions (Substitution)
open SignatureNativePrefixArityLimits (pathShape pathMorphism endpointMorphism constantMorphism)
open SignatureNativePrefixBasedContext (based argument whole reflexivity contraction name generated)
open SignatureNativePrefixExternalBindings (externalMap)
open SignatureNativeArityMotionPaths (motion_constant)
open SignatureNativePrefixCodeJSource (Elimination)
open BasedIdentity (PointedFamily)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths (applyPaths paths constant)

universe u

noncomputable section

private def unit : Context.{u} where
  At _ := PUnit
  restrict _ _ := PUnit.unit
  identity _ := rfl
  compose _ _ _ := rfl
  congruent := by intros; rfl

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}

private abbrev final := external P.paths unit.{u}

private def dismiss (S : Shape P.paths) : Morphism S (final (P := P)) where
  map _ := ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩
  natural _ := Map.equal_of_apply_eq fun _ => rfl
  preserves _ := Map.equal_of_apply_eq fun _ => rfl

/-- A universe arity is an evaluated native shape with actual modelwise
    Russell names. Strict model maps need not leave those names constant. -/
structure Universe (P : Prefix B) where
  arity : Shape P.paths
  generated : Generated P.paths arity
  observe : ∀ X, Map (arity.space X) russellUniverse.{u}

/-- In particular the fixed external Russell universe can represent
    code lines whose model motion is constant. -/
def Universe.external (P : Prefix B) : Universe P where
  arity := SignatureNativePrefixExpressions.external P.paths russellUniverse.{u}
  generated := .fixed russellUniverse
  observe _ := Map.identityMap russellUniverse

/-- The actual written start and its evaluated name in that universe. -/
structure Center (host : Host.{u}) (site : Site P.paths scope) (U : Universe P)
    (written : RawTerm) (code : Term scope.total russellUniverse.{u}) where
  checked : RawTerm.code host scope written = some code
  native : Morphism site.input U.arity
  observes : ∀ X, (native.map X).thenMap (U.observe X) = (site.chart X).thenMap code.name

variable {U : Universe P} {written : RawTerm} {code : Term scope.total russellUniverse.{u}}
  (center : Center host site U written code)

private abbrev over := dismiss U.arity
private abbrev index := dismiss site.input

private theorem fixedIndex : center.native.thenMap (over (U := U)) = index (site := site) :=
  Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => rfl)

abbrev arity := based over index center.native (fixedIndex center)
abbrev prior := argument over index center.native (fixedIndex center)
abbrev line := whole over index center.native (fixedIndex center)
abbrev refl := reflexivity over index center.native (fixedIndex center)
abbrev contract := contraction over index center.native (fixedIndex center)
abbrev binder := Binder.codes code.name

variable (X : P.models.Obj)

private theorem names_start {d : Nat} (probe : ((arity center).space X).At d) :
    russellUniverse.restrict ((U.observe X).apply probe.val.2) (CubeSub.close false) =
      code.name.apply ((site.chart X).apply probe.val.1) :=
  ((U.observe X).natural probe.val.2 (CubeSub.close false)).trans
    ((congrArg (U.observe X).apply (congrArg (fun projection => projection.val.1) probe.property)).trans
      (congrArg (fun map => map.apply probe.val.1) (center.observes X)))

/-- The lexical chart is formed from the actual whole Russell name of
    the evaluated proof, at the original untouched parameter. -/
def chart : Map ((arity center).space X) (binder (code := code)).scope where
  apply probe := PointedFamily.constantPath code.name ((site.chart X).apply probe.val.1)
    ((U.observe X).apply probe.val.2) (names_start center X probe)
  natural probe sub :=
    PointedFamily.Based.equal ((site.chart X).natural probe.val.1 sub)
      (Sigma.ext (restrict_weaken_lift scope.total ((site.chart X).apply probe.val.1) sub |>.trans
        (congrArg (fun point => scope.total.restrict point CubeSub.weaken) ((site.chart X).natural probe.val.1 sub)))
        (heq_of_eq ((U.observe X).natural probe.val.2 sub.lift)))

/-- Open the very binders of the native universe-code motive. -/
def opened : Site P.paths (scope.underMotive (binder (code := code))) where
  input := arity center
  generated := generated over index center.native (fixedIndex center) site.generated U.generated (.fixed unit)
  parameter := (prior center).thenMap site.parameter
  chart := chart center
  over X := congrArg ((prior center).map X).thenMap (site.over X)

theorem chart_prior : (chart center X).thenMap (binder (code := code)).forget =
    ((prior center).map X).thenMap (site.chart X) :=
  rfl

theorem chart_whole {d : Nat} (probe : ((arity center).space X).At d) :
    ((chart center X).apply probe).path.2 = (U.observe X).apply (((line center).map X).apply probe) :=
  rfl

theorem chart_reached {d : Nat} (probe : ((arity center).space X).At d) :
    ((binder (code := code)).endpoint.apply ((chart center X).apply probe)).2 =
      (U.observe X).apply ((U.arity.space X).restrict (((line center).map X).apply probe) (CubeSub.close true)) :=
  (U.observe X).natural probe.val.2 (CubeSub.close true)

theorem chart_reflexivity : ((refl center).map X).thenMap (chart center X) =
    (site.chart X).thenMap (binder (code := code)).refl := by
  apply Map.equal_of_apply_eq
  intro d point
  refine PointedFamily.Based.equal rfl (Sigma.ext rfl (heq_of_eq ?_))
  exact ((U.observe X).natural ((center.native.map X).apply point) CubeSub.weaken).symm.trans
    (congrArg (fun value => russellUniverse.restrict value CubeSub.weaken)
      (congrArg (fun map => map.apply point) (center.observes X)))

/-- The contraction uses the actual same connection in the complete
    evaluated proof and in the opened lexical Russell argument. -/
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

def methodSite : Substitution site (opened center) :=
  ⟨refl center, (binder (code := code)).refl, fun X => (chart_reflexivity center X).symm⟩

section Call

variable {start motive method endpoint proof : RawTerm}
  (found : Elimination host scope start motive method endpoint proof)
  (center : Center host site U start found.first)

/-- A represented occurrence observes the entire checked code proof.
    Neither the strict model map nor its signed family maps alone are
    required to determine that observation. -/
structure CallPath where
  value : Morphism site.input (pathShape U.arity)
  starts : value.thenMap (endpointMorphism U.arity false) = center.native
  observation : ∀ X {d : Nat} (point : (site.input.space X).At d),
    (U.observe X).apply ((value.map X).apply point) = found.selected.line.value ((site.chart X).apply point)

variable (path : CallPath found center)

def actual : Morphism site.input (arity center) :=
  name over index center.native (fixedIndex center) (Morphism.id site.input) path.value path.starts
    (Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => rfl))

theorem actual_prior : (actual found center path).thenMap (prior center) = Morphism.id site.input :=
  Morphism.ext (funext fun _ => rfl)

theorem actual_whole : (actual found center path).thenMap (line center) = path.value :=
  Morphism.ext (funext fun _ => rfl)

/-- The evaluated call uses the exact simultaneous substitution selected
    by the native kernel from its actual original code-identity proof. -/
theorem actual_chart (X : P.models.Obj) :
    ((actual found center path).map X).thenMap (chart center X) =
      (site.chart X).thenMap found.selected.arguments.identity := by
  apply Map.equal_of_apply_eq
  intro d point
  let parameter := (site.chart X).apply point
  let selected := found.selected.arguments.identity.apply parameter
  have same := found.selected.arguments.parameter_at parameter
  refine PointedFamily.Based.equal same.symm (Sigma.ext ?_ ?_)
  · exact (congrArg (fun base => scope.total.restrict base CubeSub.weaken) same.symm).trans selected.along.symm
  · exact heq_of_eq ((path.observation X point).trans (found.selected.arguments_whole parameter).symm)

def callSubstitution : Substitution site (opened center) :=
  ⟨actual found center path, found.selected.arguments.identity, fun X => (actual_chart found center path X).symm⟩


end Call

section External

variable {start motive method endpoint proof : RawTerm}
  (found : Elimination host scope start motive method endpoint proof)
  (lexical : Morphism site.input (external P.paths scope.total))
  (names : ∀ X, lexical.map X = site.chart X)

private def nativeProof : Map scope.total (paths russellUniverse.{u}) :=
  ⟨found.selected.line.value, found.selected.line.natural⟩

private def proofMorphism :
    Morphism (external P.paths scope.total) (pathShape (Universe.external P).arity) where
  map _ := nativeProof found
  natural _ := rfl
  preserves _ :=
    (congrArg (nativeProof found).thenMap (motion_constant (Map.identityMap russellUniverse.{u}))).trans
      (Map.equal_of_apply_eq fun point => (nativeProof found).natural point CubeSub.weaken)

/-- When a lexical chart itself is evaluated through a fixed external
    shape, its checked starting code is an evaluated universe point. -/
def externalCenter : Center host site (Universe.external P) start found.first where
  checked := found.startAt
  native := lexical.thenMap (externalMap (P := P.paths) found.first.name)
  observes X := congrArg (fun map => map.thenMap found.first.name) (names X)

/-- Under the same evaluated lexical chart, the native proof reader
    supplies the entire universe path directly. No further path motion
    or signed code observation is supplied. -/
def externalCallPath : CallPath found (externalCenter found lexical names) where
  value := lexical.thenMap (proofMorphism (P := P) found)
  starts := Morphism.ext (funext fun X => Map.equal_of_apply_eq fun point =>
    (found.selected.line.end_at ((lexical.map X).apply point) false).trans
      (congrArg (fun map => map.apply ((lexical.map X).apply point)) found.selected.left_face))
  observation X {_} point := congrArg (fun (map : Map (site.input.space X) scope.total) => found.selected.line.value (map.apply point)) (names X)

end External
end
end NatCubical.Glue.Sections.SignatureNativePrefixBasedCodeMotiveSite

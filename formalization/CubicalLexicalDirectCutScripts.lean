import CubicalLexicalDirectPrincipalPeaks

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open BoundSides (Dimension)
open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open Lexical (SubstitutionContext)
open LexicalSubstitution (Geometry)

/-- Replace the written substitution and its interpretation
certificate, keeping the two declared telescopes and all formations. -/
def recodeCut (ctx : SubstitutionContext)
    (written : LexicalSubstitution ctx.n ctx.source.dimensionCount ctx.m ctx.target.dimensionCount)
    (geometry : Geometry ctx.source ctx.target written) : SubstitutionContext :=
  ⟨ctx.source, ctx.target, written, geometry, ctx.sourceDecls, ctx.targetDecls⟩

/-- Identify two spellings of a cut when they have the identical
interpreted map and declared telescopes. Every surrounding syntactic
constructor, annotation, guard and selected position is retained. -/
inductive ScriptEquivalent : {context : Presheaf.{0}} → {count : Nat} →
    {scope : Telescope context count} → {decls : VariableDeclarations scope} →
    CutSource scope decls → CutSource scope decls → Prop
  | refl (term : CutSource scope decls) : ScriptEquivalent term term
  | symm {first next : CutSource scope decls} : ScriptEquivalent first next → ScriptEquivalent next first
  | trans {first middle last : CutSource scope decls} :
      ScriptEquivalent first middle → ScriptEquivalent middle last → ScriptEquivalent first last
  | ascribeBuilt {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {first next : CutSource scope decls}
      (type : Expr .formation count scope.dimensionCount) :
      ScriptEquivalent first next → ScriptEquivalent (.ascribeBuilt type first) (.ascribeBuilt type next)
  | ascribeBuiltCode {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {first next : CutSource scope decls}
      (code : Expr .code count scope.dimensionCount) :
      ScriptEquivalent first next → ScriptEquivalent (.ascribeBuiltCode code first) (.ascribeBuiltCode code next)
  | cut (ctx : SubstitutionContext)
      (written : LexicalSubstitution ctx.n ctx.source.dimensionCount ctx.m ctx.target.dimensionCount)
      (geometry : Geometry ctx.source ctx.target written) (same : ctx.geometry.map = geometry.map)
      {first next : CutSource ctx.source ctx.sourceDecls} :
      ScriptEquivalent first next → ScriptEquivalent (.cut ctx first) (.cut (recodeCut ctx written geometry) next)
  | lambda {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {domain : Small context} (head : Derivation context domain)
      {first next : CutSource (.term scope domain) (decls.termExtension head)} :
      ScriptEquivalent first next →
      ScriptEquivalent (decls := decls) (.lambda head first) (.lambda head next)
  | apply {fn nextFn arg nextArg : CutSource scope decls} :
      ScriptEquivalent fn nextFn → ScriptEquivalent arg nextArg →
      ScriptEquivalent (.apply fn arg) (.apply nextFn nextArg)
  | pair {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {domain : Small context} {family : Small domain.family.total}
      (head : Derivation context domain) (tail : Derivation _ family)
      {first nextFirst second nextSecond : CutSource scope decls} :
      ScriptEquivalent first nextFirst → ScriptEquivalent second nextSecond →
      ScriptEquivalent (.pair head tail first second) (.pair head tail nextFirst nextSecond)
  | first {term next : CutSource scope decls} : ScriptEquivalent term next → ScriptEquivalent (.first term) (.first next)
  | second {term next : CutSource scope decls} : ScriptEquivalent term next → ScriptEquivalent (.second term) (.second next)
  | pathAbstract {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {body next : CutSource scope.dimension decls.dimensionExtension} :
      ScriptEquivalent body next → ScriptEquivalent (decls := decls) (.pathAbstract body) (.pathAbstract next)
  | pathAt {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} (family : Expr .formation count (scope.dimensionCount + 1))
      {low nextLow high nextHigh : CutSource scope decls}
      {body nextBody : CutSource scope.dimension decls.dimensionExtension} :
      ScriptEquivalent low nextLow → ScriptEquivalent high nextHigh → ScriptEquivalent body nextBody →
      ScriptEquivalent (.pathAt family low high body) (.pathAt family nextLow nextHigh nextBody)
  | pathApply {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} (position : Dimension scope.dimensionCount)
      {term next : CutSource scope decls} :
      ScriptEquivalent term next → ScriptEquivalent (.pathApply term position) (.pathApply next position)
  | glue {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} (formed : DependentGlue.Formation context)
      {base nextBase : CutSource scope decls}
      {part nextPart : CutSource (.face scope formed.input.face) (decls.faceExtension formed.input.face)} :
      ScriptEquivalent base nextBase → ScriptEquivalent part nextPart →
      ScriptEquivalent (.glue formed base part) (.glue formed nextBase nextPart)
  | unglue {term next : CutSource scope decls} : ScriptEquivalent term next → ScriptEquivalent (.unglue term) (.unglue next)
  | compose {context : Presheaf.{0}} {count arity : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} (family : Expr .formation count (scope.dimensionCount + 1))
      (guards : Fin arity → WrittenFace scope) {cap nextCap : CutSource scope decls}
      {walls nextWalls : (i : Fin arity) → CutSource (.dimension (.face scope (guards i).interpret.face))
        (decls.faceExtension (guards i).interpret.face).dimensionExtension} :
      ScriptEquivalent cap nextCap → (∀ i, ScriptEquivalent (walls i) (nextWalls i)) →
      ScriptEquivalent (.compose family cap guards walls) (.compose family nextCap guards nextWalls)

theorem ScriptEquivalent.eliminate_eq {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {first next : CutSource scope decls}
    (same : ScriptEquivalent first next) (host : Host) :
    eliminate host first = eliminate host next := by
  induction same with
  | refl _ => rfl
  | symm _ same => exact same.symm
  | trans _ _ first next => exact first.trans next
  | ascribeBuilt _ _ same => simp only [eliminate, same]
  | ascribeBuiltCode _ _ same => simp only [eliminate, same]
  | cut ctx written geometry chosen _ same =>
    simp only [eliminate, recodeCut, same, chosen]
  | lambda _ _ same => simp only [eliminate, same]
  | apply _ _ fn arg => simp only [eliminate, fn, arg]
  | pair _ _ _ _ first next => simp only [eliminate, first, next]
  | first _ same => simp only [eliminate, same]
  | second _ same => simp only [eliminate, same]
  | pathAbstract _ same => simp only [eliminate, same]
  | pathAt _ _ _ _ low high body => simp only [eliminate, low, high, body]
  | pathApply _ _ same => simp only [eliminate, same]
  | glue _ _ _ whole part => simp only [eliminate, whole, part]
  | unglue _ same => simp only [eliminate, same]
  | compose _ _ _ _ cap walls =>
    simp only [eliminate, cap, funext walls]

theorem ScriptEquivalent.compile_eq {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {first next : CutSource scope decls}
    (same : ScriptEquivalent first next) (host : Host) :
    compile host first = compile host next :=
  congrArg (Option.map (fun read : SurfaceReading scope => ParameterSurface.decorated read.term))
    (same.eliminate_eq host)

theorem ScriptEquivalent.weight_eq {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {first next : CutSource scope decls}
    (same : ScriptEquivalent first next) : first.reductionWeight = next.reductionWeight := by
  induction same with
  | refl _ => rfl
  | symm _ same => exact same.symm
  | trans _ _ first next => exact first.trans next
  | ascribeBuilt _ _ same => simp only [reductionWeight, same]
  | ascribeBuiltCode _ _ same => simp only [reductionWeight, same]
  | cut ctx written geometry chosen _ same =>
    change _ + 1 = _ + 1
    exact congrArg (· + 1) same
  | lambda _ _ same => simp only [reductionWeight, same]
  | apply _ _ fn arg => simp only [reductionWeight, fn, arg]
  | pair _ _ _ _ first next => simp only [reductionWeight, first, next]
  | first _ same => simp only [reductionWeight, same]
  | second _ same => simp only [reductionWeight, same]
  | pathAbstract _ same => simp only [reductionWeight, same]
  | pathAt _ _ _ _ low high body => simp only [reductionWeight, low, high, body]
  | pathApply _ _ same => simp only [reductionWeight, same]
  | glue _ _ _ whole part => simp only [reductionWeight, whole, part]
  | unglue _ same => simp only [reductionWeight, same]
  | compose _ _ _ _ cap walls => simp only [reductionWeight, cap, funext walls]

def scriptSetoid {context : Presheaf.{0}} (scope : Telescope context count) (decls : VariableDeclarations scope) :
    Setoid (CutSource scope decls) where
  r := ScriptEquivalent
  iseqv := ⟨ScriptEquivalent.refl, ScriptEquivalent.symm, ScriptEquivalent.trans⟩

abbrev ScriptClass {context : Presheaf.{0}} (scope : Telescope context count) (decls : VariableDeclarations scope) :=
  Quotient (scriptSetoid scope decls)

def scriptClass {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
    (term : CutSource scope decls) : ScriptClass scope decls :=
  Quotient.mk _ term

def compileScriptClass (host : Host) {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} : ScriptClass scope decls → Option (ParameterSurface scope) :=
  Quotient.lift (compile host) (fun _ _ same => ScriptEquivalent.compile_eq same host)

def scriptClassWeight {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} : ScriptClass scope decls → Nat :=
  Quotient.lift reductionWeight (fun _ _ same => ScriptEquivalent.weight_eq same)

/-- Lift the checked principal reduction to script classes. A step
is witnessed by an actual reduction of concrete representatives. -/
inductive ScriptClassStep (host : Host) {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} : ScriptClass scope decls → ScriptClass scope decls → Prop
  | represented {first next : CutSource scope decls} :
      PrincipalStep host first next → ScriptClassStep host (scriptClass first) (scriptClass next)

theorem ScriptClassStep.stronglyNormalizing {host : Host} {context : Presheaf.{0}}
    {scope : Telescope context count} {decls : VariableDeclarations scope} :
    WellFounded (fun next first : ScriptClass scope decls => ScriptClassStep host first next) := by
  apply Subrelation.wf _ (measure scriptClassWeight).wf
  intro next first move
  cases move with
  | represented step => exact step.decreases (principalRules_decrease host)

theorem ScriptClassStep.reading_eq {host : Host} {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {first next : ScriptClass scope decls}
    (move : ScriptClassStep host first next) (receiver : Conversions) :
    (compileScriptClass host first).bind (ParameterSurface.infer receiver) =
      (compileScriptClass host next).bind (ParameterSurface.infer receiver) := by
  cases move with
  | represented step =>
    change (compile host _).bind (ParameterSurface.infer receiver) =
      (compile host _).bind (ParameterSurface.infer receiver)
    rw [observe_compiled, observe_compiled]
    exact (step.toEquality (principalRules_sound host)).observe_eq

/-- Two actual lambda reductions can write their argument differently.
The argument derivation and selected conversion still determine one
geometric section, so the residual cuts are script-equivalent. -/
theorem lambda_script_equivalent {host : Host} {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {domain : Small context} (head : Derivation context domain)
    (body : CutSource (.term scope domain) (decls.termExtension head)) {arg : CutSource scope decls}
    {first next : SurfaceReading scope} {usedFirst usedNext : SurfaceAt scope head}
    (argFirst : Derives host arg first) (argNext : Derives host arg next)
    (chosenFirst : first.coerce host.lexical.conversions head = some usedFirst)
    (chosenNext : next.coerce host.lexical.conversions head = some usedNext)
    (firstScript nextScript : LexicalTerm count scope.dimensionCount) :
    ScriptEquivalent (.cut (SubstitutionContext.singleTerm decls head firstScript usedFirst.member) body)
      (.cut (SubstitutionContext.singleTerm decls head nextScript usedNext.member) body) := by
  have readsSame := sameReading argFirst argNext
  subst next
  have conversionsSame := Option.some.inj (chosenFirst.symm.trans chosenNext)
  subst usedNext
  exact .cut (SubstitutionContext.singleTerm decls head firstScript usedFirst.member)
    (.singleTerm nextScript) (Geometry.singleTerm scope nextScript usedFirst.member) rfl (.refl body)

theorem PrincipalRoot.lambda_classes_eq {host : Host} {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {domain : Small context} {head : Derivation context domain}
    {body : CutSource (.term scope domain) (decls.termExtension head)} {arg first next : CutSource scope decls}
    (left : PrincipalRoot host (.apply (.lambda head body) arg) first)
    (right : PrincipalRoot host (.apply (.lambda head body) arg) next) :
    scriptClass first = scriptClass next := by
  cases left with
  | lambda _ argFirst chosenFirst firstScript =>
    cases right with
    | lambda _ argNext chosenNext nextScript =>
      exact Quotient.sound (lambda_script_equivalent head body argFirst argNext chosenFirst chosenNext firstScript nextScript)

theorem ScriptEquivalent.passiveSpine_eq {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {first next : CutSource scope decls} (same : ScriptEquivalent first next) :
    first.passiveSpine = next.passiveSpine := by
  induction same with
  | refl _ => rfl
  | symm _ same => exact same.symm
  | trans _ _ first next => exact first.trans next
  | cut _ _ _ _ _ same => simp only [passiveSpine, same] <;> rfl
  | ascribeBuilt _ _ same => simp only [passiveSpine, same]
  | ascribeBuiltCode _ _ same => simp only [passiveSpine, same]
  | _ => rfl

def scriptClassSpine {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} : ScriptClass scope decls → Option PassiveSpine :=
  Quotient.lift passiveSpine (fun _ _ same => ScriptEquivalent.passiveSpine_eq same)

theorem ScriptClassStep.spineStep {host : Host} {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {first next : ScriptClass scope decls}
    (move : ScriptClassStep host first next) :
    SpineStep host scope decls (scriptClassSpine first) (scriptClassSpine next) := by
  cases move with
  | represented step => exact ⟨_, _, rfl, rfl, step⟩

abbrev ScriptClassSteps (host : Host) {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} :=
  SimpleFunctions.ReductionPath (ScriptClassStep host (decls := decls))

/-- The exact script quotient removes the lambda spelling fork. A
declaration with a checked Path endpoint still has a structural fork:
the two branches have distinct passive spines. -/
theorem scriptClasses_declared_path_fork :
    ∃ (host : Host) (decls : VariableDeclarations (Telescope.empty PresheafNat.terminal))
      (source first next : ScriptClass (Telescope.empty PresheafNat.terminal) decls),
      ScriptClassStep host source first ∧ ScriptClassStep host source next ∧
      (∀ receiver, (compileScriptClass host first).bind (ParameterSurface.infer receiver) =
        (compileScriptClass host next).bind (ParameterSurface.infer receiver)) ∧
      ¬ ∃ common, ScriptClassSteps host first common ∧ ScriptClassSteps host next common := by
  obtain ⟨host, decls, source, first, next, leftStep, rightStep, leftSpine, rightSpine, _⟩ :=
    PrincipalPathPeakExample.exists_declared_path_spine_peak
  let left := ScriptClassStep.represented leftStep
  let right := ScriptClassStep.represented rightStep
  refine ⟨host, decls, scriptClass source, scriptClass first, scriptClass next,
    left, right, fun receiver => (left.reading_eq receiver).symm.trans (right.reading_eq receiver), ?_⟩
  rintro ⟨common, firstPath, nextPath⟩
  have left := firstPath.lift scriptClassSpine (fun step => SimpleFunctions.ReductionPath.single step.spineStep)
  have right := nextPath.lift scriptClassSpine (fun step => SimpleFunctions.ReductionPath.single step.spineStep)
  change SimpleFunctions.ReductionPath _ first.passiveSpine (scriptClassSpine common) at left
  change SimpleFunctions.ReductionPath _ next.passiveSpine (scriptClassSpine common) at right
  rw [leftSpine] at left
  rw [rightSpine] at right
  have different : PassiveSpine.cut (.ascribe .name) ≠ .ascribe .name := by
    intro same
    cases same
  exact (SpineStep.no_common_reduct (host := host) (scope := Telescope.empty PresheafNat.terminal)
    (decls := decls) different) ⟨_, left, right⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

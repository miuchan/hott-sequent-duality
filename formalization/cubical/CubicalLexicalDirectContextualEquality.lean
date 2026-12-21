import CubicalLexicalDirectPrincipalCuts
import CubicalLexicalDirectObservationHeads
import CubicalLexicalDirectObservationBoundary

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open BoundSides (Dimension)
open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open DependentPaths (computedEndpoints formPath)
open Lexical (SubstitutionContext)
open CutBoundary (PrincipalComputation)

private def pullRead {old new : Presheaf.{0}} (change : Map new old) (reading : InferredMember old) :
    InferredMember new :=
  ⟨_, reading.member.pull change, .pull reading.formation change⟩

private def lambdaRead {context : Presheaf.{0}} {domain : Small context} (head : Derivation context domain)
    (reading : InferredMember domain.family.total) : InferredMember context :=
  ⟨_, DependentPiSigma.lambda reading.member, .pi head reading.formation⟩

private def pathRead {context : Presheaf.{0}} (reading : InferredMember (Russell.UATransport.intervalProduct context)) :
    InferredMember context :=
  ⟨_, DependentPaths.abstract reading.member, formPath reading.formation (computedEndpoints reading.member)⟩

private def decodeRead {context : Presheaf.{0}} (reading : Reading context)
    (value : Section reading.formed.expected.type) : InferredMember context :=
  ⟨_, cast (congrArg Section reading.decodes.symm) value, reading.asType.form⟩

private theorem decoded_read_exact {context : Presheaf.{0}} {scope : Telescope context count}
    (reading : Reading context) (body : SurfaceAt scope reading.formed.expected.form) :
    (reading.atDecodedFormation body).term.inferredMember = decodeRead reading body.member := by
  change InferredMember.mk _ (reading.atDecodedFormation body).member
    (reading.atDecodedFormation body).term.read.formation = _
  rw [(reading.atDecodedFormation body).formation, reading.atDecodedFormation_member body]
  rfl

/-- Interpret a written sequent by its native type, section and
formation. Only the lexical leaves still call their own term checker.
The surrounding rules perform their actual observations without
requiring the derivation trees of their operands. -/
def observe (host : Host) :
    {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
      {decls : VariableDeclarations scope} → CutSource scope decls → Option (InferredMember context)
  | _, _, _, decls, .ascribe type term =>
    (checkAscription host decls type term).map SurfaceReading.inferredMember
  | _, _, scope, decls, .ascribeCode code term =>
    (checkDecoded host scope decls code term).map SurfaceReading.inferredMember
  | _, _, scope, decls, .ascribeBuilt type term => do
    let formed ← infer host scope decls type
    let child ← observe host term
    CutBoundary.observeCoercion host.lexical.conversions formed.expected.form child
  | _, _, scope, decls, .ascribeBuiltCode code term => do
    let formed ← infer host scope decls code
    let child ← observe host term
    (CutBoundary.observeSection host.lexical.conversions formed.formed.expected.form child).map (decodeRead formed)
  | _, _, scope, _, .name label => (host.lexical.termName scope label).map SurfaceReading.inferredMember
  | _, _, _, decls, .variable index => some (decls.readVariable index).inferredMember
  | _, _, _, _, .cut ctx term => (observe host term).map (pullRead ctx.geometry.map)
  | _, _, _, _, .lambda head body => (observe host body).map (lambdaRead head)
  | _, _, _, _, .apply fn arg => do
    let fnRead ← observe host fn
    let argRead ← observe host arg
    Observation.apply host.lexical.conversions fnRead argRead
  | _, _, _, _, .pair head tail lhs rhs => do
    let first ← observe host lhs
    match CutBoundary.observeSection host.lexical.conversions head first with
    | none => none
    | some left => do
      let next ← observe host rhs
      (CutBoundary.observeSection host.lexical.conversions (.pull tail left.member) next).map
        (fun right => ⟨_, pairTerm left right, .sigma head tail⟩)
  | _, _, _, _, .first term => (observe host term).bind Observation.first
  | _, _, _, _, .second term => (observe host term).bind Observation.second
  | _, _, _, _, .pathAbstract body => (observe host body).map pathRead
  | _, _, scope, decls, .pathAt family lower upper body => do
    let formed ← infer host scope.dimension decls.dimensionExtension family
    let low ← observe host lower
    let high ← observe host upper
    let line ← observe host body
    CutBoundary.observePath host.lexical formed.expected.form low high line
  | _, _, scope, _, .pathApply term pos =>
    (observe host term).bind (fun reading => Observation.pathApply scope reading pos)
  | _, _, _, _, .glue formed base part => do
    let whole ← observe host base
    let localPart ← observe host part
    CutBoundary.observeGlue host.lexical formed whole localPart
  | _, _, scope, _, .unglue term => (observe host term).bind (Observation.unglue scope)
  | _, _, scope, decls, .compose family cap guards walls => do
    let ambient ← infer host scope.dimension decls.dimensionExtension family
    let lower ← observe host cap
    let sides ← allTable (fun i => observe host (walls i))
    CutBoundary.observeCompose host.lexical ambient lower ⟨_, guards, sides⟩

private theorem observe_bind {A : Type u} {B : Type v} {P : Type w} {Q : Type x}
    (source : Option A) (run : A → Option B) (observeA : A → P) (observeB : B → Q)
    (runObserved : P → Option Q)
    (factor : ∀ value, (run value).map observeB = runObserved (observeA value)) :
    (source.bind run).map observeB = (source.map observeA).bind runObserved := by
  cases source with
  | none => rfl
  | some value => exact factor value

private theorem applied_order (host : Host) {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} (fn arg : CutSource scope decls) :
    eliminate host (.apply fn arg) = (do
      let first ← eliminate host fn
      let second ← eliminate host arg
      first.apply host.lexical.conversions second) := by
  rw [eliminate]
  cases eliminate host fn with
  | none => rfl
  | some fnRead =>
    cases eliminate host arg with
    | none =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      cases fnRead.productHead <;> rfl
    | some second => rfl

/-- The proof-producing compiler and the observation interpreter give
the same complete native reading, including failure. -/
theorem observe_exact (host : Host) {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} (written : CutSource scope decls) :
    (eliminate host written).map SurfaceReading.inferredMember = observe host written := by
  induction written with
  | ascribe type term => rfl
  | ascribeCode code term => rfl
  | name label => rfl
  | «variable» index => rfl
  | ascribeBuilt type term ih =>
    rw [eliminate, observe, ← ih]
    cases infer host _ _ type with
    | none => rfl
    | some formed =>
      cases eliminate host term with
      | none => rfl
      | some reading =>
        simp only [Option.bind_eq_bind, Option.bind_some, Option.map_some]
        rw [← CutBoundary.coerce_observation host.lexical.conversions formed.expected.form reading]
        cases reading.coerce host.lexical.conversions formed.expected.form <;> rfl
  | ascribeBuiltCode code term ih =>
    rw [eliminate, observe, ← ih]
    cases infer host _ _ code with
    | none => rfl
    | some formed =>
      cases eliminate host term with
      | none => rfl
      | some reading =>
        simp only [Option.bind_eq_bind, Option.bind_some, Option.map_some]
        rw [← CutBoundary.coerce_section_observation host.lexical.conversions formed.formed.expected.form reading]
        cases reading.coerce host.lexical.conversions formed.formed.expected.form with
        | none => rfl
        | some operand => exact congrArg some (decoded_read_exact formed operand)
  | cut ctx term ih =>
    rw [eliminate, observe, ← ih]
    cases eliminate host term with
    | none => rfl
    | some reading => exact congrArg some (reading.pull_reading ctx.target ctx.geometry.map)
  | lambda head term ih =>
    rw [eliminate, observe, ← ih]
    cases eliminate host term <;> rfl
  | apply fn arg fnIH argIH =>
    rw [applied_order, observe, ← fnIH, ← argIH]
    cases eliminate host fn with
    | none => rfl
    | some first =>
      cases eliminate host arg with
      | none => rfl
      | some second => exact Observation.apply_exact host.lexical.conversions first second
  | pair head tail lhs rhs firstIH nextIH =>
    rw [eliminate, observe, ← firstIH, ← nextIH]
    cases eliminate host lhs with
    | none => rfl
    | some first =>
      simp only [Option.bind_eq_bind, Option.bind_some, Option.map_some]
      rw [← CutBoundary.coerce_section_observation host.lexical.conversions head first]
      cases first.coerce host.lexical.conversions head with
      | none => rfl
      | some left =>
        cases eliminate host rhs with
        | none => rfl
        | some next =>
          simp only [Option.bind_some, Option.map_some]
          rw [← CutBoundary.coerce_section_observation host.lexical.conversions (.pull tail left.member.member) next]
          cases next.coerce host.lexical.conversions (.pull tail left.member.member) with
          | none => rfl
          | some right =>
            change some (InferredMember.mk _ (pairTerm left.member right.member)
              (.sigma left.term.read.formation tail)) = _
            rw [left.formation]
            rfl
  | first term ih =>
    rw [eliminate, observe, ← ih]
    exact observe_bind (eliminate host term) _ _ _ _ Observation.first_exact
  | second term ih =>
    rw [eliminate, observe, ← ih]
    exact observe_bind (eliminate host term) _ _ _ _ Observation.second_exact
  | pathAbstract term ih =>
    rw [eliminate, observe, ← ih]
    cases eliminate host term <;> rfl
  | pathAt family lower upper body lowIH highIH bodyIH =>
    rename_i localContext localCount localScope localDecls
    rw [eliminate, observe, ← lowIH, ← highIH, ← bodyIH]
    cases infer host localScope.dimension localDecls.dimensionExtension family with
    | none => rfl
    | some formed =>
      cases eliminate host lower with
      | none => rfl
      | some low =>
        cases eliminate host upper with
        | none => rfl
        | some high =>
          cases eliminate host body with
          | none => rfl
          | some line => exact CutBoundary.path_observation _ _ low high line
  | pathApply term position ih =>
    rw [eliminate, observe, ← ih]
    exact observe_bind (eliminate host term) _ _ _ _
      (fun reading => Observation.pathApply_exact reading position)
  | glue formed base part baseIH partIH =>
    rw [eliminate, observe, ← baseIH, ← partIH]
    cases eliminate host base with
    | none => rfl
    | some whole =>
      cases eliminate host part with
      | none => rfl
      | some localPart => exact CutBoundary.glue_observation _ _ whole localPart
  | unglue term ih =>
    rw [eliminate, observe, ← ih]
    exact observe_bind (eliminate host term) _ _ _ _ Observation.unglue_exact
  | compose family cap guards walls capIH wallsIH =>
    rename_i localContext localCount arity localScope localDecls
    rw [eliminate, observe, ← capIH, ← funext wallsIH]
    cases infer host localScope.dimension localDecls.dimensionExtension family with
    | none => rfl
    | some ambient =>
      cases eliminate host cap with
      | none => rfl
      | some lower =>
        simp only [Option.bind_eq_bind, Option.bind_some, Option.map_some]
        rw [← CutBoundary.allTable_observation (fun i => eliminate host (walls i))
          (fun _ reading => reading.inferredMember)]
        cases allTable (fun i => eliminate host (walls i)) with
        | none => rfl
        | some selected => exact CutBoundary.compose_observation _ _ lower ⟨_, guards, selected⟩

theorem observe_compiled (host : Host) {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} (written : CutSource scope decls) (receiver : Conversions) :
    (compile host written).bind (ParameterSurface.infer receiver) = observe host written := by
  rw [← observe_exact host written]
  unfold compile
  cases eliminate host written <;> rfl

/-- The compatible equivalence generated by the checked principal
computations. The parameters of each surrounding rule remain its
actual written formation, scope, guard and operand order. -/
inductive ContextualEquality (host : Host) : {context : Presheaf.{0}} → {count : Nat} →
    {scope : Telescope context count} → {decls : VariableDeclarations scope} →
    CutSource scope decls → CutSource scope decls → Prop
  | principal {first next : CutSource scope decls} :
      PrincipalComputation host first next → ContextualEquality host first next
  | refl (written : CutSource scope decls) : ContextualEquality host written written
  | symm {first next : CutSource scope decls} :
      ContextualEquality host first next → ContextualEquality host next first
  | trans {first middle last : CutSource scope decls} :
      ContextualEquality host first middle → ContextualEquality host middle last → ContextualEquality host first last
  | ascribeBuilt {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {first next : CutSource scope decls}
      (type : Expr .formation count scope.dimensionCount) :
      ContextualEquality host first next → ContextualEquality host (.ascribeBuilt type first) (.ascribeBuilt type next)
  | ascribeBuiltCode {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {first next : CutSource scope decls}
      (code : Expr .code count scope.dimensionCount) :
      ContextualEquality host first next →
      ContextualEquality host (.ascribeBuiltCode code first) (.ascribeBuiltCode code next)
  | cut (ctx : SubstitutionContext) {first next : CutSource ctx.source ctx.sourceDecls} :
      ContextualEquality host first next → ContextualEquality host (.cut ctx first) (.cut ctx next)
  | lambda {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {domain : Small context} (head : Derivation context domain)
      {first next : CutSource (.term scope domain) (decls.termExtension head)} :
      ContextualEquality host first next →
      ContextualEquality host (decls := decls) (.lambda head first) (.lambda head next)
  | apply {fn nextFn arg nextArg : CutSource scope decls} :
      ContextualEquality host fn nextFn → ContextualEquality host arg nextArg →
      ContextualEquality host (.apply fn arg) (.apply nextFn nextArg)
  | pair {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {domain : Small context} {family : Small domain.family.total}
      (head : Derivation context domain) (tail : Derivation _ family)
      {first nextFirst second nextSecond : CutSource scope decls} :
      ContextualEquality host first nextFirst → ContextualEquality host second nextSecond →
      ContextualEquality host (.pair head tail first second) (.pair head tail nextFirst nextSecond)
  | first {term next : CutSource scope decls} :
      ContextualEquality host term next → ContextualEquality host (.first term) (.first next)
  | second {term next : CutSource scope decls} :
      ContextualEquality host term next → ContextualEquality host (.second term) (.second next)
  | pathAbstract {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {body next : CutSource scope.dimension decls.dimensionExtension} :
      ContextualEquality host body next →
      ContextualEquality host (decls := decls) (.pathAbstract body) (.pathAbstract next)
  | pathAt {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} (family : Expr .formation count (scope.dimensionCount + 1))
      {low nextLow high nextHigh : CutSource scope decls}
      {body nextBody : CutSource scope.dimension decls.dimensionExtension} :
      ContextualEquality host low nextLow → ContextualEquality host high nextHigh →
      ContextualEquality host body nextBody →
      ContextualEquality host (.pathAt family low high body) (.pathAt family nextLow nextHigh nextBody)
  | pathApply {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} (pos : Dimension scope.dimensionCount)
      {term next : CutSource scope decls} :
      ContextualEquality host term next → ContextualEquality host (.pathApply term pos) (.pathApply next pos)
  | glue {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} (formed : DependentGlue.Formation context)
      {base nextBase : CutSource scope decls}
      {part nextPart : CutSource (.face scope formed.input.face) (decls.faceExtension formed.input.face)} :
      ContextualEquality host base nextBase → ContextualEquality host part nextPart →
      ContextualEquality host (.glue formed base part) (.glue formed nextBase nextPart)
  | unglue {term next : CutSource scope decls} :
      ContextualEquality host term next → ContextualEquality host (.unglue term) (.unglue next)
  | compose {context : Presheaf.{0}} {count arity : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} (family : Expr .formation count (scope.dimensionCount + 1))
      (guards : Fin arity → WrittenFace scope) {cap nextCap : CutSource scope decls}
      {walls nextWalls : (i : Fin arity) → CutSource (.dimension (.face scope (guards i).interpret.face))
        (decls.faceExtension (guards i).interpret.face).dimensionExtension} :
      ContextualEquality host cap nextCap → (∀ i, ContextualEquality host (walls i) (nextWalls i)) →
      ContextualEquality host (.compose family cap guards walls) (.compose family nextCap guards nextWalls)

theorem ContextualEquality.observe_eq {host : Host} {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {first next : CutSource scope decls}
    (same : ContextualEquality host first next) : observe host first = observe host next := by
  induction same with
  | principal calculation =>
    rw [← observe_exact, ← observe_exact, calculation.sourceAt.accepts, calculation.targetAt.accepts]
    exact congrArg some calculation.reads
  | refl _ => rfl
  | symm _ proven => exact proven.symm
  | trans _ _ first next => exact first.trans next
  | ascribeBuilt _ _ proven => simp only [observe, proven]
  | ascribeBuiltCode _ _ proven => simp only [observe, proven]
  | cut _ _ proven => simp only [observe, proven]
  | lambda _ _ proven => simp only [observe, proven]
  | apply _ _ fn arg => simp only [observe, fn, arg]
  | pair _ _ _ _ first next => simp only [observe, first, next]
  | first _ term => simp only [observe, term]
  | second _ term => simp only [observe, term]
  | pathAbstract _ body => simp only [observe, body]
  | pathAt _ _ _ _ low high body => simp only [observe, low, high, body]
  | pathApply _ _ term => simp only [observe, term]
  | glue _ _ _ base part => simp only [observe, base, part]
  | unglue _ term => simp only [observe, term]
  | compose _ _ _ _ cap walls =>
    simp only [observe, cap, funext walls]

theorem ContextualEquality.transport {host : Host} {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {first next : CutSource scope decls}
    (same : ContextualEquality host first next) {reading : SurfaceReading scope}
    (checked : Derives host first reading) :
    ∃ result, Derives host next result ∧ reading.inferredMember = result.inferredMember := by
  have equality := same.observe_eq
  rw [← observe_exact, ← observe_exact, checked.accepts] at equality
  cases query : eliminate host next with
  | none =>
    rw [query] at equality
    contradiction
  | some result =>
    rw [query] at equality
    exact ⟨result, eliminate_reflects host next result query, Option.some.inj equality⟩

theorem ContextualEquality.compile_preserves {host : Host} {context : Presheaf.{0}}
    {scope : Telescope context count} {decls : VariableDeclarations scope} {first next : CutSource scope decls}
    (same : ContextualEquality host first next) {output : ParameterSurface scope}
    (accepted : compile host first = some output) :
    ∃ result : ParameterSurface scope, compile host next = some result ∧ result.CutFreeSyntax ∧
      ∀ receiver, output.infer receiver = result.infer receiver := by
  obtain ⟨reading, readAt, rfl⟩ := Option.map_eq_some_iff.mp accepted
  obtain ⟨target, targetAt, agrees⟩ := same.transport (eliminate_reflects host first reading readAt)
  obtain ⟨result, compiled, cutFree, readingEq, _⟩ := compile_exact targetAt
  exact ⟨result, compiled, cutFree, fun receiver => (congrArg some agrees).trans (readingEq receiver).symm⟩

theorem ContextualEquality.sameAcceptance {host : Host} {context : Presheaf.{0}}
    {scope : Telescope context count} {decls : VariableDeclarations scope} {first next : CutSource scope decls}
    (same : ContextualEquality host first next) :
    (compile host first).isSome ↔ (compile host next).isSome := by
  constructor
  · intro accepted
    obtain ⟨output, found⟩ := Option.isSome_iff_exists.mp accepted
    obtain ⟨next, compiled, _⟩ := same.compile_preserves found
    exact Option.isSome_iff_exists.mpr ⟨next, compiled⟩
  · intro accepted
    obtain ⟨output, found⟩ := Option.isSome_iff_exists.mp accepted
    obtain ⟨first, compiled, _⟩ := same.symm.compile_preserves found
    exact Option.isSome_iff_exists.mpr ⟨first, compiled⟩

section Wall

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
variable {arity : Nat} (guards : Fin arity → WrittenFace scope)

abbrev WallSource (index : Fin arity) :=
  CutSource (.dimension (.face scope (guards index).interpret.face))
    (decls.faceExtension (guards index).interpret.face).dimensionExtension

def replaceWall (walls : ∀ i, WallSource (decls := decls) guards i) (atWall : Fin arity)
    (replacement : WallSource (decls := decls) guards atWall) (i : Fin arity) :
    WallSource (decls := decls) guards i :=
  if same : i = atWall then same.symm ▸ replacement else walls i

/-- A single whole-wall computation lifts to the actual ordered Kan
expression, with the dependent scopes of every wall fixed. -/
theorem ContextualEquality.composeAtWall {host : Host}
    (family : Expr .formation count (scope.dimensionCount + 1)) (cap : CutSource scope decls)
    (walls : ∀ i, WallSource (decls := decls) guards i) (atWall : Fin arity)
    {first next : WallSource (decls := decls) guards atWall}
    (same : ContextualEquality host first next) :
    ContextualEquality host (.compose family cap guards (replaceWall guards walls atWall first))
      (.compose family cap guards (replaceWall guards walls atWall next)) := by
  refine .compose family guards (.refl cap) ?_
  intro i
  by_cases exactWall : i = atWall
  · subst i
    simpa [replaceWall] using same
  · simp only [replaceWall, dite_eq_right exactWall]
    exact .refl (walls i)

end Wall

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

import CubicalNativeContextualNatComputation
import CubicalLexicalJudgmentAdequacy

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.WrittenNat

open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open Scoped (Read asRead NaturalOrigin)
open Lexical (SubstitutionContext)
open NativeCutProof (ofReading normalReading)

set_option maxHeartbeats 2600000
noncomputable section

/-- The Nat additions use the original lexical and Russell syntax for
    ordinary operands and for the written dependent motive. Only the
    predecessor and recursive result are in scope in the step body. -/
inductive Source : Nat → Nat → Type where
  | surface (term : LexicalTerm n d) : Source n d
  | ascribe (type : Expr .formation n d) (term : LexicalTerm n d) : Source n d
  | zero : Source n d
  | succ (arg : Source n d) : Source n d
  | recursor (motive : Expr .formation (n + 1) d) (atZero : Source n d)
      (atStep : Source (n + 2) d) (scrutinee : Source n d) : Source n d

def Source.nodes : Source n d → Nat
  | .surface _ | .ascribe _ _ | .zero => 1
  | .succ arg => arg.nodes + 1
  | .recursor _ base step scrutinee => base.nodes + step.nodes + scrutinee.nodes + 1

private theorem Source.step_nodes (motive : Expr .formation (n + 1) d)
    (base : Source n d) (step : Source (n + 2) d) (scrutinee : Source n d) :
    step.nodes < (Source.recursor motive base step scrutinee).nodes := by
  simp only [Source.nodes]
  omega

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
  {motive : Small (natural c).family.total}

def zeroReading (scope : Telescope c n) : SurfaceReading scope :=
  (pack (zeroProof scope)).normalReading

def succReading (arg : Read scope) : SurfaceReading scope :=
  (pack (successorProof scope arg.value)).normalReading

def chosenMethods (form : Derivation _ motive)
    (atZero : SurfaceAt scope (.pull form (zero (c := c)).member))
    (atStep : SurfaceAt (stepScope scope motive) (.pull form (stepIndex motive))) : Methods motive :=
  ⟨atZero.member, atStep.member⟩

def recReading (form : Derivation _ motive)
    (atZero : SurfaceAt scope (.pull form (zero (c := c)).member))
    (atStep : SurfaceAt (stepScope scope motive) (.pull form (stepIndex motive)))
    (scrutinee : Read scope) : SurfaceReading scope :=
  (pack (eliminateProof form (chosenMethods form atZero atStep) scrutinee.proof)).normalReading

structure Recognizer where
  atoms : NaturalOrigin.AtomQuery

def checkNat (recognizer : Recognizer) (reading : SurfaceReading scope) : Option (Read scope) :=
  (NaturalOrigin.infer recognizer.atoms reading.formation).map (asRead reading)

/-- Extend ordinary synthesis by checking an actual written motive and
    both raw methods. The successor method is checked in the dependent
    two-declaration telescope rebuilt from the motive. -/
def checkFuel (host : Host) (recognizer : Recognizer) :
    Nat → {c : Presheaf.{0}} → {n : Nat} → (scope : Telescope c n) → VariableDeclarations scope →
      Source n scope.dimensionCount → Option (SurfaceReading scope)
  | 0, _, _, _, _, _ => none
  | _ + 1, _, _, scope, decls, .surface term => Lexical.synthesizeWithDeclarations host.lexical scope decls term
  | _ + 1, _, _, _, decls, .ascribe type term => CutSource.eliminate host (decls := decls) (.ascribe type term)
  | _ + 1, _, _, scope, _, .zero => some (zeroReading scope)
  | fuel + 1, _, _, scope, decls, .succ arg => do
    let reading ← checkFuel host recognizer fuel scope decls arg
    let value ← checkNat recognizer reading
    return succReading value
  | fuel + 1, _, _, scope, decls, .recursor motive atZero atStep scrutinee => do
    let family ← LexicalRussell.Direct.infer host (.term scope (natural _))
      (decls.termExtension (naturalForm _)) motive
    let form := family.expected.form
    let first ← checkFuel host recognizer fuel scope decls atZero
    let base ← first.coerce host.lexical.conversions (.pull form zero.member)
    let next ← checkFuel host recognizer fuel (stepScope scope family.expected.type) (stepDecls decls form) atStep
    let step ← next.coerce host.lexical.conversions (.pull form (stepIndex family.expected.type))
    let reading ← checkFuel host recognizer fuel scope decls scrutinee
    let value ← checkNat recognizer reading
    return recReading form base step value

def check (host : Host) (recognizer : Recognizer) (scope : Telescope c n)
    (decls : VariableDeclarations scope) (written : Source n scope.dimensionCount) : Option (SurfaceReading scope) :=
  checkFuel host recognizer written.nodes scope decls written

/-- Independent source checks retain the writing and complete premise
    derivations. The Nat operand test is the prior formation recognizer,
    just as the ordinary checker uses its existing head selection tests. -/
inductive Derives (host : Host) (recognizer : Recognizer) :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} →
    {_decls : VariableDeclarations scope} → Source n scope.dimensionCount → SurfaceReading scope → Prop
  | surface {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {term : LexicalTerm n scope.dimensionCount} {reading : SurfaceReading scope}
      (accepted : Lexical.Synthesizes host.lexical scope decls term reading) :
      Derives host recognizer (_decls := decls) (.surface term) reading
  | ascribe {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {type : Expr .formation n scope.dimensionCount} {term : LexicalTerm n scope.dimensionCount} {reading : SurfaceReading scope}
      (accepted : CutSource.Derives host (decls := decls) (.ascribe type term) reading) :
      Derives host recognizer (_decls := decls) (.ascribe type term) reading
  | zero {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope} :
      Derives host recognizer (_decls := decls) .zero (zeroReading scope)
  | succ {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {arg : Source n scope.dimensionCount} {reading : SurfaceReading scope} {value : Read scope}
      (accepted : Derives host recognizer (_decls := decls) arg reading)
      (isNat : checkNat recognizer reading = some value) :
      Derives host recognizer (_decls := decls) (.succ arg) (succReading value)
  | recursor {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {written : Expr .formation (n + 1) scope.dimensionCount}
      {atZero scrutinee : Source n scope.dimensionCount} {atStep : Source (n + 2) scope.dimensionCount}
      {family : Lexical.TypeReading (natural c).family.total}
      {first reading : SurfaceReading scope}
      {next : SurfaceReading (stepScope scope family.expected.type)}
      {base : SurfaceAt scope (.pull family.expected.form zero.member)}
      {step : SurfaceAt (stepScope scope family.expected.type)
        (.pull family.expected.form (stepIndex family.expected.type))}
      {value : Read scope}
      (formed : Forms host (.term scope (natural c)) (decls.termExtension (naturalForm c)) written family)
      (baseAt : Derives host recognizer (_decls := decls) atZero first)
      (baseSelected : first.coerce host.lexical.conversions (.pull family.expected.form zero.member) = some base)
      (stepAt : Derives host recognizer (_decls := stepDecls decls family.expected.form) atStep next)
      (stepSelected : next.coerce host.lexical.conversions
        (.pull family.expected.form (stepIndex family.expected.type)) = some step)
      (argAt : Derives host recognizer (_decls := decls) scrutinee reading)
      (isNat : checkNat recognizer reading = some value) :
      Derives host recognizer (_decls := decls) (.recursor written atZero atStep scrutinee)
        (recReading family.expected.form base step value)

/-- With a complete primitive query, an actual Nat origin provides a
    usable checked operand. -/
theorem checkNat_available (recognizer : Recognizer) (covers : NaturalOrigin.AtomQuery.Complete recognizer.atoms)
    (reading : SurfaceReading scope) (origin : NaturalOrigin reading.formation) :
    (checkNat recognizer reading).isSome := by
  unfold checkNat
  rw [Option.isSome_map]
  exact NaturalOrigin.infer_complete recognizer.atoms covers origin

theorem checkNat_origin (recognizer : Recognizer) (reading : SurfaceReading scope)
    {result : Read scope} (selected : checkNat recognizer reading = some result) :
    ∃ origin : NaturalOrigin reading.formation, result = asRead reading origin := by
  obtain ⟨origin, _, equals⟩ := Option.map_eq_some_iff.mp selected
  exact ⟨origin, equals.symm⟩

theorem soundFuel (host : Host) (recognizer : Recognizer) (fuel : Nat) :
    ∀ {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      (written : Source n scope.dimensionCount) {reading : SurfaceReading scope},
      checkFuel host recognizer fuel scope decls written = some reading →
        Derives host recognizer (_decls := decls) written reading := by
  induction fuel with
  | zero =>
    intro c n scope decls written reading selected
    cases selected
  | succ fuel ih =>
    intro c n scope decls written reading selected
    cases written with
    | surface term => exact .surface ((Lexical.synthesize_iff host.lexical _ _ term reading).mp selected)
    | ascribe type term => exact .ascribe ((CutSource.eliminate_iff host _ reading).mp selected)
    | zero =>
      have same : zeroReading scope = reading := Option.some.inj selected
      exact same ▸ .zero
    | succ arg =>
      simp only [checkFuel, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at selected
      obtain ⟨entry, checked, value, nat, rfl⟩ := selected
      exact .succ (ih arg checked) nat
    | recursor motive atZero atStep scrutinee =>
      simp only [checkFuel, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at selected
      obtain ⟨family, formed, first, rawZero, base, selectedZero, next, rawStep, step, selectedStep,
        entry, rawValue, value, nat, rfl⟩ := selected
      exact .recursor ((LexicalRussell.Direct.infer_iff host (.term scope (natural c))
        (decls.termExtension (naturalForm c)) motive family).mp formed)
        (ih atZero rawZero) selectedZero
        (ih (scope := stepScope scope family.expected.type) (decls := stepDecls decls family.expected.form) atStep rawStep)
        selectedStep
        (ih scrutinee rawValue) nat

theorem completeFuel (host : Host) (recognizer : Recognizer) {fuel : Nat}
    {written : Source n scope.dimensionCount} {reading : SurfaceReading scope}
    (accepted : Derives host recognizer (_decls := decls) written reading) (enough : written.nodes ≤ fuel) :
    checkFuel host recognizer fuel scope decls written = some reading := by
  induction accepted generalizing fuel with
  | surface accepted =>
    cases fuel with
    | zero => simp [Source.nodes] at enough
    | succ fuel => exact (Lexical.synthesize_iff host.lexical _ _ _ _).mpr accepted
  | ascribe accepted =>
    cases fuel with
    | zero => simp [Source.nodes] at enough
    | succ fuel => exact accepted.accepts
  | zero =>
    cases fuel with
    | zero => simp [Source.nodes] at enough
    | succ fuel => rfl
  | succ accepted isNat ih =>
    cases fuel with
    | zero => simp [Source.nodes] at enough
    | succ fuel =>
      simp only [checkFuel, ih (fuel := fuel) (by simp only [Source.nodes] at enough; omega), isNat, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  | @recursor cc nn ss ds code rawZero rawValue rawStep family first reading next base step value
      formed _ baseSelected _ stepSelected _ isNat ihZero ihStep ihValue =>
    cases fuel with
    | zero => simp [Source.nodes] at enough
    | succ fuel =>
      have stepReads : checkFuel host recognizer fuel (stepScope ss family.expected.type)
          (stepDecls ds family.expected.form) rawStep = some next :=
        ihStep (Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le (Source.step_nodes code rawZero rawStep rawValue) enough))
      simp only [checkFuel, formed.accepts,
        ihZero (fuel := fuel) (by simp only [Source.nodes] at enough; omega), baseSelected,
        stepReads, stepSelected,
        ihValue (fuel := fuel) (by simp only [Source.nodes] at enough; omega), isNat, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

theorem check_iff (host : Host) (recognizer : Recognizer)
    (written : Source n scope.dimensionCount) (reading : SurfaceReading scope) :
    check host recognizer scope decls written = some reading ↔ Derives host recognizer (_decls := decls) written reading :=
  ⟨soundFuel host recognizer written.nodes written, fun accepted => completeFuel host recognizer accepted (Nat.le_refl _)⟩

/-- A common written entry for the original cut language and the raw
    Nat extension. Mixed cuts may surround either form. -/
inductive Written : {c : Presheaf.{0}} → {n : Nat} → (scope : Telescope c n) → VariableDeclarations scope → Type 1
  | ordinary {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      (term : CutSource scope decls) : Written scope decls
  | natural {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      (term : Source n scope.dimensionCount) : Written scope decls
  | cut (ctx : SubstitutionContext) (body : Written ctx.source ctx.sourceDecls) :
      Written ctx.target ctx.targetDecls

namespace Written

def synthesize (host : Host) (recognizer : Recognizer) :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {decls : VariableDeclarations scope} →
      Written scope decls → Option (SurfaceReading scope)
  | _, _, _, _, .ordinary term => CutSource.eliminate host term
  | _, _, scope, decls, .natural term => check host recognizer scope decls term
  | _, _, _, _, .cut ctx body => (synthesize host recognizer body).map (·.pull ctx.target ctx.geometry.map)
termination_by structural _ _ _ _ term => term

inductive Checks (host : Host) (recognizer : Recognizer) :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {_decls : VariableDeclarations scope} →
      Written scope _decls → SurfaceReading scope → Prop
  | ordinary {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {term : CutSource scope decls} {reading : SurfaceReading scope}
      (accepted : CutSource.Derives host term reading) : Checks host recognizer (.ordinary term) reading
  | natural {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {term : Source n scope.dimensionCount} {reading : SurfaceReading scope}
      (accepted : Derives host recognizer (_decls := decls) term reading) :
      Checks host recognizer (.natural term : Written scope decls) reading
  | cut {ctx : SubstitutionContext} {body : Written ctx.source ctx.sourceDecls}
      {reading : SurfaceReading ctx.source} (accepted : Checks host recognizer body reading) :
      Checks host recognizer (.cut ctx body) (reading.pull ctx.target ctx.geometry.map)

theorem synthesize_sound (host : Host) (recognizer : Recognizer) (term : Written scope decls)
    {reading : SurfaceReading scope} :
    synthesize host recognizer term = some reading → Checks host recognizer term reading := by
  induction term with
  | ordinary term => exact fun seen => .ordinary ((CutSource.eliminate_iff host term reading).mp seen)
  | natural term => exact fun seen => .natural ((check_iff host recognizer term reading).mp seen)
  | cut ctx body ih =>
    intro selected
    obtain ⟨entry, reads, rfl⟩ := Option.map_eq_some_iff.mp selected
    exact .cut ((ih reads))

theorem synthesize_complete (host : Host) (recognizer : Recognizer)
    {term : Written scope decls} {reading : SurfaceReading scope}
    (accepted : Checks host recognizer term reading) :
    synthesize host recognizer term = some reading := by
  induction accepted with
  | ordinary accepted => exact accepted.accepts
  | natural accepted => exact (check_iff host recognizer _ _).mpr accepted
  | @cut ctx body reading accepted ih =>
    exact congrArg (Option.map (·.pull ctx.target ctx.geometry.map)) ih

theorem synthesize_iff (host : Host) (recognizer : Recognizer) (term : Written scope decls)
    (reading : SurfaceReading scope) :
    synthesize host recognizer term = some reading ↔ Checks host recognizer term reading :=
  ⟨synthesize_sound host recognizer term, synthesize_complete host recognizer⟩

theorem cut_reads (host : Host) (recognizer : Recognizer) (ctx : SubstitutionContext)
    {body : Written ctx.source ctx.sourceDecls} {reading : SurfaceReading ctx.source}
    (accepted : Checks host recognizer body reading) :
    synthesize host recognizer (.cut ctx body) = some (reading.pull ctx.target ctx.geometry.map) :=
  (synthesize_iff host recognizer _ _).mpr (.cut accepted)

/-- Synthesis after the original written mixed cut has exactly the
    inferred member of the actual native cut with that code. -/
theorem native_cut_reads (ctx : SubstitutionContext) (reading : SurfaceReading ctx.source) :
    (reading.pull ctx.target ctx.geometry.map).inferredMember =
      ((ofReading reading).underSubstitution ctx.target ctx.geometry.code).inferredMember := by
  rw [NativeCutProof.underSubstitution_inferred_exact, NativeCutProof.ofReading_inferred_exact,
    SurfaceReading.pull_reading]
  rfl

end Written

private theorem normal_reads (proof : NativeCutProof scope) :
    proof.normalReading.inferredMember = proof.inferredMember :=
  proof.proof.normalizeCuts.quoteDecorated_member.trans
    (congrArg (InferredMember.mk proof.type proof.member) proof.proof.normalizeCuts_formation)

section Result

variable (form : Derivation _ motive)
  (base : SurfaceAt scope (.pull form (zero (c := c)).member))
  (step : SurfaceAt (stepScope scope motive) (.pull form (stepIndex motive)))

/-- The raw rule returns the dependent method at the actual Nat
    scrutinee, including the literal selected result formation. -/
theorem recReading_exact (input : Read scope) :
    (recReading form base step input).inferredMember =
      ⟨motive.reindex input.value.member, (chosenMethods form base step).eliminate input.value,
        .pull form input.value.member⟩ :=
  (normal_reads (pack (eliminateProof form (chosenMethods form base step) input.proof))).trans
    (congrArg (fun value => InferredMember.mk _ value (.pull form input.value.member))
      (section_eq_of_member (pi_beta (chosenMethods form base step).recursor input.value)))

theorem recReading_zero :
    (recReading form base step (Read.zero scope)).inferredMember =
      (zeroReduct form base.term.read.allowCuts).inferredMember :=
  (normal_reads (pack (eliminateProof form (chosenMethods form base step) (Read.zero scope).proof))).trans
    (zeroBeta_exact form (chosenMethods form base step) base.term.read.allowCuts)

theorem recReading_successor (input : Read scope) :
    (recReading form base step input.successor).inferredMember =
      (successorReduct form (chosenMethods form base step) input.value step.term.read.allowCuts).inferredMember :=
  (normal_reads (pack (eliminateProof form (chosenMethods form base step) input.successor.proof))).trans
    (successorBeta_exact form (chosenMethods form base step) (arg := input.value) step.term.read.allowCuts)

/-- Compare the checked recursive result under a genuine mixed cut
    with rereading the moved motive and actual methods. The canonical
    comparison restores the result formation at the moved scrutinee. -/
theorem recReading_cut (input : Read scope) {new : Presheaf.{0}} {k : Nat} (target : Telescope new k)
    {change : Map new c} (cut : MixedSubstitution.Code new scope change) :
    (SurfaceReading.ofDecorated (.convert
      (.pull (Substitution.movedMotive form change).tree (input.pull target cut).value.member)
      (Substitution.resultFrame (target := target) form cut input).identityIso
      ((recReading form base step input).pull target change).term)).inferredMember =
      (Substitution.rebuildElimination (target := target) form cut (chosenMethods form base step) input).inferredMember :=
  Substitution.elimination_reads form cut (chosenMethods form base step) input

end Result


end
end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.WrittenNat

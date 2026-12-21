import CubicalNativeUnifiedCCHMJudgements
import CubicalGeneratedFormationDescriptors
import CubicalNativePartialPrincipalNormalization

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.FormationCertificates

open FormationCompiler (Derivation)
open GeneratedFormation (Certificate Names Located Resolver certify certify_complete)
open NativeCutProof.NatNormalization.PartialPrincipalSearch (Query)
open NativeJudgement.StepSearch (Inspection)
open NativeCutProof.NatNormalization (strategyRoots)
open ScheduledRussellProducts (Small)
open WrittenNat (Recognizer)

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
  {mode : Judgement} {goal : Goal c mode} {names : Names}

/-- The chosen native formation in the actual result of each of the
four written judgments. The original output retains its term or code. -/
def expected : {mode : Judgement} → (goal : Goal c mode) → Output scope goal → ExpectedType c
  | _, .synth, entry => inferredExpected entry.inferredMember
  | _, .check target, _ => target.expected
  | _, .russell .formation, entry => entry.expected
  | _, .russell .code, entry => entry.formed.expected

theorem checked_formation {target : Lexical.TypeReading c}
    (entry : Output scope (.check target)) : entry.term.read.formation = (expected (.check target) entry).form :=
  entry.formation

structure Checked (names : Names) (scope : Telescope c n) (goal : Goal c mode) where
  output : Output scope goal
  certificate : Certificate names (expected goal output).form

/-- Certify the exact unified written output without another
elaboration or a choice of an equivalent formation. -/
noncomputable def read (host : Host) (recognizer : Recognizer) (resolve : Resolver names)
    (written : Written scope decls goal) : Option (Checked names scope goal) := do
  let output ← Written.read host recognizer written
  let certificate ← certify resolve (expected goal output).form
  return ⟨output, certificate⟩

theorem read_exact {host : Host} {recognizer : Recognizer} {resolve : Resolver names}
    {written : Written scope decls goal} {selected : Checked names scope goal}
    (found : read host recognizer resolve written = some selected) :
    Written.read host recognizer written = some selected.output := by
  unfold read at found
  obtain ⟨output, accepts, next⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨_, _, exactPacket⟩ := Option.bind_eq_some_iff.mp next
  cases Option.some.inj exactPacket
  exact accepts

theorem read_checks {host : Host} {recognizer : Recognizer} {resolve : Resolver names}
    {written : Written scope decls goal} {selected : Checked names scope goal}
    (found : read host recognizer resolve written = some selected) :
    Written.Checks host recognizer written selected.output :=
  Written.sound host recognizer written (read_exact found)

theorem read_complete (host : Host) (recognizer : Recognizer) (resolve : Resolver names)
    (complete : resolve.Complete) {written : Written scope decls goal} {output : Output scope goal}
    (accepts : Written.Checks host recognizer written output) (known : Certificate names (expected goal output).form) :
    ∃ result, read host recognizer resolve written = some result ∧ result.output = output := by
  obtain ⟨actual, found⟩ := Option.isSome_iff_exists.mp (certify_complete resolve complete known)
  exact ⟨⟨output, actual⟩, by simp [read, Written.complete host recognizer accepts, found], rfl⟩

/-- Exact comparison of the selected native formation, across any
of the four modes at the same context. -/
def Checked.compare {nextCount : Nat} {nextScope : Telescope c nextCount} {nextMode : Judgement}
    {nextGoal : Goal c nextMode} (first : Checked names scope goal) (next : Checked names nextScope nextGoal) : Bool :=
  first.certificate.compare next.certificate

theorem Checked.compare_iff {nextCount : Nat} {nextScope : Telescope c nextCount} {nextMode : Judgement}
    {nextGoal : Goal c nextMode} (first : Checked names scope goal) (next : Checked names nextScope nextGoal) :
    first.compare next = true ↔ expected goal first.output = expected nextGoal next.output :=
  (first.certificate.compare_iff next.certificate).trans
    ⟨fun same => eq_of_heq (Sigma.mk.inj same).2, fun same => congrArg (Sigma.mk c) same⟩

theorem Checked.compare_code_sound {nextCount : Nat} {nextScope : Telescope c nextCount}
    (first : Checked names scope (.russell .code)) (next : Checked names nextScope (.russell .code))
    (same : first.compare next = true) : first.output.code = next.output.code := by
  have forms := (first.compare_iff next).mp same
  have codes := congrArg (fun form : ExpectedType c => DependentRussell.quote form.form) forms
  exact first.output.quote_exact.symm.trans (codes.trans next.output.quote_exact)

theorem expected_pull {new : Presheaf.{0}} {k : Nat} (target : Telescope new k) (change : Map new c)
    (goal : Goal c mode) (output : Output scope goal) :
    expected (pullGoal change goal) (pullOutput target change goal output) =
      ⟨_, .pull (expected goal output).form change⟩ := by
  cases goal with
  | synth => exact congrArg inferredExpected (output.pull_reading target change)
  | check type => rfl
  | russell kind => cases kind <;> rfl

/-- A mixed written cut needs only one registration for its actual
map to extend its source descriptor in all four judgment modes. -/
def Checked.pull {new : Presheaf.{0}} {k : Nat} (target : Telescope new k) {change : Map new c}
    (entry : Checked names scope goal) (named : Located names (.pull change)) :
    Checked names target (pullGoal change goal) :=
  ⟨pullOutput target change goal entry.output, by
    rw [expected_pull]
    exact .pull entry.certificate named⟩

theorem read_cut_complete (host : Host) (recognizer : Recognizer) (resolve : Resolver names)
    (complete : resolve.Complete) (ctx : Lexical.SubstitutionContext) {goal : Goal ctx.old mode}
    {written : Written ctx.source ctx.sourceDecls goal} (entry : Checked names ctx.source goal)
    (accepts : Written.Checks host recognizer written entry.output)
    (named : Located names (.pull ctx.geometry.map)) :
    ∃ result, read host recognizer resolve (.cut ctx written) = some result ∧
      result.output = pullOutput ctx.target ctx.geometry.map goal entry.output :=
  read_complete host recognizer resolve complete (.cut accepts) (entry.pull ctx.target named).certificate

/-- The explicit typed head exposure supplied at a native proof. The
head equality and its dependent argument data are kept by the index. -/
inductive OrdinaryHead : {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} →
    {A : Small c} → {a : Section A} → NativeJudgement true scope a → Type 1
  | lambda {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {domain : Small c} {family : Small domain.family.total}
      (head : Derivation c domain) (selected : Derivation _ family) {body : Section family} {arg : Section domain}
      (premise : NativeJudgement false (.term s domain) body) (operand : NativeJudgement false s arg) :
      OrdinaryHead (.apply selected (.lambda head premise.allowCuts) operand.allowCuts)
  | first {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {domain : Small c} {family : Small domain.family.total}
      (head : Derivation c domain) (tail : Derivation _ family)
      {left : Section domain} {right : Section (family.reindex left.member)}
      (lhs : NativeJudgement false s left) (rhs : NativeJudgement false s right) :
      OrdinaryHead (.first head (.pair tail lhs.allowCuts rhs.allowCuts))
  | second {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {domain : Small c} {family : Small domain.family.total}
      (tail : Derivation _ family) {left : Section domain} {right : Section (family.reindex left.member)}
      (lhs : NativeJudgement false s left) (rhs : NativeJudgement false s right) :
      OrdinaryHead (.second tail (.pair tail lhs.allowCuts rhs.allowCuts))

def OrdinaryHead.answer (resolve : Resolver names) {A : Small c} {a : Section A}
    {before : NativeJudgement true scope a} (head : OrdinaryHead before) :
    Option (Inspection strategyRoots.moves before) :=
  match head with
  | .lambda domain selected premise operand => do
    let actual ← certify resolve premise.formation
    let target ← certify resolve selected
    return GeneratedFormation.lambdaByDescriptor domain selected premise operand actual target
  | .first domain tail lhs rhs => do
    let actual ← certify resolve lhs.formation
    let target ← certify resolve domain
    return GeneratedFormation.firstByDescriptor domain tail lhs rhs actual target
  | .second tail lhs rhs => do
    let actual ← certify resolve rhs.formation
    let target ← certify resolve (.pull tail _)
    return GeneratedFormation.secondByDescriptor tail lhs rhs actual target

abbrev ExposeOrdinary :=
  ∀ {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c} {a : Section A}
    (before : NativeJudgement true scope a), Option (OrdinaryHead before)

/-- Supply the partial principal search with decidable ordinary
head checks. Missing exposure or primitive registration stays pending. -/
def query (resolve : Resolver names) (expose : ExposeOrdinary) : Query :=
  fun before _ => (expose before).bind (OrdinaryHead.answer resolve)

def OrdinaryHead.Registered (names : Names) {A : Small c} {a : Section A}
    {before : NativeJudgement true scope a} : OrdinaryHead before → Prop
  | .lambda _ selected premise _ =>
    Nonempty (Certificate names premise.formation) ∧ Nonempty (Certificate names selected)
  | .first domain _ lhs _ =>
    Nonempty (Certificate names lhs.formation) ∧ Nonempty (Certificate names domain)
  | .second tail (left := fstValue) _ rhs =>
    Nonempty (Certificate names rhs.formation) ∧ Nonempty (Certificate names (.pull tail fstValue.member))

theorem OrdinaryHead.answer_complete (resolve : Resolver names) (complete : resolve.Complete) {A : Small c} {a : Section A}
    {before : NativeJudgement true scope a} (head : OrdinaryHead before) (registered : head.Registered names) :
    (head.answer resolve).isSome = true := by
  cases head <;>
    obtain ⟨⟨actual⟩, ⟨selected⟩⟩ := registered <;>
    obtain ⟨_, actualFound⟩ := Option.isSome_iff_exists.mp (certify_complete resolve complete actual) <;>
    obtain ⟨_, selectedFound⟩ := Option.isSome_iff_exists.mp (certify_complete resolve complete selected) <;>
    simp [OrdinaryHead.answer, actualFound, selectedFound]

theorem query_complete_at (resolve : Resolver names) (complete : resolve.Complete) (expose : ExposeOrdinary)
    {A : Small c} {a : Section A} {before : NativeJudgement true scope a}
    (eligible : NativeCutProof.NatNormalization.principalHead before = true) {head : OrdinaryHead before}
    (selected : expose before = some head) (registered : head.Registered names) :
    (query resolve expose before eligible).isSome = true := by
  change ((expose before).bind (OrdinaryHead.answer resolve)).isSome = true
  rw [selected, Option.bind_some]
  exact head.answer_complete resolve complete registered

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.FormationCertificates

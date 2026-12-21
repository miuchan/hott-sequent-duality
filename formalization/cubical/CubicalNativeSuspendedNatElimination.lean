import CubicalNativeScopedNatReadback

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Scoped

open FormationCompiler (Derivation)
open OpenNatElimination (Normal Neutral Source SourceEnv)
open ScheduledRussellProducts (Small)

variable {c : Presheaf.{0}} {n variables : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
  {host : Host} {motive : Small (natural c).family.total} {form : Derivation _ motive}
  {methods : Methods motive}

/-- The dormant methods are the independently checked terms of the
arbitrary motive, including the genuine dependent two-declaration scope. -/
structure Branches (host : Host) (decls : VariableDeclarations scope)
    (form : Derivation _ motive) (methods : Methods motive) where
  zeroProof : NativeJudgement true scope methods.atZero
  stepProof : NativeJudgement true (stepScope scope motive) methods.atStep
  zeroTerm : NatTerm host scope decls (pack zeroProof)
  stepTerm : NatTerm host (stepScope scope motive) (stepDecls decls form) (pack stepProof)

namespace Branches

def apply (_ : Branches host decls form methods) (argument : Read scope) : NativeCutProof scope :=
  pack (eliminateProof form methods argument.proof)

private theorem arg_congr (branches : Branches host decls form methods) (a b : Read scope)
    (same : a.canonicalProof.inferredMember = b.canonicalProof.inferredMember) :
    (branches.apply a).inferredMember = (branches.apply b).inferredMember := by
  rw [a.canonicalProof_reads, b.canonicalProof_reads] at same
  have values := eq_of_heq ((InferredMember.mk.injEq ..).mp same).2.1
  obtain ⟨left, leftProof⟩ := a
  obtain ⟨right, rightProof⟩ := b
  change left = right at values
  cases values
  rfl

/-- Normalize only the scrutinee to decide the dependent head. A stopped
recursor writes out its original motive and both checked methods. -/
def readHead (branches : Branches host decls form methods) (slots : Slots scope variables) (d : Nat) :
    Normal variables → NativeCutProof scope
  | .zero => zeroReduct form branches.zeroProof
  | .succ predecessor => successorReduct form methods (emit (predecessor.quote d) slots).value branches.stepProof
  | .neutral neutral => branches.apply (emit (neutral.quote d) slots)

theorem readHead_exact (branches : Branches host decls form methods) (slots : Slots scope variables)
    (d : Nat) : ∀ input : Normal variables,
    (branches.readHead slots d input).inferredMember =
      (branches.apply (emit (input.quote d) slots)).inferredMember
  | .zero => (zeroBeta_exact form methods branches.zeroProof).symm
  | .succ _ => (successorBeta_exact form methods branches.stepProof).symm
  | .neutral _ => rfl

theorem normalize_exact (branches : Branches host decls form methods)
    (slots : Slots scope variables) (input : Source d variables) :
    (branches.readHead slots d input.normalize).inferredMember =
      (branches.apply (emit input slots)).inferredMember :=
  (branches.readHead_exact slots d input.normalize).trans
    (branches.arg_congr _ _ (emit_normal_reads input slots))

/-- Replay the stopped or exposed rule after arbitrary hereditary Nat
substitution. The endpoint agrees with independent native elaboration
of the written substituted term including its inferred dependent type. -/
theorem substitute_exact (branches : Branches host decls form methods)
    {a b : Nat} (input : Source d a) (arguments : SourceEnv d a b) (slots : Slots scope b) :
    (branches.readHead slots d (input.normalize.substitute (fun i => (arguments i).normalize))).inferredMember =
      (branches.apply (emit (input.plug arguments) slots)).inferredMember :=
  (branches.readHead_exact slots d _).trans
    (branches.arg_congr _ _ (emit_substitution_reads input arguments slots))

/-- A numeral exposed by hereditary substitution takes the corresponding
β branch, also after any further mixed substitution of the actual telescope. -/
theorem substitute_cut_replays (branches : Branches host decls form methods)
    {a b : Nat} (input : Source d a) (arguments : SourceEnv d a b) (slots : Slots scope b)
    {new : Presheaf.{0}} {k : Nat} (target : Telescope new k) {change : Map new c}
    (cut : MixedSubstitution.Code new scope change) :
    NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization
      ((branches.readHead slots d (input.normalize.substitute (fun i => (arguments i).normalize))).underSubstitution target cut)
      ((branches.apply (emit (input.plug arguments) slots)).underSubstitution target cut) := by
  apply NativeCutProof.symmetricCutSpecialization_iff_unital.mpr
  rw [NativeCutProof.underSubstitution_inferred_exact, NativeCutProof.underSubstitution_inferred_exact]
  exact InferredMember.onPullback_preserves_unital
    (congrArg InferredMember.unital (branches.substitute_exact input arguments slots)) change

end Branches

/-- A neutral read retains the code of the stuck operand and the actual
typed method packet. It can be emitted without evaluating a numeral. -/
structure Suspended (host : Host) (decls : VariableDeclarations scope)
    (form : Derivation _ motive) (methods : Methods motive) (variables : Nat) where
  scrutinee : Neutral variables
  branches : Branches host decls form methods

namespace Suspended

def reading (call : Suspended host decls form methods variables) (slots : Slots scope variables)
    (d : Nat) : NativeCutProof scope :=
  call.branches.readHead slots d (.neutral call.scrutinee)

theorem reading_exact (call : Suspended host decls form methods variables) (slots : Slots scope variables)
    (d : Nat) :
    (call.reading slots d).inferredMember =
      (call.branches.apply (emit (call.scrutinee.quote d) slots)).inferredMember :=
  rfl

def replay (call : Suspended host decls form methods variables) {b : Nat}
    (arguments : SourceEnv d variables b) (slots : Slots scope b) : NativeCutProof scope :=
  call.branches.readHead slots d ((Normal.neutral call.scrutinee).substitute (fun i => (arguments i).normalize))

theorem replay_exact (call : Suspended host decls form methods variables) {b : Nat}
    (arguments : SourceEnv d variables b) (slots : Slots scope b) :
    (call.replay arguments slots).inferredMember =
      (call.branches.apply (emit ((call.scrutinee.quote d).plug arguments) slots)).inferredMember := by
  have normalized : (call.scrutinee.quote d).normalize = .neutral call.scrutinee :=
    Neutral.quote_normalize d call.scrutinee
  simpa only [replay, normalized] using call.branches.substitute_exact (call.scrutinee.quote d) arguments slots

def replaceArgument {b : Nat} (arguments : SourceEnv d variables b) (index : Fin variables)
    (replacement : Source d b) : SourceEnv d variables b :=
  fun other => if other = index then replacement else arguments other

/-- An actual replacement of a reflected variable by a zero constructor
selects the typed zero reduct without a separate endpoint condition. -/
theorem replay_variable_zero (branches : Branches host decls form methods) (index : Fin variables)
    {b : Nat} (arguments : SourceEnv d variables b) (slots : Slots scope b) :
    (Suspended.mk (.var index) branches).replay (replaceArgument arguments index .zero) slots =
      zeroReduct form branches.zeroProof := by
  change branches.readHead slots d ((replaceArgument arguments index .zero index).normalize) = _
  rw [replaceArgument, ite_eq_left rfl]
  rfl

/-- A successor replacement selects the exact two-declaration method
cut, even when its predecessor remains open. -/
theorem replay_variable_successor (branches : Branches host decls form methods) (index : Fin variables)
    {b : Nat} (arguments : SourceEnv d variables b) (predecessor : Source d b) (slots : Slots scope b) :
    (Suspended.mk (.var index) branches).replay (replaceArgument arguments index (.succ predecessor)) slots =
      successorReduct form methods (emit (predecessor.normalize.quote d) slots).value branches.stepProof := by
  change branches.readHead slots d ((replaceArgument arguments index (.succ predecessor) index).normalize) = _
  rw [replaceArgument, ite_eq_left rfl]
  rfl

end Suspended
end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Scoped

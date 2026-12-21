import CubicalNativeFiniteSigmaNormalization

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.FiniteOrdinaryNormalization

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open GeneratedFormation (Names Resolver Certificate certify certify_complete)
open FormationCertificates (OrdinaryHead)
open NativeCutProof (OrdinaryBeta ordinaryPackedRoots lambdaCut ofReading_normalReading)
open NativeCutProof.NatNormalization
open NativeJudgement (CompatibleStep)
open SimpleFunctions (ReductionPath)

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c} {a : Section A}

/-- Keep every step of a finite evaluation at the actual original
    dependent section. -/
structure Execution (proof : NativeJudgement true scope a) where
  reduct : NativeJudgement true scope a
  trace : ReductionPath (CompatibleStep Integrated.searchRoots) proof reduct

namespace Execution

def reflexive (proof : NativeJudgement true scope a) : Execution proof := ⟨proof, .refl proof⟩

variable {proof : NativeJudgement true scope a} (value : Execution proof)

def thenDo (after : Execution value.reduct) : Execution proof :=
  ⟨after.reduct, value.trace.trans after.trace⟩

def under {B : Small c} {b : Section B} (enclose : NativeJudgement true scope a → NativeJudgement true scope b)
    (carry : ∀ {first next}, CompatibleStep Integrated.searchRoots first next →
      CompatibleStep Integrated.searchRoots (enclose first) (enclose next)) : Execution (enclose proof) :=
  ⟨enclose value.reduct, value.trace.lift enclose (fun step => .single (carry step))⟩

theorem exactTrace : ReductionPath Integrated.Exact (pack proof) (pack value.reduct) :=
  value.trace.lift pack (fun step => .single (Integrated.exact_iff_compatible.mpr (.atProof step)))

theorem reads : (pack value.reduct).inferredMember = (pack proof).inferredMember :=
  (Integrated.trace_reads value.exactTrace).symm

def ofPath {target : NativeCutProof scope} (trace : ReductionPath Integrated.Exact (pack proof) target) :
    {result : Execution proof // pack result.reduct = target} := by
  obtain ⟨type, member, next⟩ := target
  have same := InferredMember.mk.inj (Integrated.trace_reads trace)
  have sameType : A = type := same.1
  subst type
  have sameMember : a = member := eq_of_heq same.2.1
  subst member
  refine ⟨⟨next, NativeCutProof.Compatible.path_atProof_iff.mp ?_⟩, rfl⟩
  exact trace.lift id (fun step => .single (Integrated.exact_iff_compatible.mp step))

def ofBeta {target : NativeCutProof scope} (move : OrdinaryBeta (pack proof) target) :
    {result : Execution proof // pack result.reduct = target} :=
  ofPath (.single (Integrated.includes_sigma_trace
    ((ordinaryPackedRoots.compatible move move.preserves_inferredMember).weakenRoots
      (larger := RebuiltSigmaProjection.traceRoots) Or.inr)))

def fromSigma (value : FiniteSigmaNormalization.Execution proof) : Execution proof :=
  ⟨value.reduct, NativeCutProof.Compatible.path_atProof_iff.mp
    (value.exactTrace.lift id (fun step => .single (Integrated.exact_iff_compatible.mp step)))⟩

/-- The actual administrative normal form contracts the original native
    cut, with its selected argument and literal pulled family. -/
def cuts (proof : NativeJudgement true scope a) : Execution proof :=
  ⟨proof.normalizeCuts.allowCuts, NativeCutProof.Compatible.path_atProof_iff.mp (by
    have moved := (pack proof).reaches_normalReading
    rw [ofReading_normalReading] at moved
    exact moved.lift id (fun step => .single
      (Integrated.exact_iff_compatible.mp (.inl (.inl (.inl step))))))⟩

end Execution

variable {names : Names} (forms : Resolver names)

/-- Inspect the chosen codomain of a literal typed λ. Exact formation
    comparison supplies the real argument cut, with no semantic equality
    operation on arbitrary proofs. -/
def selectLambda {proof : NativeJudgement true scope a} : OrdinaryHead proof → Option (Execution proof)
  | .lambda (domain := domain) (arg := argValue) head selected body arg => do
    let actual ← certify forms body.formation
    let declared ← certify forms selected
    match actual.decideFormation declared with
    | isFalse _ => none
    | isTrue same =>
      let cut := MixedSubstitution.Code.factor (.term scope domain) argValue.member
      have beta : OrdinaryBeta (pack (.apply selected (.lambda head body.allowCuts) arg.allowCuts))
          (lambdaCut body cut) := by
        subst selected
        exact .lambda head body arg cut
      return (Execution.ofBeta beta).val
  | _ => none

def selectRoot (proof : NativeJudgement true scope a) : Option (Execution proof) :=
  ((AutomaticOrdinary.expose forms proof).bind (selectLambda forms)).orElse fun _ =>
    (FiniteSigmaNormalization.selectRoot forms proof).map Execution.fromSigma

/-- A bounded executor over actual typed native premises. Both function
    and argument are evaluated before application. A successful β call
    continues through its actual argument code, not a substituted
    expression guessed from the untyped syntax. -/
def execute : Nat → {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} →
    {A : Small c} → {a : Section A} →
    (proof : NativeJudgement true scope a) → Option (Execution proof)
  | 0, _, _, _, _, _, _ => none
  | _ + 1, _, _, _, _, _, .supplied form value => some (Execution.reflexive (.supplied form value))
  | _ + 1, _, _, _, _, _, .variable s index => some (Execution.reflexive (.variable s index))
  | _ + 1, _, _, _, _, _, .lambda head body => some (Execution.reflexive (.lambda head body))
  | fuel + 1, _, _, _, _, _, .pair tail lhs rhs => do
    let left ← execute fuel lhs
    let right ← execute fuel rhs
    let first := left.under (fun left => .pair tail left rhs) (CompatibleStep.pairLeft tail rhs)
    let next := right.under (.pair tail left.reduct) (CompatibleStep.pairRight tail left.reduct)
    return first.thenDo next
  | fuel + 1, _, _, _, _, _, .apply selected fn arg => do
    let function ← execute fuel fn
    let operand ← execute fuel arg
    let first := function.under (fun atFn => .apply selected atFn arg) (CompatibleStep.applyFn selected arg)
    let next := operand.under (.apply selected function.reduct) (CompatibleStep.applyArg selected function.reduct)
    let beta ← selectRoot forms (.apply selected function.reduct operand.reduct)
    let continuation ← execute fuel beta.reduct
    return ((first.thenDo next).thenDo beta).thenDo continuation
  | fuel + 1, _, _, _, _, _, .first head body => do
    let inside ← execute fuel body
    let result ← selectRoot forms (.first head inside.reduct)
    return (inside.under (.first head) (CompatibleStep.first head)).thenDo result
  | fuel + 1, _, _, _, _, _, .second tail body => do
    let inside ← execute fuel body
    let result ← selectRoot forms (.second tail inside.reduct)
    return (inside.under (.second tail) (CompatibleStep.second tail)).thenDo result
  | fuel + 1, _, _, targetScope, _, _, .substitute rfl code body => do
    let structural := Execution.cuts (.substitute (newScope := targetScope) rfl code body)
    let next ← execute fuel structural.reduct
    return structural.thenDo next
  | fuel + 1, _, _, _, _, _, .convert form iso body =>
    (execute fuel body).map fun inside => inside.under (.convert form iso) (CompatibleStep.convert form iso)
  | _ + 1, _, _, _, _, _, _ => none

section Principal

variable {domain : Small c} {family : Small domain.family.total}

theorem lambda_selected (complete : forms.Complete) (head : Derivation c domain)
    (selected : Derivation domain.family.total family)
    {body : Section family} {arg : Section domain}
    (premise : NativeJudgement false (.term scope domain) body) (operand : NativeJudgement false scope arg)
    (domainNamed : Certificate names head) (selectedNamed : Certificate names selected)
    (domainExact : operand.formation = head) (exactBody : premise.formation = selected) :
    ∃ computed, selectRoot forms (.apply selected (.lambda head premise.allowCuts) operand.allowCuts) = some computed ∧
      pack computed.reduct = lambdaCut premise (MixedSubstitution.Code.factor (.term scope domain) arg.member) := by
  have exposed := AutomaticOrdinary.lambda_replays forms head selected premise operand complete
    domainNamed selectedNamed domainExact exactBody
  obtain ⟨actual, actualAt⟩ := Option.isSome_iff_exists.mp (certify_complete forms complete (exactBody.symm ▸ selectedNamed))
  obtain ⟨required, requiredAt⟩ := Option.isSome_iff_exists.mp (certify_complete forms complete selectedNamed)
  simp only [selectRoot, exposed, Option.bind_eq_bind, Option.bind_some, selectLambda, actualAt, requiredAt]
  split
  · rename_i refused _
    exact (refused exactBody).elim
  · exact ⟨_, rfl, (Execution.ofBeta _).property⟩

variable (tail : Derivation domain.family.total family)
  {left : Section domain} {right : Section (family.reindex left.member)}
  (lhs : NativeJudgement false scope left) (rhs : NativeJudgement false scope right)

theorem first_selected (complete : forms.Complete) (head : Derivation c domain)
    (domainNamed : Certificate names head) (familyNamed : Certificate names (.given family))
    (matched : lhs.formation = head) :
    ∃ result, selectRoot forms (.first head (.pair tail lhs.allowCuts rhs.allowCuts)) = some result ∧
      pack result.reduct = pack lhs.allowCuts := by
  obtain ⟨result, found, same⟩ :=
    FiniteSigmaNormalization.first_selected forms tail lhs rhs complete head domainNamed familyNamed matched
  exact ⟨result |> Execution.fromSigma, by simp only [selectRoot, AutomaticOrdinary.expose, Option.bind_none,
    Option.orElse_none, found, Option.map_some], same⟩

theorem second_selected (complete : forms.Complete)
    (domainNamed : Certificate names (.given domain)) (tailNamed : Certificate names tail)
    (fibreNamed : Certificate names (.pull tail left.member)) (matched : rhs.formation = .pull tail left.member) :
    ∃ result, selectRoot forms (.second tail (.pair tail lhs.allowCuts rhs.allowCuts)) = some result ∧
      pack result.reduct = pack rhs.allowCuts := by
  obtain ⟨result, found, same⟩ :=
    FiniteSigmaNormalization.second_selected forms tail lhs rhs complete domainNamed tailNamed fibreNamed matched
  exact ⟨result |> Execution.fromSigma, by simp only [selectRoot, AutomaticOrdinary.expose, Option.bind_none,
    Option.orElse_none, found, Option.map_some], same⟩

end Principal

/-- Independent finite evaluation plans. Application records each checked
    operand's result and a plan for the literal dependent β cut. The bound
    only limits search; terminal constructors allow arbitrary spare fuel. -/
inductive Plan (names : Names) {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} :
    Nat → {A : Small c} → {a : Section A} → NativeJudgement true scope a → NativeCutProof scope → Prop where
  | supplied (fuel : Nat) {A : Small c} (form : Derivation c A) (value : Section A) :
      Plan names (fuel + 1) (.supplied form value) (pack (.supplied form value))
  | variable (fuel : Nat) (index : Fin n) :
      Plan names (fuel + 1) (.variable scope index) (pack (.variable scope index))
  | lambda (fuel : Nat) {A : Small c} {B : Small A.family.total} {body : Section B}
      (head : Derivation c A) (premise : NativeJudgement true (.term scope A) body) :
      Plan names (fuel + 1) (.lambda head premise) (pack (.lambda head premise))
  | pair {fuel : Nat} {A : Small c} {B : Small A.family.total} {a : Section A} {b : Section (B.reindex a.member)}
      (tail : Derivation A.family.total B)
      {left leftNormal : NativeJudgement true scope a} {right rightNormal : NativeJudgement true scope b}
      (lhs : Plan names fuel left (pack leftNormal)) (rhs : Plan names fuel right (pack rightNormal)) :
      Plan names (fuel + 1) (.pair tail left right) (pack (.pair tail leftNormal rightNormal))
  | apply {fuel : Nat} {A : Small c} {B : Small A.family.total} {f : Section (A.pi B)} {arg : Section A}
      {body : Section B} {fn : NativeJudgement true scope f} {value : NativeJudgement true scope arg}
      (head : Derivation c A) (selected : Derivation A.family.total B)
      (premise : NativeJudgement false (.term scope A) body) (operand : NativeJudgement false scope arg)
      (function : Plan names fuel fn (pack (.lambda head premise.allowCuts)))
      (argument : Plan names fuel value (pack operand.allowCuts))
      (namedHead : Certificate names head) (namedSelected : Certificate names selected)
      (argumentFormation : operand.formation = head) (bodyFormation : premise.formation = selected)
      {target : NativeCutProof scope}
      (continued : Plan names fuel (lambdaCut premise (MixedSubstitution.Code.factor (.term scope A) arg.member)).proof target) :
      Plan names (fuel + 1) (.apply selected fn value) target
  | first {fuel : Nat} {A : Small c} {B : Small A.family.total} {left : Section A}
      {right : Section (B.reindex left.member)} {value : Section (A.sigma B)}
      (head : Derivation c A) (tail : Derivation A.family.total B) {operand : NativeJudgement true scope value}
      (lhs : NativeJudgement false scope left) (rhs : NativeJudgement false scope right)
      (child : Plan names fuel operand (pack (.pair tail lhs.allowCuts rhs.allowCuts)))
      (domainNamed : Certificate names head) (familyNamed : Certificate names (.given B))
      (matched : lhs.formation = head) :
      Plan names (fuel + 1) (.first head operand) (pack lhs.allowCuts)
  | second {fuel : Nat} {A : Small c} {B : Small A.family.total} {left : Section A}
      {right : Section (B.reindex left.member)} {value : Section (A.sigma B)}
      (tail : Derivation A.family.total B) {operand : NativeJudgement true scope value}
      (lhs : NativeJudgement false scope left) (rhs : NativeJudgement false scope right)
      (child : Plan names fuel operand (pack (.pair tail lhs.allowCuts rhs.allowCuts)))
      (domainNamed : Certificate names (.given A)) (tailNamed : Certificate names tail)
      (fibreNamed : Certificate names (.pull tail left.member)) (matched : rhs.formation = .pull tail left.member) :
      Plan names (fuel + 1) (.second tail operand) (pack rhs.allowCuts)
  | substitute {fuel : Nat} {old : Presheaf.{0}} {m : Nat} {source : Telescope old m}
      {A : Small old} {a : Section A} {change : Map c old}
      (code : MixedSubstitution.Code c source change) (child : NativeJudgement true source a)
      {target : NativeCutProof scope}
      (continued : Plan names fuel (Execution.cuts (.substitute (newScope := scope) rfl code child)).reduct target) :
      Plan names (fuel + 1) (.substitute rfl code child) target
  | convert {fuel : Nat} {A B : Small c} {a : Section A}
      (form : Derivation c B) (iso : FibrantIso A B) {body result : NativeJudgement true scope a}
      (child : Plan names fuel body (pack result)) :
      Plan names (fuel + 1) (.convert form iso body) (pack (.convert form iso result))

/-- Any finite successful plan can be given more available fuel, without
    changing the selected terminal proof. -/
theorem Plan.more {fuel : Nat} {proof : NativeJudgement true scope a}
    {target : NativeCutProof scope} (plan : Plan names fuel proof target) : Plan names (fuel + 1) proof target := by
  induction plan with
  | supplied fuel form value => exact .supplied (fuel + 1) form value
  | «variable» fuel index => exact .variable (fuel + 1) index
  | lambda fuel head premise => exact .lambda (fuel + 1) head premise
  | pair tail _ _ left right => exact .pair tail left right
  | apply head selected premise operand _ _ namedHead namedSelected argAt bodyAt _ fn arg continued =>
    exact .apply head selected premise operand fn arg namedHead namedSelected argAt bodyAt continued
  | first head tail lhs rhs _ namedHead namedFamily matched continued =>
    exact .first head tail lhs rhs continued namedHead namedFamily matched
  | second tail lhs rhs _ namedDomain namedTail namedFibre matched continued =>
    exact .second tail lhs rhs continued namedDomain namedTail namedFibre matched
  | substitute code child _ continued => exact .substitute code child continued
  | convert form iso _ child => exact .convert form iso child

theorem Plan.addFuel {fuel : Nat} {proof : NativeJudgement true scope a}
    {target : NativeCutProof scope} (plan : Plan names fuel proof target) (more : Nat) :
    Plan names (fuel + more) proof target := by
  induction more with
  | zero => exact plan
  | succ extra previous => exact previous.more

theorem Plan.enoughFuel {fuel budget : Nat} {proof : NativeJudgement true scope a}
    {target : NativeCutProof scope} (plan : Plan names fuel proof target) (enough : fuel ≤ budget) :
    Plan names budget proof target := by
  have expanded := plan.addFuel (budget - fuel)
  rwa [Nat.add_sub_of_le enough] at expanded

/-- Every previous finite Σ plan is a finite mixed plan, with its exact
    original target. Child computations are padded to a common budget. -/
theorem Plan.ofSigma {proof : NativeJudgement true scope a} {target : NativeCutProof scope}
    (plan : FiniteSigmaNormalization.Plan names proof target) : ∃ fuel, Plan names fuel proof target := by
  induction plan with
  | supplied form value => exact ⟨1, .supplied 0 form value⟩
  | pair tail _ _ first next =>
    obtain ⟨leftFuel, lhs⟩ := first
    obtain ⟨rightFuel, rhs⟩ := next
    exact ⟨_, .pair tail (lhs.enoughFuel (Nat.le_max_left leftFuel rightFuel))
      (rhs.enoughFuel (Nat.le_max_right leftFuel rightFuel))⟩
  | first head tail lhs rhs _ namedHead namedFamily matched next =>
    obtain ⟨fuel, child⟩ := next
    exact ⟨fuel + 1, .first head tail lhs rhs child namedHead namedFamily matched⟩
  | second tail lhs rhs _ namedDomain namedTail namedFibre matched next =>
    obtain ⟨fuel, child⟩ := next
    exact ⟨fuel + 1, .second tail lhs rhs child namedDomain namedTail namedFibre matched⟩

private theorem retag_run {fuel : Nat} {before after output : NativeCutProof scope}
    (same : before = after)
    (runs : ∃ result, execute forms fuel after.proof = some result ∧ pack result.reduct = output) :
    ∃ result, execute forms fuel before.proof = some result ∧ pack result.reduct = output := by
  cases same
  exact runs

theorem execute_complete (complete : forms.Complete) {fuel : Nat} {first : NativeJudgement true scope a}
    {target : NativeCutProof scope} (plan : Plan names fuel first target) :
    ∃ result, execute forms fuel first = some result ∧ pack result.reduct = target := by
  induction plan with
  | supplied fuel form value => exact ⟨_, rfl, rfl⟩
  | «variable» fuel index => exact ⟨_, rfl, rfl⟩
  | lambda fuel head premise => exact ⟨_, rfl, rfl⟩
  | pair tail _ _ left right =>
    obtain ⟨leftRun, leftFound, leftSame⟩ := left
    obtain ⟨rightRun, rightFound, rightSame⟩ := right
    have leftSame := eq_of_heq (NativeCutProof.mk.inj leftSame).2.2
    have rightSame := eq_of_heq (NativeCutProof.mk.inj rightSame).2.2
    simp only [execute, leftFound, rightFound, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    exact ⟨_, rfl, by simp only [Execution.thenDo, Execution.under, leftSame, rightSame]⟩
  | @apply fuel domain family f arg body fn value head selected premise operand _ _ namedHead namedSelected argAt bodyAt target _ fnReady argReady bodyReady =>
    obtain ⟨normalizedFn, fnFound, fnSame⟩ := fnReady
    obtain ⟨normalizedArg, argFound, argSame⟩ := argReady
    have eqFunction : f = DependentPiSigma.lambda body := eq_of_heq (NativeCutProof.mk.inj fnSame).2.1
    subst f
    have fnProof : normalizedFn.reduct = .lambda head premise.allowCuts := eq_of_heq (NativeCutProof.mk.inj fnSame).2.2
    have argProof : normalizedArg.reduct = operand.allowCuts := eq_of_heq (NativeCutProof.mk.inj argSame).2.2
    have selectedBeta : ∃ beta, selectRoot forms (.apply selected normalizedFn.reduct normalizedArg.reduct) = some beta ∧
        pack beta.reduct = lambdaCut premise (MixedSubstitution.Code.factor (.term scope domain) arg.member) := by
      rw [fnProof, argProof]
      exact lambda_selected forms complete head selected premise operand namedHead namedSelected argAt bodyAt
    obtain ⟨beta, found, same⟩ := selectedBeta
    obtain ⟨last, lastFound, lastSame⟩ := retag_run forms same bodyReady
    simp only [execute, fnFound, argFound, Option.bind_eq_bind, Option.bind_some, found, Option.pure_def]
    change execute forms fuel beta.reduct = some last at lastFound
    rw [lastFound]
    exact ⟨_, rfl, lastSame⟩
  | @first fuel domain family left right value head tail operand lhs rhs _ domainNamed familyNamed matched ready =>
    obtain ⟨inside, innerFound, innerSame⟩ := ready
    have sameValue : value = pairTerm left right := eq_of_heq (NativeCutProof.mk.inj innerSame).2.1
    subst value
    have samePair : inside.reduct = .pair tail lhs.allowCuts rhs.allowCuts :=
      eq_of_heq (NativeCutProof.mk.inj innerSame).2.2
    have selected : ∃ branch, selectRoot forms (.first head inside.reduct) = some branch ∧
        pack branch.reduct = pack lhs.allowCuts := by
      rw [samePair]
      exact first_selected forms tail lhs rhs complete head domainNamed familyNamed matched
    obtain ⟨beta, found, same⟩ := selected
    simp only [execute, innerFound, Option.bind_eq_bind, Option.bind_some, found, Option.pure_def]
    exact ⟨_, rfl, same⟩
  | @second fuel domain family left right value tail operand lhs rhs _ domainNamed tailNamed fibreNamed matched ready =>
    obtain ⟨inside, innerFound, innerSame⟩ := ready
    have sameValue : value = pairTerm left right := eq_of_heq (NativeCutProof.mk.inj innerSame).2.1
    subst value
    have samePair : inside.reduct = .pair tail lhs.allowCuts rhs.allowCuts :=
      eq_of_heq (NativeCutProof.mk.inj innerSame).2.2
    have selected : ∃ branch, selectRoot forms (.second tail inside.reduct) = some branch ∧
        pack branch.reduct = pack rhs.allowCuts := by
      rw [samePair]
      exact second_selected forms tail lhs rhs complete domainNamed tailNamed fibreNamed matched
    obtain ⟨beta, found, same⟩ := selected
    simp only [execute, innerFound, Option.bind_eq_bind, Option.bind_some, found, Option.pure_def]
    exact ⟨_, rfl, same⟩
  | substitute code child _ ready =>
    obtain ⟨last, found, same⟩ := ready
    simp only [execute, found, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    exact ⟨_, rfl, same⟩
  | convert form iso _ ready =>
    obtain ⟨inside, found, same⟩ := ready
    have same := eq_of_heq (NativeCutProof.mk.inj same).2.2
    simp only [execute, found, Option.map_some]
    exact ⟨_, rfl, by simp only [Execution.under, same]⟩

/-- A terminal recognizer is orthogonal to ordinary computation. It can
    identify a primitive supplied proof or richer supported constructor
    trees without changing the mixed executor. -/
abbrev TerminalReader (scope : Telescope c n) :=
  (proof : NativeCutProof scope) → Option (PLift (∀ next, ¬ Integrated.Full proof next))

def runTerminal (recognize : TerminalReader scope) (fuel : Nat) (source : NativeCutProof scope) :
    Option (Integrated.Result source) := do
  let computed ← execute forms fuel source.proof
  match recognize (pack computed.reduct) with
  | none => none
  | some terminal => some ⟨pack computed.reduct, computed.exactTrace, terminal.down, computed.reads⟩

/-- An independent mixed Π/Σ plan with a recognized full terminal produces
    that literal native terminal, with a trace in the existing relation. -/
theorem runTerminal_complete (complete : forms.Complete) (recognize : TerminalReader scope)
    {fuel : Nat} {source target : NativeCutProof scope} (plan : Plan names fuel source.proof target)
    (terminal : (recognize target).isSome = true) :
    ∃ result, runTerminal forms recognize fuel source = some result ∧ result.last = target := by
  obtain ⟨computed, found, same⟩ := execute_complete forms complete plan
  have stop : (recognize (pack computed.reduct)).isSome = true := same.symm ▸ terminal
  obtain ⟨witness, stopped⟩ := Option.isSome_iff_exists.mp stop
  simp only [runTerminal, found, Option.bind_eq_bind, Option.bind_some, stopped]
  exact ⟨_, rfl, same⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.FiniteOrdinaryNormalization

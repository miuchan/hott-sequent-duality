import CubicalNativeResidualSigmaKeys
import CubicalNativeOrdinaryReceiptHints
import CubicalNativeConstructorTerminals

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.FiniteSigmaNormalization

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open GeneratedFormation (Names Resolver Certificate certify certify_complete)
open FormationCertificates (OrdinaryHead)
open NativeCutProof.NatNormalization
open NativeJudgement (CompatibleStep)
open ResidualSigmaKeys (Root sigmaRoots Atoms AtomReader Key)
open ResidualReceiptCatalogue (ScopedProof)
open SimpleFunctions (ReductionPath)

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c} {a : Section A}

/-- A computed finite projection schedule stays at the original native
    dependent section throughout. -/
structure Execution (proof : NativeJudgement true scope a) where
  reduct : NativeJudgement true scope a
  trace : ReductionPath (CompatibleStep sigmaRoots.align) proof reduct

namespace Execution

def reflexive (proof : NativeJudgement true scope a) : Execution proof :=
  ⟨proof, .refl proof⟩

variable {proof : NativeJudgement true scope a} (value : Execution proof)

def thenDo (after : Execution value.reduct) : Execution proof :=
  ⟨after.reduct, value.trace.trans after.trace⟩

def under {B : Small c} {b : Section B} (enclose : NativeJudgement true scope a → NativeJudgement true scope b)
    (carry : ∀ {first next}, CompatibleStep sigmaRoots.align first next →
      CompatibleStep sigmaRoots.align (enclose first) (enclose next)) : Execution (enclose proof) :=
  ⟨enclose value.reduct, value.trace.lift enclose fun step => .single (carry step)⟩

theorem packedTrace : ReductionPath (NativeCutProof.Compatible sigmaRoots.align) (pack proof) (pack value.reduct) :=
  value.trace.lift pack (fun step => .single (.atProof step))

theorem exactTrace : ReductionPath Integrated.Exact (pack proof) (pack value.reduct) :=
  value.packedTrace.lift id (fun step => .single (ResidualSigmaKeys.includes step))

theorem reads : (pack value.reduct).inferredMember = (pack proof).inferredMember :=
  (Integrated.trace_reads value.exactTrace).symm

/-- Recover the literal selected field with the source's dependent index.
    The packed computation still reads exactly the chosen native proof. -/
def ofRoot {target : NativeCutProof scope} (move : Root (pack proof) target) :
    {run : Execution proof // pack run.reduct = target} := by
  obtain ⟨type, member, selected⟩ := target
  have same := InferredMember.mk.inj move.ordinary.preserves_inferredMember
  have typeEq : A = type := same.1
  subst type
  have memberEq : a = member := eq_of_heq same.2.1
  subst member
  exact ⟨⟨selected, .single (.root move)⟩, rfl⟩

end Execution

variable {names : Names} (forms : Resolver names)

/-- Run a projection only when the actual selected formation is the
    literal required one. In the second branch this comparison uses
    the original first member to select the dependent fibre. -/
def selectHead {proof : NativeJudgement true scope a} : OrdinaryHead proof → Option (Execution proof)
  | .lambda _ _ _ _ => none
  | .first head tail lhs rhs => do
    let actual ← certify forms lhs.formation
    let selected ← certify forms head
    match actual.decideFormation selected with
    | isFalse _ => none
    | isTrue same =>
      have beta : Root (pack (.first head (.pair tail lhs.allowCuts rhs.allowCuts))) (pack lhs.allowCuts) :=
        same ▸ .first tail lhs rhs
      return (Execution.ofRoot beta).val
  | .second tail lhs rhs => do
    let actual ← certify forms rhs.formation
    let selected ← certify forms (.pull tail _)
    match actual.decideFormation selected with
    | isFalse _ => none
    | isTrue same => return (Execution.ofRoot (.second tail lhs rhs same)).val

def selectRoot (proof : NativeJudgement true scope a) : Option (Execution proof) :=
  (AutomaticSigma.expose forms proof).bind (selectHead forms)

/-- A bottom-up evaluator of the actual supplied/pair/projection native
    fragment. Unregistered fields and mismatched projection annotations
    do not yield an asserted normal form. -/
def execute : {A : Small c} → {a : Section A} →
    (proof : NativeJudgement true scope a) → Option (Execution proof)
  | _, _, .supplied form value => some (Execution.reflexive (.supplied form value))
  | _, _, .pair tail lhs rhs => do
    let left ← execute lhs
    let right ← execute rhs
    let first := left.under (fun left => .pair tail left rhs) (CompatibleStep.pairLeft tail rhs)
    let next := right.under (.pair tail left.reduct) (CompatibleStep.pairRight tail left.reduct)
    return first.thenDo next
  | _, _, .first head body => do
    let inside ← execute body
    let result ← selectRoot forms (.first head inside.reduct)
    return (inside.under (.first head) (CompatibleStep.first head)).thenDo result
  | _, _, .second tail body => do
    let inside ← execute body
    let result ← selectRoot forms (.second tail inside.reduct)
    return (inside.under (.second tail) (CompatibleStep.second tail)).thenDo result
  | _, _, _ => none
termination_by structural _ _ proof => proof

section Projections

variable {domain : Small c} {family : Small domain.family.total}
  {left : Section domain} {right : Section (family.reindex left.member)}
  (tail : Derivation domain.family.total family)
  (lhs : NativeJudgement false scope left) (rhs : NativeJudgement false scope right)

theorem first_selected (complete : forms.Complete) (head : Derivation c domain)
    (domainNamed : Certificate names head) (familyNamed : Certificate names (.given family))
    (matched : lhs.formation = head) :
    ∃ result, selectRoot forms (.first head (.pair tail lhs.allowCuts rhs.allowCuts)) = some result ∧
      pack result.reduct = pack lhs.allowCuts := by
  have exposed := AutomaticSigma.first_replays forms head tail lhs rhs complete domainNamed familyNamed matched
  obtain ⟨actual, actualAt⟩ := Option.isSome_iff_exists.mp
    (certify_complete forms complete (matched.symm ▸ domainNamed))
  obtain ⟨required, requiredAt⟩ := Option.isSome_iff_exists.mp (certify_complete forms complete domainNamed)
  simp only [selectRoot, exposed, Option.bind_eq_bind, Option.bind_some, selectHead, actualAt, requiredAt]
  split
  · rename_i refused _
    exact (refused matched).elim
  · exact ⟨_, rfl, (Execution.ofRoot _).property⟩

theorem second_selected (complete : forms.Complete) (domainNamed : Certificate names (.given domain)) (tailNamed : Certificate names tail)
    (fibreNamed : Certificate names (.pull tail left.member)) (matched : rhs.formation = .pull tail left.member) :
    ∃ result, selectRoot forms (.second tail (.pair tail lhs.allowCuts rhs.allowCuts)) = some result ∧
      pack result.reduct = pack rhs.allowCuts := by
  have exposed := AutomaticSigma.second_replays forms tail lhs rhs complete domainNamed tailNamed
  obtain ⟨actual, actualAt⟩ := Option.isSome_iff_exists.mp
    (certify_complete forms complete (matched.symm ▸ fibreNamed))
  obtain ⟨required, requiredAt⟩ := Option.isSome_iff_exists.mp (certify_complete forms complete fibreNamed)
  simp only [selectRoot, exposed, Option.bind_eq_bind, Option.bind_some, selectHead, actualAt, requiredAt]
  split
  · rename_i refused _
    exact (refused matched).elim
  · exact ⟨_, rfl, (Execution.ofRoot _).property⟩

/-- A scheduled first projection after normalization of its operand is
    visible to the existing residual receipt discovery at the same proof. -/
theorem first_hint (complete : forms.Complete) (head : Derivation c domain)
    (domainNamed : Certificate names head) (familyNamed : Certificate names (.given family))
    (matched : lhs.formation = head) :
    ResidualReceiptDiscovery.ready (OrdinaryReceiptHints.hints forms)
      (.first head (.pair tail lhs.allowCuts rhs.allowCuts)) :=
  OrdinaryReceiptHints.first_ready forms tail lhs rhs complete head domainNamed familyNamed matched

theorem second_hint (complete : forms.Complete)
    (domainNamed : Certificate names (.given domain)) (tailNamed : Certificate names tail)
    (fibreNamed : Certificate names (.pull tail left.member)) (matched : rhs.formation = .pull tail left.member) :
    ResidualReceiptDiscovery.ready (OrdinaryReceiptHints.hints forms)
      (.second tail (.pair tail lhs.allowCuts rhs.allowCuts)) :=
  OrdinaryReceiptHints.second_ready forms tail lhs rhs complete domainNamed tailNamed fibreNamed matched

/-- A mismatch at the selected dependent fibre is detected by the
    reflective formation comparator after the head has been exposed. -/
theorem second_rejected (complete : forms.Complete)
    (actualNamed : Certificate names rhs.formation) (requiredNamed : Certificate names (.pull tail left.member))
    (mismatch : rhs.formation ≠ .pull tail left.member) :
    selectHead forms (OrdinaryHead.second tail lhs rhs) = none := by
  obtain ⟨actual, actualAt⟩ := Option.isSome_iff_exists.mp (certify_complete forms complete actualNamed)
  obtain ⟨required, requiredAt⟩ := Option.isSome_iff_exists.mp (certify_complete forms complete requiredNamed)
  simp only [selectHead, actualAt, requiredAt, Option.bind_eq_bind, Option.bind_some]
  split
  · rfl
  · rename_i matched _
    exact (mismatch matched).elim

end Projections

/-- Independent normalization plans spell the expected normalized pair
    at each projection. Both selected annotation equalities are literal,
    and only the names needed for those exact observations are required. -/
inductive Plan (names : Names) {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} :
    {A : Small c} → {a : Section A} → NativeJudgement true scope a → NativeCutProof scope → Prop where
  | supplied {A : Small c} (form : Derivation c A) (value : Section A) :
      Plan names (NativeJudgement.supplied form value) (pack (.supplied form value))
  | pair {A : Small c} {B : Small A.family.total} {a : Section A} {b : Section (B.reindex a.member)}
      (tail : Derivation A.family.total B)
      {left leftNormal : NativeJudgement true scope a} {right rightNormal : NativeJudgement true scope b}
      (lhs : Plan names left (pack leftNormal)) (rhs : Plan names right (pack rightNormal)) :
      Plan names (.pair tail left right) (pack (.pair tail leftNormal rightNormal))
  | first {A : Small c} {B : Small A.family.total} {a : Section A} {b : Section (B.reindex a.member)}
      {value : Section (A.sigma B)} (head : Derivation c A) (tail : Derivation A.family.total B)
      {operand : NativeJudgement true scope value} (lhs : NativeJudgement false scope a)
      (rhs : NativeJudgement false scope b)
      (child : Plan names operand (pack (.pair tail lhs.allowCuts rhs.allowCuts)))
      (domainNamed : Certificate names head) (familyNamed : Certificate names (.given B))
      (matched : lhs.formation = head) :
      Plan names (.first head operand) (pack lhs.allowCuts)
  | second {A : Small c} {B : Small A.family.total} {a : Section A} {b : Section (B.reindex a.member)}
      {value : Section (A.sigma B)} (tail : Derivation A.family.total B)
      {operand : NativeJudgement true scope value} (lhs : NativeJudgement false scope a)
      (rhs : NativeJudgement false scope b)
      (child : Plan names operand (pack (.pair tail lhs.allowCuts rhs.allowCuts)))
      (domainNamed : Certificate names (.given A)) (tailNamed : Certificate names tail)
      (fibreNamed : Certificate names (.pull tail a.member)) (matched : rhs.formation = .pull tail a.member) :
      Plan names (.second tail operand) (pack rhs.allowCuts)

theorem execute_complete (complete : forms.Complete) {first : NativeJudgement true scope a}
    {target : NativeCutProof scope} (plan : Plan names first target) :
    ∃ run, execute forms first = some run ∧ pack run.reduct = target := by
  induction plan with
  | supplied form value => exact ⟨_, rfl, rfl⟩
  | pair tail lhs rhs nextL nextR =>
    obtain ⟨leftRun, leftFound, leftSame⟩ := nextL
    obtain ⟨rightRun, rightFound, rightSame⟩ := nextR
    have leftSame := eq_of_heq (NativeCutProof.mk.inj leftSame).2.2
    have rightSame := eq_of_heq (NativeCutProof.mk.inj rightSame).2.2
    simp only [execute, leftFound, rightFound, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    exact ⟨_, rfl, by simp only [Execution.thenDo, Execution.under, leftSame, rightSame]⟩
  | @first domain family left right value head tail operand lhs rhs child domainNamed familyNamed matched ready =>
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
  | @second domain family left right value tail operand lhs rhs child domainNamed tailNamed fibreNamed matched ready =>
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

/-- The resulting logical tree consists entirely of supplied leaves and
    dependent pairs. This is separate from the full native terminal test. -/
inductive ConstructorTree : NativeJudgement.RuleTree → Prop where
  | leaf : ConstructorTree (.node .leaf [])
  | pair {left right : NativeJudgement.RuleTree}
      (lhs : ConstructorTree left) (rhs : ConstructorTree right) :
      ConstructorTree (.node .pair [left, right])

theorem Plan.constructorTree {first : NativeJudgement true scope a}
    {target : NativeCutProof scope} (plan : Plan names first target) : ConstructorTree target.proof.tree := by
  induction plan with
  | supplied _ _ => exact .leaf
  | pair _ _ _ first next => exact .pair first next
  | first _ _ _ _ _ _ _ _ child =>
    cases child with
    | pair left right => exact left
  | second _ _ _ _ _ _ _ _ child =>
    cases child with
    | pair left right => exact right

/-- At zero ordinary variables, even supplied leaves at pulled formations
    receive a terminal certificate. Every constructor tree produced by a
    finite Σ plan can therefore be inspected to a full terminal. -/
theorem Plan.constructorRecognized {first : NativeJudgement true scope a}
    {target : NativeCutProof scope} (plan : Plan names first target) (empty : n = 0) :
    (NativeCutProof.ConstructorTerminals.read target).isSome = true := by
  induction plan with
  | supplied form value =>
    exact (NativeCutProof.ConstructorTerminals.supplied_read form value).mpr
      (NativeCutProof.SuppliedTerminal.read_without_variables empty form value)
  | pair tail _ _ left right =>
    exact (NativeCutProof.ConstructorTerminals.pair_read tail _ _).mpr ⟨left, right⟩
  | first _ tail lhs rhs _ _ _ _ inside =>
    exact ((NativeCutProof.ConstructorTerminals.pair_read tail lhs.allowCuts rhs.allowCuts).mp inside).1
  | second tail lhs rhs _ _ _ _ _ inside =>
    exact ((NativeCutProof.ConstructorTerminals.pair_read tail lhs.allowCuts rhs.allowCuts).mp inside).2

section Primitive

variable {atoms : Atoms} (resolve : AtomReader atoms)

private def withRead {X : Type u} {Y : Type v} (available : Option X)
    (use : (value : X) → available = some value → Option Y) : Option Y :=
  match available with
  | none => none
  | some value => use value rfl

private theorem withRead_some {X : Type u} {Y : Type v} {available : Option X}
    {use : (value : X) → available = some value → Option Y} {value : X} (found : available = some value) :
    withRead available use = use value found := by
  cases found
  rfl

/-- A finite native Σ run ending at a certified primitive terminal, with
    exact scoped registration at both ends. No residual table is supplied. -/
structure Result (source : NativeCutProof scope) where
  normal : Integrated.Result source
  originalKey : Key
  finalKey : Key
  originalNamed : (ResidualSigmaKeys.view forms resolve).key (ScopedProof.ofProof source) = some originalKey
  finalNamed : (ResidualSigmaKeys.view forms resolve).key (ScopedProof.ofProof normal.last) = some finalKey

private def runWith (terminalRead : (proof : NativeCutProof scope) →
    Option (PLift (∀ next, ¬ Integrated.Full proof next))) (source : NativeCutProof scope) :
    Option (Result forms resolve source) :=
  withRead ((ResidualSigmaKeys.view forms resolve).key (ScopedProof.ofProof source)) fun originalKey originalNamed =>
    (execute forms source.proof).bind fun computation =>
      (terminalRead (pack computation.reduct)).bind fun terminal =>
        withRead ((ResidualSigmaKeys.view forms resolve).key (ScopedProof.ofProof (pack computation.reduct)))
          fun finalKey finalNamed =>
            some ⟨⟨pack computation.reduct, computation.exactTrace, terminal.down, computation.reads⟩,
              originalKey, finalKey, originalNamed, finalNamed⟩

private theorem runWith_complete (terminalRead : (proof : NativeCutProof scope) →
    Option (PLift (∀ next, ¬ Integrated.Full proof next))) (complete : forms.Complete) {source target : NativeCutProof scope}
    (plan : Plan names source.proof target)
    (named : ((ResidualSigmaKeys.view forms resolve).key (ScopedProof.ofProof source)).isSome = true)
    (terminal : (terminalRead target).isSome = true) :
    ∃ result, runWith forms resolve terminalRead source = some result ∧ result.normal.last = target := by
  obtain ⟨executed, actual, same⟩ := execute_complete forms complete plan
  obtain ⟨key, originalNamed⟩ := Option.isSome_iff_exists.mp named
  obtain ⟨endKey, lastNamed⟩ := Option.isSome_iff_exists.mp
    (ResidualSigmaKeys.trace_named forms resolve executed.packedTrace named)
  have ready : (terminalRead (pack executed.reduct)).isSome = true := by
    rw [same]
    exact terminal
  obtain ⟨done, recognizedTerminal⟩ := Option.isSome_iff_exists.mp ready
  simp only [runWith, withRead_some originalNamed, actual, Option.bind_some, recognizedTerminal, withRead_some lastNamed]
  exact ⟨_, rfl, same⟩

def runPrimitive (source : NativeCutProof scope) : Option (Result forms resolve source) :=
  runWith forms resolve NativeCutProof.SuppliedTerminal.read source

/-- Any registered finite Σ plan with a recognized supplied terminal
    yields its exact native result. -/
theorem runPrimitive_complete (complete : forms.Complete) {source target : NativeCutProof scope}
    (plan : Plan names source.proof target)
    (named : ((ResidualSigmaKeys.view forms resolve).key (ScopedProof.ofProof source)).isSome = true)
    (terminal : (NativeCutProof.SuppliedTerminal.read target).isSome = true) :
    ∃ result, runPrimitive forms resolve source = some result ∧ result.normal.last = target :=
  runWith_complete forms resolve NativeCutProof.SuppliedTerminal.read complete plan named terminal

/-- Complete a Σ run at an entire introduction tree using the same
    exact trace and keys as at a supplied terminal. -/
def runConstructor (source : NativeCutProof scope) : Option (Result forms resolve source) :=
  runWith forms resolve NativeCutProof.ConstructorTerminals.read source

theorem runConstructor_complete (complete : forms.Complete) {source target : NativeCutProof scope}
    (plan : Plan names source.proof target)
    (named : ((ResidualSigmaKeys.view forms resolve).key (ScopedProof.ofProof source)).isSome = true)
    (terminal : (NativeCutProof.ConstructorTerminals.read target).isSome = true) :
    ∃ result, runConstructor forms resolve source = some result ∧ result.normal.last = target :=
  runWith_complete forms resolve NativeCutProof.ConstructorTerminals.read complete plan named terminal

theorem runConstructor_without_variables (complete : forms.Complete) {source target : NativeCutProof scope}
    (plan : Plan names source.proof target)
    (named : ((ResidualSigmaKeys.view forms resolve).key (ScopedProof.ofProof source)).isSome = true)
    (empty : n = 0) :
    ∃ result, runConstructor forms resolve source = some result ∧ result.normal.last = target :=
  runConstructor_complete forms resolve complete plan named (plan.constructorRecognized empty)

end Primitive

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.FiniteSigmaNormalization

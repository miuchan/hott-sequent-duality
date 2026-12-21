import CubicalLexicalDirectEmptyFormationDecision

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)

abbrev PullRecord := (context : Presheaf.{0}) × ExpectedType context

/-- Resolve a packed source to its recorded name, when it has one. -/
structure PullOrigins.Resolver (origins : PullOrigins) where
  find : (source : PullRecord) → Option {name : Nat // origins.lookup name = some source}
  complete : ∀ {source : PullRecord} {name : Nat}, origins.lookup name = some source → (find source).isSome

/-- Compare candidates only against the entries of the registry. -/
abbrev PullOrigins.EntryTest (origins : PullOrigins) :=
  ∀ (name : Nat) (stored : PullRecord), origins.lookup name = some stored →
    ∀ candidate : PullRecord, Decidable (candidate = stored)

private def findListedOrigin {origins : PullOrigins} (test : origins.EntryTest)
    (candidate : PullRecord) (name : Nat) : Option {index : Nat // origins.lookup index = some candidate} :=
  match exactEntry : origins.lookup name with
  | none => none
  | some stored =>
    letI := test name stored exactEntry candidate
    if same : candidate = stored then some ⟨name, same.symm ▸ exactEntry⟩ else none

private theorem findListedOrigin_complete {origins : PullOrigins} (test : origins.EntryTest)
    {candidate : PullRecord} {name : Nat} (exactEntry : origins.lookup name = some candidate) :
    (findListedOrigin test candidate name).isSome := by
  unfold findListedOrigin
  split
  · rename_i missed
    rw [exactEntry] at missed
    contradiction
  · rename_i stored matched
    have equal := Option.some.inj (exactEntry.symm.trans matched)
    subst stored
    simp

/-- A finite registry needs only exact tests against its listed entries. -/
def PullOrigins.Resolver.ofList {origins : PullOrigins} (names : List Nat)
    (coverage : ∀ {index : Nat} {stored : PullRecord}, origins.lookup index = some stored → index ∈ names)
    (test : origins.EntryTest) : origins.Resolver where
  find candidate := names.findSome? (findListedOrigin test candidate)
  complete exactEntry := List.findSome?_isSome_iff.mpr
    ⟨_, coverage exactEntry, findListedOrigin_complete test exactEntry⟩

/-- For a native Path node, test the exact ambient context. -/
abbrev PathAmbientTest :=
  ∀ (base ambient : Presheaf.{0}), Decidable (ambient = Russell.UATransport.intervalProduct base)

private def pathWithAmbient {origins : PullOrigins}
    {base ambient : Presheaf.{0}} {type : Small ambient} {family : Derivation ambient type}
    (ambientExact : ambient = Russell.UATransport.intervalProduct base)
    (certificate : EmptyFormationCertificate origins family)
    (line : PathLine base type.family.projection) :
    EmptyFormationCertificate origins (.path family line) := by
  subst ambient
  exact .path certificate line

/-- Read the formation already returned by a checker. Only pull origins
and the original ambient of a Path node require a separate lookup. -/
def lookupFormationCertificate {origins : PullOrigins} (resolve : origins.Resolver) (ambient : PathAmbientTest) :
    {context : Presheaf.{0}} → {type : Small context} → (form : Derivation context type) →
      Option (EmptyFormationCertificate origins form)
  | _, _, .given value => some (.given value)
  | _, _, .universeTerm code => some (.universeTerm code)
  | _, _, .pi head body => do
    let first ← lookupFormationCertificate resolve ambient head
    let next ← lookupFormationCertificate resolve ambient body
    return .pi first next
  | _, _, .sigma head body => do
    let first ← lookupFormationCertificate resolve ambient head
    let next ← lookupFormationCertificate resolve ambient body
    return .sigma first next
  | _, _, .path (base := base) (context := opened) family line =>
    letI := ambient base opened
    if same : opened = Russell.UATransport.intervalProduct base then
      (lookupFormationCertificate resolve ambient family).map fun cert => pathWithAmbient same cert line
    else none
  | _, _, .glue base partialType extension => do
    let first ← lookupFormationCertificate resolve ambient base
    let next ← lookupFormationCertificate resolve ambient partialType
    return .glue first next extension
  | _, _, .pull (context := original) (type := before) body reindex =>
    (resolve.find ⟨original, ⟨before, body⟩⟩).map fun found => .pull found.val found.property reindex

private theorem lookup_of_certificate {origins : PullOrigins} (resolve : origins.Resolver) (ambient : PathAmbientTest)
    {context : Presheaf.{0}} {type : Small context} {form : Derivation context type}
    (certificate : EmptyFormationCertificate origins form) : (lookupFormationCertificate resolve ambient form).isSome := by
  induction certificate with
  | given => rfl
  | universeTerm => rfl
  | pi head body foundHead foundBody =>
    obtain ⟨_, headAt⟩ := Option.isSome_iff_exists.mp foundHead
    obtain ⟨_, bodyAt⟩ := Option.isSome_iff_exists.mp foundBody
    simp [lookupFormationCertificate, headAt, bodyAt]
  | sigma head body foundHead foundBody =>
    obtain ⟨_, headAt⟩ := Option.isSome_iff_exists.mp foundHead
    obtain ⟨_, bodyAt⟩ := Option.isSome_iff_exists.mp foundBody
    simp [lookupFormationCertificate, headAt, bodyAt]
  | path family line found =>
    simpa [lookupFormationCertificate] using found
  | glue base part extension foundBase foundPart =>
    obtain ⟨_, baseAt⟩ := Option.isSome_iff_exists.mp foundBase
    obtain ⟨_, partAt⟩ := Option.isSome_iff_exists.mp foundPart
    simp [lookupFormationCertificate, baseAt, partAt]
  | pull name found reindex =>
    simpa [lookupFormationCertificate] using resolve.complete found

theorem lookupFormationCertificate_exact {origins : PullOrigins} (resolve : origins.Resolver) (ambient : PathAmbientTest)
    {context : Presheaf.{0}} {type : Small context} (form : Derivation context type) :
    (lookupFormationCertificate resolve ambient form).isSome ↔ Nonempty (EmptyFormationCertificate origins form) := by
  constructor
  · intro seen
    obtain ⟨certificate, _⟩ := Option.isSome_iff_exists.mp seen
    exact ⟨certificate⟩
  · rintro ⟨certificate⟩
    exact lookup_of_certificate resolve ambient certificate

/-- Decide equality with a certified target even when the candidate
has no certificate. In that case equality would itself supply one. -/
def decideFromCertifiedGoal {origins : PullOrigins} (resolve : origins.Resolver) (ambient : PathAmbientTest)
    {context : Presheaf.{0}} (empty : EmptyCubeContext context) {goal : ExpectedType context}
    (target : EmptyFormationCertificate origins goal.form) (candidate : ExpectedType context) :
    Decidable (candidate = goal) :=
  match result : lookupFormationCertificate resolve ambient candidate.form with
  | some certificate => certificate.decideExpected empty target
  | none => .isFalse fun equal => by
    have available : Nonempty (EmptyFormationCertificate origins candidate.form) := by
      cases equal
      exact ⟨target⟩
    have found := (lookupFormationCertificate_exact resolve ambient candidate.form).mpr available
    rw [result] at found
    contradiction

/-- Supply the term-side goal test directly from the actual term
reader, without a certificate premise on its successful outputs. -/
abbrev sourceGoalTestFromLookup {origins : PullOrigins} (resolve : origins.Resolver) (ambient : PathAmbientTest)
    {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
    {host : Host} {goal : ExpectedType context} (empty : EmptyCubeContext context)
    (target : EmptyFormationCertificate origins goal.form) : SourceGoalTest host decls goal :=
  fun _ reading _ => decideFromCertifiedGoal resolve ambient empty target (inferredExpected reading.inferredMember)

/-- The same certificate lookup decides the actual formation results. -/
abbrev formationGoalTestFromLookup {origins : PullOrigins} (resolve : origins.Resolver) (ambient : PathAmbientTest)
    {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
    {host : Host} {goal : ExpectedType context} (empty : EmptyCubeContext context)
    (target : EmptyFormationCertificate origins goal.form) : FormationGoalTest host decls goal :=
  fun _ reading _ => decideFromCertifiedGoal resolve ambient empty target reading.expected

def findCanonicalEmptyQuoteFromLookup {origins : PullOrigins} (resolve : origins.Resolver) (ambient : PathAmbientTest)
    {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
    {host : Host} {goal : ExpectedType context} {empty : EmptyCubeContext context}
    (known : EmptyQuotePresentation host decls goal empty)
    (target : EmptyFormationCertificate origins goal.form) (source : CutSource scope decls) :
    Option (CutSource scope decls) :=
  findCanonicalEmptyQuote known (formationGoalTestFromLookup resolve ambient empty target)
    (sourceGoalTestFromLookup resolve ambient empty target) source

theorem findCanonicalEmptyQuoteFromLookup_exact {origins : PullOrigins} (resolve : origins.Resolver)
    (ambient : PathAmbientTest) {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {host : Host} {goal : ExpectedType context} {empty : EmptyCubeContext context}
    (known : EmptyQuotePresentation host decls goal empty)
    (target : EmptyFormationCertificate origins goal.form) {source result : CutSource scope decls} :
    findCanonicalEmptyQuoteFromLookup resolve ambient known target source = some result ↔
      (∃ read, Derives host source read ∧ inferredExpected read.inferredMember = goal) ∧
        CanonicalEmptyQuoteRoot host source result :=
  findCanonicalEmptyQuote_exact known _ _

/-- A root accepted by the lookup-based program has the exact cut-free
native reading at every receiving registry. -/
theorem findCanonicalEmptyQuoteFromLookup_readback {origins : PullOrigins} (resolve : origins.Resolver)
    (ambient : PathAmbientTest) {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {host : Host} {goal : ExpectedType context} {empty : EmptyCubeContext context}
    (known : EmptyQuotePresentation host decls goal empty)
    (target : EmptyFormationCertificate origins goal.form) {source result : CutSource scope decls}
    (recognized : findCanonicalEmptyQuoteFromLookup resolve ambient known target source = some result) :
    ∃ output, compile host result = some output ∧ output.CutFreeSyntax ∧
      ∀ receiver, output.infer receiver = some (emptyNativeReading goal empty) := by
  let test : FormationGoalTest host decls goal := formationGoalTestFromLookup resolve ambient empty target
  let chosen := CanonicalEmptyQuote.ofDecidableGoal known test
  have resultAt : result = chosen.quote := by
    unfold findCanonicalEmptyQuoteFromLookup findCanonicalEmptyQuote at recognized
    obtain ⟨_, _, choice⟩ := Option.bind_eq_some_iff.mp recognized
    split at choice
    · exact (Option.some.inj choice).symm
    · contradiction
  rw [resultAt]
  exact chosen.presentation.compile_exact

section ArbitrarySemanticOrigins

private def propositionContext (condition : Prop) : Presheaf.{0} where
  At _ := PLift condition
  restrict value _ := value
  identity _ := rfl
  compose _ _ _ := rfl
  congruent := by
    intro _ _ value _ _ equivalent
    rfl

private def toTerminal (context : Presheaf.{0}) : Map context PresheafNat.terminal :=
  ⟨fun _ => (), fun _ _ => rfl⟩

private def sourceType (condition : Prop) : Small (propositionContext condition) :=
  PresheafNat.fibrantNat.reindex (toTerminal (propositionContext condition))

private def absentMap {context : Presheaf.{0}} (empty : EmptyCubeContext context) (target : Presheaf.{0}) :
    Map context target where
  apply value := (empty value).elim
  natural value _ := (empty value).elim

/-- The semantic host can hide an arbitrary proposition in an original
context, including at a pull into the empty context. -/
def propositionPull {context : Presheaf.{0}} (empty : EmptyCubeContext context) (condition : Prop) :
    ExpectedType context :=
  ⟨_, .pull (.given (sourceType condition)) (absentMap empty (propositionContext condition))⟩

theorem propositionPull_eq_iff {context : Presheaf.{0}} (empty : EmptyCubeContext context) (condition : Prop) :
    propositionPull empty condition = propositionPull empty True ↔ condition := by
  constructor
  · intro same
    have sources := (EmptyFormationCertificate.pull_goal_eq_iff_origin empty
      (.given (sourceType condition)) (.given (sourceType True))
      (absentMap empty (propositionContext condition)) (absentMap empty (propositionContext True))).mp same
    have contexts := congrArg Sigma.fst sources
    have cubes := congrArg (fun base : Presheaf.{0} => base.At 0) contexts
    have inhabited : PLift condition := cast cubes.symm (PLift.up True.intro)
    exact inhabited.down
  · intro proved
    have same : condition = True := propext ⟨fun _ => True.intro, fun _ => proved⟩
    rw [same]

/-- A uniform literal goal comparison for every semantic formation
over an empty context would decide arbitrary propositions. -/
def propositionDecisionOfUnrestrictedGoals {context : Presheaf.{0}} (empty : EmptyCubeContext context)
    (compare : ∀ first next : ExpectedType context, Decidable (first = next))
    (condition : Prop) : Decidable condition :=
  match compare (propositionPull empty condition) (propositionPull empty True) with
  | .isTrue same => .isTrue ((propositionPull_eq_iff empty condition).mp same)
  | .isFalse different => .isFalse (fun proved => different ((propositionPull_eq_iff empty condition).mpr proved))

end ArbitrarySemanticOrigins

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

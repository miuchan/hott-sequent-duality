import CubicalNativeScopedPathApplication
import CubicalNativeResidualSigmaKeys
import CubicalNativeUniformNatHead

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.ScopedNatElimination

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open GeneratedFormation (Names Resolver Certificate certify certify_complete)
open ResidualSigmaKeys (Atom Atoms Named AtomReader)
open NativeCutProof.NatNormalization
open Scoped (Read)
open ScopedPathApplication (Selected)
open SimpleFunctions (ReductionPath)

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c} {a : Section A}
variable {names : Names} {atoms : Atoms} (forms : Resolver names) (resolve : AtomReader atoms)

/-- Retain the original dependent methods when their runtime section is
    named. Distinct latent step methods cannot be recovered from an
    opaque native section alone. -/
structure Entry (atoms : Atoms) (c : Presheaf.{0}) where
  motive : Small (natural c).family.total
  methods : Methods motive
  registered : Named atoms (.member methods.recursor)

def Entry.ofChecked {host : Host} {recognizer : WrittenNat.Recognizer} {decls : VariableDeclarations scope}
    {motive : Source (.russell .formation) (n + 1) scope.dimensionCount}
    {base : Source .check n scope.dimensionCount}
    {step : Source .check (n + 2) scope.dimensionCount} {input : Source .synth n scope.dimensionCount}
    (head : ExtendedHeadDecision.RecursorHead host recognizer decls motive base step input)
    (registered : Named atoms (.member (WrittenNat.chosenMethods head.family.expected.form head.atZero head.atStep).recursor)) :
    Entry atoms c :=
  ⟨head.family.expected.type, WrittenNat.chosenMethods head.family.expected.form head.atZero head.atStep, registered⟩

structure MethodsTable (atoms : Atoms) (c : Presheaf.{0}) where
  entries : List (Entry atoms c)
  unique : ∀ {first next}, first ∈ entries → next ∈ entries →
    first.registered.index = next.registered.index → first = next

private structure ReadMethod (table : MethodsTable atoms c) {d : Presheaf.{0}} {family : Small d}
    (value : Section family) where
  entry : Entry atoms c
  listed : entry ∈ table.entries
  reads : Atom.member entry.methods.recursor = .member value

private def chooseMethod {d : Presheaf.{0}} {family : Small d} {value : Section family}
    (table : MethodsTable atoms c) (observed : Named atoms (.member value))
    (candidate : {entry // entry ∈ table.entries}) : Option (ReadMethod table value) :=
  if matchesKey : candidate.val.registered.index = observed.index then
    some ⟨candidate.val, candidate.property,
      Option.some.inj (candidate.val.registered.exact.symm.trans
        ((congrArg atoms.lookup matchesKey).trans observed.exact))⟩
  else none

private def readMethod {d : Presheaf.{0}} {family : Small d}
    (table : MethodsTable atoms c) (value : Section family) : Option (ReadMethod table value) := do
  let key ← (resolve (.member value)).map (fun value => (ULift.up value : ULift.{1} _))
  table.entries.attach.findSome? (chooseMethod table key.down)

private theorem readMethod_complete (table : MethodsTable atoms c) (entry : Entry atoms c)
    (listed : entry ∈ table.entries) (observed : resolve (.member entry.methods.recursor) = some entry.registered) :
    readMethod resolve table entry.methods.recursor = some ⟨entry, listed, rfl⟩ := by
  unfold readMethod
  simp only [observed, Option.map_some, Option.bind_eq_bind, Option.bind_some]
  let name := entry.registered
  let offered : {candidate // candidate ∈ table.entries} := ⟨entry, listed⟩
  have available : (table.entries.attach.findSome? (chooseMethod table name)).isSome = true :=
    List.findSome?_isSome_iff.mpr ⟨offered, List.mem_attach _ _, by
      unfold chooseMethod
      rw [dite_eq_left (show offered.val.registered.index = name.index from rfl)]
      rfl⟩
  obtain ⟨result, found⟩ := Option.isSome_iff_exists.mp available
  obtain ⟨_, candidate, _, _, hit, _⟩ := List.findSome?_eq_some_iff.mp found
  have resultEq : result = ⟨entry, listed, rfl⟩ := by
    unfold chooseMethod at hit
    split at hit
    · rename_i same
      have entryEq : candidate.val = entry := table.unique candidate.property listed same
      have candidateEq : candidate = offered := Subtype.ext entryEq
      subst candidate
      exact (Option.some.inj hit).symm
    · contradiction
  exact found.trans (congrArg some resultEq)

private structure LambdaBody (proof : NativeJudgement true scope a) where
  domain : Small c
  family : Small domain.family.total
  domainForm : Derivation c domain
  bodyForm : Derivation domain.family.total family
  body : Section family
  reads : pack proof = pack (.lambda domainForm (.supplied bodyForm body))

private def readLambda :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {A : Small c} → {a : Section A} →
    (proof : NativeJudgement true scope a) → Option (LambdaBody proof)
  | _, _, _, _, _, .lambda domainForm (.supplied bodyForm body) =>
    some ⟨_, _, domainForm, bodyForm, body, rfl⟩
  | _, _, _, _, _, _ => none

private def compareForms {c d : Presheaf.{0}} {A : Small c} {B : Small d}
    (left : Derivation c A) (right : Derivation d B) :
    Option (ULift.{1} (PLift (GeneratedFormation.pack left = GeneratedFormation.pack right))) := do
  let first ← certify forms left
  let next ← certify forms right
  if same : first.compare next = true then some ⟨⟨(first.compare_iff next).mp same⟩⟩ else none

private theorem compareForms_refl {old : Presheaf.{0}} {family : Small old}
    (form : Derivation old family) (complete : forms.Complete) (named : Certificate names form) :
    compareForms forms form form = some ⟨⟨rfl⟩⟩ := by
  obtain ⟨key, found⟩ := Option.isSome_iff_exists.mp (certify_complete forms complete named)
  simp only [compareForms, found, Option.bind_eq_bind, Option.bind_some,
    dite_eq_left ((key.compare_iff key).mpr rfl)]

private theorem form_fields {A B : Small c} {left : Derivation c A} {right : Derivation c B}
    (same : GeneratedFormation.pack left = GeneratedFormation.pack right) :
    A = B ∧ HEq left right :=
  ExpectedType.mk.inj (eq_of_heq (Sigma.mk.inj same).2)

/-- The entire actual native application is the checked recursor with
    the registered original methods and the exact supplied scrutinee. -/
inductive Head : NativeCutProof scope → Type 1 where
  | checked {motive : Small (natural c).family.total}
      (form : Derivation _ motive) (methods : Methods motive) (argument : Section (natural c)) :
      Head (pack (eliminateProof form methods (.supplied (naturalForm c) argument)))

private def align {domain : Small c} {family : Small domain.family.total}
    (selected : Derivation _ family) {fn : Section (domain.pi family)} (fnProof : NativeJudgement true scope fn)
    (actual : LambdaBody fnProof)
    {arg : Section domain} (argForm : Derivation c domain)
    (entry : Entry atoms c)
    (domainRead : GeneratedFormation.pack argForm = GeneratedFormation.pack (naturalForm c))
    (lambdaRead : GeneratedFormation.pack actual.domainForm = GeneratedFormation.pack (naturalForm c))
    (bodyRead : GeneratedFormation.pack actual.bodyForm = GeneratedFormation.pack selected)
    (methodRead : Atom.member entry.methods.recursor = .member actual.body) :
    Head (pack (.apply selected fnProof (.supplied argForm arg))) := by
  obtain ⟨lambdaDomain, lambdaFamily, lambdaForm, bodyForm, body, whole⟩ := actual
  change GeneratedFormation.pack lambdaForm = GeneratedFormation.pack (naturalForm c) at lambdaRead
  change GeneratedFormation.pack bodyForm = GeneratedFormation.pack selected at bodyRead
  change Atom.member entry.methods.recursor = .member body at methodRead
  obtain ⟨domainEq, argFormEq⟩ := form_fields domainRead
  subst domain
  have argFormEq := eq_of_heq argFormEq
  subst argForm
  obtain ⟨lambdaDomainEq, lambdaFormEq⟩ := form_fields lambdaRead
  subst lambdaDomain
  have lambdaFormEq := eq_of_heq lambdaFormEq
  subst lambdaForm
  obtain ⟨familyEq, formationEq⟩ := form_fields bodyRead
  subst family
  have formationEq := eq_of_heq formationEq
  subst selected
  have memberFields := Atom.member.inj methodRead
  have motiveEq : entry.motive = lambdaFamily := eq_of_heq memberFields.2.1
  subst lambdaFamily
  have bodyEq : entry.methods.recursor = body := eq_of_heq memberFields.2.2
  subst body
  have fnEq : fn = DependentPiSigma.lambda entry.methods.recursor :=
    eq_of_heq (NativeCutProof.mk.inj whole).2.1
  subst fn
  have fnProofEq : fnProof = .lambda (naturalForm c) (.supplied bodyForm entry.methods.recursor) :=
    eq_of_heq (NativeCutProof.mk.inj whole).2.2
  subst fnProof
  exact .checked bodyForm entry.methods arg

structure Registry (atoms : Atoms) where
  methods : ∀ {c : Presheaf.{0}} {n : Nat}, Telescope c n → MethodsTable atoms c
  generators : ∀ {c : Presheaf.{0}} {n : Nat}, Telescope c n → Option (FiniteGenerators c)

/-- Reflection reads the native spine, then compares only checked
    formation descriptors and the single retained recursor-section name. -/
def expose (registry : Registry atoms) :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} →
    {A : Small c} → {a : Section A} → (proof : NativeJudgement true scope a) → Option (Head (pack proof))
  | c, _, scope, _, _, .apply selected fn (.supplied argForm arg) => do
    let actual ← readLambda fn
    let argument ← compareForms forms argForm (naturalForm c)
    let binder ← compareForms forms actual.domainForm (naturalForm c)
    let motive ← compareForms forms actual.bodyForm selected
    let methods ← readMethod resolve (registry.methods scope) actual.body
    return align selected fn actual argForm methods.entry argument.down.down binder.down.down motive.down.down methods.reads
  | _, _, _, _, _, _ => none

set_option allowUnsafeReducibility true in
attribute [local reducible] pack NativeCutProof.underSubstitution

/-- Registration matches the entire original native recursor, with the
    method choice retained even when other entries occur in the table. -/
theorem expose_registered (registry : Registry atoms) (entry : Entry atoms c)
    (listed : entry ∈ (registry.methods scope).entries)
    (observed : resolve (.member entry.methods.recursor) = some entry.registered)
    (form : Derivation _ entry.motive) (argument : Section (natural c))
    (complete : forms.Complete) (natNamed : Certificate names (naturalForm c))
    (motiveNamed : Certificate names form) :
    expose forms resolve registry (eliminateProof form entry.methods (.supplied (naturalForm c) argument) :
      NativeJudgement true scope _) = some (.checked form entry.methods argument) := by
  simp only [eliminateProof, expose, readLambda, compareForms_refl forms _ complete natNamed,
    compareForms_refl forms _ complete motiveNamed, Option.bind_eq_bind, Option.bind_some]
  rw [readMethod_complete resolve (registry.methods scope) entry listed observed]
  rfl

private theorem leaf_exact {first next : NativeCutProof scope} (step : LeafRoot first next) :
    Integrated.Exact first next :=
  .inl (.inl (.inr ((leafRoots.compatible step step.full.preserves_inferredMember).weakenRoots
    (larger := Rebuilt.exactRoots) (fun edge => .inl (.inr edge)))))

def Head.argument {source : NativeCutProof scope} : Head source → Read scope
  | .checked _ _ argument => ⟨argument, .supplied (naturalForm c) argument⟩

def Head.select {source : NativeCutProof scope} : (head : Head source) →
    UniformNatHead.Decision head.argument → Option (Selected source)
  | .checked form methods _, .zero reads => some
    ⟨zeroReduct form (.supplied (.pull form zero.member) methods.atZero), by
      change _ = zero at reads
      cases reads
      exact leaf_exact (.zero form methods (.pull form zero.member))⟩
  | .checked form methods _, .successor predecessor reads => some
    ⟨successorReduct form methods predecessor.value (.supplied (.pull form (stepIndex _)) methods.atStep), by
      change _ = successor predecessor.value at reads
      cases reads
      exact leaf_exact (.successor form methods predecessor (.pull form (stepIndex _)))⟩
  | _, .mixed .. => none

theorem Head.select_zero {motive : Small (natural c).family.total}
    (form : Derivation _ motive) (methods : Methods motive) (argument : Section (natural c))
    (reads : argument = zero) :
    ((Head.checked (scope := scope) form methods argument).select (.zero reads)).map Selected.target =
      some (zeroReduct form (.supplied (.pull form zero.member) methods.atZero)) := rfl

theorem Head.select_successor {motive : Small (natural c).family.total}
    (form : Derivation _ motive) (methods : Methods motive) (argument : Section (natural c))
    (predecessor : Read scope) (reads : argument = successor predecessor.value) :
    ((Head.checked (scope := scope) form methods argument).select (.successor predecessor reads)).map Selected.target =
      some (successorReduct form methods predecessor.value
        (.supplied (.pull form (stepIndex _)) methods.atStep)) := rfl

/-- Select a branch of the actual argument only when it is uniformly
    zero or uniformly a successor on all finite generating probes. -/
def find (registry : Registry atoms) (source : NativeCutProof scope) : Option (Selected source) := do
  let head ← expose forms resolve registry source.proof
  let probes ← (registry.generators scope).map (fun value => (ULift.up value : ULift.{1} _))
  head.select (UniformNatHead.decideHead probes.down head.argument)

theorem Head.select_available {source : NativeCutProof scope} (head : Head source)
    (decision : UniformNatHead.Decision head.argument) :
    (head.select decision).isSome = true ↔ UniformNatHead.ConstructorCase head.argument := by
  rw [← decision.active_exact]
  cases head
  cases decision <;> rfl

theorem find_available (registry : Registry atoms) {source : NativeCutProof scope} {head : Head source}
    (seen : expose forms resolve registry source.proof = some head)
    {probes : FiniteGenerators c} (registered : registry.generators scope = some probes) :
    (find forms resolve registry source).isSome = true ↔ UniformNatHead.ConstructorCase head.argument := by
  simp only [find, seen, registered, Option.bind_eq_bind, Option.bind_some, Option.map_some]
  exact head.select_available _

theorem find_registered (registry : Registry atoms) (entry : Entry atoms c)
    (listed : entry ∈ (registry.methods scope).entries)
    (observed : resolve (.member entry.methods.recursor) = some entry.registered)
    (form : Derivation _ entry.motive) (argument : Section (natural c))
    (complete : forms.Complete) (natNamed : Certificate names (naturalForm c))
    (motiveNamed : Certificate names form) {probes : FiniteGenerators c}
    (registered : registry.generators scope = some probes) :
    (find forms resolve registry (pack (eliminateProof form entry.methods (.supplied (naturalForm c) argument) :
      NativeJudgement true scope _))).isSome = true ↔
      UniformNatHead.ConstructorCase (⟨argument, .supplied (naturalForm c) argument⟩ : Read scope) := by
  let head := Head.checked (scope := scope) form entry.methods argument
  have seen : expose forms resolve registry (eliminateProof form entry.methods
      (.supplied (scope := scope) (naturalForm c) argument)) = some head :=
    expose_registered forms resolve registry entry listed observed form argument complete natNamed motiveNamed
  exact find_available forms resolve registry (head := head) seen registered

private theorem different {source target : NativeCutProof scope} (step : Integrated.Exact source target) :
    source ≠ target := by
  intro same
  subst target
  have terminating := Integrated.exact_stronglyNormalizing.apply source
  induction terminating with
  | intro current _ descend => exact descend current step step

/-- A typed native Nat receipt at the current proof premise. The
    residual scheduler can move it through its actual enclosing frame. -/
def hints (registry : Registry atoms) : ResidualReceiptDiscovery.Hints := fun proof =>
  (find forms resolve registry (pack proof)).map fun selected =>
    CertifiedResidualReplay.PrefixReceipt.ofPacked (.single selected.step) (different selected.step)

theorem hints_ready_iff (registry : Registry atoms) (proof : NativeJudgement true scope a) :
    ResidualReceiptDiscovery.ready (hints forms resolve registry) proof ↔
      (find forms resolve registry (pack proof)).isSome = true := by
  unfold ResidualReceiptDiscovery.ready hints
  rw [Option.isSome_map]

def Selected.carry {old : Presheaf.{0}} {m : Nat} {earlier : Telescope old m}
    {input : NativeCutProof earlier} (choice : Selected input) (target : Telescope c n)
    {change : Map c old} (code : MixedSubstitution.Code c earlier change) :
    Selected (input.underSubstitution target code) :=
  ⟨choice.target.underSubstitution target code, Integrated.underSubstitution choice.step target code⟩

/-- Descend through the literal native mixed-cut spine. The selected
    method is carried back through the actual source and target scopes
    with the original checked substitution codes. -/
def findUnderCuts (registry : Registry atoms) :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} →
    {A : Small c} → {a : Section A} → (proof : NativeJudgement true scope a) → Option (Selected (pack proof))
  | _, _, target, _, _, .substitute rfl code inner =>
    (findUnderCuts registry inner).map fun choice =>
      (Selected.carry (input := pack inner) choice target code :
        Selected ((pack inner).underSubstitution target code))
  | _, _, _, _, _, proof => find forms resolve registry (pack proof)
termination_by structural _ _ _ _ _ proof => proof

theorem findUnderCuts_substitute (registry : Registry atoms)
    {old : Presheaf.{0}} {m : Nat} {source : Telescope old m} {B : Small old}
    {member : Section B} {change : Map c old} (code : MixedSubstitution.Code c source change)
    (operand : NativeJudgement true source member) :
    findUnderCuts forms resolve registry (.substitute (newScope := scope) rfl code operand) =
      (findUnderCuts forms resolve registry operand).map fun choice =>
        (Selected.carry (input := pack operand) choice scope code :
          Selected ((pack operand).underSubstitution scope code)) := rfl

/-- Every detected native constructor branch survives an arbitrary
    checked mixed cut with its exact original substitution code. -/
theorem findUnderCuts_registered (registry : Registry atoms) (entry : Entry atoms c)
    (listed : entry ∈ (registry.methods scope).entries)
    (observed : resolve (.member entry.methods.recursor) = some entry.registered)
    (form : Derivation _ entry.motive) (argument : Section (natural c))
    (complete : forms.Complete) (natNamed : Certificate names (naturalForm c))
    (motiveNamed : Certificate names form) {probes : FiniteGenerators c}
    (registered : registry.generators scope = some probes)
    {new : Presheaf.{0}} {k : Nat} (target : Telescope new k) {change : Map new c}
    (code : MixedSubstitution.Code new scope change) :
    (findUnderCuts forms resolve registry (.substitute (newScope := target) rfl code
      (eliminateProof form entry.methods (.supplied (naturalForm c) argument)))).isSome = true ↔
      UniformNatHead.ConstructorCase (⟨argument, .supplied (naturalForm c) argument⟩ : Read scope) := by
  rw [findUnderCuts_substitute (scope := target) forms resolve registry code
    (eliminateProof form entry.methods (.supplied (scope := scope) (naturalForm c) argument)), Option.isSome_map]
  exact find_registered forms resolve registry entry listed observed form argument complete natNamed motiveNamed registered

/-- Follow the selected whole native reduct with scoped normalization,
    without an external fuel bound. -/
def execute (registry : Registry atoms) (source : NativeCutProof scope) :
    Option (FiniteOrdinaryNormalization.Execution source.proof) :=
  (findUnderCuts forms resolve registry source.proof).bind (ScopedPathApplication.follow forms)

theorem execute_complete (registry : Registry atoms) (complete : forms.Complete)
    {source target : NativeCutProof scope} {selected : Selected (pack source.proof)}
    (choice : findUnderCuts forms resolve registry source.proof = some selected)
    (plan : ScopedOrdinaryNormalization.Plan names selected.target.proof target) :
    ∃ result, execute forms resolve registry source = some result ∧ pack result.reduct = target := by
  obtain ⟨run, found, same⟩ := ScopedPathApplication.follow_complete forms complete selected plan
  exact ⟨run, by simp only [execute, choice, Option.bind_some, found], same⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.ScopedNatElimination

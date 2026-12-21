import CubicalNativeResidualReceiptCatalogue

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.ResidualSigmaKeys

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open GeneratedFormation (Names Resolver Descriptor Certificate certify certify_complete)
open ResidualReceiptCatalogue (ScopedProof View)
open NativeCutProof (OrdinaryBeta)
open NativeCutProof.NatNormalization
open SimpleFunctions (ReductionPath)

/-- The only opaque data named here are primitive checked presentation
    fields: a telescope, a chosen family, or a supplied section. -/
inductive Atom where
  | scope {c : Presheaf.{0}} {n : Nat} (scope : Telescope c n)
  | family {c : Presheaf.{0}} (type : Small c)
  | member {c : Presheaf.{0}} {type : Small c} (value : Section type)

structure Atoms where
  lookup : Nat → Option Atom

structure Named (atoms : Atoms) (atom : Atom) where
  index : Nat
  exact : atoms.lookup index = some atom

abbrev AtomReader (atoms : Atoms) := (atom : Atom) → Option (Named atoms atom)

private theorem Named.same {atoms : Atoms} {source target : Atom} (first : Named atoms source)
    (next : Named atoms target) (same : first.index = next.index) : source = target :=
  Option.some.inj (first.exact.symm.trans ((congrArg atoms.lookup same).trans next.exact))

/-- Codes distinguish the actual constructors and all dependent formation
    parameters. The hidden family of first and hidden domain of second
    also have names, so no injectivity of semantic Σ types is assumed. -/
inductive TreeCode where
  | supplied (form : Descriptor) (member : Nat)
  | pair (tail : Descriptor) (left right : TreeCode)
  | first (head : Descriptor) (codomain : Nat) (body : TreeCode)
  | second (domain : Nat) (tail : Descriptor) (body : TreeCode)
  deriving DecidableEq

inductive Coded (names : Names) (atoms : Atoms) :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {A : Small c} → {value : Section A} →
      NativeJudgement true scope value → Type 1 where
  | supplied {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c} {value : Section A}
      {form : Derivation c A} (formation : Certificate names form) (member : Named atoms (.member value)) :
      Coded names atoms (NativeJudgement.supplied (scope := scope) form value)
  | pair {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c}
      {B : Small A.family.total} {a : Section A} {b : Section (B.reindex a.member)}
      {tail : Derivation A.family.total B} {left : NativeJudgement true scope a}
      {right : NativeJudgement true scope b}
      (formation : Certificate names tail) (first : Coded names atoms left) (second : Coded names atoms right) :
      Coded names atoms (.pair tail left right)
  | first {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c}
      {B : Small A.family.total} {value : Section (A.sigma B)}
      {head : Derivation c A} {body : NativeJudgement true scope value}
      (formation : Certificate names head) (codomain : Named atoms (.family B)) (inside : Coded names atoms body) :
      Coded names atoms (.first head body)
  | second {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c}
      {B : Small A.family.total} {value : Section (A.sigma B)}
      {tail : Derivation A.family.total B} {body : NativeJudgement true scope value}
      (domain : Named atoms (.family A)) (formation : Certificate names tail) (inside : Coded names atoms body) :
      Coded names atoms (.second tail body)

namespace Coded

def key : {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {A : Small c} → {value : Section A} →
    {proof : NativeJudgement true scope value} → Coded names atoms proof → TreeCode
  | _, _, _, _, _, _, .supplied form member => .supplied form.descriptor member.index
  | _, _, _, _, _, _, .pair form left right => .pair form.descriptor left.key right.key
  | _, _, _, _, _, _, .first form codomain body => .first form.descriptor codomain.index body.key
  | _, _, _, _, _, _, .second domain form body => .second domain.index form.descriptor body.key

private theorem formation_same {c : Presheaf.{0}} {A B : Small c}
    {first : Derivation c A} {next : Derivation c B}
    (left : Certificate names first) (right : Certificate names next) (same : left.descriptor = right.descriptor) :
    A = B ∧ HEq first next :=
  ExpectedType.mk.inj (eq_of_heq (Sigma.mk.inj ((Certificate.compare_exact left right).mp same)).2)

/-- The transparent Σ key reflects equality of the entire native
    proof at its registered telescope, not merely its result member. -/
theorem reflects {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A B : Small c}
    {a : Section A} {b : Section B} {first : NativeJudgement true scope a} {next : NativeJudgement true scope b}
    (left : Coded names atoms first) (right : Coded names atoms next) (same : left.key = right.key) :
    pack first = pack next := by
  induction left generalizing B with
  | @supplied A a form formation member =>
    cases right <;> simp only [key, TreeCode.supplied.injEq, reduceCtorEq] at same
    rename_i B b nextForm nextFormation nextMember
    obtain ⟨types, forms⟩ := formation_same formation nextFormation same.1
    subst B
    have values := eq_of_heq (Atom.member.inj (member.same nextMember same.2)).2.2
    subst b
    have forms := eq_of_heq forms
    subst nextForm
    rfl
  | @pair A ABody a aBody form left right formation lhs rhs il ir =>
    cases right <;> simp only [key, TreeCode.pair.injEq, reduceCtorEq] at same
    rename_i B BBody b bBody nextForm nextLeft nextRight nextFormation nLhs nRhs
    obtain ⟨domainEq, firstEq, firstProofEq⟩ := NativeCutProof.mk.inj (il nLhs same.2.1)
    subst B
    have firstEq := eq_of_heq firstEq
    subst b
    have firstProofEq := eq_of_heq firstProofEq
    subst nextLeft
    obtain ⟨codomainEq, forms⟩ := formation_same formation nextFormation same.1
    subst BBody
    have forms := eq_of_heq forms
    subst nextForm
    obtain ⟨_, secondEq, secondProofEq⟩ := NativeCutProof.mk.inj (ir nRhs same.2.2)
    have secondEq := eq_of_heq secondEq
    subst bBody
    have secondProofEq := eq_of_heq secondProofEq
    subst nextRight
    rfl
  | @first A ABody v form proof formation codomain inside ih =>
    cases right <;> simp only [key, TreeCode.first.injEq, reduceCtorEq] at same
    rename_i B BBody w nextForm nextProof nextFormation nextCodomain nextInside
    obtain ⟨domains, forms⟩ := formation_same formation nextFormation same.1
    subst B
    have codomains := eq_of_heq (Atom.family.inj (codomain.same nextCodomain same.2.1)).2
    subst BBody
    have forms := eq_of_heq forms
    subst nextForm
    obtain ⟨_, members, proofs⟩ := NativeCutProof.mk.inj (ih nextInside same.2.2)
    have members := eq_of_heq members
    subst w
    have proofs := eq_of_heq proofs
    subst nextProof
    rfl
  | @second A ABody v form proof domain formation inside ih =>
    cases right <;> simp only [key, TreeCode.second.injEq, reduceCtorEq] at same
    rename_i B BBody w nextForm nextProof nextDomain nextFormation nextInside
    have domains := eq_of_heq (Atom.family.inj (domain.same nextDomain same.1)).2
    subst B
    obtain ⟨codomains, forms⟩ := formation_same formation nextFormation same.2.1
    subst BBody
    have forms := eq_of_heq forms
    subst nextForm
    obtain ⟨_, members, proofs⟩ := NativeCutProof.mk.inj (ih nextInside same.2.2)
    have members := eq_of_heq members
    subst w
    have proofs := eq_of_heq proofs
    subst nextProof
    rfl

end Coded

variable {names : Names} {atoms : Atoms} (forms : Resolver names) (resolve : AtomReader atoms)

/-- Read the entire transparent Σ derivation. Unsupported operations and
    unregistered primitives return no key. -/
def read : {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {A : Small c} → {value : Section A} →
    (proof : NativeJudgement true scope value) → Option (Coded names atoms proof)
  | _, _, _, _, _, .supplied form value => do
    let formation ← certify forms form
    let some member := resolve (.member value) | none
    return .supplied formation member
  | _, _, _, _, _, .pair form left right => do
    let formation ← certify forms form
    let lhs ← read left
    let rhs ← read right
    return .pair formation lhs rhs
  | _, _, _, _, _, .first (bodyType := B) head body => do
    let formation ← certify forms head
    let some codomain := resolve (.family B) | none
    let inside ← read body
    return .first formation codomain inside
  | _, _, _, _, _, .second (domain := A) tail body => do
    let some domain := resolve (.family A) | none
    let formation ← certify forms tail
    let inside ← read body
    return .second domain formation inside
  | _, _, _, _, _, _ => none
termination_by structural _ _ _ _ _ proof => proof

structure Key where
  scope : Nat
  tree : TreeCode
  deriving DecidableEq

private structure ScopedCode (site : ScopedProof) where
  scope : Named atoms (.scope site.scope)
  proof : Coded names atoms site.proof.proof

private def readScoped (site : ScopedProof) : Option (ScopedCode (names := names) (atoms := atoms) site) :=
  match resolve (.scope site.scope) with
  | none => none
  | some scope => (read forms resolve site.proof.proof).map fun proof => ⟨scope, proof⟩

private def ScopedCode.key {site : ScopedProof} (coded : ScopedCode (names := names) (atoms := atoms) site) : Key :=
  ⟨coded.scope.index, coded.proof.key⟩

private theorem ScopedCode.reflects {site next : ScopedProof}
    (first : ScopedCode (names := names) (atoms := atoms) site)
    (last : ScopedCode (names := names) (atoms := atoms) next) (same : first.key = last.key) :
    site = next := by
  obtain ⟨context, count, scope, proof⟩ := site
  obtain ⟨nextContext, nextCount, nextScope, nextProof⟩ := next
  obtain ⟨scopeIndex, treeEq⟩ := Key.mk.inj same
  obtain ⟨contextEq, countEq, scopeEq⟩ := Atom.scope.inj (first.scope.same last.scope scopeIndex)
  change context = nextContext at contextEq
  change count = nextCount at countEq
  subst nextContext
  subst nextCount
  change HEq scope nextScope at scopeEq
  have scopeEq := eq_of_heq scopeEq
  subst nextScope
  exact congrArg (ScopedProof.ofProof (scope := scope)) (first.proof.reflects last.proof treeEq)

/-- A concrete partial view for the residual catalogue. Its comparison
    never asks equality of an arbitrary interpreted native proof. -/
def view : View Key where
  key site := (readScoped forms resolve site).map ScopedCode.key
  reflects first next := by
    obtain ⟨left, _, leftKey⟩ := Option.map_eq_some_iff.mp first
    obtain ⟨right, _, rightKey⟩ := Option.map_eq_some_iff.mp next
    exact left.reflects right (leftKey.trans rightKey.symm)

/-- Turn the actual scope and proof registrations into a catalogue key. -/
theorem view_available {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n}
    (proof : NativeCutProof scope) {known : Named atoms (.scope scope)}
    (scopeRead : resolve (.scope scope) = some known)
    (proofRead : (read forms resolve proof.proof).isSome = true) :
    ((view forms resolve).key (ScopedProof.ofProof proof)).isSome = true := by
  simpa only [view, readScoped, ScopedProof.ofProof, scopeRead, Option.isSome_map] using proofRead

/-- Coverage of the primitive registered names is separate from structural
    proof reading. No completeness on unregistered atoms is assumed. -/
def Complete (resolve : AtomReader atoms) : Prop :=
  ∀ atom, Nonempty (Named atoms atom) → (resolve atom).isSome = true

theorem read_complete (knownForms : forms.Complete) (knownAtoms : Complete resolve)
    {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c} {a : Section A}
    {proof : NativeJudgement true scope a} (coded : Coded names atoms proof) :
    (read forms resolve proof).isSome = true := by
  induction coded with
  | supplied formation member =>
    obtain ⟨_, found⟩ := Option.isSome_iff_exists.mp (certify_complete forms knownForms formation)
    obtain ⟨_, selected⟩ := Option.isSome_iff_exists.mp (knownAtoms _ ⟨member⟩)
    simp only [read, found, selected, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.isSome_some]
  | pair formation _ _ left right =>
    obtain ⟨_, found⟩ := Option.isSome_iff_exists.mp (certify_complete forms knownForms formation)
    obtain ⟨_, first⟩ := Option.isSome_iff_exists.mp left
    obtain ⟨_, next⟩ := Option.isSome_iff_exists.mp right
    simp only [read, found, first, next, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.isSome_some]
  | first formation codomain _ inside =>
    obtain ⟨_, found⟩ := Option.isSome_iff_exists.mp (certify_complete forms knownForms formation)
    obtain ⟨_, selected⟩ := Option.isSome_iff_exists.mp (knownAtoms _ ⟨codomain⟩)
    obtain ⟨_, readBody⟩ := Option.isSome_iff_exists.mp inside
    simp only [read, found, selected, readBody, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.isSome_some]
  | second domain formation _ inside =>
    obtain ⟨_, found⟩ := Option.isSome_iff_exists.mp (certify_complete forms knownForms formation)
    obtain ⟨_, selected⟩ := Option.isSome_iff_exists.mp (knownAtoms _ ⟨domain⟩)
    obtain ⟨_, readBody⟩ := Option.isSome_iff_exists.mp inside
    simp only [read, found, selected, readBody, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.isSome_some]

/-- The actual direct principal rules on a selected Σ pair. This
    subrelation leaves the application and administrative rules separate. -/
inductive Root : {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} →
    NativeCutProof scope → NativeCutProof scope → Prop where
  | first {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n}
      {A : Small c} {B : Small A.family.total} {a : Section A} {b : Section (B.reindex a.member)}
      (tail : Derivation A.family.total B) (left : NativeJudgement false scope a) (right : NativeJudgement false scope b) :
      Root (NativeCutProof.firstRedex tail left right) (pack left.allowCuts)
  | second {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n}
      {A : Small c} {B : Small A.family.total} {a : Section A} {b : Section (B.reindex a.member)}
      (tail : Derivation A.family.total B) (left : NativeJudgement false scope a) (right : NativeJudgement false scope b)
      (chosen : right.formation = .pull tail a.member) :
      Root (NativeCutProof.secondRedex tail left right) (pack right.allowCuts)

theorem Root.ordinary {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {first next : NativeCutProof scope}
    (step : Root first next) : OrdinaryBeta first next := by
  cases step with
  | first tail left right => exact .first tail left right
  | second tail left right chosen => exact .second tail left right chosen

def sigmaRoots : NativeCutProof.PackedRoots := ⟨Root⟩

theorem includes {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {first next : NativeCutProof scope}
    (step : NativeCutProof.Compatible sigmaRoots.align first next) : Integrated.Exact first next :=
  Integrated.includes_sigma_trace (step.weakenRoots (larger := RebuiltSigmaProjection.traceRoots) (fun edge => .inr (Root.ordinary edge)))


section Availability

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c} {B : Small A.family.total}
  {a : Section A} {b : Section (B.reindex a.member)} {pair : Section (A.sigma B)}

theorem read_pair_iff (tail : Derivation A.family.total B)
    (left : NativeJudgement true scope a) (right : NativeJudgement true scope b) :
    (read forms resolve (.pair tail left right)).isSome = true ↔
      (certify forms tail).isSome = true ∧ (read forms resolve left).isSome = true ∧
        (read forms resolve right).isSome = true := by
  cases formed : certify forms tail <;> cases lhs : read forms resolve left <;> cases rhs : read forms resolve right <;>
    simp [read, formed, lhs, rhs]

theorem read_first_iff (head : Derivation c A) (operand : NativeJudgement true scope pair) :
    (read forms resolve (.first head operand)).isSome = true ↔
      (certify forms head).isSome = true ∧ (resolve (.family B)).isSome = true ∧
        (read forms resolve operand).isSome = true := by
  cases formed : certify forms head <;> cases domain : resolve (.family B) <;> cases child : read forms resolve operand <;>
    simp [read, formed, domain, child]

theorem read_second_iff (tail : Derivation A.family.total B) (operand : NativeJudgement true scope pair) :
    (read forms resolve (.second tail operand)).isSome = true ↔
      (resolve (.family A)).isSome = true ∧ (certify forms tail).isSome = true ∧
        (read forms resolve operand).isSome = true := by
  cases domain : resolve (.family A) <;> cases formed : certify forms tail <;> cases child : read forms resolve operand <;>
    simp [read, formed, domain, child]

end Availability

theorem Root.retains {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {first next : NativeCutProof scope}
    (step : Root first next) (coded : (read forms resolve first.proof).isSome = true) :
    (read forms resolve next.proof).isSome = true := by
  cases step with
  | first tail left right =>
    change (read forms resolve (.first left.formation (.pair tail left.allowCuts right.allowCuts))).isSome = true at coded
    exact ((read_pair_iff forms resolve tail _ _).mp ((read_first_iff forms resolve left.formation _).mp coded).2.2).2.1
  | second tail left right chosen =>
    change (read forms resolve (.second tail (.pair tail left.allowCuts right.allowCuts))).isSome = true at coded
    exact ((read_pair_iff forms resolve tail _ _).mp ((read_second_iff forms resolve tail _).mp coded).2.2).2.2

/-- At a projection head, the residual code is the code of the selected
    child already present in the original registered pair. -/
def TreeCode.contractHead : TreeCode → Option TreeCode
  | .first _ _ (.pair _ left _) => some left
  | .second _ _ (.pair _ _ right) => some right
  | _ => none

theorem Root.key_step {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {first next : NativeCutProof scope}
    (step : Root first next) (coded : (read forms resolve first.proof).isSome = true) :
    ((read forms resolve first.proof).map Coded.key).bind TreeCode.contractHead =
      (read forms resolve next.proof).map Coded.key := by
  cases step with
  | first tail left right =>
    change (read forms resolve (.first left.formation (.pair tail left.allowCuts right.allowCuts))).isSome = true at coded
    obtain ⟨head, family, child⟩ := (read_first_iff forms resolve left.formation _).mp coded
    obtain ⟨tailForm, lhs, rhs⟩ := (read_pair_iff forms resolve tail _ _).mp child
    obtain ⟨_, selectedHead⟩ := Option.isSome_iff_exists.mp head
    obtain ⟨_, selectedFamily⟩ := Option.isSome_iff_exists.mp family
    obtain ⟨_, selectedTail⟩ := Option.isSome_iff_exists.mp tailForm
    obtain ⟨_, selectedLeft⟩ := Option.isSome_iff_exists.mp lhs
    obtain ⟨_, selectedRight⟩ := Option.isSome_iff_exists.mp rhs
    simp [NativeCutProof.firstRedex, pack, read, selectedHead, selectedFamily, selectedTail, selectedLeft, selectedRight,
      Coded.key, TreeCode.contractHead]
  | second tail left right conversion =>
    change (read forms resolve (.second tail (.pair tail left.allowCuts right.allowCuts))).isSome = true at coded
    obtain ⟨domain, _, child⟩ := (read_second_iff forms resolve tail _).mp coded
    obtain ⟨tailForm, lhs, rhs⟩ := (read_pair_iff forms resolve tail _ _).mp child
    obtain ⟨_, selectedDomain⟩ := Option.isSome_iff_exists.mp domain
    obtain ⟨_, selectedTail⟩ := Option.isSome_iff_exists.mp tailForm
    obtain ⟨_, selectedLeft⟩ := Option.isSome_iff_exists.mp lhs
    obtain ⟨_, selectedRight⟩ := Option.isSome_iff_exists.mp rhs
    simp [NativeCutProof.secondRedex, pack, read, selectedDomain, selectedTail, selectedLeft, selectedRight,
      Coded.key, TreeCode.contractHead]

/-- The computable reader continues to return a key after a contextual
    direct projection. Unchanged nodes keep exactly their previous
    registrations, so no assumption of resolver completeness is needed. -/
theorem read_after {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c} {a : Section A}
    {first next : NativeJudgement true scope a}
    (step : NativeJudgement.CompatibleStep sigmaRoots.align first next)
    (known : (read forms resolve first).isSome = true) : (read forms resolve next).isSome = true := by
  induction step with
  | root edge => exact Root.retains forms resolve edge known
  | pairLeft form tail moved ih =>
    obtain ⟨annotation, lhs, rhs⟩ := (read_pair_iff forms resolve form _ _).mp known
    exact (read_pair_iff forms resolve form _ _).mpr ⟨annotation, ih lhs, rhs⟩
  | pairRight form head moved ih =>
    obtain ⟨annotation, lhs, rhs⟩ := (read_pair_iff forms resolve form _ _).mp known
    exact (read_pair_iff forms resolve form _ _).mpr ⟨annotation, lhs, ih rhs⟩
  | first head moved ih =>
    obtain ⟨annotation, domain, child⟩ := (read_first_iff forms resolve head _).mp known
    exact (read_first_iff forms resolve head _).mpr ⟨annotation, domain, ih child⟩
  | second tail moved ih =>
    obtain ⟨domain, annotation, child⟩ := (read_second_iff forms resolve tail _).mp known
    exact (read_second_iff forms resolve tail _).mpr ⟨domain, annotation, ih child⟩
  | _ => simp only [read, Option.isSome_none, Bool.false_eq_true] at known

theorem trace_coded {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {first next : NativeCutProof scope}
    (trace : ReductionPath (NativeCutProof.Compatible sigmaRoots.align) first next)
    (known : (read forms resolve first.proof).isSome = true) : (read forms resolve next.proof).isSome = true := by
  induction trace with
  | refl => exact known
  | more step tail ih =>
    cases step with
    | atProof move => exact ih (read_after forms resolve move known)

/-- The actual finite key view stays defined along every finite contextual
    Σ chain, with literal access to the residual through the catalogue. -/
theorem trace_named {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {first next : NativeCutProof scope}
    (trace : ReductionPath (NativeCutProof.Compatible sigmaRoots.align) first next)
    (known : ((view forms resolve).key (ScopedProof.ofProof first)).isSome = true) :
    ((view forms resolve).key (ScopedProof.ofProof next)).isSome = true := by
  unfold view readScoped at known ⊢
  cases selected : resolve (.scope scope) with
  | none => simp only [ScopedProof.ofProof, selected, Option.isSome_map, Option.isSome_none, Bool.false_eq_true] at known
  | some registered =>
    simp only [ScopedProof.ofProof, selected, Option.isSome_map] at known ⊢
    exact trace_coded forms resolve trace known

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.ResidualSigmaKeys

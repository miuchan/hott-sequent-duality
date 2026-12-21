import CubicalNativePrincipalHeadDecision

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.GeneratedFormation

open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)

/-- Only the opaque fields of a checked formation receive names.
Binders and recursively generated formation children remain structural. -/
inductive Payload where
  | given {c : Presheaf.{0}} (type : Small c)
  | code {c : Presheaf.{0}} (code : Map c russellUniverse.{0})
  | pull {old new : Presheaf.{0}} (change : Map new old)
  | path {old c : Presheaf.{0}} {family : Small old} (line : PathLine c family.family.projection)
  | glue {c : Presheaf.{0}} (input : DisplayedGlueInput.{0} c)
      (extension : Data.FibreExtension (data := input.glueData) (cof := Cofibrations.original))

structure Names where
  lookup : Nat → Option Payload
  unique : ∀ {left right payload}, lookup left = some payload → lookup right = some payload → left = right

structure Located (names : Names) (payload : Payload) where
  name : Nat
  reads : names.lookup name = some payload

def Names.ofList (entries : List Payload) (unique : entries.Nodup) : Names where
  lookup name := entries[name]?
  unique left right := unique.eq_of_getElem?_eq (List.getElem?_eq_some_iff.mp left).choose (left.trans right.symm)

namespace Located

theorem payload_eq {names : Names} {A B : Payload} (a : Located names A) (b : Located names B)
    (same : a.name = b.name) : A = B :=
  Option.some.inj (a.reads.symm.trans ((congrArg names.lookup same).trans b.reads))

theorem name_eq {names : Names} {A B : Payload} (a : Located names A) (b : Located names B)
    (same : A = B) : a.name = b.name :=
  names.unique a.reads (b.reads.trans (congrArg some same.symm))

end Located

inductive Descriptor where
  | given (name : Nat)
  | code (name : Nat)
  | pi (domain codomain : Descriptor)
  | sigma (domain codomain : Descriptor)
  | path (family : Descriptor) (line : Nat)
  | glue (base part : Descriptor) (extension : Nat)
  | pull (body : Descriptor) (map : Nat)
  deriving DecidableEq

/-- A descriptor certificate is indexed by the actual native
formation, including its literal chosen Kan structure. -/
inductive Certificate (names : Names) : {c : Presheaf.{0}} → {A : Small c} → Derivation c A → Type 1
  | given {c : Presheaf.{0}} {A : Small c} (found : Located names (.given A)) :
      Certificate names (.given A)
  | code {c : Presheaf.{0}} {value : Map c russellUniverse.{0}} (found : Located names (.code value)) :
      Certificate names (.universeTerm value)
  | pi {c : Presheaf.{0}} {A : Small c} {B : Small A.family.total}
      {head : Derivation c A} {tail : Derivation A.family.total B}
      (domain : Certificate names head) (codomain : Certificate names tail) :
      Certificate names (.pi head tail)
  | sigma {c : Presheaf.{0}} {A : Small c} {B : Small A.family.total}
      {head : Derivation c A} {tail : Derivation A.family.total B}
      (domain : Certificate names head) (codomain : Certificate names tail) :
      Certificate names (.sigma head tail)
  | path {old c : Presheaf.{0}} {A : Small old} {family : Derivation old A}
      {line : PathLine c A.family.projection} (body : Certificate names family)
      (found : Located names (Payload.path (family := A) line)) :
      Certificate names (.path family line)
  | glue {c : Presheaf.{0}} {input : DisplayedGlueInput.{0} c}
      {base : Derivation c input.base} {part : Derivation input.face.context input.part}
      {extension : Data.FibreExtension (data := input.glueData) (cof := Cofibrations.original)}
      (head : Certificate names base) (localPart : Certificate names part)
      (found : Located names (.glue input extension)) :
      Certificate names (.glue base part extension)
  | pull {old new : Presheaf.{0}} {A : Small old} {body : Derivation old A} {change : Map new old}
      (prior : Certificate names body) (found : Located names (.pull change)) :
      Certificate names (.pull body change)

namespace Certificate

variable {names : Names}

def descriptor : {c : Presheaf.{0}} → {A : Small c} → {form : Derivation c A} → Certificate names form → Descriptor
  | _, _, _, .given key => .given key.name
  | _, _, _, .code key => .code key.name
  | _, _, _, .pi domain body => .pi (descriptor domain) (descriptor body)
  | _, _, _, .sigma domain body => .sigma (descriptor domain) (descriptor body)
  | _, _, _, .path family key => .path (descriptor family) key.name
  | _, _, _, .glue base part key => .glue (descriptor base) (descriptor part) key.name
  | _, _, _, .pull body key => .pull (descriptor body) key.name

end Certificate

abbrev Packed := (c : Presheaf.{0}) × ExpectedType c

def pack {c : Presheaf.{0}} {A : Small c} (form : Derivation c A) : Packed := ⟨c, ⟨A, form⟩⟩

private inductive View where
  | given (payload : Payload)
  | code (payload : Payload)
  | pi (domain codomain : Packed)
  | sigma (domain codomain : Packed)
  | path (family : Packed) (payload : Payload)
  | glue (base part : Packed) (payload : Payload)
  | pull (body : Packed) (payload : Payload)

private def view : Packed → View
  | ⟨_, ⟨_, .given value⟩⟩ => .given (.given value)
  | ⟨_, ⟨_, .universeTerm code⟩⟩ => .code (.code code)
  | ⟨_, ⟨_, .pi head tail⟩⟩ => .pi (pack head) (pack tail)
  | ⟨_, ⟨_, .sigma head tail⟩⟩ => .sigma (pack head) (pack tail)
  | ⟨_, ⟨_, .path family line⟩⟩ => .path (pack family) (.path line)
  | ⟨_, ⟨_, .glue (input := input) base part extension⟩⟩ => .glue (pack base) (pack part) (.glue input extension)
  | ⟨_, ⟨_, .pull body change⟩⟩ => .pull (pack body) (.pull change)

private theorem pack_inj {c next : Presheaf.{0}} {A : Small c} {B : Small next}
    {first : Derivation c A} {second : Derivation next B} (same : pack first = pack second) :
    c = next ∧ HEq A B ∧ HEq first second := by
  have parts := Sigma.mk.inj same
  change c = next ∧ _ at parts
  cases parts.1
  have expected := ExpectedType.mk.inj (eq_of_heq parts.2)
  exact ⟨rfl, heq_of_eq expected.1, expected.2⟩

namespace Certificate

variable {names : Names} {c next : Presheaf.{0}} {A : Small c} {B : Small next}
  {first : Derivation c A} {second : Derivation next B}

private theorem descriptor_sound (left : Certificate names first) (right : Certificate names second)
    (same : left.descriptor = right.descriptor) : pack first = pack second := by
  induction left generalizing next with
  | given found =>
    cases right <;> simp only [descriptor, Descriptor.given.injEq, reduceCtorEq] at same
    rename_i found'
    obtain ⟨site, value⟩ := Payload.given.inj (found.payload_eq found' same)
    cases site; cases value
    rfl
  | code found =>
    cases right <;> simp only [descriptor, Descriptor.code.injEq, reduceCtorEq] at same
    rename_i found'
    obtain ⟨site, value⟩ := Payload.code.inj (found.payload_eq found' same)
    cases site; cases value
    rfl
  | pi domain body domIH bodyIH =>
    cases right <;> simp only [descriptor, Descriptor.pi.injEq, reduceCtorEq] at same
    rename_i domain' body'
    obtain ⟨site, type, form⟩ := pack_inj (domIH domain' same.1)
    cases site; cases type; cases form
    obtain ⟨_, fibre, tail⟩ := pack_inj (bodyIH body' same.2)
    cases fibre; cases tail
    rfl
  | sigma domain body domIH bodyIH =>
    cases right <;> simp only [descriptor, Descriptor.sigma.injEq, reduceCtorEq] at same
    rename_i domain' body'
    obtain ⟨site, type, form⟩ := pack_inj (domIH domain' same.1)
    cases site; cases type; cases form
    obtain ⟨_, fibre, tail⟩ := pack_inj (bodyIH body' same.2)
    cases fibre; cases tail
    rfl
  | path family found ih =>
    cases right <;> simp only [descriptor, Descriptor.path.injEq, reduceCtorEq] at same
    rename_i family' line' found'
    obtain ⟨_, _, form⟩ := pack_inj (ih family' same.1)
    obtain ⟨oldSite, newSite, carrier, line⟩ := Payload.path.inj (found.payload_eq found' same.2)
    cases oldSite; cases newSite; cases carrier; cases line; cases form
    rfl
  | glue base part found baseIH partIH =>
    cases right <;> simp only [descriptor, Descriptor.glue.injEq, reduceCtorEq] at same
    rename_i base' part' found'
    obtain ⟨site, input, extension⟩ := Payload.glue.inj (found.payload_eq found' same.2.2)
    cases site; cases input; cases extension
    obtain ⟨_, _, baseForm⟩ := pack_inj (baseIH base' same.1)
    obtain ⟨_, _, partForm⟩ := pack_inj (partIH part' same.2.1)
    cases baseForm; cases partForm
    rfl
  | pull body found ih =>
    cases right <;> simp only [descriptor, Descriptor.pull.injEq, reduceCtorEq] at same
    rename_i body' change' found'
    obtain ⟨_, carrier, form⟩ := pack_inj (ih body' same.1)
    obtain ⟨oldSite, newSite, maps⟩ := Payload.pull.inj (found.payload_eq found' same.2)
    cases oldSite; cases newSite; cases maps; cases carrier; cases form
    rfl

private theorem descriptor_complete (left : Certificate names first) (right : Certificate names second)
    (same : pack first = pack second) : left.descriptor = right.descriptor := by
  induction left generalizing next with
  | given found =>
    have sameView := congrArg view same
    cases right <;> simp only [view, pack, View.given.injEq, reduceCtorEq] at sameView
    rename_i found'
    exact congrArg Descriptor.given (found.name_eq found' sameView)
  | code found =>
    have sameView := congrArg view same
    cases right <;> simp only [view, pack, View.code.injEq, reduceCtorEq] at sameView
    rename_i found'
    exact congrArg Descriptor.code (found.name_eq found' sameView)
  | pi domain body domIH bodyIH =>
    have sameView := congrArg view same
    cases right <;> simp only [view, pack, View.pi.injEq, reduceCtorEq] at sameView
    rename_i domain' body'
    rw [descriptor, descriptor, domIH domain' sameView.1, bodyIH body' sameView.2]
  | sigma domain body domIH bodyIH =>
    have sameView := congrArg view same
    cases right <;> simp only [view, pack, View.sigma.injEq, reduceCtorEq] at sameView
    rename_i domain' body'
    rw [descriptor, descriptor, domIH domain' sameView.1, bodyIH body' sameView.2]
  | path family found ih =>
    have sameView := congrArg view same
    cases right <;> simp only [view, pack, View.path.injEq, reduceCtorEq] at sameView
    rename_i family' line' found'
    rw [descriptor, descriptor, ih family' sameView.1, found.name_eq found' sameView.2]
  | glue base part found baseIH partIH =>
    have sameView := congrArg view same
    cases right <;> simp only [view, pack, View.glue.injEq, reduceCtorEq] at sameView
    rename_i base' part' found'
    rw [descriptor, descriptor, baseIH base' sameView.1, partIH part' sameView.2.1, found.name_eq found' sameView.2.2]
  | pull body found ih =>
    have sameView := congrArg view same
    cases right <;> simp only [view, pack, View.pull.injEq, reduceCtorEq] at sameView
    rename_i body' change' found'
    rw [descriptor, descriptor, ih body' sameView.1, found.name_eq found' sameView.2]

/-- Descriptor comparison is exact even for different ambient
contexts. It preserves both the chosen family and the formation tree. -/
theorem compare_exact (left : Certificate names first) (right : Certificate names second) :
    left.descriptor = right.descriptor ↔ pack first = pack second :=
  ⟨descriptor_sound left right, descriptor_complete left right⟩

def compare (left : Certificate names first) (right : Certificate names second) : Bool :=
  decide (left.descriptor = right.descriptor)

theorem compare_iff (left : Certificate names first) (right : Certificate names second) :
    left.compare right = true ↔ pack first = pack second :=
  decide_eq_true_iff.trans (compare_exact left right)

def decideExpected {first next : ExpectedType c} (left : Certificate names first.form)
    (right : Certificate names next.form) : Decidable (first = next) :=
  decidable_of_iff (left.descriptor = right.descriptor)
    ((compare_exact left right).trans ⟨fun same => eq_of_heq (Sigma.mk.inj same).2, fun same => congrArg (Sigma.mk c) same⟩)

def decideFormation {first next : Derivation c A} (left : Certificate names first)
    (right : Certificate names next) : Decidable (first = next) :=
  decidable_of_iff (left.descriptor = right.descriptor)
    ((compare_exact left right).trans ⟨fun same => eq_of_heq (pack_inj same).2.2, fun same => congrArg pack same⟩)

end Certificate

/-- Resolve canonical names for primitive fields. There is no query
for a whole generated formation, and no query at a Π or Σ node. -/
abbrev Resolver (names : Names) := ∀ payload : Payload, Option (Located names payload)

def Resolver.Complete {names : Names} (resolve : Resolver names) : Prop :=
  ∀ payload : Payload, Nonempty (Located names payload) → (resolve payload).isSome = true

private def lookupLifted {names : Names} (resolve : Resolver names) (payload : Payload) :
    Option (ULift.{1} (Located names payload)) :=
  (resolve payload).map ULift.up

/-- Traverse the actual checked derivation. Any missing primitive
registration causes failure without fabricating a descriptor. -/
def certify {names : Names} (resolve : Resolver names) :
    {c : Presheaf.{0}} → {A : Small c} → (form : Derivation c A) → Option (Certificate names form)
  | _, _, .given value => (resolve (.given value)).map Certificate.given
  | _, _, .universeTerm value => (resolve (.code value)).map Certificate.code
  | _, _, .pi head tail => do
    let first ← certify resolve head
    let next ← certify resolve tail
    return .pi first next
  | _, _, .sigma head tail => do
    let first ← certify resolve head
    let next ← certify resolve tail
    return .sigma first next
  | _, _, .path family line => do
    let body ← certify resolve family
    let key ← lookupLifted resolve (.path line)
    return .path body key.down
  | _, _, .glue (input := input) base part extension => do
    let head ← certify resolve base
    let localPart ← certify resolve part
    let key ← lookupLifted resolve (.glue input extension)
    return .glue head localPart key.down
  | _, _, .pull body change => do
    let prior ← certify resolve body
    let key ← lookupLifted resolve (.pull change)
    return .pull prior key.down

theorem certify_complete {names : Names} (resolve : Resolver names) (complete : resolve.Complete)
    {c : Presheaf.{0}} {A : Small c} {form : Derivation c A} (known : Certificate names form) :
    (certify resolve form).isSome = true := by
  induction known with
  | given found => simpa only [certify, Option.isSome_map] using complete _ ⟨found⟩
  | code found => simpa only [certify, Option.isSome_map] using complete _ ⟨found⟩
  | pi domain body first next =>
    obtain ⟨_, foundFirst⟩ := Option.isSome_iff_exists.mp first
    obtain ⟨_, foundNext⟩ := Option.isSome_iff_exists.mp next
    simp [certify, foundFirst, foundNext]
  | sigma domain body first next =>
    obtain ⟨_, foundFirst⟩ := Option.isSome_iff_exists.mp first
    obtain ⟨_, foundNext⟩ := Option.isSome_iff_exists.mp next
    simp [certify, foundFirst, foundNext]
  | path family found prior =>
    obtain ⟨_, body⟩ := Option.isSome_iff_exists.mp prior
    obtain ⟨_, registered⟩ := Option.isSome_iff_exists.mp (complete _ ⟨found⟩)
    simp [certify, lookupLifted, body, registered]
  | glue base part found first next =>
    obtain ⟨_, foundFirst⟩ := Option.isSome_iff_exists.mp first
    obtain ⟨_, foundNext⟩ := Option.isSome_iff_exists.mp next
    obtain ⟨_, registered⟩ := Option.isSome_iff_exists.mp (complete _ ⟨found⟩)
    simp [certify, lookupLifted, foundFirst, foundNext, registered]
  | pull family found prior =>
    obtain ⟨_, body⟩ := Option.isSome_iff_exists.mp prior
    obtain ⟨_, registered⟩ := Option.isSome_iff_exists.mp (complete _ ⟨found⟩)
    simp [certify, lookupLifted, body, registered]

structure Checked (names : Names) (kind : Kind) (c : Presheaf.{0}) where
  reading : kind.Result c
  certificate : Certificate names (kind.formed reading).expected.form

/-- Use the original formation compiler and certify its exact
selected result. The compiler's binding, endpoint and Glue checks
run before the finite description is assembled. -/
def inferChecked (host : Host) {names : Names} (resolve : Resolver names)
    {c : Presheaf.{0}} {n : Nat} (scope : Telescope c n) (decls : VariableDeclarations scope)
    {kind : Kind} (written : Expr kind n scope.dimensionCount) : Option (Checked names kind c) := do
  let reading ← infer host scope decls written
  let cert ← certify resolve (kind.formed reading).expected.form
  return ⟨reading, cert⟩

theorem inferChecked_reads {host : Host} {names : Names} {resolve : Resolver names}
    {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
    {kind : Kind} {written : Expr kind n scope.dimensionCount} {checked : Checked names kind c}
    (accepted : inferChecked host resolve scope decls written = some checked) :
    infer host scope decls written = some checked.reading := by
  unfold inferChecked at accepted
  obtain ⟨read, reported, rest⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨certificate, _, built⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj built
  exact reported

theorem inferChecked_complete {host : Host} {names : Names} {resolve : Resolver names}
    (complete : resolve.Complete)
    {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
    {kind : Kind} {written : Expr kind n scope.dimensionCount} {reading : kind.Result c}
    (accepted : infer host scope decls written = some reading)
    (known : Certificate names (kind.formed reading).expected.form) :
    ∃ checked, inferChecked host resolve scope decls written = some checked ∧ checked.reading = reading := by
  obtain ⟨cert, found⟩ := Option.isSome_iff_exists.mp (certify_complete resolve complete known)
  exact ⟨⟨reading, cert⟩, by simp [inferChecked, accepted, found], rfl⟩

open NativeJudgement.StepSearch (Inspection)
open NativeCutProof.NatNormalization (strategyRoots)
open NativeCutProof.NatNormalization.PrincipalHeadDecision (lambdaQuery firstQuery secondQuery)

variable {names : Names} {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n}
  {domain : Small c} {family : Small domain.family.total}

def lambdaByDescriptor (head : Derivation c domain) (selected : Derivation _ family)
    {body : Section family} {arg : Section domain}
    (premise : NativeJudgement false (.term scope domain) body) (operand : NativeJudgement false scope arg)
    (actualKey : Certificate names premise.formation) (selectedKey : Certificate names selected) :
    Inspection strategyRoots.moves (.apply selected (.lambda head premise.allowCuts) operand.allowCuts) :=
  lambdaQuery head selected premise operand (actualKey.decideFormation selectedKey)

def firstByDescriptor (head : Derivation c domain) (tail : Derivation _ family)
    {left : Section domain} {right : Section (family.reindex left.member)}
    (lhs : NativeJudgement false scope left) (rhs : NativeJudgement false scope right)
    (actualKey : Certificate names lhs.formation) (selectedKey : Certificate names head) :
    Inspection strategyRoots.moves (.first head (.pair tail lhs.allowCuts rhs.allowCuts)) :=
  firstQuery head tail lhs rhs (actualKey.decideFormation selectedKey)

def secondByDescriptor (tail : Derivation _ family)
    {left : Section domain} {right : Section (family.reindex left.member)}
    (lhs : NativeJudgement false scope left) (rhs : NativeJudgement false scope right)
    (actualKey : Certificate names rhs.formation) (selectedKey : Certificate names (.pull tail left.member)) :
    Inspection strategyRoots.moves (.second tail (.pair tail lhs.allowCuts rhs.allowCuts)) :=
  secondQuery tail lhs rhs (actualKey.decideFormation selectedKey)

namespace PullCollision

open RecursiveSystemTerms.DependentNat (natural terminalMap)

private abbrev terminal := PresheafNat.terminal

private abbrev booleans : Presheaf.{0} where
  At _ := Bool
  restrict value _ := value
  identity _ := rfl
  compose _ _ _ := rfl
  congruent := by intros; rfl

def choosePoint (side : Bool) : Map terminal booleans :=
  ⟨fun _ => side, fun _ _ => rfl⟩

private theorem choices_distinct : Payload.pull (choosePoint false) ≠ Payload.pull (choosePoint true) := by
  intro fitted
  have maps : choosePoint false = choosePoint true := eq_of_heq (Payload.pull.inj fitted).2.2
  have points : false = true := congrArg (fun (map : Map terminal booleans) => map.apply (d := 0) ()) maps
  contradiction

def sourceForm : Derivation booleans (natural booleans) :=
  .given (natural booleans)

def form (side : Bool) : Derivation terminal ((natural booleans).reindex (choosePoint side)) :=
  .pull sourceForm (choosePoint side)

theorem chosen_type (side : Bool) : (natural booleans).reindex (choosePoint side) = natural terminal :=
  (Fibrant.reindex_compose PresheafNat.fibrantNat (terminalMap booleans) (choosePoint side)).trans
    (congrArg PresheafNat.fibrantNat.reindex (Map.equal_of_apply_eq fun _ => rfl))

/-- Keeping the same source formation and the very same chosen
target type does not determine the literal pull formation at a
nonempty context. The map field is essential to the comparison. -/
theorem literal_distinct : pack (form false) ≠ pack (form true) := by
  intro coincides
  exact choices_distinct (View.pull.inj (congrArg view coincides)).2

private def entries : List Payload :=
  [.given (natural booleans), .pull (choosePoint false), .pull (choosePoint true)]

private theorem entries_unique : entries.Nodup := by
  have distinct : choosePoint false ≠ choosePoint true := fun equal => choices_distinct (congrArg Payload.pull equal)
  simp [entries, distinct]

def demoNames : Names := Names.ofList entries entries_unique

def low : Certificate demoNames (form false) :=
  .pull (.given ⟨0, rfl⟩) ⟨1, rfl⟩

def high : Certificate demoNames (form true) :=
  .pull (.given ⟨0, rfl⟩) ⟨2, rfl⟩

theorem distinguish : low.compare high = false := rfl

end PullCollision

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.GeneratedFormation

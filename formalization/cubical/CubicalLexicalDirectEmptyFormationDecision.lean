import CubicalLexicalDirectEmptyFormationFields

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open EmptyBases

/-- Names for the literal formations on the sources of explicit pulls.
An origin can have nonempty cubes. Two names cannot name the same
packed context and formation. -/
structure PullOrigins where
  lookup : Nat → Option ((context : Presheaf.{0}) × ExpectedType context)
  unique : ∀ {first next origin}, lookup first = some origin → lookup next = some origin → first = next

inductive EmptyFormationKey where
  | given
  | universeTerm
  | pi (domain body : EmptyFormationKey)
  | sigma (domain body : EmptyFormationKey)
  | path (family : EmptyFormationKey)
  | glue (base part : EmptyFormationKey)
  | pull (origin : Nat)
  deriving DecidableEq

/-- The certificate follows the actual formation tree. Path uses its
ordinary ambient interval context. A pull records the exact original
context and formation, since emptiness of its target does not determine
the source. -/
inductive EmptyFormationCertificate (origins : PullOrigins) :
    {context : Presheaf.{0}} → {type : Small context} → Derivation context type → Type 1
  | given (value : Small context) : EmptyFormationCertificate origins (.given value)
  | universeTerm (value : Map context russellUniverse.{0}) : EmptyFormationCertificate origins (.universeTerm value)
  | pi {domain : Small context} {codomain : Small domain.family.total}
      {first : Derivation context domain} {next : Derivation domain.family.total codomain}
      (domainKey : EmptyFormationCertificate origins first) (bodyKey : EmptyFormationCertificate origins next) :
      EmptyFormationCertificate origins (.pi first next)
  | sigma {domain : Small context} {codomain : Small domain.family.total}
      {first : Derivation context domain} {next : Derivation domain.family.total codomain}
      (domainKey : EmptyFormationCertificate origins first) (bodyKey : EmptyFormationCertificate origins next) :
      EmptyFormationCertificate origins (.sigma first next)
  | path {ambient : Small (Russell.UATransport.intervalProduct context)}
      {family : Derivation _ ambient} (familyKey : EmptyFormationCertificate origins family)
      (line : PathLine context ambient.family.projection) : EmptyFormationCertificate origins (.path family line)
  | glue {input : DisplayedGlueInput.{0} context} {base : Derivation context input.base}
      {part : Derivation input.face.context input.part}
      (baseKey : EmptyFormationCertificate origins base) (partKey : EmptyFormationCertificate origins part)
      (extension : Data.FibreExtension (data := input.glueData) (cof := Cofibrations.original)) :
      EmptyFormationCertificate origins (.glue base part extension)
  | pull {old new : Presheaf.{0}} {type : Small old} {body : Derivation old type}
      (name : Nat) (found : origins.lookup name = some ⟨old, ⟨type, body⟩⟩) (map : Map new old) :
      EmptyFormationCertificate origins (.pull body map)

namespace EmptyFormationCertificate

variable {origins : PullOrigins} {context : Presheaf.{0}} {type : Small context}
variable {form : Derivation context type}

def key : {ambient : Presheaf.{0}} → {value : Small ambient} → {tree : Derivation ambient value} →
    EmptyFormationCertificate origins tree → EmptyFormationKey
  | _, _, _, .given _ => .given
  | _, _, _, .universeTerm _ => .universeTerm
  | _, _, _, .pi domain body => .pi (key domain) (key body)
  | _, _, _, .sigma domain body => .sigma (key domain) (key body)
  | _, _, _, .path family _ => .path (key family)
  | _, _, _, .glue base part _ => .glue (key base) (key part)
  | _, _, _, .pull entry _ _ => .pull entry

private abbrev PackedFormation := (context : Presheaf.{0}) × ExpectedType context

private def pack {ambient : Presheaf.{0}} {value : Small ambient} (tree : Derivation ambient value) :
    PackedFormation := ⟨ambient, ⟨value, tree⟩⟩

/-- Project the immediate children before comparing dependent indices. -/
private inductive Children where
  | given
  | universeTerm
  | pi (domain body : PackedFormation)
  | sigma (domain body : PackedFormation)
  | path (family : PackedFormation)
  | glue (base part : PackedFormation)
  | pull (origin : PackedFormation)

private def Children.of : PackedFormation → Children
  | ⟨_, ⟨_, .given _⟩⟩ => .given
  | ⟨_, ⟨_, .universeTerm _⟩⟩ => .universeTerm
  | ⟨_, ⟨_, .pi domain body⟩⟩ => .pi (pack domain) (pack body)
  | ⟨_, ⟨_, .sigma domain body⟩⟩ => .sigma (pack domain) (pack body)
  | ⟨_, ⟨_, .path family _⟩⟩ => .path (pack family)
  | ⟨_, ⟨_, .glue base part _⟩⟩ => .glue (pack base) (pack part)
  | ⟨_, ⟨_, .pull origin _⟩⟩ => .pull (pack origin)

/-- At an empty target, comparing explicit pulls needs exactly the
literal source context and formation. The two maps out of that target
are automatically equal once their codomains coincide. -/
theorem pull_goal_eq_iff_origin
    (empty : EmptyCubeContext context)
    {firstContext nextContext : Presheaf.{0}} {firstValue : Small firstContext} {nextValue : Small nextContext}
    (first : Derivation firstContext firstValue) (next : Derivation nextContext nextValue)
    (firstMap : Map context firstContext) (nextMap : Map context nextContext) :
    (⟨_, .pull first firstMap⟩ : ExpectedType context) = ⟨_, .pull next nextMap⟩ ↔
      (⟨firstContext, ⟨firstValue, first⟩⟩ : (origin : Presheaf.{0}) × ExpectedType origin) =
      ⟨nextContext, ⟨nextValue, next⟩⟩ := by
  constructor
  · intro same
    have payload := congrArg (fun expected : ExpectedType context => Children.of ⟨context, expected⟩) same
    exact Children.pull.inj payload
  · intro equal
    obtain ⟨rfl, origin⟩ := Sigma.mk.inj equal
    have exactOrigin := eq_of_heq origin
    rw [ExpectedType.mk.injEq] at exactOrigin
    obtain ⟨rfl, body⟩ := exactOrigin
    cases body
    cases maps_equal empty firstMap nextMap
    rfl

private theorem key_equal_of_packed (code : EmptyFormationCertificate origins form)
    {nextContext : Presheaf.{0}} {nextType : Small nextContext} {next : Derivation nextContext nextType}
    (other : EmptyFormationCertificate origins next) (equal : pack form = pack next) : code.key = other.key := by
  induction code generalizing nextContext with
  | given value =>
    have children := congrArg Children.of equal
    cases other <;> simp only [pack, Children.of, reduceCtorEq] at children
    rfl
  | universeTerm value =>
    have children := congrArg Children.of equal
    cases other <;> simp only [pack, Children.of, reduceCtorEq] at children
    rfl
  | pi domain body ihDomain ihBody =>
    have children := congrArg Children.of equal
    cases other with
    | pi domain' body' =>
      simp only [pack, Children.of, Children.pi.injEq] at children
      simp only [key, ihDomain domain' children.1, ihBody body' children.2]
    | _ => simp only [pack, Children.of, reduceCtorEq] at children
  | sigma domain body ihDomain ihBody =>
    have children := congrArg Children.of equal
    cases other with
    | sigma domain' body' =>
      simp only [pack, Children.of, Children.sigma.injEq] at children
      simp only [key, ihDomain domain' children.1, ihBody body' children.2]
    | _ => simp only [pack, Children.of, reduceCtorEq] at children
  | path family line ih =>
    have children := congrArg Children.of equal
    cases other with
    | path family' line' =>
      simp only [pack, Children.of, Children.path.injEq] at children
      simp only [key, ih family' children]
    | _ => simp only [pack, Children.of, reduceCtorEq] at children
  | glue base part extension ihBase ihPart =>
    have children := congrArg Children.of equal
    cases other with
    | glue base' part' extension' =>
      simp only [pack, Children.of, Children.glue.injEq] at children
      simp only [key, ihBase base' children.1, ihPart part' children.2]
    | _ => simp only [pack, Children.of, reduceCtorEq] at children
  | pull entry found map =>
    have children := congrArg Children.of equal
    cases other with
    | pull entry' found' map' =>
      simp only [Children.of, pack, Children.pull.injEq] at children
      exact congrArg EmptyFormationKey.pull (origins.unique found (found'.trans (congrArg some children.symm)))
    | _ => simp only [pack, Children.of, reduceCtorEq] at children

theorem key_unique (code other : EmptyFormationCertificate origins form) : code.key = other.key := by
  exact key_equal_of_packed code other rfl

theorem compare_sound (code : EmptyFormationCertificate origins form) (empty : EmptyCubeContext context)
    {nextType : Small context} {next : Derivation context nextType}
    (other : EmptyFormationCertificate origins next) (same : code.key = other.key) :
    (⟨type, form⟩ : ExpectedType context) = ⟨nextType, next⟩ := by
  induction code with
  | given value =>
    cases other <;> simp only [key, reduceCtorEq] at same
    exact congrArg (fun entry : Small _ => (⟨entry, .given entry⟩ : ExpectedType _)) (fibrant_equal empty _ _)
  | universeTerm value =>
    cases other <;> simp only [key, reduceCtorEq] at same
    rename_i nextValue
    cases maps_equal empty value nextValue
    rfl
  | @pi context domain codomain first next domainKey bodyKey ihDomain ihBody =>
    cases other <;> simp only [key, EmptyFormationKey.pi.injEq, reduceCtorEq] at same
    rename_i nextDomain nextCodomain first' next' domainKey' bodyKey'
    have domains := ihDomain empty domainKey' same.1
    rw [ExpectedType.mk.injEq] at domains
    obtain ⟨rfl, equivalence⟩ := domains
    cases equivalence
    have bodies := ihBody (total_empty empty domain.family) bodyKey' same.2
    rw [ExpectedType.mk.injEq] at bodies
    obtain ⟨rfl, equivalence⟩ := bodies
    cases equivalence
    rfl
  | @sigma context domain codomain first next domainKey bodyKey ihDomain ihBody =>
    cases other <;> simp only [key, EmptyFormationKey.sigma.injEq, reduceCtorEq] at same
    rename_i nextDomain nextCodomain first' next' domainKey' bodyKey'
    have domains := ihDomain empty domainKey' same.1
    rw [ExpectedType.mk.injEq] at domains
    obtain ⟨rfl, equivalence⟩ := domains
    cases equivalence
    have bodies := ihBody (total_empty empty domain.family) bodyKey' same.2
    rw [ExpectedType.mk.injEq] at bodies
    obtain ⟨rfl, equivalence⟩ := bodies
    cases equivalence
    rfl
  | @path context ambient family familyKey line ih =>
    cases other <;> simp only [key, EmptyFormationKey.path.injEq, reduceCtorEq] at same
    rename_i ambient' family' familyKey' line'
    have families := ih (interval_empty empty) familyKey' same
    rw [ExpectedType.mk.injEq] at families
    obtain ⟨rfl, equivalence⟩ := families
    cases equivalence
    cases pathLines_equal empty line line'
    rfl
  | @glue context input base part baseKey partKey extension ihBase ihPart =>
    cases other <;> simp only [key, EmptyFormationKey.glue.injEq, reduceCtorEq] at same
    rename_i input' base' part' baseKey' partKey' extension'
    cases glueInputs_equal empty input input'
    have bases := ihBase empty baseKey' same.1
    rw [ExpectedType.mk.injEq] at bases
    cases bases.2
    have parts := ihPart (face_empty empty input.face) partKey' same.2
    rw [ExpectedType.mk.injEq] at parts
    cases parts.2
    cases extensions_equal empty extension extension'
    rfl
  | @pull old new sourceType body name found map =>
    cases other <;> simp only [key, EmptyFormationKey.pull.injEq, reduceCtorEq] at same
    rename_i old' sourceType' body' name' found' map'
    subst name'
    exact (pull_goal_eq_iff_origin empty body body' map map').mpr (Option.some.inj (found.symm.trans found'))

theorem compare_exact (empty : EmptyCubeContext context) {first next : ExpectedType context}
    (code : EmptyFormationCertificate origins first.form) (other : EmptyFormationCertificate origins next.form) :
    code.key = other.key ↔ first = next := by
  constructor
  · intro same
    cases first
    cases next
    exact code.compare_sound empty other same
  · rintro rfl
    exact code.key_unique other

def decideExpected (empty : EmptyCubeContext context) {first next : ExpectedType context}
    (code : EmptyFormationCertificate origins first.form) (other : EmptyFormationCertificate origins next.form) :
    Decidable (first = next) :=
  if same : code.key = other.key then .isTrue ((compare_exact empty code other).mp same)
  else .isFalse (fun equal => same ((compare_exact empty code other).mpr equal))

end EmptyFormationCertificate

section ReaderTests

variable {origins : PullOrigins} {context : Presheaf.{0}} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {host : Host} {goal : ExpectedType context}

abbrev formationGoalTestFromCertificates (empty : EmptyCubeContext context)
    (target : EmptyFormationCertificate origins goal.form)
    (certifies : ∀ (written : Expr .formation count scope.dimensionCount) (read : Lexical.TypeReading context),
      infer host scope decls written = some read → EmptyFormationCertificate origins read.expected.form) :
    FormationGoalTest host decls goal :=
  fun written read accepted => (certifies written read accepted).decideExpected empty target

abbrev sourceGoalTestFromCertificates (empty : EmptyCubeContext context)
    (target : EmptyFormationCertificate origins goal.form)
    (certifies : ∀ (source : CutSource scope decls) (read : SurfaceReading scope),
      eliminate host source = some read →
        EmptyFormationCertificate origins (inferredExpected read.inferredMember).form) :
    SourceGoalTest host decls goal :=
  fun source read accepted => (certifies source read accepted).decideExpected empty target

end ReaderTests

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

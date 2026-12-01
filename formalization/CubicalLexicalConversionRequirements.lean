import CubicalLexicalOrdinarySubstitutionRules

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)

/-- Conversion uses the two actual formations, including their
contexts and chosen types. -/
structure ConversionKey where
  context : Presheaf.{0}
  before : Small context
  after : Small context
  source : Derivation context before
  target : Derivation context after

abbrev ConversionKey.Answer (key : ConversionKey) := FibrantIso key.before key.after

def Conversions.readKey (registry : Conversions) (key : ConversionKey) : Option key.Answer :=
  registry.query key.source key.target

/-- Every successful lookup keeps its exact certificate. -/
def Conversions.Extends (base next : Conversions) : Prop :=
  ∀ (key : ConversionKey) {answer : key.Answer}, base.readKey key = some answer →
    next.readKey key = some answer

structure ConversionRequirement where
  key : ConversionKey
  answer : key.Answer

namespace ConversionRequirement

variable {I : Type u} (requests : I → ConversionRequirement)

/-- A deterministic conversion registry must select the same actual
isomorphism at repeated occurrences of an exact query. -/
def Coherent : Prop :=
  ∀ i j (same : (requests i).key = (requests j).key),
    (same ▸ (requests i).answer : (requests j).key.Answer) = (requests j).answer

def Satisfied (registry : Conversions) : Prop :=
  ∀ i, registry.readKey (requests i).key = some (requests i).answer

def Retains (fallback registry : Conversions) : Prop :=
  ∀ key : ConversionKey, (∀ i, (requests i).key ≠ key) → registry.readKey key = fallback.readKey key

private theorem transport_read {first next : ConversionKey} (same : first = next)
    (registry : Conversions) :
    (same ▸ registry.readKey first : Option next.Answer) = registry.readKey next := by
  subst next
  rfl

private theorem transport_some {first next : ConversionKey} (same : first = next) (answer : first.Answer) :
    (same ▸ some answer : Option next.Answer) = some (same ▸ answer : next.Answer) := by
  subst next
  rfl

theorem coherent_of_satisfied {registry : Conversions} (satisfied : Satisfied requests registry) :
    Coherent requests := by
  intro i j same
  have exact := transport_read same registry
  rw [satisfied i, satisfied j, transport_some] at exact
  exact Option.some.inj exact

/-- Realize an indexed set of supplied conversions. The stored values
are already native Kan-preserving isomorphisms; the search selects
a matching key. Unmentioned queries go to the supplied registry. -/
noncomputable def install (fallback : Conversions) : Conversions := by
  classical
  refine ⟨fun {context} {before after} source target => ?_⟩
  let key : ConversionKey := ⟨context, before, after, source, target⟩
  exact if present : ∃ i, (requests i).key = key then
    some (Classical.choose_spec present ▸ (requests (Classical.choose present)).answer : key.Answer)
  else fallback.readKey key

theorem install_satisfies (fallback : Conversions) (coherent : Coherent requests) :
    Satisfied requests (install requests fallback) := by
  classical
  intro i
  let key := (requests i).key
  have present : ∃ j, (requests j).key = key := ⟨i, rfl⟩
  change (if found : ∃ j, (requests j).key = key then
    some (Classical.choose_spec found ▸ (requests (Classical.choose found)).answer : key.Answer)
    else fallback.readKey key) = some (requests i).answer
  rw [dite_eq_left present]
  exact congrArg some (coherent (Classical.choose present) i (Classical.choose_spec present))

theorem install_retains (fallback : Conversions) : Retains requests fallback (install requests fallback) := by
  classical
  intro key absent
  have missing : ¬ ∃ i, (requests i).key = key := fun ⟨i, actual⟩ => absent i actual
  change (if found : ∃ j, (requests j).key = key then
    some (Classical.choose_spec found ▸ (requests (Classical.choose found)).answer : key.Answer)
    else fallback.readKey key) = fallback.readKey key
  rw [dite_eq_right missing]

theorem realizable_iff (fallback : Conversions) :
    (∃ registry, Satisfied requests registry ∧ Retains requests fallback registry) ↔ Coherent requests :=
  ⟨fun ⟨_, satisfied, _⟩ => coherent_of_satisfied requests satisfied,
    fun coherent => ⟨install requests fallback, install_satisfies requests fallback coherent, install_retains requests fallback⟩⟩

theorem singleton_coherent (stored : ConversionRequirement) :
    Coherent (fun _ : Unit => stored) := by
  intro _ _ same
  rfl

end ConversionRequirement

/-- Replay constrains the image of the section actually checked at
each occurrence of a conversion. The lookup key contains neither that
section nor the surrounding rule. -/
structure ConversionObservation where
  key : ConversionKey
  operand : Section key.before
  result : Section key.after

namespace ConversionObservation

variable {I : Type u} (observations : I → ConversionObservation)

def Solves (key : ConversionKey) (answer : key.Answer) : Prop :=
  ∀ i (atKey : (observations i).key = key),
    convert (atKey.symm ▸ answer : (observations i).key.Answer) (observations i).operand =
      (observations i).result

def Compatible : Prop :=
  ∀ key : ConversionKey, (∃ i, (observations i).key = key) →
    ∃ answer : key.Answer, Solves observations key answer

def Satisfied (registry : Conversions) : Prop :=
  ∀ i, ∃ answer, registry.readKey (observations i).key = some answer ∧
    convert answer (observations i).operand = (observations i).result

def Retains (fallback registry : Conversions) : Prop :=
  ∀ key : ConversionKey, (∀ i, (observations i).key ≠ key) →
    registry.readKey key = fallback.readKey key

theorem singleton_compatible (observation : ConversionObservation)
    (answer : observation.key.Answer) (acts : convert answer observation.operand = observation.result) :
    Compatible (fun _ : Unit => observation) := by
  intro key present
  obtain ⟨_, same⟩ := present
  cases same
  exact ⟨answer, fun _ _ => acts⟩

theorem compatible_of_satisfied {registry : Conversions}
    (satisfied : Satisfied observations registry) : Compatible observations := by
  intro key present
  obtain ⟨i, same⟩ := present
  obtain ⟨answer, selected, _⟩ := satisfied i
  let atKey : key.Answer := same ▸ answer
  have exactKey : registry.readKey key = some atKey := by
    rw [← ConversionRequirement.transport_read same registry, selected,
      ConversionRequirement.transport_some]
  refine ⟨atKey, ?_⟩
  intro j other
  obtain ⟨chosen, selectedOther, computed⟩ := satisfied j
  have sameAnswer := ConversionRequirement.transport_read other.symm registry
  rw [exactKey, selectedOther, ConversionRequirement.transport_some] at sameAnswer
  rw [Option.some.inj sameAnswer]
  exact computed

/-- Choose a single Kan-preserving isomorphism at each used key that
realizes all of its observations. -/
noncomputable def install (fallback : Conversions)
    (compatible : Compatible observations) : Conversions := by
  classical
  refine ⟨fun {context} {before after} source target => ?_⟩
  let key : ConversionKey := ⟨context, before, after, source, target⟩
  exact if present : ∃ i, (observations i).key = key then
    some (Classical.choose (compatible key present))
  else fallback.readKey key

theorem install_satisfies (fallback : Conversions) (compatible : Compatible observations) :
    Satisfied observations (install observations fallback compatible) := by
  classical
  intro i
  let key := (observations i).key
  have present : ∃ j, (observations j).key = key := ⟨i, rfl⟩
  let answer := Classical.choose (compatible key present)
  refine ⟨answer, ?_, (Classical.choose_spec (compatible key present)) i rfl⟩
  change (if found : ∃ j, (observations j).key = key then
    some (Classical.choose (compatible key found)) else fallback.readKey key) = some answer
  rw [dite_eq_left present]

theorem install_retains (fallback : Conversions) (compatible : Compatible observations) :
    Retains observations fallback (install observations fallback compatible) := by
  classical
  intro key absent
  have missing : ¬ ∃ i, (observations i).key = key := fun ⟨i, actual⟩ => absent i actual
  change (if found : ∃ j, (observations j).key = key then
    some (Classical.choose (compatible key found)) else fallback.readKey key) = fallback.readKey key
  rw [dite_eq_right missing]

theorem realizable_iff (fallback : Conversions) :
    (∃ registry, Satisfied observations registry ∧ Retains observations fallback registry) ↔
      Compatible observations :=
  ⟨fun ⟨_, satisfied, _⟩ => compatible_of_satisfied observations satisfied,
    fun compatible => ⟨install observations fallback compatible,
      install_satisfies observations fallback compatible,
      install_retains observations fallback compatible⟩⟩

/-- An old answer at a queried key must already realize every
observation there if that answer is to remain unchanged. -/
def OldAnswersAgree (base : Conversions) : Prop :=
  ∀ key (answer : key.Answer),
    base.readKey key = some answer → Solves observations key answer

/-- Keep successful old answers and fill only missing keys. -/
noncomputable def augment (base : Conversions) (compatible : Compatible observations) : Conversions :=
  ⟨fun before after =>
    (base.query before after).orElse (fun _ => (install observations base compatible).query before after)⟩

theorem augment_extends (base : Conversions) (compatible : Compatible observations) :
    base.Extends (augment observations base compatible) := by
  intro key answer chosen
  change (base.readKey key).orElse (fun _ => (install observations base compatible).readKey key) = some answer
  rw [chosen]
  rfl

theorem augment_retains (base : Conversions) (compatible : Compatible observations) :
    Retains observations base (augment observations base compatible) := by
  intro key absent
  change (base.readKey key).orElse (fun _ => (install observations base compatible).readKey key) = base.readKey key
  rw [install_retains observations base compatible key absent]
  cases base.readKey key <;> rfl

theorem augment_satisfies (base : Conversions) (compatible : Compatible observations)
    (old : OldAnswersAgree observations base) : Satisfied observations (augment observations base compatible) := by
  intro i
  let key := (observations i).key
  cases chosen : base.readKey key with
  | none =>
    obtain ⟨answer, found, acts⟩ := install_satisfies observations base compatible i
    refine ⟨answer, ?_, acts⟩
    change (base.readKey key).orElse (fun _ => (install observations base compatible).readKey key) = some answer
    rw [chosen]
    exact found
  | some answer =>
    exact ⟨answer, augment_extends observations base compatible key chosen,
      old key answer chosen i rfl⟩

theorem augmentable_iff (base : Conversions) :
    (∃ registry, base.Extends registry ∧ Satisfied observations registry ∧ Retains observations base registry) ↔
      Compatible observations ∧ OldAnswersAgree observations base := by
  constructor
  · rintro ⟨registry, preserves, satisfied, _⟩
    refine ⟨compatible_of_satisfied observations satisfied, ?_⟩
    intro key answer chosen i atKey
    have known := ConversionRequirement.transport_read atKey.symm registry
    rw [preserves key chosen, ConversionRequirement.transport_some] at known
    obtain ⟨actual, query, acts⟩ := satisfied i
    rw [query] at known
    rw [Option.some.inj known]
    exact acts
  · rintro ⟨compatible, old⟩
    exact ⟨augment observations base compatible, augment_extends observations base compatible,
      augment_satisfies observations base compatible old, augment_retains observations base compatible⟩

end ConversionObservation

namespace Lexical

open FormationCompiler (Comparison)

/-- Record the actual transported conversion for a given re-synthesized term
and expected formation at the changed telescope. -/
def transportedRequirement {targetHost : LexicalHost} {ctx : SubstitutionContext}
    {written : ctx.SourceTerm} {original : SurfaceReading ctx.source}
    (moved : RecheckedSynthesis targetHost ctx written original)
    (before : ExpectedType ctx.old) (after : ExpectedType ctx.new)
    (goal : Comparison after.type before.type ctx.geometry.map)
    (initial : FibrantIso original.type before.type) : ConversionRequirement :=
  ⟨⟨ctx.new, moved.reading.type, after.type, moved.reading.formation, after.form⟩,
    reindexCheckingIso ctx.geometry moved.comparison goal initial⟩

/-- This observation is exactly the information used by the term
replay conversion clause after subterm synthesis. -/
def transportedObservation {targetHost : LexicalHost} {ctx : SubstitutionContext}
    {written : ctx.SourceTerm} {original : SurfaceReading ctx.source}
    (moved : RecheckedSynthesis targetHost ctx written original)
    (before : ExpectedType ctx.old) (after : ExpectedType ctx.new)
    (goal : Comparison after.type before.type ctx.geometry.map)
    (initial : FibrantIso original.type before.type) : ConversionObservation :=
  let requested := transportedRequirement moved before after goal initial
  ⟨requested.key, moved.reading.member, convert requested.answer moved.reading.member⟩

theorem replayed_conversion_observation {I : Type u} {observations : I → ConversionObservation}
    {registry : Conversions} (satisfied : ConversionObservation.Satisfied observations registry)
    {targetHost : LexicalHost} {ctx : SubstitutionContext}
    {written : ctx.SourceTerm} {original : SurfaceReading ctx.source}
    (moved : RecheckedSynthesis targetHost ctx written original)
    (before : ExpectedType ctx.old) (after : ExpectedType ctx.new)
    (goal : Comparison after.type before.type ctx.geometry.map)
    (initial : FibrantIso original.type before.type)
    (i : I) (covered : observations i = transportedObservation moved before after goal initial) :
    ∃ actualIso, registry.query moved.reading.formation after.form = some actualIso ∧
      convert actualIso moved.reading.member =
        convert (reindexCheckingIso ctx.geometry moved.comparison goal initial) moved.reading.member := by
  have accepted := satisfied i
  rw [covered] at accepted
  exact accepted

end Lexical

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

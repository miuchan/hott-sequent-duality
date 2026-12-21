import CubicalSignatureNativeIndexedSupportedCompletion
import CubicalSignatureNativeRelativeKanSmallness

namespace NatCubical.Glue.Sections.SignatureNativeDisplayedTableSupport

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixTableContinuity (Probe Relation)
open SignatureNativeRawAritySmallSupport (Embeds Supported)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeIndexedSupportedCompletion (widen)
open SignatureNativeGeneratedRawArities (Generated)
open SignatureNativePrefixRawArityMonos (variableArity parameterArity parameter table)
open PrincipalMatching (DirectedStages OrdinalShape)

universe u

noncomputable section

section Displays

variable {K : Context.{u}} (slots : Displayed.{u+1,u} K) {d : Nat} (base : K.At d)

/-- All generalized probes over a held parameter have a small actual
code. The code keeps the complete substitution and the slot at that
substitution in the original displayed family. -/
abbrev ProbeCode := Σ e : Nat, Σ sub : CubeSub d e, slots.fibre (K.restrict base sub)

def readProbe (point : ProbeCode slots base) : Probe slots.projection base :=
  ⟨point.1, point.2.1, ⟨K.restrict base point.2.1, point.2.2⟩, rfl⟩

def nameProbe (point : Probe slots.projection base) : ProbeCode slots base :=
  ⟨point.degree, point.sub, cast (congrArg (fun value => slots.fibre value) point.over) point.slot.2⟩

theorem read_name_probe (point : Probe slots.projection base) : readProbe slots base (nameProbe slots base point) = point := by
  obtain ⟨_, _, ⟨above, value⟩, equality⟩ := point
  change above = _ at equality
  cases equality
  rfl

private theorem nameProbe_injective : Function.Injective (nameProbe slots base) :=
  fun first next same =>
    ((read_name_probe slots base first).symm.trans (congrArg (readProbe slots base) same)).trans
      (read_name_probe slots base next)

theorem probe_embeds : Embeds (Probe slots.projection base) (ProbeCode slots base) :=
  ⟨nameProbe slots base, nameProbe_injective slots base⟩

abbrev RelationCode := Σ point : ProbeCode slots base, (Σ e : Nat, CubeSub point.1 e) ⊕ CubeSub d point.1

def nameRelation : Relation slots.projection base → RelationCode slots base
  | .restrict point sub => ⟨nameProbe slots base point, .inl ⟨_, sub⟩⟩
  | .congruent point sub _ => ⟨nameProbe slots base point, .inr sub⟩

private theorem nameRelation_injective : Function.Injective (nameRelation slots base) := by
  intro first next same
  cases first with
  | restrict prior left =>
    cases next with
    | restrict later right =>
      have probes := nameProbe_injective slots base (congrArg Sigma.fst same)
      subst later
      have moves := Sum.inl.inj (eq_of_heq (Sigma.mk.inj same).2)
      have size := congrArg Sigma.fst moves
      cases size
      cases eq_of_heq (Sigma.mk.inj moves).2
      rfl
    | congruent later right equivalent =>
      have probes := nameProbe_injective slots base (congrArg Sigma.fst same)
      subst later
      cases eq_of_heq (Sigma.mk.inj same).2
  | congruent prior left equivalent =>
    cases next with
    | restrict later right =>
      have probes := nameProbe_injective slots base (congrArg Sigma.fst same)
      subst later
      cases eq_of_heq (Sigma.mk.inj same).2
    | congruent later right agrees =>
      have probes := nameProbe_injective slots base (congrArg Sigma.fst same)
      subst later
      cases Sum.inr.inj (eq_of_heq (Sigma.mk.inj same).2)
      rfl

/-- Code both naturality and generalized congruence relations. Proofs
that two substitutions are equivalent add no further coordinates. -/
theorem relation_embeds : Embeds (Relation slots.projection base) (RelationCode slots base) :=
  ⟨nameRelation slots base, nameRelation_injective slots base⟩

/-- If the external parameter presheaf itself has small names, all of
the actual fibres and their generalized relations have a single small
support, obtained by tagging the per-parameter codes. -/
theorem uniform_of_small_parameters (small : Small.{u} K) :
    ∃ Support : Type u, ∀ {d} (base : K.At d),
      Embeds (Probe slots.projection base) Support ∧ Embeds (Relation slots.projection base) Support := by
  let names (rank : Nat) := Classical.choice (small rank)
  let Support : Type u := Σ rank : Nat, Σ code : (names rank).names,
    ProbeCode slots ((names rank).read code) ⊕ RelationCode slots ((names rank).read code)
  refine ⟨Support, ?_⟩
  intro rank base
  obtain ⟨code, rfl⟩ := (names rank).covers base
  refine ⟨⟨fun orig => ⟨rank, code, .inl (nameProbe slots ((names rank).read code) orig)⟩, ?_⟩,
    ⟨fun orig => ⟨rank, code, .inr (nameRelation slots ((names rank).read code) orig)⟩, ?_⟩⟩
  · intro first next same
    have tags : (⟨code, .inl (nameProbe slots ((names rank).read code) first)⟩ :
        Σ code : (names rank).names, ProbeCode slots ((names rank).read code) ⊕ RelationCode slots ((names rank).read code)) =
      ⟨code, .inl (nameProbe slots ((names rank).read code) next)⟩ := eq_of_heq (Sigma.mk.inj same).2
    exact nameProbe_injective slots _ (Sum.inl.inj (eq_of_heq (Sigma.mk.inj tags).2))
  · intro first next same
    have tags : (⟨code, .inr (nameRelation slots ((names rank).read code) first)⟩ :
        Σ code : (names rank).names, ProbeCode slots ((names rank).read code) ⊕ RelationCode slots ((names rank).read code)) =
      ⟨code, .inr (nameRelation slots ((names rank).read code) next)⟩ := eq_of_heq (Sigma.mk.inj same).2
    exact nameRelation_injective slots _ (Sum.inr.inj (eq_of_heq (Sigma.mk.inj tags).2))

section Table

open SignatureNativePrefixRecursiveCellTower (Endofunctor)
open SignatureNativePrefixRecursiveFixedGuards (Parameter)

variable {A : Context.{u}} {F : Endofunctor A}

/-- A native dependent table over this actual displayed external
domain gets its support from the original parameter names and any
already supported recursive body. -/
theorem tabulate_supported (small : Small.{u} K) (coordinate : Parameter F slots.total)
    (body : Generated F) {BodySupport : Type u} (supported : Supported BodySupport body) :
    ∃ Support : Type u, Supported Support (.tabulate slots.projection coordinate body) := by
  obtain ⟨TableSupport, cells⟩ := uniform_of_small_parameters slots small
  refine ⟨BodySupport ⊕ TableSupport, ⟨fun base => ?_, widen body ⟨Sum.inl, fun _ _ same => Sum.inl.inj same⟩ supported⟩⟩
  obtain ⟨⟨probe, probes⟩, ⟨relation, relations⟩⟩ := cells base
  exact ⟨⟨Sum.inr ∘ probe, fun _ _ same => probes (Sum.inr.inj same)⟩,
    ⟨Sum.inr ∘ relation, fun _ _ same => relations (Sum.inr.inj same)⟩⟩

end Table
end Displays

section Obstruction

/-- A legal external presheaf of all small constant type names. -/
def typeNames : Context.{u} where
  At _ := Type u
  restrict name _ := name
  identity _ := rfl
  compose _ _ _ := rfl
  congruent := by intros; rfl

/-- Its fibres are actual small types, even though no fixed small type
can provide names for the probes in all these fibres. -/
def universalSlots : Displayed.{u+1,u} typeNames.{u} where
  fibre name := name
  restrict value _ := value
  identity _ := HEq.rfl
  compose _ _ _ := HEq.rfl
  congruent := by intros; rfl

/-- The obstruction already occurs for an admissible external fibrant
type. A box in this discrete family has the same upper and lower value. -/
def universalExternal : Fibrant.{u+1,u} typeNames.{u} where
  family := universalSlots
  kan := {
    compose box _ := box.cap
    atUpper box _ := box.capAt
    natural _ _ _ := rfl
    full box _ active := (box.lower CubeSub.identity active).symm }

private theorem no_diagonal (S : Type u) (encode : (S → Bool) → S) (injective : Function.Injective encode) : False := by
  classical
  let decode (name : S) : S → Bool :=
    if h : ∃ predicate, encode predicate = name then Classical.choose h else fun _ => false
  have cancel (predicate : S → Bool) : decode (encode predicate) = predicate := by
    have found : ∃ prior, encode prior = encode predicate := ⟨predicate, rfl⟩
    exact (dite_eq_left found).trans (injective (Classical.choose_spec found))
  let diagonal (name : S) := !(decode name name)
  let name := encode diagonal
  have equal : decode name name = !(decode name name) := congrFun (cancel diagonal) name
  cases h : decode name name <;> simp [h] at equal

/-- No one small support can name all the probes over the original
external parameters. Degree-zero identity probes already suffice. -/
theorem no_uniform_probe_support (S : Type u)
    (support : ∀ {d} (base : typeNames.{u}.At d), Embeds (Probe universalSlots.projection base) S) : False := by
  let base : typeNames.{u}.At 0 := S → Bool
  obtain ⟨names, injective⟩ := support base
  let atIdentity (predicate : S → Bool) : Probe universalSlots.projection base :=
    ⟨0, CubeSub.identity, ⟨base, predicate⟩, rfl⟩
  apply no_diagonal S (names ∘ atIdentity)
  intro first next same
  have slots := congrArg (fun point : Probe universalSlots.projection base =>
    (show (Σ T : Type u, T) from point.slot)) (injective same)
  exact eq_of_heq (Sigma.mk.inj slots).2

variable (A : Context.{u})

abbrev body := parameterArity (variableArity A) universalSlots.{u}.total
abbrev coordinate := parameter (variableArity A) universalSlots.{u}.total

/-- One actual recursive table arity over the admissible dependent
external type. This is an instance of the native table constructor. -/
def universalTable : Generated (table universalSlots.{u}.projection (body A) (coordinate A)) :=
  .tabulate universalSlots.projection (coordinate A) (.parameter .carrier _)

/-- Separate smallness at every external parameter is insufficient
for the common small support used by the current joint completion. -/
theorem table_not_supported (S : Type u) : ¬ Supported S (universalTable A) :=
  fun supported => no_uniform_probe_support S (fun base => (supported.1 base).1)

/-- The problem is already present in the directed bound itself. The
parameter naming the type of all stages places every stage among its
own identity probes, so a common bound would be a greatest stage. -/
theorem table_bound_forces_last (I : DirectedStages.{u}) (bounded : (universalTable A).Bounds I) :
    ∃ last, ∀ stage, I.reaches stage last := by
  let base : typeNames.{u}.At 0 := I.Stage
  let assign (point : Probe universalSlots.projection base) : I.Stage :=
    (nameProbe universalSlots base point).2.2
  let identityAt (stage : I.Stage) : Probe universalSlots.projection base :=
    ⟨0, CubeSub.identity, ⟨base, stage⟩, rfl⟩
  obtain ⟨last, bounds⟩ := bounded.1.probes base assign
  exact ⟨last, fun stage => bounds (identityAt stage)⟩

/-- No same-universe ordinal without a last stage satisfies the
present native common-stage criterion for this recursive table. -/
theorem no_cofinal_ordinal_bounds (O : OrdinalShape.{u}) (start : O.Index)
    (noLast : ∀ first, ∃ next, O.before first next) : ¬ (universalTable A).Bounds (O.directed start) := by
  intro bounded
  obtain ⟨last, bounds⟩ := table_bound_forces_last A (O.directed start) bounded
  obtain ⟨later, strict⟩ := noLast last
  rcases bounds later with same | reverse
  · exact O.no_self last (same ▸ strict)
  · exact O.no_self last (O.trans strict reverse)

end Obstruction
end
end NatCubical.Glue.Sections.SignatureNativeDisplayedTableSupport

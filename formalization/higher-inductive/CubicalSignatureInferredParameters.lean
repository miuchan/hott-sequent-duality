import CubicalSignatureComputationScopes

namespace NatCubical.Glue.Sections.SignatureInferredParameters

open SignatureIdentityCompiler (Context)
open SignatureSurface (Synthesized)
open SignatureLexicalTypeClosure (Value)
open SignatureComputationScopes (State)
open SignatureGeneratedComputations (Parameters)
open PrincipalMatching PrincipalMatching.DecodedConstructors
open PrincipalMatching.DecodedConstructors.ProfileCompiler
open DeclarativeRaw.Named (Names)

universe m u

variable {J : SortCategory.{m,m}} {SortLabel VarLabel : Type m}

/-- Give the original de Bruijn positions distinct written names. -/
structure Labels (VarLabel : Type m) where
  print : Nat → VarLabel
  decide : DecidableEq VarLabel
  injective : Function.Injective print

namespace Labels

def numeric : Labels Nat := ⟨id, inferInstance, fun _ _ same => same⟩

def add (labels : Labels VarLabel) {Scope : Type m} (before : Names VarLabel Scope) (index : Nat) :
    Names VarLabel (Scope ⊕ PUnit) where
  lookup name := @ite _ (name = labels.print index) (labels.decide name (labels.print index))
    (some (.inr PUnit.unit)) ((before.lookup name).map Sum.inl)
  denotes name
    | .inl earlier => name ≠ labels.print index ∧ before.denotes name earlier
    | .inr _ => name = labels.print index
  exact name slot := by
    letI := labels.decide
    rcases slot with earlier | mark
    · by_cases same : name = labels.print index
      · simp [same]
      · simp [same, Option.map_eq_some_iff, before.exact]
    · cases mark
      by_cases same : name = labels.print index
      · simp [same]
      · simp [same, Option.map_eq_some_iff]

end Labels

/-- The scope includes the generated raw bindings and their original
    lexical indices. The inverse converts actual typed slots back to them. -/
structure PrefixState (J : SortCategory.{m,m}) (VarLabel : Type m) where
  Scope : Type m
  prior : Prefix J Scope
  names : Names VarLabel Scope
  origin : Scope → Nat
  decode : prior.arity.scope.Variable → Scope
  decode_position : ∀ slot, decode (prior.position slot) = slot
  position_decode : ∀ slot, prior.position (decode slot) = slot

namespace PrefixState

def empty : PrefixState J VarLabel :=
  ⟨PEmpty, Prefix.empty J, ⟨fun _ empty => empty.elim, fun _ => none, fun _ empty => empty.elim⟩,
    PEmpty.elim, PEmpty.elim, fun impossible => impossible.elim, fun impossible => impossible.elim⟩

def extend (earlier : PrefixState J VarLabel) (labels : Labels VarLabel) (index : Nat) (profile : J.Obj × Nat) :
    PrefixState J VarLabel where
  Scope := earlier.Scope ⊕ PUnit
  prior := earlier.prior.extend (fun _ => profile)
  names := labels.add earlier.names index
  origin := Sum.elim earlier.origin (fun _ => index)
  decode := Sum.elim (Sum.inl ∘ earlier.decode) Sum.inr
  decode_position := by
    rintro (slot | mark)
    · exact congrArg Sum.inl (earlier.decode_position slot)
    · rfl
  position_decode := by
    rintro (slot | mark)
    · exact congrArg Sum.inl (earlier.position_decode slot)
    · rfl

def profileAt (scope : PrefixState J VarLabel) (slot : scope.Scope) : J.Obj × Nat :=
  let typed := scope.prior.position slot
  (scope.prior.arity.scope.sort typed, scope.prior.arity.scope.cube typed)

def ExactNames (scope : PrefixState J VarLabel) (labels : Labels VarLabel) : Prop :=
  ∀ name slot, scope.names.denotes name slot ↔ name = labels.print (scope.origin slot)

theorem empty_names (labels : Labels VarLabel) : (empty (J := J)).ExactNames labels :=
  fun _ impossible => impossible.elim

theorem extend_names {earlier : PrefixState J VarLabel} (labels : Labels VarLabel) (index : Nat) (profile : J.Obj × Nat)
    (before : earlier.ExactNames labels) (fresh : ∀ slot, earlier.origin slot ≠ index) :
    (earlier.extend labels index profile).ExactNames labels := by
  intro name slot
  rcases slot with earlierSlot | mark
  · change name ≠ labels.print index ∧ earlier.names.denotes name earlierSlot ↔
      name = labels.print (earlier.origin earlierSlot)
    rw [before]
    exact ⟨And.right, fun canonical => ⟨fun shadowed =>
      fresh earlierSlot (labels.injective (canonical.symm.trans shadowed)), canonical⟩⟩
  · rfl

end PrefixState

/-- The host relates an actual local reading to its written symbolic
    profile. Relative shapes may refer to earlier retained parameters. -/
abbrev Classifies (Γ : Context.{u}) :=
  ∀ {Scope : Type m}, (prior : Prefix J Scope) → (names : Names VarLabel Scope) → (origin : Scope → Nat) →
    Nat → Synthesized Γ → Shape SortLabel VarLabel → J.Obj × Nat → Prop

variable (labels : Labels VarLabel) (sorts : Names SortLabel J.Obj)
  {Γ : Context.{u}} (classifies : Classifies (J := J) (SortLabel := SortLabel) (VarLabel := VarLabel) Γ)

structure Candidate (scope : PrefixState J VarLabel) (index : Nat) (actual : Synthesized Γ) where
  shape : Shape SortLabel VarLabel
  profile : J.Obj × Nat
  reads : shape.Reads sorts scope.names scope.prior profile
  explains : classifies scope.prior scope.names scope.origin index actual shape profile

abbrev Unique (scope : PrefixState J VarLabel) (index : Nat) (actual : Synthesized Γ) :=
  { candidate : Candidate sorts classifies scope index actual // ∀ alternative, alternative = candidate }

/-- The noncomputable checker rejects an absent reading or competing
    distinct readings. A caller may supply an exact decidable classifier
    by proving the unique reading of its chosen shape. -/
noncomputable def classify (scope : PrefixState J VarLabel) (index : Nat) (actual : Synthesized Γ) :
    Option (Unique sorts classifies scope index actual) := by
  classical
  exact if found : Nonempty (Unique sorts classifies scope index actual) then some (Classical.choice found) else none

theorem classify_replays {scope : PrefixState J VarLabel} {index : Nat} {actual : Synthesized Γ}
    (found : Unique sorts classifies scope index actual) : classify sorts classifies scope index actual = some found := by
  classical
  unfold classify
  rw [dite_eq_left (show Nonempty (Unique sorts classifies scope index actual) from ⟨found⟩)]
  exact congrArg some (Subtype.ext (found.property _))

theorem classify_iff {scope : PrefixState J VarLabel} {index : Nat} {actual : Synthesized Γ} :
    (classify sorts classifies scope index actual).isSome ↔ Nonempty (Unique sorts classifies scope index actual) :=
  ⟨fun found => ⟨Option.get _ found⟩, fun ⟨found⟩ => Option.isSome_of_eq_some (classify_replays sorts classifies found)⟩

theorem classify_missing {scope : PrefixState J VarLabel} {index : Nat} {actual : Synthesized Γ}
    (absent : ¬ Nonempty (Candidate sorts classifies scope index actual)) : classify sorts classifies scope index actual = none := by
  cases seen : classify sorts classifies scope index actual with
  | none => rfl
  | some found => exact (absent ⟨found.val⟩).elim

theorem classify_ambiguous {scope : PrefixState J VarLabel} {index : Nat} {actual : Synthesized Γ}
    (first other : Candidate sorts classifies scope index actual) (different : first ≠ other) :
    classify sorts classifies scope index actual = none := by
  cases seen : classify sorts classifies scope index actual with
  | none => rfl
  | some found => exact (different ((found.property first).trans (found.property other).symm)).elim

variable (keep : Nat → Synthesized Γ → Bool) (locals : List (Value Γ))

structure RetainedAt (index : Nat) (profile : J.Obj × Nat) where
  before : PrefixState J VarLabel
  value : Value Γ
  found : locals[index]? = some value
  core : Synthesized Γ
  read : value.eraseCore = some core
  retained : keep index core = true
  classified : Unique sorts classifies before index core
  profile_exact : classified.val.profile = profile

/-- The trace records every inspected local. Retained parameters keep
    their actual lexical value and exact dependent profile reading. -/
inductive Trace : PrefixState J VarLabel → List Nat → Type (max (m+1) (u+2)) where
  | done {scope} : Trace scope []
  | erased {scope index previous} (value : Value Γ) (found : locals[index]? = some value)
      (erased : value.eraseCore = none) (tail : Trace scope previous) : Trace scope (index :: previous)
  | omitted {scope index previous} (value : Value Γ) (found : locals[index]? = some value)
      (core : Synthesized Γ) (read : value.eraseCore = some core) (omitted : keep index core = false)
      (tail : Trace scope previous) : Trace scope (index :: previous)
  | retained {scope index previous} (value : Value Γ) (found : locals[index]? = some value)
      (core : Synthesized Γ) (read : value.eraseCore = some core) (retained : keep index core = true)
      (classified : Unique sorts classifies scope index core)
      (tail : Trace (scope.extend labels index classified.val.profile) previous) : Trace scope (index :: previous)

namespace Trace

variable {labels sorts classifies keep locals}

def parameters : ∀ {scope : PrefixState J VarLabel} {indices}, Trace labels sorts classifies keep locals scope indices →
    Parameters (VarLabel := VarLabel) sorts scope.prior
  | scope, _, .done => .stop scope.names
  | _, _, .erased _ _ _ tail => tail.parameters
  | _, _, .omitted _ _ _ _ _ tail => tail.parameters
  | scope, _, .retained _ _ _ _ _ chosen tail =>
    .extend scope.names (fun _ : PUnit => chosen.val.shape) (fun _ => chosen.val.profile) (fun _ => chosen.val.reads) tail.parameters

def final : ∀ {scope : PrefixState J VarLabel} {indices}, Trace labels sorts classifies keep locals scope indices → PrefixState J VarLabel
  | scope, _, .done => scope
  | _, _, .erased _ _ _ tail => tail.final
  | _, _, .omitted _ _ _ _ _ tail => tail.final
  | _, _, .retained _ _ _ _ _ _ tail => tail.final

theorem inputs_exact {scope : PrefixState J VarLabel} {indices} (accepted : Trace labels sorts classifies keep locals scope indices) :
    accepted.parameters.inputs = accepted.final.prior.arity := by
  induction accepted with
  | done => rfl
  | erased _ _ _ _ ih => exact ih
  | omitted _ _ _ _ _ _ ih => exact ih
  | retained _ _ _ _ _ _ _ ih => exact ih

/-- Carry each final slot to the earlier scope or to the exact lexical
    reading which introduced it. Its full sort and dimension are kept. -/
theorem final_slot {scope : PrefixState J VarLabel} {indices} (accepted : Trace labels sorts classifies keep locals scope indices)
    (slot : accepted.final.Scope) :
    (∃ earlier : scope.Scope, accepted.final.origin slot = scope.origin earlier ∧
      accepted.final.profileAt slot = scope.profileAt earlier) ∨
    (accepted.final.origin slot ∈ indices ∧
      Nonempty (RetainedAt sorts classifies keep locals (accepted.final.origin slot) (accepted.final.profileAt slot))) := by
  induction accepted with
  | done => exact Or.inl ⟨slot, rfl, rfl⟩
  | erased _ _ _ _ ih =>
    exact (ih slot).imp id (fun ⟨listed, read⟩ => ⟨List.mem_cons_of_mem _ listed, read⟩)
  | omitted _ _ _ _ _ _ ih =>
    exact (ih slot).imp id (fun ⟨listed, read⟩ => ⟨List.mem_cons_of_mem _ listed, read⟩)
  | @retained scope index indices value found core read retained classified tail ih =>
    rcases ih slot with ⟨earlier | fresh, origin, profile⟩ | ⟨listed, already⟩
    · exact Or.inl ⟨earlier, origin, profile⟩
    · change tail.final.origin slot = index at origin
      change tail.final.profileAt slot = classified.val.profile at profile
      apply Or.inr
      change tail.final.origin slot ∈ index :: indices ∧ Nonempty
        (RetainedAt sorts classifies keep locals (tail.final.origin slot) (tail.final.profileAt slot))
      rw [origin, profile]
      exact ⟨List.mem_cons_self, ⟨⟨scope, value, found, core, read, retained, classified, rfl⟩⟩⟩
    · exact Or.inr ⟨List.mem_cons_of_mem _ listed, already⟩

theorem names_exact {scope : PrefixState J VarLabel} {indices} (accepted : Trace labels sorts classifies keep locals scope indices)
    (distinct : indices.Nodup) (fresh : ∀ slot, scope.origin slot ∉ indices) (before : scope.ExactNames labels) :
    accepted.final.ExactNames labels := by
  induction accepted with
  | done => exact before
  | erased _ _ _ _ ih => exact ih (List.nodup_cons.mp distinct).2 (fun slot seen => fresh slot (List.mem_cons_of_mem _ seen)) before
  | omitted _ _ _ _ _ _ ih => exact ih (List.nodup_cons.mp distinct).2 (fun slot seen => fresh slot (List.mem_cons_of_mem _ seen)) before
  | @retained scope index _ _ _ _ _ _ classified _ ih =>
    have freshHead (slot : scope.Scope) : scope.origin slot ≠ index := fun equal =>
      fresh slot (equal ▸ List.mem_cons_self)
    refine ih (List.nodup_cons.mp distinct).2 ?_ (scope.extend_names labels index classified.val.profile before freshHead)
    rintro (slot | mark) seen
    · exact fresh slot (List.mem_cons_of_mem _ seen)
    · exact (List.nodup_cons.mp distinct).1 seen

def embed : ∀ {scope : PrefixState J VarLabel} {indices} (accepted : Trace labels sorts classifies keep locals scope indices),
    scope.Scope → accepted.final.Scope
  | _, _, .done, slot => slot
  | _, _, .erased _ _ _ tail, slot => tail.embed slot
  | _, _, .omitted _ _ _ _ _ tail, slot => tail.embed slot
  | _, _, .retained _ _ _ _ _ _ tail, slot => tail.embed (.inl slot)

theorem embed_origin {scope : PrefixState J VarLabel} {indices} (accepted : Trace labels sorts classifies keep locals scope indices)
    (slot : scope.Scope) : accepted.final.origin (accepted.embed slot) = scope.origin slot := by
  induction accepted with
  | done => rfl
  | erased _ _ _ _ ih => exact ih slot
  | omitted _ _ _ _ _ _ ih => exact ih slot
  | retained _ _ _ _ _ _ _ ih => exact ih (.inl slot)

theorem retains_all {scope : PrefixState J VarLabel} {indices} (accepted : Trace labels sorts classifies keep locals scope indices)
    {position : Nat} {value : Value Γ} {core : Synthesized Γ} (listed : position ∈ indices)
    (byPosition : locals[position]? = some value) (asCore : value.eraseCore = some core) (chosen : keep position core = true) :
    ∃ slot : accepted.final.Scope, accepted.final.origin slot = position := by
  induction accepted with
  | done => exact (List.not_mem_nil listed).elim
  | erased other found erased _ ih =>
    rcases List.mem_cons.mp listed with same | rest
    · subst position
      have equal := Option.some.inj (found.symm.trans byPosition)
      subst other
      cases erased.symm.trans asCore
    · exact ih rest
  | omitted other found earlier read omitted _ ih =>
    rcases List.mem_cons.mp listed with same | rest
    · subst position
      have equal := Option.some.inj (found.symm.trans byPosition)
      subst other
      have sameCore := Option.some.inj (read.symm.trans asCore)
      subst earlier
      cases omitted.symm.trans chosen
    · exact ih rest
  | retained _ _ _ _ _ _ tail ih =>
    rcases List.mem_cons.mp listed with same | rest
    · subst position
      exact ⟨tail.embed (.inr PUnit.unit), tail.embed_origin (.inr PUnit.unit)⟩
    · exact ih rest

def rawSlot {scope : PrefixState J VarLabel} {indices} (accepted : Trace labels sorts classifies keep locals scope indices)
    (slot : accepted.parameters.inputs.scope.Variable) : accepted.final.Scope :=
  accepted.final.decode (cast (congrArg (fun (arity : Arity J) => arity.scope.Variable) accepted.inputs_exact) slot)

private theorem profile_cast_to (scope : PrefixState J VarLabel) {arity : Arity J}
    (same : arity = scope.prior.arity) (slot : arity.scope.Variable) :
    scope.profileAt (scope.decode (cast (congrArg (fun (arity : Arity J) => arity.scope.Variable) same) slot)) =
      (arity.scope.sort slot, arity.scope.cube slot) := by
  subst arity
  unfold PrefixState.profileAt
  simp only [cast_eq, scope.position_decode]

theorem rawSlot_profile {scope : PrefixState J VarLabel} {indices} (accepted : Trace labels sorts classifies keep locals scope indices)
    (slot : accepted.parameters.inputs.scope.Variable) :
    accepted.final.profileAt (accepted.rawSlot slot) =
      (accepted.parameters.inputs.scope.sort slot, accepted.parameters.inputs.scope.cube slot) :=
  profile_cast_to accepted.final accepted.inputs_exact slot

def typedSlot {scope : PrefixState J VarLabel} {indices} (accepted : Trace labels sorts classifies keep locals scope indices)
    (slot : accepted.final.Scope) : accepted.parameters.inputs.scope.Variable :=
  cast (congrArg (fun (arity : Arity J) => arity.scope.Variable) accepted.inputs_exact.symm)
    (accepted.final.prior.position slot)

theorem raw_typed {scope : PrefixState J VarLabel} {indices} (accepted : Trace labels sorts classifies keep locals scope indices)
    (slot : accepted.final.Scope) : accepted.rawSlot (accepted.typedSlot slot) = slot := by
  unfold rawSlot typedSlot
  rw [cast_cast, cast_eq, accepted.final.decode_position]

theorem typed_raw {scope : PrefixState J VarLabel} {indices} (accepted : Trace labels sorts classifies keep locals scope indices)
    (slot : accepted.parameters.inputs.scope.Variable) : accepted.typedSlot (accepted.rawSlot slot) = slot := by
  unfold typedSlot rawSlot
  rw [accepted.final.position_decode, cast_cast, cast_eq]

private def moveNames {A B : Type m} (names : Names VarLabel A) (to : A → B) (back : B → A)
    (toBack : ∀ value, to (back value) = value) (backTo : ∀ value, back (to value) = value) : Names VarLabel B where
  lookup name := (names.lookup name).map to
  denotes name slot := names.denotes name (back slot)
  exact name slot := by
    change (names.lookup name).map to = some slot ↔ names.denotes name (back slot)
    rw [Option.map_eq_some_iff]
    constructor
    · rintro ⟨address, found, rfl⟩
      rw [backTo]
      exact (names.exact _ _).mp found
    · intro found
      exact ⟨back slot, (names.exact _ _).mpr found, toBack slot⟩

def inputNames {scope : PrefixState J VarLabel} {indices} (accepted : Trace labels sorts classifies keep locals scope indices) :
    Names VarLabel accepted.parameters.inputs.scope.Variable :=
  moveNames accepted.final.names accepted.typedSlot accepted.rawSlot accepted.typed_raw accepted.raw_typed

end Trace

section EmittedNames

variable {Token : Type m}

def emittedFit : ∀ {Scope : Type m} {prior : Prefix J Scope} (parameters : Parameters (VarLabel := VarLabel) sorts prior)
    (label : SortLabel) (degree : Nat) {layout : Layout.{m}}, Layout.Fits J layout prior.arity →
    Layout.Fits J ((parameters.emit (Token := Token) label degree).layout layout (parameters.rawChoice label degree)) parameters.inputs
  | _, _, .stop _, _, _, _, fit => fit
  | _, _, .extend _ _ _ _ tail, label, degree, _, fit => emittedFit tail label degree (.extend fit)

namespace Trace

variable {labels sorts classifies keep locals}
  (accepted : Trace labels sorts classifies keep locals (PrefixState.empty (J := J) (VarLabel := VarLabel)) indices)
  (label : SortLabel) (degree : Nat)

/-- Written names at the actual raw slot layout of the emitted header.
    The caller supplies the result label and degree of that same header. -/
def emittedNames : Names VarLabel
    (((accepted.parameters.emit (Token := Token) label degree).layout .empty (accepted.parameters.rawChoice label degree)).Slot) :=
  let fit := emittedFit (Token := Token) sorts accepted.parameters label degree .empty
  moveNames accepted.inputNames fit.decode fit.encode fit.decode_encode fit.encode_decode

def emittedSlot
    (slot : ((accepted.parameters.emit (Token := Token) label degree).layout .empty (accepted.parameters.rawChoice label degree)).Slot) :
    accepted.parameters.inputs.scope.Variable :=
  (emittedFit (Token := Token) sorts accepted.parameters label degree .empty).encode slot

def emittedOrigin
    (slot : ((accepted.parameters.emit (Token := Token) label degree).layout .empty (accepted.parameters.rawChoice label degree)).Slot) :
    Nat :=
  accepted.final.origin (accepted.rawSlot (accepted.emittedSlot label degree slot))

end Trace

end EmittedNames

private inductive Inspected {α : Type _} (input : Option α) where
  | missing (noneFound : input = none)
  | present (value : α) (someFound : input = some value)

private def inspect {α : Type _} (input : Option α) : Inspected input := by
  cases input with
  | none => exact .missing rfl
  | some value => exact .present value rfl

private theorem inspect_none {α : Type _} {input : Option α} (found : input = none) : inspect input = .missing found := by
  subst input
  rfl

private theorem inspect_some {α : Type _} {input : Option α} {value : α} (found : input = some value) :
    inspect input = .present value found := by
  subst input
  rfl

noncomputable def inferFrom : ∀ (scope : PrefixState J VarLabel) (indices : List Nat),
    Option (Trace labels sorts classifies keep locals scope indices)
  | _, [] => some .done
  | scope, index :: previous =>
    match inspect locals[index]? with
    | .missing _ => none
    | .present value found =>
      match inspect value.eraseCore with
      | .missing erased => (inferFrom scope previous).map (.erased value found erased)
      | .present core read =>
        if retained : keep index core = true then
          match classify sorts classifies scope index core with
          | none => none
          | some classified =>
            (inferFrom (scope.extend labels index classified.val.profile) previous).map
              (.retained value found core read retained classified)
        else (inferFrom scope previous).map (.omitted value found core read (by simpa using retained))

/-- Visit the actual context from older to newer locals. Field shapes
    may depend on the retained names that have already been introduced. -/
def order (current : State.{u} Value) := (List.range current.locals.length).reverse

theorem inferFrom_replay {scope : PrefixState J VarLabel} {indices : List Nat}
    (trace : Trace labels sorts classifies keep locals scope indices) :
    inferFrom labels sorts classifies keep locals scope indices = some trace := by
  induction trace with
  | done => rfl
  | erased value found erased tail ih =>
    simp only [inferFrom, inspect_some found, inspect_none erased, ih, Option.map_some]
  | omitted value found core read omitted tail ih =>
    simp only [inferFrom, inspect_some found, inspect_some read, omitted, Bool.false_eq_true, dite_false, ih, Option.map_some]
  | retained value found core read retained unique tail ih =>
    simp only [inferFrom, inspect_some found, inspect_some read, dite_eq_left retained,
      classify_replays sorts classifies unique, ih, Option.map_some]

noncomputable def infer (current : State.{u} Value)
    (classification : Classifies (J := J) (SortLabel := SortLabel) (VarLabel := VarLabel) current.context)
    (retain : Nat → Synthesized current.context → Bool) :
    Option (Trace labels sorts classification retain current.locals PrefixState.empty (order current)) :=
  inferFrom labels sorts classification retain current.locals PrefixState.empty (order current)

theorem infer_replay (current : State.{u} Value)
    (classification : Classifies (J := J) (SortLabel := SortLabel) (VarLabel := VarLabel) current.context)
    (retain : Nat → Synthesized current.context → Bool)
    (trace : Trace labels sorts classification retain current.locals PrefixState.empty (order current)) :
    infer labels sorts current classification retain = some trace :=
  inferFrom_replay labels sorts classification retain current.locals trace

theorem infer_iff (current : State.{u} Value)
    (classification : Classifies (J := J) (SortLabel := SortLabel) (VarLabel := VarLabel) current.context)
    (retain : Nat → Synthesized current.context → Bool) :
    (infer labels sorts current classification retain).isSome ↔
      Nonempty (Trace labels sorts classification retain current.locals PrefixState.empty (order current)) :=
  ⟨fun found => ⟨Option.get _ found⟩,
    fun ⟨trace⟩ => Option.isSome_of_eq_some (infer_replay labels sorts current classification retain trace)⟩

theorem order_nodup (current : State.{u} Value) : (order current).Nodup := by
  exact (List.reverse_perm _).symm.nodup List.nodup_range

namespace Trace

variable {labels sorts} {current : State.{u} Value}
  {classification : Classifies (J := J) (SortLabel := SortLabel) (VarLabel := VarLabel) current.context}
  {retain : Nat → Synthesized current.context → Bool}

theorem inferred_names
    (accepted : Trace labels sorts classification retain current.locals PrefixState.empty (order current)) :
    accepted.final.ExactNames labels :=
  accepted.names_exact (order_nodup current) (fun impossible => impossible.elim) (PrefixState.empty_names labels)

theorem inferred_slot
    (accepted : Trace labels sorts classification retain current.locals PrefixState.empty (order current))
    (slot : accepted.parameters.inputs.scope.Variable) :
    Nonempty (RetainedAt sorts classification retain current.locals (accepted.final.origin (accepted.rawSlot slot))
      (accepted.parameters.inputs.scope.sort slot, accepted.parameters.inputs.scope.cube slot)) := by
  have located := accepted.final_slot (accepted.rawSlot slot)
  rcases located with ⟨impossible, _, _⟩ | ⟨_, read⟩
  · exact impossible.elim
  · exact (accepted.rawSlot_profile slot) ▸ read

theorem inferred_origin_injective
    (accepted : Trace labels sorts classification retain current.locals PrefixState.empty (order current)) :
    Function.Injective accepted.final.origin := by
  intro first other same
  let name := labels.print (accepted.final.origin first)
  have firstRead := (accepted.final.names.exact name first).mpr ((accepted.inferred_names name first).mpr rfl)
  have otherRead := (accepted.final.names.exact name other).mpr
    ((accepted.inferred_names name other).mpr (congrArg labels.print same))
  exact Option.some.inj (firstRead.symm.trans otherRead)

theorem emitted_name_exact {Token : Type m}
    (accepted : Trace labels sorts classification retain current.locals PrefixState.empty (order current))
    (label : SortLabel) (degree : Nat) (name : VarLabel)
    (slot : ((accepted.parameters.emit (Token := Token) label degree).layout .empty (accepted.parameters.rawChoice label degree)).Slot) :
    (accepted.emittedNames label degree).denotes name slot ↔ name = labels.print (accepted.emittedOrigin label degree slot) :=
  accepted.inferred_names name (accepted.rawSlot (accepted.emittedSlot label degree slot))

theorem emitted_slot_exact {Token : Type m}
    (accepted : Trace labels sorts classification retain current.locals PrefixState.empty (order current))
    (label : SortLabel) (degree : Nat)
    (slot : ((accepted.parameters.emit (Token := Token) label degree).layout .empty (accepted.parameters.rawChoice label degree)).Slot) :
    let typed := accepted.emittedSlot label degree slot
    Nonempty (RetainedAt sorts classification retain current.locals (accepted.emittedOrigin label degree slot)
      (accepted.parameters.inputs.scope.sort typed, accepted.parameters.inputs.scope.cube typed)) :=
  accepted.inferred_slot (accepted.emittedSlot label degree slot)

end Trace

end NatCubical.Glue.Sections.SignatureInferredParameters

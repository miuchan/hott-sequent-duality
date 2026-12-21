import CubicalSignatureInferredParameters
import CubicalSignaturePointwiseCompiler

namespace NatCubical.Glue.Sections.SignatureInferredDomainGuards

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureLexicalTypeClosure (Value)
open SignatureSurface (Synthesized)
open SignatureInferredParameters (Labels Classifies PrefixState Trace emittedFit)
open PrincipalMatching PrincipalMatching.DecodedConstructors
open PrincipalMatching.DecodedConstructors.ProfileCompiler
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PointwiseCompiler
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)

universe m u

variable {J : SortCategory.{m,m}} {SortLabel VarLabel Token Root RootLabel : Type m}
  (table : Table SortLabel VarLabel Token Root RootLabel)

/-- Each new slot is explicitly unconstrained or has an index expression
    in the preceding scope. Its profile fixes the origin of the observation. -/
inductive Field (profile : J.Obj × Nat) : Type (m+1) where
  | free
  | index (parent : J.Obj) (dimension : Nat) (project : J.Hom profile.1 parent)
      (restrict : CubeSub profile.2 dimension) (expected : Independent.Term (J := J) table)

namespace Field

variable {table} {profile : J.Obj × Nat}

def emit : Field table profile → Option (Independent.Index (J := J) table)
  | .free => none
  | .index parent dimension project restrict expected =>
    some ⟨parent, dimension, ⟨profile.1, profile.2, project, restrict⟩, expected⟩

def reading (source : Field table profile) : FieldReading profile.1 profile.2 source.emit :=
  match source with
  | .free => PUnit.unit
  | .index .. => ⟨rfl, rfl⟩

end Field

/-- Recognize the domain of an actual retained local in its original
    lexical state and its inferred earlier parameter scope. -/
abbrev Reifies (Γ : Context.{u}) :=
  (scope : PrefixState J VarLabel) → (index : Nat) → Value Γ → Synthesized Γ →
    (profile : J.Obj × Nat) → Field table profile → Prop

variable {table} {Γ : Context.{u}} (reifies : Reifies (J := J) table Γ)
  {labels : Labels VarLabel} {sorts : Names SortLabel J.Obj}
  {classifies : Classifies (J := J) (SortLabel := SortLabel) (VarLabel := VarLabel) Γ}
  {keep : Nat → Synthesized Γ → Bool} {locals : List (Value Γ)}

abbrev Selection (scope : PrefixState J VarLabel) (index : Nat) (value : Value Γ) (core : Synthesized Γ) (profile : J.Obj × Nat) :=
  { field : Field table profile // reifies scope index value core profile field ∧
    ∀ other, reifies scope index value core profile other → other = field }

noncomputable def select (scope : PrefixState J VarLabel) (index : Nat) (value : Value Γ)
    (core : Synthesized Γ) (profile : J.Obj × Nat) : Option (Selection reifies scope index value core profile) := by
  classical
  exact if found : Nonempty (Selection reifies scope index value core profile) then some (Classical.choice found) else none

theorem select_replay {scope : PrefixState J VarLabel} {index : Nat} {value : Value Γ} {core : Synthesized Γ}
    {profile : J.Obj × Nat} (selected : Selection reifies scope index value core profile) :
    select reifies scope index value core profile = some selected := by
  classical
  unfold select
  have found : Nonempty (Selection reifies scope index value core profile) := ⟨selected⟩
  rw [dite_eq_left found]
  exact congrArg some (Subtype.ext (selected.property.2 _ (Classical.choice found).property.1))

/-- Interpret exactly the slots retained in the actual parameter trace.
    Each present guard keeps its own domain reification witness. -/
inductive Plan : ∀ {scope : PrefixState J VarLabel} {indices : List Nat},
    Trace labels sorts classifies keep locals scope indices → Type (max (m+1) (u+2)) where
  | done {scope} : Plan (.done (scope := scope))
  | erased {scope index previous value found erased} {tail : Trace labels sorts classifies keep locals scope previous} :
      Plan tail → Plan (.erased (index := index) value found erased tail)
  | omitted {scope index previous value found core read excluded} {tail : Trace labels sorts classifies keep locals scope previous} :
      Plan tail → Plan (.omitted (index := index) value found core read excluded tail)
  | retained {scope index previous value found core read retain}
      {chosen : SignatureInferredParameters.Unique sorts classifies scope index core}
      {tail : Trace labels sorts classifies keep locals (scope.extend labels index chosen.val.profile) previous}
      (source : Selection reifies scope index value core chosen.val.profile) :
      Plan tail → Plan (.retained value found core read retain chosen tail)

noncomputable def infer : ∀ {scope : PrefixState J VarLabel} {indices : List Nat}
    (trace : Trace labels sorts classifies keep locals scope indices), Option (Plan reifies trace)
  | _, _, .done => some .done
  | _, _, .erased _ _ _ tail => (infer tail).map Plan.erased
  | _, _, .omitted _ _ _ _ _ tail => (infer tail).map Plan.omitted
  | scope, index :: _, .retained value _ core _ _ classified tail =>
    match select reifies scope index value core classified.val.profile with
    | none => none
    | some selected => (infer tail).map (.retained selected)

theorem infer_replay {scope : PrefixState J VarLabel} {indices : List Nat}
    {trace : Trace labels sorts classifies keep locals scope indices} (plan : Plan reifies trace) :
    infer reifies trace = some plan := by
  induction plan with
  | done => rfl
  | erased _ ih => simp only [infer, ih, Option.map_some]
  | omitted _ ih => simp only [infer, ih, Option.map_some]
  | retained source _ ih => simp only [infer, select_replay reifies source, ih, Option.map_some]

theorem infer_iff {scope : PrefixState J VarLabel} {indices : List Nat}
    (trace : Trace labels sorts classifies keep locals scope indices) :
    (infer reifies trace).isSome ↔ Nonempty (Plan reifies trace) :=
  ⟨fun found => ⟨Option.get _ found⟩, fun ⟨plan⟩ => Option.isSome_of_eq_some (infer_replay reifies plan)⟩

section Rendering

def prefixNames (scope : PrefixState J VarLabel) : Names VarLabel scope.prior.arity.scope.Variable where
  lookup token := (scope.names.lookup token).map scope.prior.position
  denotes token slot := scope.names.denotes token (scope.decode slot)
  exact token slot := by
    change (scope.names.lookup token).map scope.prior.position = some slot ↔ _
    rw [Option.map_eq_some_iff]
    constructor
    · rintro ⟨earlier, named, rfl⟩
      rw [scope.decode_position]
      exact (scope.names.exact _ _).mp named
    · intro named
      exact ⟨scope.decode slot, (scope.names.exact _ _).mpr named, scope.position_decode slot⟩

def rawNames (scope : PrefixState J VarLabel) {layout : Layout.{m}}
    (fit : Layout.Fits J layout scope.prior.arity) : Names VarLabel layout.Slot where
  lookup token := ((prefixNames scope).lookup token).map fit.decode
  denotes token slot := (prefixNames scope).denotes token (fit.encode slot)
  exact token slot := by
    change ((prefixNames scope).lookup token).map fit.decode = some slot ↔ _
    rw [Option.map_eq_some_iff]
    constructor
    · rintro ⟨earlier, named, rfl⟩
      rw [fit.encode_decode]
      exact ((prefixNames scope).exact _ _).mp named
    · intro named
      exact ⟨fit.encode slot, ((prefixNames scope).exact _ _).mpr named, fit.decode_encode slot⟩

private theorem names_by_lookup {A : Type m} {first next : Names VarLabel A} (same : first.lookup = next.lookup) : first = next := by
  have denotes : first.denotes = next.denotes := funext fun token => funext fun slot => propext
    ((first.exact token slot).symm.trans ((congrArg (fun read => read token = some slot) same).to_iff.trans (next.exact token slot)))
  cases first
  cases next
  cases same
  cases denotes
  rfl

theorem names_exact (scope : PrefixState J VarLabel) {layout : Layout.{m}} (fit : Layout.Fits J layout scope.prior.arity) :
    fit.bindings (rawNames scope fit) = prefixNames scope := by
  apply names_by_lookup
  funext token
  change (((prefixNames scope).lookup token).map fit.decode).map fit.encode = _
  cases (prefixNames scope).lookup token with
  | none => rfl
  | some slot => exact congrArg some (fit.encode_decode slot)

theorem prefix_name_exact (scope : PrefixState J VarLabel) (labels : Labels VarLabel)
    (source : scope.ExactNames labels) (name : VarLabel) (slot : scope.prior.arity.scope.Variable) :
    (prefixNames scope).denotes name slot ↔ name = labels.print (scope.origin (scope.decode slot)) :=
  source name (scope.decode slot)

variable (header : Table.Checked sorts table) (sortEq : DecidableEq J.Obj)

namespace Field

variable {profile : J.Obj × Nat} (field : Field table profile)

noncomputable def named (prior : Arity J) : Option (DeclarativeRaw.Named.IndexDecl VarLabel header.names prior profile.1 profile.2) :=
  printField header field.reading

theorem lower_exact (prior : Arity J) :
    (match field.emit with
      | none => some none
      | some raw => (raw.lower (arity := prior) header sortEq profile.1 profile.2).map some) =
      some (field.named header prior) := by
  cases field with
  | free => rfl
  | index parent dimension project restrict expected =>
    unfold emit Index.lower
    have verified : (Observation.mk profile.1 profile.2 project restrict).check sortEq profile.1 profile.2 =
        some ⟨rfl, rfl⟩ := Observation.check_replay _ sortEq _
    simp only [verified, Option.map_some]
    rfl

end Field

namespace Plan

variable {reifies}

def emit : ∀ {scope : PrefixState J VarLabel} {indices : List Nat}
    {trace : Trace labels sorts classifies keep locals scope indices}, Plan reifies trace →
    (label : SortLabel) → (degree : Nat) →
    ∀ {layout : Layout.{m}}, Layout.Fits J layout scope.prior.arity → Independent.Domains (J := J) table layout →
      Independent.Domains (J := J) table
        ((trace.parameters.emit (Token := Token) label degree).layout layout (trace.parameters.rawChoice label degree))
  | _, _, _, .done, _, _, _, _, raw => raw
  | _, _, _, .erased tail, label, degree, _, fit, raw => emit tail label degree fit raw
  | _, _, _, .omitted tail, label, degree, _, fit, raw => emit tail label degree fit raw
  | scope, _, _, .retained source tail, label, degree, _, fit, raw =>
    emit tail label degree (.extend fit) (.extend raw (rawNames scope fit) (fun _ => source.val.emit))

/-- The named argument telescope is independent of the result name and
    degree. Companion and beta use literally the same named scope. -/
noncomputable def named {scope : PrefixState J VarLabel} {indices : List Nat}
    {trace : Trace labels sorts classifies keep locals scope indices} (plan : Plan reifies trace)
    (earlier : DeclarativeRaw.Named.Telescope VarLabel header.names scope.prior.arity) :
    DeclarativeRaw.Named.Telescope VarLabel header.names trace.parameters.inputs := by
  induction plan with
  | done => exact earlier
  | erased _ ih => exact ih earlier
  | omitted _ ih => exact ih earlier
  | @retained scope _ _ _ _ _ _ _ _ _ source _ ih =>
    exact ih (.extend earlier (prefixNames scope) (fun _ => source.val.named header scope.prior.arity))

theorem emitLower {scope : PrefixState J VarLabel} {indices : List Nat}
    {trace : Trace labels sorts classifies keep locals scope indices} (plan : Plan reifies trace)
    (label : SortLabel) (degree : Nat) {layout : Layout.{m}} (fit : Layout.Fits J layout scope.prior.arity)
    (raw : Independent.Domains (J := J) table layout) (earlier : DeclarativeRaw.Named.Telescope VarLabel header.names scope.prior.arity)
    (before : Independent.Domains.lower header sortEq Assembly.classical fit raw = some earlier) :
    Independent.Domains.lower header sortEq Assembly.classical
        (emittedFit (Token := Token) sorts trace.parameters label degree fit) (plan.emit label degree fit raw) =
      some (plan.named header earlier) := by
  induction plan generalizing layout with
  | done => exact before
  | erased _ ih => exact ih fit raw earlier before
  | omitted _ ih => exact ih fit raw earlier before
  | @retained scope index previous value found core read retain chosen trace source tail ih =>
    apply ih (.extend fit) (.extend raw (rawNames scope fit) (fun _ => source.val.emit))
    rw [← names_exact scope fit]
    exact Independent.Domains.lower_extend_replay header sortEq Assembly.classical Assembly.classical_complete
      _ _ _ _ earlier before _ (fun _ => source.val.lower_exact header sortEq scope.prior.arity)

theorem emit_lower {indices : List Nat}
    {trace : Trace labels sorts classifies keep locals (PrefixState.empty (J := J) (VarLabel := VarLabel)) indices}
    (plan : Plan reifies trace) (label : SortLabel) (degree : Nat) :
    Independent.Domains.lower header sortEq Assembly.classical
        (emittedFit (Token := Token) sorts trace.parameters label degree .empty) (plan.emit label degree .empty .empty) =
      some (plan.named header .empty) :=
  plan.emitLower header sortEq label degree .empty .empty .empty rfl

theorem contexts_agree {scope : PrefixState J VarLabel} {indices : List Nat}
    {trace : Trace labels sorts classifies keep locals scope indices} (plan : Plan reifies trace)
    (sortEq : DecidableEq J.Obj)
    (earlier : DeclarativeRaw.Named.Telescope VarLabel header.names scope.prior.arity)
    (first next : (plan.named header earlier).Checked) : first.context = next.context := by
  have before := DeclarativeRaw.Named.Telescope.check_replay sortEq Assembly.classical Assembly.classical_complete first
  have after := DeclarativeRaw.Named.Telescope.check_replay sortEq Assembly.classical Assembly.classical_complete next
  exact congrArg DeclarativeRaw.Named.Telescope.Checked.context (Option.some.inj (before.symm.trans after))

end Plan

end Rendering

section ScopedGuards

variable {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  (header : Table.Checked sorts table) (sortEq : DecidableEq J.Obj)
  (domains : Signature.Domains header.signature)

namespace Field

variable {profile : J.Obj × Nat} (scope : PrefixState J VarLabel)
  (field : Field table profile)

noncomputable abbrev Scoped := DeclarativeRaw.Named.Telescope.FieldChecked (prefixNames scope)
  (field.named header scope.prior.arity)

noncomputable def scopeCheck : Option (field.Scoped header scope) :=
  DeclarativeRaw.Named.Telescope.readField (prefixNames scope) sortEq Assembly.classical
    (field.named header scope.prior.arity)

/-- A checked present index retains the original observation and the
    exact named reading of its expression in the earlier scope. -/
theorem index_provenance {parent : J.Obj} {dimension : Nat}
    {project : J.Hom profile.1 parent} {restrict : CubeSub profile.2 dimension} {expected : Independent.Term (J := J) table}
    (checked : (Field.index parent dimension project restrict expected : Field table profile).Scoped header scope) :
    ∃ code : Signature.Code header.signature scope.prior.arity.scope parent dimension,
      DeclarativeRaw.Named.Reads (prefixNames scope) (expected.lower header) code ∧
      checked.decoded = some ⟨parent, dimension, project, restrict, code⟩ := by
  rcases checked with ⟨decoded, reads⟩
  change DeclarativeRaw.Named.Telescope.FieldRead (prefixNames scope)
    (some ⟨parent, dimension, project, restrict, expected.lower header⟩) decoded at reads
  cases reads with
  | present _ guarded => exact ⟨_, guarded, rfl⟩

def Licensed (earlier : Signature.Context header.signature scope.prior.arity)
    (checked : field.Scoped header scope) : Prop :=
  ∀ present : checked.decoded.isSome, (checked.decoded.get present).expected.Licensed domains C (AdaptiveGuards.Writer earlier)

noncomputable def freeScoped : (Field.free : Field table profile).Scoped header scope :=
  ⟨none, .absent⟩

theorem free_licensed (earlier : Signature.Context header.signature scope.prior.arity) :
    (Field.free : Field table profile).Licensed (C := C) header domains scope earlier (freeScoped header scope) := by
  intro impossible
  cases impossible

section EarlierLocal

variable (slot : scope.prior.arity.scope.Variable) (token : VarLabel)
  (project : J.Hom profile.1 (scope.prior.arity.scope.sort slot))
  (restrict : CubeSub profile.2 (scope.prior.arity.scope.cube slot))

/-- An observed face of the new local is identified with one actual
    earlier input. The earlier input supplies its result sort and degree. -/
def fromEarlier : Field table profile :=
  .index (scope.prior.arity.scope.sort slot) (scope.prior.arity.scope.cube slot) project restrict (.var token)

noncomputable def earlierScoped (name : (prefixNames scope).denotes token slot) :
    (fromEarlier (table := table) scope slot token project restrict).Scoped header scope :=
  ⟨some ⟨_, _, project, restrict, .var slot⟩,
    .present _ (.var token slot name)⟩

theorem earlier_licensed (name : (prefixNames scope).denotes token slot)
    (earlier : Signature.Context header.signature scope.prior.arity) :
    (fromEarlier (table := table) scope slot token project restrict).Licensed (C := C) header domains scope earlier
      (earlierScoped header scope slot token project restrict name) := by
  intro _
  exact .var slot

end EarlierLocal

/-- Filling the new slot amounts to evaluating its original expected
    index at the earlier input tuple and comparing it to the observed cube. -/
theorem index_value {parent : J.Obj} {dimension : Nat}
    {project : J.Hom profile.1 parent} {restrict : CubeSub profile.2 dimension} {expected : Independent.Term (J := J) table}
    (checked : (Field.index parent dimension project restrict expected : Field table profile).Scoped header scope)
    {Y : Diagram.{m,m,m} J}
    (rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (header.signature.profile C) Y)
    (earlier : Signature.Context header.signature scope.prior.arity)
    (env : (Arity.small scope.prior.arity profile.1 profile.2).scope.Env Y) :
    ∃ code : Signature.Code header.signature scope.prior.arity.scope parent dimension,
      DeclarativeRaw.Named.Reads (prefixNames scope) (expected.lower header) code ∧
      (Signature.Context.Valid rows (.extend earlier (fun _ : PUnit => checked.decoded)) env ↔
        earlier.Valid rows (fun slot => env (.inl slot)) ∧
        DemandTerm.Eval rows (fun slot => env (.inl slot)) (code.lower C)
          ((Y.arrow project).apply ((Y.carrier profile.1).restrict (env (.inr PUnit.unit)) restrict))) := by
  obtain ⟨code, named, expectedAt⟩ := index_provenance header scope checked
  have compare (field : Option (Signature.IndexAt header.signature scope.prior.arity.scope profile.1 profile.2))
      (same : field = some ⟨parent, dimension, project, restrict, code⟩) :
      Signature.Context.Valid rows (.extend earlier (fun _ : PUnit => field)) env ↔
        earlier.Valid rows (fun slot => env (.inl slot)) ∧
        DemandTerm.Eval rows (fun slot => env (.inl slot)) (code.lower C)
          ((Y.arrow project).apply ((Y.carrier profile.1).restrict (env (.inr PUnit.unit)) restrict)) := by
    subst field
    constructor
    · rintro ⟨before, tested⟩
      exact ⟨before, tested ⟨PUnit.unit, rfl⟩⟩
    · rintro ⟨before, tested⟩
      refine ⟨before, ?_⟩
      rintro ⟨⟨⟩, _⟩
      exact tested
  exact ⟨code, named, compare checked.decoded expectedAt⟩

end Field

namespace Plan

variable {reifies}

/-- Each new field has its own original scope proof and a license
    over the typed previous prefix. No whole-source acceptance is assumed. -/
def Pointwise {scope : PrefixState J VarLabel} {indices : List Nat}
    {trace : Trace labels sorts classifies keep locals scope indices} (plan : Plan reifies trace)
    (earlier : Signature.Context header.signature scope.prior.arity)
    (final : Signature.Context header.signature trace.parameters.inputs) : Prop := by
  induction plan with
  | done => exact final = earlier
  | erased _ ih => exact ih earlier final
  | omitted _ ih => exact ih earlier final
  | @retained scope _ _ _ _ _ _ _ _ _ source _ ih =>
    exact ∃ checked : source.val.Scoped header scope,
      source.val.Licensed (C := C) header domains scope earlier checked ∧ ih (.extend earlier (fun _ => checked.decoded)) final

theorem pointwise_sound {scope : PrefixState J VarLabel} {indices : List Nat}
    {trace : Trace labels sorts classifies keep locals scope indices} (plan : Plan reifies trace)
    (earlier : DeclarativeRaw.Named.Telescope VarLabel header.names scope.prior.arity)
    (before : Signature.Context header.signature scope.prior.arity)
    (final : Signature.Context header.signature trace.parameters.inputs)
    (previous : earlier.Reads before) (allowed : AdaptiveGuards.PrefixReads (C := C) domains before)
    (checked : plan.Pointwise (C := C) header domains before final) :
    (plan.named header earlier).Reads final ∧ AdaptiveGuards.PrefixReads (C := C) domains final := by
  induction plan with
  | done =>
    change final = before at checked
    cases checked
    exact ⟨previous, allowed⟩
  | erased _ ih => exact ih earlier before final previous allowed checked
  | omitted _ ih => exact ih earlier before final previous allowed checked
  | @retained scope _ _ _ _ _ _ _ _ _ source tail ih =>
    obtain ⟨field, licensed, rest⟩ := checked
    let nextNamed := DeclarativeRaw.Named.Telescope.extend earlier (prefixNames scope) (fun _ : PUnit => source.val.named header scope.prior.arity)
    let nextContext := Signature.Context.extend before (fun _ : PUnit => field.decoded)
    have namedRead : nextNamed.Reads nextContext := .extend previous (fun _ => field.reads)
    have nextAllowed : AdaptiveGuards.PrefixReads (C := C) domains nextContext :=
      ⟨allowed, fun slot => licensed slot.property⟩
    exact ih nextNamed nextContext final namedRead nextAllowed rest

theorem pointwise_compiler {indices : List Nat}
    {trace : Trace labels sorts classifies keep locals (PrefixState.empty (J := J) (VarLabel := VarLabel)) indices}
    (plan : Plan reifies trace) (final : Signature.Context header.signature trace.parameters.inputs)
    (checked : plan.Pointwise (C := C) header domains .empty final) :
    let named := plan.named header .empty
    let accepted : named.Checked := ⟨final, (plan.pointwise_sound header domains .empty .empty final .empty True.intro checked).1⟩
    named.check sortEq Assembly.classical = some accepted ∧
      DeclarativeRaw.PrefixTyped C domains final := by
  exact ⟨DeclarativeRaw.Named.Telescope.check_replay sortEq Assembly.classical Assembly.classical_complete _,
    AdaptiveGuards.prefix_typed domains _ (plan.pointwise_sound header domains .empty .empty final .empty True.intro checked).2⟩

theorem pointwise_guard_replay {indices : List Nat}
    {trace : Trace labels sorts classifies keep locals (PrefixState.empty (J := J) (VarLabel := VarLabel)) indices}
    (plan : Plan reifies trace) (final : Signature.Context header.signature trace.parameters.inputs)
    (checked : plan.Pointwise (C := C) header domains .empty final) :
    (AdaptiveGuards.checkPrefix (C := C) domains Assembly.classical final).isSome :=
  (AdaptiveGuards.checkPrefix_iff domains Assembly.classical Assembly.classical_complete final).mpr
    (plan.pointwise_sound header domains .empty .empty final .empty True.intro checked).2

end Plan

end ScopedGuards

end NatCubical.Glue.Sections.SignatureInferredDomainGuards

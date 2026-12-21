import CubicalSignatureCheckedConstructorSources

namespace NatCubical.Glue.Sections.SignatureGeneratedClauseDomains

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open BoundSides (CubeSub)
open SignatureCheckedConstructorSources (singletonTable)
open SignatureIntrinsicBoundaries (Clause DomainClause Domains)
open SignatureLexicalBoundaryLowering (HeadNames joinedHeader freshFit)

universe m

noncomputable section

variable {J : SortCategory.{m,m}} {SortLabel VarLabel Token : Type m}

/-- The name lookups before each retained product in a selected raw
branch. External choice does not add a retained slot. -/
inductive PrefixNames (VarLabel : Type m) : Layout.{m} → Type (m+1) where
  | empty : PrefixNames VarLabel .empty
  | extend {layout : Layout.{m}} {I : Type m} :
      PrefixNames VarLabel layout → Names VarLabel layout.Slot → PrefixNames VarLabel (.extend layout I)

def branchNames : ∀ {Scope : Type m} (raw : Written SortLabel VarLabel Token Scope)
    (choice : raw.Choice) {layout : Layout.{m}}, PrefixNames VarLabel layout → layout.Slot = Scope →
    PrefixNames VarLabel (raw.layout layout choice)
  | _, .result _ _, _, _, names, _ => names
  | _, .product I variables _ body, choice, _, names, scope =>
    branchNames body choice (.extend names (scope.symm ▸ variables))
      (congrArg (fun before : Type m => before ⊕ I) scope)
  | _, .external _ _ body, choice, _, names, scope =>
    branchNames (body choice.1) choice.2 names scope

variable {Root RootLabel : Type m}

def operationNames (table : Table SortLabel VarLabel Token Root RootLabel) (op : table.RawOperation) :
    PrefixNames VarLabel (table.rawLayout op) :=
  branchNames (table.declare op.1) op.2 .empty rfl

/-- The prior scope and the current grade of one checked input slot. -/
structure FieldScope (J : SortCategory.{m,m}) (VarLabel : Type m) where
  layout : Layout.{m}
  arity : Arity J
  fit : Layout.Fits J layout arity
  names : Names VarLabel layout.Slot
  sort : J.Obj
  degree : Nat

def slotScope : ∀ {layout : Layout.{m}} {arity : Arity J},
    Layout.Fits J layout arity → PrefixNames VarLabel layout → layout.Slot → FieldScope J VarLabel
  | _, _, .empty, .empty, slot => slot.elim
  | _, _, .extend prior, .extend names _, .inl slot => slotScope prior names slot
  | _, _, .extend (sort := sort) (cube := cube) prior, .extend _ names, .inr slot =>
    ⟨_, _, prior, names, sort slot, cube slot⟩

theorem slot_grade {layout : Layout.{m}} {arity : Arity J} (fit : Layout.Fits J layout arity)
    (names : PrefixNames VarLabel layout) (slot : layout.Slot) :
    ((slotScope fit names slot).sort, (slotScope fit names slot).degree) =
      (arity.scope.sort (fit.encode slot), arity.scope.cube (fit.encode slot)) := by
  induction fit with
  | empty => exact slot.elim
  | extend prior ih =>
    cases names with
    | extend names current =>
      rcases slot with slot | slot
      · exact ih names slot
      · rfl

variable {SortRoot SortRootLabel : Type m} {table : Table SortLabel VarLabel Token SortRoot SortRootLabel}
  {sorts : Names SortLabel J.Obj} (header : Table.Checked sorts table)
  (registry : HeadResolution.Registry header.interleaved)

set_option hygiene false in
local notation "BoundNames" scope:arg => (scope).fit.bindings (scope).names

/-- One guarded field supplies a projection and restriction from its
checked grade, together with one expected lexical expression in the
actual earlier slots. All other slots can be left absent. -/
structure Field (scope : FieldScope J VarLabel) where
  parent : J.Obj
  dimension : Nat
  project : J.Hom scope.sort parent
  restrict : CubeSub scope.degree dimension
  expected : Clause header (BoundNames scope) registry

namespace Field

variable {header registry} {scope : FieldScope J VarLabel} (field : Field header registry scope)

def clause : DomainClause header registry scope.arity (BoundNames scope) :=
  ⟨field.parent, field.dimension, ⟨scope.sort, scope.degree, field.project, field.restrict⟩, field.expected⟩

variable (heads : HeadNames header registry)

def read : Option (Independent.Index (J := J) table) := field.clause.lower heads

theorem read_exact {target : Independent.Index (J := J) table} (found : field.read heads = some target) :
    ∃ checked, field.expected.check heads field.parent field.dimension = some checked ∧
      target = ⟨field.parent, field.dimension, ⟨scope.sort, scope.degree, field.project, field.restrict⟩, checked.body.term⟩ :=
  field.clause.lower_exact heads found

theorem read_named (sortEq : DecidableEq J.Obj) {target : Independent.Index (J := J) table}
    (found : field.read heads = some target) :
    ∃ checked, field.expected.check heads field.parent field.dimension = some checked ∧
      target.lower header sortEq (arity := scope.arity) scope.sort scope.degree =
        some ⟨field.parent, field.dimension, field.project, field.restrict, checked.body.term.lower header⟩ := by
  obtain ⟨checked, derived, rfl⟩ := field.read_exact heads found
  refine ⟨checked, derived, ?_⟩
  unfold Independent.Index.lower
  rw [Observation.check_replay _ sortEq ⟨rfl, rfl⟩]
  rfl

end Field

section Earlier

open SignatureIntrinsicBoundaries (Checked Compiles Local ScopeBindings Symbolic)

variable {header registry} {scope : FieldScope J VarLabel}

/-- A written local reference to one of the actual earlier input
variables. The retained lookup records the original lexical index. -/
structure EarlierBinding (header : Table.Checked sorts table) (scope : FieldScope J VarLabel) where
  locals : List (Option (Local header (BoundNames scope)))
  binds : ScopeBindings header (BoundNames scope) locals
  index : Nat
  slot : scope.arity.scope.Variable
  token : VarLabel
  named : (BoundNames scope).denotes token slot
  selected : locals[index]? = some (some ⟨_, _, Symbolic.ofVariable token slot named⟩)

variable (binding : EarlierBinding header scope)

def Field.fromEarlier (registry : HeadResolution.Registry header.interleaved)
    (project : J.Hom scope.sort (scope.arity.scope.sort binding.slot))
    (restrict : CubeSub scope.degree (scope.arity.scope.cube binding.slot)) : Field header registry scope :=
  ⟨_, _, project, restrict,
    ⟨binding.locals, binding.binds, .localVar binding.index, fun _ _ {_} {_} _ => False⟩⟩

private theorem variable_body (heads : HeadNames header registry)
    {i d} {locals : List (Option (Local header (BoundNames scope)))} {index : Nat}
    (term : Symbolic header (BoundNames scope) i d)
    (found : locals[index]? = some (some ⟨_, _, term⟩))
    (accepted : Checked header (BoundNames scope) registry heads
      (fun _ _ {_} {_} _ => False) locals (.localVar index) i d) :
    accepted.body = term := by
  obtain ⟨body, derives⟩ := accepted
  cases derives with
  | localVar actual =>
    have same := Option.some.inj (Option.some.inj (actual.symm.trans found))
    cases same
    rfl
  | extension _ impossible => exact impossible.elim

/-- The earlier-field guard compiles to the selected named variable.
This uses the written local occurrence and does not depend on which
proof the intrinsic checker selects. -/
theorem Field.fromEarlier_read (heads : HeadNames header registry)
    (project : J.Hom scope.sort (scope.arity.scope.sort binding.slot))
    (restrict : CubeSub scope.degree (scope.arity.scope.cube binding.slot)) :
    let field := Field.fromEarlier binding registry project restrict
    field.read heads = some ⟨field.parent, field.dimension, field.clause.observe, .var binding.token⟩ := by
  dsimp only
  let field := Field.fromEarlier binding registry project restrict
  let term := Symbolic.ofVariable (header := header) binding.token binding.slot binding.named
  have compiled := (field.expected.check_iff heads field.parent field.dimension).mpr
    ⟨⟨term, Compiles.localVar binding.selected⟩⟩
  let checked := (field.expected.check heads field.parent field.dimension).get compiled
  have found : field.expected.check heads field.parent field.dimension = some checked := (Option.some_get compiled).symm
  have exactBody : checked.body = term := variable_body heads term binding.selected checked
  change ((field.expected.check heads field.parent field.dimension).map
    fun accepted => (⟨field.parent, field.dimension, field.clause.observe, accepted.body.term⟩ :
      Independent.Index (J := J) table)) = _
  rw [found, Option.map_some, exactBody]
  rfl

end Earlier

abbrev Fields {layout : Layout.{m}} {arity : Arity J} (fit : Layout.Fits J layout arity)
    (names : PrefixNames VarLabel layout) :=
  ∀ slot : layout.Slot, Option (Field header registry (slotScope fit names slot))

/-- Fold sparse field choices along the checked layout. No separate
domain telescope or list of typed arguments is supplied. -/
def ofFields : ∀ {layout : Layout.{m}} {arity : Arity J} (fit : Layout.Fits J layout arity)
    (names : PrefixNames VarLabel layout), Fields header registry fit names → Domains header registry fit
  | _, _, .empty, .empty, _ => .empty
  | _, _, .extend prior, .extend names scope, fields =>
    .extend (ofFields prior names (fun slot => fields (.inl slot))) scope
      (fun slot => (fields (.inr slot)).map Field.clause)

/-- Read an absent field as an unrestricted one, or check the written
expected index in the prior scope of a present field. -/
def readField (heads : HeadNames header registry) {scope : FieldScope J VarLabel}
    (field : Option (Field header registry scope)) : Option (Option (Independent.Index (J := J) table)) :=
  match field.map Field.clause with
  | none => some none
  | some declaration => (declaration.lower heads).map some

def indexAt : ∀ {layout : Layout.{m}},
    Independent.Domains (J := J) table layout → layout.Slot → Option (Independent.Index (J := J) table)
  | _, .empty, slot => slot.elim
  | _, .extend prior _ _, .inl slot => indexAt prior slot
  | _, .extend _ _ fields, .inr slot => fields slot

def lowered : ∀ {layout : Layout.{m}}, PrefixNames VarLabel layout →
    (layout.Slot → Option (Independent.Index (J := J) table)) → Independent.Domains (J := J) table layout
  | _, .empty, _ => .empty
  | _, .extend prior names, fields => .extend (lowered prior (fun slot => fields (.inl slot))) names
      (fun slot => fields (.inr slot))

theorem indexAt_lowered {layout : Layout.{m}} (names : PrefixNames VarLabel layout)
    (fields : layout.Slot → Option (Independent.Index (J := J) table)) (slot : layout.Slot) :
    indexAt (lowered names fields) slot = fields slot := by
  induction names with
  | empty => exact slot.elim
  | extend prior _ induction =>
    rcases slot with slot | slot
    · exact induction _ slot
    · rfl

variable (heads : HeadNames header registry)

private theorem readField_current {layout : Layout.{m}} {arity : Arity J} {I : Type m}
    {sort : I → J.Obj} {cube : I → Nat} (fit : Layout.Fits J layout arity)
    (names : PrefixNames VarLabel layout) (variables : Names VarLabel layout.Slot)
    (fields : Fields header registry (Layout.Fits.extend (sort := sort) (cube := cube) fit) (.extend names variables))
    (slot : I) :
    readField header registry heads (fields (.inr slot)) =
      (match show Option (DomainClause header registry arity (fit.bindings variables)) from
          (fields (.inr slot)).map (fun field => field.clause) with
        | none => some none
        | some declaration => (declaration.lower heads).map some) := by
  cases fields (.inr slot) <;> rfl

theorem lower_replay {layout : Layout.{m}} {arity : Arity J} (fit : Layout.Fits J layout arity)
    (names : PrefixNames VarLabel layout) (fields : Fields header registry fit names)
    (entries : layout.Slot → Option (Independent.Index (J := J) table))
    (reads : ∀ slot, readField header registry heads (fields slot) = some (entries slot)) :
    (ofFields header registry fit names fields).lower heads = some (lowered names entries) := by
  induction fit with
  | empty =>
    cases names
    rfl
  | @extend layout arity I sort cube prior induction =>
    cases names with
    | extend before variables =>
      have beforeRead := induction before (fun slot => fields (.inl slot))
        (fun slot => entries (.inl slot)) (fun slot => reads (.inl slot))
      let prefixDomains := ofFields header registry prior before (fun slot => fields (.inl slot))
      let newFields : I → Option (DomainClause header registry arity (prior.bindings variables)) :=
        fun slot => (fields (.inr slot)).map fun field => field.clause
      let attempt := fun slot =>
        match newFields slot with
        | none => some none
        | some declaration => (declaration.lower heads).map some
      have read (slot : I) : attempt slot = some (entries (.inr slot)) :=
        (readField_current header registry heads prior before variables fields slot).symm.trans (reads (.inr slot))
      change SignatureIntrinsicBoundaries.Domains.lower heads
        (.extend (sort := sort) (cube := cube) prefixDomains variables newFields) = _
      rw [SignatureIntrinsicBoundaries.Domains.lower, beforeRead]
      dsimp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      change ((DeclarativeRaw.Named.Assembly.collect Assembly.classical attempt).bind fun next =>
        some (Independent.Domains.extend (lowered before (fun slot => entries (.inl slot))) variables next)) = _
      rw [DeclarativeRaw.Named.Assembly.collect_of_exact _ Assembly.classical_complete _ read]
      rfl

/-- Each accepted field is the result of the actual read at its original
slot, including the fields that were left unrestricted. -/
theorem lower_exact {layout : Layout.{m}} {arity : Arity J} (fit : Layout.Fits J layout arity)
    (names : PrefixNames VarLabel layout) (fields : Fields header registry fit names)
    {target : Independent.Domains (J := J) table layout}
    (found : (ofFields header registry fit names fields).lower heads = some target) :
    ∀ slot, readField header registry heads (fields slot) = some (indexAt target slot) := by
  induction fit with
  | empty => intro slot; exact slot.elim
  | @extend layout arity I sort cube prior induction =>
    cases names with
    | extend before variables =>
      let prefixDomains := ofFields header registry prior before (fun slot => fields (.inl slot))
      let newFields : I → Option (DomainClause header registry arity (prior.bindings variables)) :=
        fun slot => (fields (.inr slot)).map fun field => field.clause
      have read : SignatureIntrinsicBoundaries.Domains.lower heads
          (.extend (sort := sort) (cube := cube) prefixDomains variables newFields) = some target := found
      obtain ⟨completed, defined, same, previous, each⟩ :=
        SignatureIntrinsicBoundaries.Domains.lower_exact heads prefixDomains variables newFields read
      subst target
      rintro (slot | slot)
      · exact induction before _ previous slot
      · exact (readField_current header registry heads prior before variables fields slot).trans (each slot)

theorem lowered_exact {layout : Layout.{m}} {arity : Arity J} (fit : Layout.Fits J layout arity)
    (names : PrefixNames VarLabel layout) (fields : Fields header registry fit names)
    {target : Independent.Domains (J := J) table layout}
    (found : (ofFields header registry fit names fields).lower heads = some target) :
    target = lowered names (indexAt target) :=
  Option.some.inj (found.symm.trans
    (lower_replay header registry heads fit names fields (indexAt target)
      (lower_exact header registry heads fit names fields found)))

theorem lower_iff {layout : Layout.{m}} {arity : Arity J} (fit : Layout.Fits J layout arity)
    (names : PrefixNames VarLabel layout) (fields : Fields header registry fit names) :
    ((ofFields header registry fit names fields).lower heads).isSome ↔
      ∀ slot, (readField header registry heads (fields slot)).isSome := by
  constructor
  · intro found slot
    exact Option.isSome_of_eq_some (lower_exact header registry heads fit names fields (Option.some_get found).symm slot)
  · intro ready
    let values := fun slot => (readField header registry heads (fields slot)).get (ready slot)
    exact Option.isSome_of_eq_some (lower_replay header registry heads fit names fields values
      (fun slot => (Option.some_get (ready slot)).symm))

private def readNamedField (sortEq : DecidableEq J.Obj) (scope : FieldScope J VarLabel)
    (index : Option (Independent.Index (J := J) table)) :
    Option (Option (DeclarativeRaw.Named.IndexDecl VarLabel header.names scope.arity scope.sort scope.degree)) :=
  match index with
  | none => some none
  | some index => (index.lower header sortEq (arity := scope.arity) scope.sort scope.degree).map some

private theorem readNamedField_of_read (sortEq : DecidableEq J.Obj) {scope : FieldScope J VarLabel}
    (field : Option (Field header registry scope)) {index : Option (Independent.Index (J := J) table)}
    (found : readField header registry heads field = some index) :
    (readNamedField header sortEq scope index).isSome := by
  cases field with
  | none =>
    have same : index = none := (Option.some.inj found).symm
    subst index
    rfl
  | some field =>
    change (field.read heads).map some = some index at found
    obtain ⟨last, read, rfl⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨_, _, named⟩ := field.read_named heads sortEq read
    simp only [readNamedField, named, Option.map_some, Option.isSome_some]

private theorem named_of_slots (sortEq : DecidableEq J.Obj) {layout : Layout.{m}} {arity : Arity J}
    (fit : Layout.Fits J layout arity) (names : PrefixNames VarLabel layout)
    (indices : layout.Slot → Option (Independent.Index (J := J) table))
    (ready : ∀ slot, (readNamedField header sortEq (slotScope fit names slot) (indices slot)).isSome) :
    (Independent.Domains.lower header sortEq Assembly.classical fit (lowered names indices)).isSome := by
  induction fit with
  | empty =>
    cases names
    rfl
  | @extend layout arity I sort cube before induction =>
    cases names with
    | extend prior variables =>
      have beforeReady := induction prior (fun slot => indices (.inl slot)) (fun slot => ready (.inl slot))
      let earlier := (Independent.Domains.lower header sortEq Assembly.classical before
        (lowered prior (fun slot => indices (.inl slot)))).get beforeReady
      have previous : Independent.Domains.lower header sortEq Assembly.classical before
          (lowered prior (fun slot => indices (.inl slot))) = some earlier :=
        (Option.some_get beforeReady).symm
      let attempt (slot : I) :
          Option (Option (DeclarativeRaw.Named.IndexDecl VarLabel header.names arity (sort slot) (cube slot))) :=
        match indices (.inr slot) with
        | none => some none
        | some ix => (ix.lower header sortEq (arity := arity) (sort slot) (cube slot)).map some
      have read (slot : I) : (attempt slot).isSome := ready (.inr slot)
      let entries := fun slot => (attempt slot).get (read slot)
      have each : ∀ slot, attempt slot = some (entries slot) := fun slot => (Option.some_get (read slot)).symm
      rw [lowered, Independent.Domains.lower, previous]
      dsimp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      change ((DeclarativeRaw.Named.Assembly.collect Assembly.classical attempt).bind fun next =>
        some (DeclarativeRaw.Named.Telescope.extend earlier (before.bindings variables) next)).isSome
      rw [DeclarativeRaw.Named.Assembly.collect_of_exact _ Assembly.classical_complete entries each]
      rfl

/-- The fields produced by a successful intrinsic read also pass the
ordinary named telescope's grade and observation checks. -/
theorem named_lower_of_read (sortEq : DecidableEq J.Obj) {layout : Layout.{m}} {arity : Arity J}
    (fit : Layout.Fits J layout arity) (names : PrefixNames VarLabel layout) (fields : Fields header registry fit names)
    {target : Independent.Domains (J := J) table layout}
    (found : (ofFields header registry fit names fields).lower heads = some target) :
    (Independent.Domains.lower header sortEq Assembly.classical fit target).isSome := by
  have named := named_of_slots header sortEq fit names (indexAt target) (fun slot =>
    readNamedField_of_read header registry heads sortEq (fields slot) (lower_exact header registry heads fit names fields found slot))
  exact (lowered_exact header registry heads fit names fields found).symm ▸ named

section Fresh

variable {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J} {sortEq : DecidableEq J.Obj}
  (constructor : Written SortLabel VarLabel Token PEmpty)
  (earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq)
  (fresh : Table.Checked sorts (singletonTable constructor))
  (nativeRegistry : HeadResolution.Registry (joinedHeader earlier (singletonTable constructor) fresh).interleaved)

set_option hygiene false in
local notation "FreshTable" => singletonTable constructor

set_option hygiene false in
local notation "Fit" op:arg => freshFit earlier (FreshTable) fresh op

abbrev FreshFields (op : (FreshTable).RawOperation) :=
  Fields (joinedHeader earlier (FreshTable) fresh) nativeRegistry (Fit op) (operationNames (FreshTable) op)

/-- Build a generated constructor's argument domains at each of its
actual selected external branches. -/
def freshArguments (fields : ∀ op, FreshFields constructor earlier fresh nativeRegistry op)
    (op : (FreshTable).RawOperation) :
    Domains (joinedHeader earlier (FreshTable) fresh) nativeRegistry (Fit op) :=
  ofFields (joinedHeader earlier (FreshTable) fresh) nativeRegistry (Fit op) (operationNames (FreshTable) op) (fields op)

def unrestrictedArguments :=
  freshArguments constructor earlier fresh nativeRegistry (fun _ _ => none)

theorem unrestrictedArguments_lower (heads : HeadNames (joinedHeader earlier (FreshTable) fresh) nativeRegistry)
    (op : (FreshTable).RawOperation) :
    (unrestrictedArguments constructor earlier fresh nativeRegistry op).lower heads =
      some (lowered (operationNames (FreshTable) op) (fun _ => none)) :=
  lower_replay (joinedHeader earlier (FreshTable) fresh) nativeRegistry heads (Fit op)
    (operationNames (FreshTable) op) (fun _ => none) (fun _ => none) (fun _ => rfl)

end Fresh

end
end NatCubical.Glue.Sections.SignatureGeneratedClauseDomains

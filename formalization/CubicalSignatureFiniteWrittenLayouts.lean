import CubicalSignatureFiniteRawScope

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ConstructorOperands.Layout

universe m

private def transfer {A B : Type m} (initial : Layout A)
    (forward : A → B) (backward : B → A)
    (fromTo : ∀ a, backward (forward a) = a) (toFrom : ∀ b, forward (backward b) = b) : Layout B where
  size := initial.size
  slot i := forward (initial.slot i)
  number b := initial.number (backward b)
  slot_number b := (congrArg forward (initial.slot_number (backward b))).trans (toFrom b)
  number_slot i := (congrArg initial.number (fromTo (initial.slot i))).trans (initial.number_slot i)

private def split {n : Nat} {F : Fin (n+1) → Type m} :
    ((i : Fin (n+1)) × F i) → F 0 ⊕ ((i : Fin n) × F i.succ)
  | ⟨i, value⟩ =>
    Fin.cases (motive := fun j => F j → F 0 ⊕ ((k : Fin n) × F k.succ))
      Sum.inl (fun j input => .inr ⟨j, input⟩) i value

private def combine {n : Nat} {F : Fin (n+1) → Type m} :
    F 0 ⊕ ((i : Fin n) × F i.succ) → ((i : Fin (n+1)) × F i)
  | .inl value => ⟨0, value⟩
  | .inr ⟨i, value⟩ => ⟨i.succ, value⟩

private theorem split_combine {n : Nat} {F : Fin (n+1) → Type m}
    (input : F 0 ⊕ ((i : Fin n) × F i.succ)) : split (combine input) = input := by
  rcases input with input | ⟨i, value⟩ <;> rfl

private theorem combine_split {n : Nat} {F : Fin (n+1) → Type m}
    (input : (i : Fin (n+1)) × F i) : combine (split input) = input := by
  rcases input with ⟨i, data⟩
  exact Fin.cases (motive := fun j => ∀ value : F j, combine (split ⟨j, value⟩) = ⟨j, value⟩)
    (fun _ => rfl) (fun _ _ => rfl) i data

private def ordinalSum : (n : Nat) → {F : Fin n → Type m} → (∀ i, Layout (F i)) → Layout ((i : Fin n) × F i)
  | 0, _, _ => {
    size := 0
    slot i := i.elim0
    number value := value.1
    slot_number value := value.1.elim0
    number_slot i := i.elim0 }
  | n+1, _, each =>
    transfer ((each 0).merge (ordinalSum n (fun i => each i.succ))) combine split split_combine combine_split

/-- Traverse dependent finite blocks in the order of the outer
    layout. Every fibre keeps its own enumeration and cardinality. -/
def dependentSum {A : Type m} {F : A → Type m} (outer : Layout A) (each : ∀ a, Layout (F a)) :
    Layout ((a : A) × F a) :=
  let flatten : ((i : Fin outer.size) × F (outer.slot i)) → ((a : A) × F a) :=
    fun ⟨i, value⟩ => ⟨outer.slot i, value⟩
  let pick : ((a : A) × F a) → ((i : Fin outer.size) × F (outer.slot i)) :=
    fun ⟨a, value⟩ => ⟨outer.number a, (outer.slot_number a).symm ▸ value⟩
  let transported {a b : A} (same : a = b) (value : F a) : HEq (same ▸ value : F b) value := by
    cases same
    rfl
  transfer (ordinalSum outer.size (fun i => each (outer.slot i))) flatten pick
    (fun ⟨i, value⟩ => Sigma.ext (outer.number_slot i) (transported (outer.slot_number (outer.slot i)).symm value))
    (fun ⟨a, value⟩ => Sigma.ext (outer.slot_number a) (transported (outer.slot_number a).symm value))

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ConstructorOperands.Layout

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.FiniteRawScope

open Signature LedgerIteration AppendConstruction
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open FiniteNamedCompiler (Cover)
open AdaptiveGuards (ArityLayout)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}}
  {SortLabel VarLabel Token Root Label : Type m}
  {sorts : Names SortLabel J.Obj} {table : Table SortLabel VarLabel Token Root Label}

/-- Finite layouts of the actual written tag families. Large
    external choices and retained slots are distinguished by their
    corresponding constructor in the written declaration itself. -/
inductive BinderLayouts : ∀ {Scope : Type m}, Written SortLabel VarLabel Token Scope → Type (m+1) where
  | result {Scope : Type m} {names : Names VarLabel Scope} {shape} : BinderLayouts (.result names shape)
  | product {Scope I : Type m} {names : Names VarLabel Scope} {fields}
      {body : Written SortLabel VarLabel Token (Scope ⊕ I)} :
      ConstructorOperands.Layout I → BinderLayouts body → BinderLayouts (.product I names fields body)
  | external {Scope I : Type m} {names : Names Token I} {branches : I → Written SortLabel VarLabel Token Scope} :
      ConstructorOperands.Layout I → (∀ i, BinderLayouts (branches i)) → BinderLayouts (.external I names branches)

namespace BinderLayouts

def covers : ∀ {Scope : Type m} {raw : Written SortLabel VarLabel Token Scope}, BinderLayouts raw → BinderCovers raw
  | _, _, .result => .result
  | _, _, .product positions tail => .product (ArityLayout.cover positions) tail.covers
  | _, _, .external positions branches => .external (ArityLayout.cover positions) (fun i => (branches i).covers)

def choices : ∀ {Scope : Type m} {raw : Written SortLabel VarLabel Token Scope},
    BinderLayouts raw → ConstructorOperands.Layout raw.Choice
  | _, _, .result => ConstructorOperands.Layout.unit
  | _, _, .product _ tail => tail.choices
  | _, _, .external tags branches => tags.dependentSum (fun tag => (branches tag).choices)

def instances {Scope : Type m} {raw : Written SortLabel VarLabel Token Scope} {prior : Arity J}
    {decl : Telescope J prior} {reader : ExternalReader Token decl}
    (written : BinderLayouts raw) (aligned : Alignment raw decl reader) : ConstructorOperands.Layout decl.Instance :=
  ConstructorOperands.Layout.transfer written.choices aligned.encode aligned.decode aligned.decode_encode aligned.encode_decode

/-- Follow the selected external branch and accumulate the actual
    retained argument layouts, using the published alignment. -/
def inputs : ∀ {Scope : Type m} {raw : Written SortLabel VarLabel Token Scope} {prior : Arity J}
    {decl : Telescope J prior} {reader : ExternalReader Token decl},
    BinderLayouts raw → Alignment raw decl reader → ArityLayout prior → (tag : decl.Instance) → ArityLayout (decl.head tag).inputs
  | _, _, _, _, _, .result, .result, earlier, _ => earlier
  | _, _, _, _, _, .product positions tail, .product aligned, earlier, tag =>
    tail.inputs aligned (.extend earlier positions) tag
  | _, _, _, _, _, .external _ branches, .external aligned, earlier, tag =>
    (branches tag.1).inputs (aligned tag.1) earlier tag.2

end BinderLayouts

/-- Finite data indexed only by the original written syntax. Law
    covers are at the original assigned raw addresses. -/
structure WrittenLayouts (body : Body (J := J) table) where
  roots : ConstructorOperands.Layout Root
  binders : ∀ root, BinderLayouts (table.declare root)
  indices : Cover ((i : J.Obj) × (d : Nat) × body.IndexLaw i d)
  cells : Cover body.Identity

namespace WrittenLayouts

variable {body : Body (J := J) table} (written : WrittenLayouts body)

def read (sorts : Names SortLabel J.Obj) : Option (ReadHeader sorts table) :=
  readHeader sorts (ArityLayout.cover written.roots) (fun root => (written.binders root).covers)

theorem read_exact (sorts : Names SortLabel J.Obj) :
    (written.read sorts).map ReadHeader.checked = Table.check sorts table Assembly.classical :=
  readHeader_exact sorts _ _

/-- Derive the finite layout for every resolved operation and its
    actual dependent slots, including branch-dependent arities. -/
def resolved (header : ReadHeader sorts table) : Layouts header.checked body where
  operations :=
    let signature := header.checked.interleaved
    let direct : ConstructorOperands.Layout signature.Operation :=
      written.roots.dependentSum fun root => (written.binders root).instances (header.aligned.alignment root)
    ConstructorOperands.Layout.transfer direct signature.encode signature.decode
      signature.decode_encode signature.encode_decode
  profiles op :=
    let signature := header.checked.interleaved
    let picked := signature.decode op
    let layout := (written.binders picked.1).inputs (header.aligned.alignment picked.1) .empty picked.2
    let equal := (signature.head_lower picked).symm.trans
      (congrArg header.checked.signature.head (signature.encode_decode op))
    (congrArg Head.inputs equal) ▸ layout
  indices := written.indices
  cells := written.cells

def scope (sorts : Names SortLabel J.Obj) (sortEq : DecidableEq J.Obj) :
    Option ((header : Table.Checked sorts table) × AlignedHeader.CoveredRun header body sortEq) :=
  (written.read sorts).bind fun header =>
    (header.aligned.scope sortEq (written.resolved header)).map fun scopedBody => ⟨header.checked, scopedBody⟩

/-- Every original accepted header and named scope are recovered
    exactly by the finite source reader, before testing adaptive guards. -/
theorem scope_complete (sorts : Names SortLabel J.Obj) (sortEq : DecidableEq J.Obj)
    {header : Table.Checked sorts table}
    (actual : RawPrefixRecovery.ScopedDependencyAssembly.FiniteCompilation.ScopedRun header body sortEq) :
    ∃ recovered, written.scope sorts sortEq = some ⟨header, recovered⟩ ∧ recovered.run = actual := by
  have found := (written.read_exact sorts).trans
    (Table.check_replay sorts table Assembly.classical Assembly.classical_complete header)
  obtain ⟨resolved, read, same⟩ := Option.map_eq_some_iff.mp found
  subst header
  obtain ⟨recovered, scopedBody, agrees⟩ := resolved.aligned.scope_complete sortEq (written.resolved resolved) actual
  exact ⟨recovered, by simp only [WrittenLayouts.scope, read, Option.bind_some, scopedBody, Option.map_some], agrees⟩

/-- Finite raw adaptive compilation, with no layout supplied for its
    subsequently resolved headers or typed operands. -/
def compile (C : DiagramChain.{m,m,m,m} S J) (sorts : Names SortLabel J.Obj) (sortEq : DecidableEq J.Obj)
    (arrows : ∀ i k, DecidableEq (J.Hom i k)) :
    Option (AdaptiveSequential.Compiled C sorts sortEq body) :=
  (written.read sorts).bind fun header =>
    FiniteRawScope.compile C arrows header.aligned (written.resolved header)

theorem compile_exact (C : DiagramChain.{m,m,m,m} S J) (sorts : Names SortLabel J.Obj)
    (sortEq : DecidableEq J.Obj) (arrows : ∀ i k, DecidableEq (J.Hom i k)) :
    written.compile C sorts sortEq arrows = AdaptiveSequential.check body C sorts sortEq := by
  unfold compile
  cases result : written.read sorts with
  | none =>
    have same := written.read_exact sorts
    rw [result] at same
    change none = Table.check sorts table Assembly.classical at same
    unfold AdaptiveSequential.check
    rw [← same]
    rfl
  | some accepted =>
    exact FiniteRawScope.compile_exact C arrows accepted.aligned (written.resolved accepted)

end WrittenLayouts

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.FiniteRawScope

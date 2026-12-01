import CubicalSignatureRawAddresses

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent

open BoundSides (CubeSub)
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root RootLabel : Type m}
  {table : Table SortLabel VarLabel Token Root RootLabel}

local notation "Name" => Table.HeadName (RootLabel := RootLabel) (Token := Token)

/-- Argument addresses refer to the written product spine of the raw
    branch. The body need not mention any generated signature. -/
inductive Term (table : Table SortLabel VarLabel Token Root RootLabel) : Type (m+1) where
  | var (name : VarLabel)
  | restrict (d e : Nat) (face : CubeSub d e) (body : Term table)
  | project (i k : J.Obj) (arrow : J.Hom i k) (body : Term table)
  | call (label : Name)
      (args : ∀ ref : table.RawReference label, (table.rawLayout ref.val).Slot → Term table)


variable {sortNames : Names SortLabel J.Obj} (header : Table.Checked sortNames table)

namespace Term

noncomputable def lower : Term (J := J) table → DeclarativeRaw.Named.Raw VarLabel header.names
  | .var name => .var name
  | .restrict d e face body => .restrict d e face (lower body)
  | .project i k arrow body => .project i k arrow (lower body)
  | .call name args => .call name fun ref slot =>
    lower (args (header.rawReference ref) ((header.inputFit ref.val).decode slot))
termination_by structural raw => raw

/-- At every actual slot the lowered body is the lowering of the
    corresponding independently supplied raw argument. -/
theorem call_argument {name : Name}
    (args : ∀ ref : table.RawReference name, (table.rawLayout ref.val).Slot → Term (J := J) table)
    (ref : header.names.Reference name) (slot : (table.rawLayout (header.rawOperation ref.val)).Slot) :
    lower header (args (header.rawReference ref) ((header.inputFit ref.val).decode ((header.inputFit ref.val).encode slot))) =
      lower header (args (header.rawReference ref) slot) :=
  congrArg (fun address => lower header (args (header.rawReference ref) address))
    ((header.inputFit ref.val).decode_encode slot)

end Term

/-- A written observation has a specified target and explicit source
    indices. Compatibility with the generated source profile is checked. -/
structure Observation (J : SortCategory.{m,m}) (target : J.Obj) (cube : Nat) where
  origin : J.Obj
  degree : Nat
  project : J.Hom origin target
  restrict : CubeSub degree cube

namespace Observation

variable {target cube} (written : Observation J target cube)

structure Checked (origin : J.Obj) (degree : Nat) : Type where
  originEq : written.origin = origin
  degreeEq : written.degree = degree

def check (sortEq : DecidableEq J.Obj) (origin : J.Obj) (degree : Nat) : Option (written.Checked origin degree) :=
  letI := sortEq
  if i : written.origin = origin then
    if d : written.degree = degree then some ⟨i, d⟩ else none
  else none

theorem check_replay (sortEq : DecidableEq J.Obj) {origin degree} (read : written.Checked origin degree) :
    written.check sortEq origin degree = some read := by
  unfold check
  rw [dite_eq_left read.originEq, dite_eq_left read.degreeEq]

theorem check_iff (sortEq : DecidableEq J.Obj) (origin : J.Obj) (degree : Nat) :
    (written.check sortEq origin degree).isSome ↔ written.origin = origin ∧ written.degree = degree := by
  constructor
  · intro good
    let read := (written.check sortEq origin degree).get good
    exact ⟨read.originEq, read.degreeEq⟩
  · rintro ⟨projection, restriction⟩
    exact Option.isSome_of_eq_some (written.check_replay sortEq ⟨projection, restriction⟩)

namespace Checked

variable {written} {origin degree} (read : written.Checked origin degree)

def project : J.Hom origin target := read.originEq ▸ written.project

def restrict : CubeSub degree cube := read.degreeEq ▸ written.restrict

end Checked

end Observation

structure Index (table : Table SortLabel VarLabel Token Root RootLabel) where
  parent : J.Obj
  dimension : Nat
  observe : Observation J parent dimension
  expected : Term (J := J) table

inductive Domains (table : Table SortLabel VarLabel Token Root RootLabel) : Layout.{m} → Type (m+1) where
  | empty : Domains table .empty
  | extend {layout : Layout.{m}} {I : Type m} (earlier : Domains table layout)
      (names : Names VarLabel layout.Slot) (fields : I → Option (Index (J := J) table)) :
      Domains table (.extend layout I)

variable (sortEq : DecidableEq J.Obj) (solver : Assembly.{m})

namespace Index

noncomputable def lower {arity : Arity J} (sort : J.Obj) (cube : Nat) (index : Index (J := J) table) :
    Option (DeclarativeRaw.Named.IndexDecl VarLabel header.names arity sort cube) :=
  (index.observe.check sortEq sort cube).map fun read =>
    ⟨index.parent, index.dimension, read.project, read.restrict, index.expected.lower header⟩

end Index

namespace Domains

noncomputable def lower : ∀ {layout : Layout.{m}} {arity : Arity J},
    Layout.Fits J layout arity → Domains (J := J) table layout →
      Option (DeclarativeRaw.Named.Telescope VarLabel header.names arity)
  | _, _, .empty, .empty => some .empty
  | _, _, .extend (sort := sort) (cube := cube) fits, .extend before names fields => do
    let prior ← lower fits before
    let collected ← DeclarativeRaw.Named.Assembly.collect solver (fun slot =>
      match fields slot with
      | none => some (none : Option (DeclarativeRaw.Named.IndexDecl VarLabel header.names _ (sort slot) (cube slot)))
      | some index => (index.lower header sortEq (sort slot) (cube slot)).map some)
    pure (.extend prior (fits.bindings names) collected)

end Domains

structure Equation (table : Table SortLabel VarLabel Token Root RootLabel) (i : J.Obj) (d : Nat) where
  subject : Name
  observe : Observation J i d
  names : ∀ ref : table.RawReference subject, Names VarLabel (table.rawLayout ref.val).Slot
  rhs : table.RawReference subject → Term (J := J) table

namespace Equation

variable {i : J.Obj} {d : Nat} (source : Equation table i d)

private theorem same_subject (first next : header.names.Reference source.subject) : first.val = next.val :=
  Option.some.inj (((header.names.exact _ _).mpr first.property).symm.trans
    ((header.names.exact _ _).mpr next.property))

noncomputable def lower : Option (DeclarativeRaw.Named.Equation VarLabel header.names i d) :=
  match header.names.read source.subject with
  | none => none
  | some selected =>
    (source.observe.check sortEq (header.signature.head selected.val).sort (header.signature.head selected.val).cube).map
      fun read => {
        subject := source.subject
        face := fun ref => congrArg (fun op => (header.signature.head op).cube)
          (source.same_subject header selected ref) ▸ read.restrict
        arrow := fun ref => congrArg (fun op => (header.signature.head op).sort)
          (source.same_subject header selected ref) ▸ read.project
        names := fun ref => (header.inputFit ref.val).bindings (source.names (header.rawReference ref))
        rhs := fun ref => (source.rhs (header.rawReference ref)).lower header }

end Equation

structure Cell (table : Table SortLabel VarLabel Token Root RootLabel) where
  subject : Name
  dimension : Nat
  names : ∀ ref : table.RawReference subject, Names VarLabel (table.rawLayout ref.val).Slot
  endpoint : table.RawReference subject → Bool → Term (J := J) table

namespace Cell

noncomputable def lower (written : Cell (J := J) table) :
    DeclarativeRaw.Named.Cell VarLabel header.names written.dimension where
  subject := written.subject
  names ref := (header.inputFit ref.val).bindings (written.names (header.rawReference ref))
  endpoint ref side := (written.endpoint (header.rawReference ref) side).lower header

end Cell

/-- This source body is written once, before profile compilation. Its
    domains and laws refer only to written declarations and host names. -/
structure Body (table : Table SortLabel VarLabel Token Root RootLabel) where
  arguments : ∀ op : table.RawOperation, Domains (J := J) table (table.rawLayout op)
  IndexLaw : J.Obj → Nat → Type m
  index : ∀ {i d}, IndexLaw i d → Equation table i d
  Identity : Type m
  identity : Identity → Cell (J := J) table

namespace Body

variable (body : Body (J := J) table)

noncomputable def lower : Option (DeclarativeRaw.Named.Source VarLabel header.names) := do
  let domains ← DeclarativeRaw.Named.Assembly.collect solver fun op : header.signature.Operation =>
    Domains.lower header sortEq solver (header.inputFit op) (body.arguments (header.rawOperation op))
  let laws ← DeclarativeRaw.Named.Assembly.collect solver fun
    (a : (i : J.Obj) × (d : Nat) × body.IndexLaw i d) => (body.index a.2.2).lower header sortEq
  pure {
    arguments := domains
    IndexLaw := body.IndexLaw
    index := fun {i d} name => laws ⟨i,d,name⟩
    Identity := body.Identity
    dimension := fun name => (body.identity name).dimension
    identity := fun name => (body.identity name).lower header }

end Body

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent

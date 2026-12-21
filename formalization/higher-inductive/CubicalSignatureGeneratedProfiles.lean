import CubicalSignatureRawAddresses

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.GeneratedProfiles

open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)

universe m v

variable {J : SortCategory.{m,m}} {SortLabel VarLabel Token Scope : Type m} {Boundary : Type v}

/-- A decoded code names a declared sort, or uses the profile of an
    earlier retained argument. -/
inductive CodeRef (SortLabel VarLabel : Type m) where
  | sort (name : SortLabel)
  | argument (name : VarLabel)

/-- Every identity layer keeps its two original boundary expressions.
    Neither the grade nor the generated declaration uses a model. -/
inductive CellType (SortLabel VarLabel : Type m) (Boundary : Type v) where
  | decode (code : CodeRef SortLabel VarLabel)
  | identity (base : CellType SortLabel VarLabel Boundary) (first next : Boundary)

namespace CellType

def identityDepth : CellType SortLabel VarLabel Boundary → Nat
  | .decode _ => 0
  | .identity base _ _ => base.identityDepth + 1

def code : CellType SortLabel VarLabel Boundary → CodeRef SortLabel VarLabel
  | .decode name => name
  | .identity base _ _ => base.code

/-- The outermost boundary pair comes first, with the source and target
    in their original order. -/
def boundaries : CellType SortLabel VarLabel Boundary → List (Boundary × Boundary)
  | .decode _ => []
  | .identity base first next => (first, next) :: base.boundaries

theorem boundaries_length (source : CellType SortLabel VarLabel Boundary) :
    source.boundaries.length = source.identityDepth := by
  induction source with
  | decode => rfl
  | identity _ _ _ ih => simp only [boundaries, identityDepth, List.length_cons, ih]

/-- Read either sign of any written identity layer, starting at the outside. -/
def endpointAt (source : CellType SortLabel VarLabel Boundary) (layer : Fin source.identityDepth)
    (side : Bool) : Boundary :=
  let pair := source.boundaries[layer.val]'(source.boundaries_length.symm ▸ layer.isLt)
  if side then pair.2 else pair.1

@[simp] theorem endpointAt_outer (base : CellType SortLabel VarLabel Boundary) (first next : Boundary) (side : Bool) :
    (CellType.identity base first next).endpointAt ⟨0, Nat.zero_lt_succ _⟩ side =
      if side then next else first := rfl

private def bump : Shape SortLabel VarLabel → Shape SortLabel VarLabel
  | .literal name cube => .literal name (cube + 1)
  | .fromArgument name extra => .fromArgument name (extra + 1)

def shape : CellType SortLabel VarLabel Boundary → Shape SortLabel VarLabel
  | .decode (.sort name) => .literal name 0
  | .decode (.argument name) => .fromArgument name 0
  | .identity base _ _ => bump base.shape

variable (sorts : Names SortLabel J.Obj) (names : Names VarLabel Scope) (prior : Prefix J Scope)

/-- Formation of a symbolic profile uses only name resolution and the
    earlier telescope. Boundary expressions are retained for the guard pass. -/
inductive Reads : CellType SortLabel VarLabel Boundary → J.Obj × Nat → Prop where
  | sort {name sort} : sorts.denotes name sort → Reads (.decode (.sort name)) (sort, 0)
  | argument {name position} : names.denotes name position → Reads (.decode (.argument name))
      (prior.arity.scope.sort (prior.position position), prior.arity.scope.cube (prior.position position))
  | identity {base first next sort cube} : Reads base (sort, cube) → Reads (.identity base first next) (sort, cube + 1)

private theorem bump_reads (shape : Shape SortLabel VarLabel) (profile : J.Obj × Nat) :
    (bump shape).Reads sorts names prior profile ↔
      ∃ base : J.Obj × Nat, shape.Reads sorts names prior base ∧ (base.1, base.2 + 1) = profile := by
  cases shape with
  | literal name cube =>
    constructor
    · intro read
      cases read with
      | literal named => exact ⟨(_, _), .literal named, rfl⟩
    · rintro ⟨base, read, rfl⟩
      cases read with
      | literal named => exact .literal named
  | fromArgument name extra =>
    constructor
    · intro read
      cases read with
      | fromArgument named => exact ⟨(_, _), .fromArgument named, rfl⟩
    · rintro ⟨base, read, rfl⟩
      cases read with
      | fromArgument named => exact .fromArgument named

theorem shape_iff (source : CellType SortLabel VarLabel Boundary) (profile : J.Obj × Nat) :
    source.shape.Reads sorts names prior profile ↔ source.Reads sorts names prior profile := by
  induction source generalizing profile with
  | decode code =>
    cases code <;> constructor <;> intro read <;> cases read
    · exact .sort ‹_›
    · exact .literal ‹_›
    · exact .argument ‹_›
    · exact .fromArgument ‹_›
  | identity base first next ih =>
    rw [shape, bump_reads]
    constructor
    · rintro ⟨⟨sort, cube⟩, read, rfl⟩
      exact .identity ((ih _).mp read)
    · intro read
      cases read with
      | identity child => exact ⟨(_, _), (ih _).mpr child, rfl⟩

/-- A profile inherits the base sort and adds one dimension for every
    syntactically present identity layer. -/
theorem identity_grade {source : CellType SortLabel VarLabel Boundary} {profile : J.Obj × Nat}
    (read : source.Reads sorts names prior profile) :
    ∃ depth, (CellType.decode source.code : CellType SortLabel VarLabel Boundary).Reads sorts names prior (profile.1, depth) ∧
      profile.2 = depth + source.identityDepth := by
  induction read with
  | sort named => exact ⟨0, .sort named, rfl⟩
  | argument named => exact ⟨_, .argument named, rfl⟩
  | identity _ ih =>
    obtain ⟨depth, named, dimension⟩ := ih
    exact ⟨depth, named, congrArg (· + 1) dimension⟩

theorem named_sort_grade {source : CellType SortLabel VarLabel Boundary} {profile : J.Obj × Nat}
    {name : SortLabel} (base : source.code = .sort name) (read : source.Reads sorts names prior profile) :
    sorts.denotes name profile.1 ∧ profile.2 = source.identityDepth := by
  obtain ⟨depth, named, dimension⟩ := identity_grade sorts names prior read
  rw [base] at named
  cases named with
  | sort denotes => exact ⟨denotes, dimension.trans (Nat.zero_add _)⟩

end CellType

/-- The grammar distinguishes retained products from external choices.
    Field and result profiles may refer to the actual earlier positions. -/
inductive ConstructorType (SortLabel VarLabel Token : Type m) (Boundary : Type v) : Type m → Type (max (m + 1) v) where
  | result {Scope : Type m} (names : Names VarLabel Scope) (type : CellType SortLabel VarLabel Boundary) :
      ConstructorType SortLabel VarLabel Token Boundary Scope
  | product {Scope : Type m} (Index : Type m) (names : Names VarLabel Scope)
      (fields : Index → CellType SortLabel VarLabel Boundary)
      (body : ConstructorType SortLabel VarLabel Token Boundary (Scope ⊕ Index)) :
      ConstructorType SortLabel VarLabel Token Boundary Scope
  | external {Scope : Type m} (Index : Type m) (names : Names Token Index)
      (branches : Index → ConstructorType SortLabel VarLabel Token Boundary Scope) :
      ConstructorType SortLabel VarLabel Token Boundary Scope

namespace ConstructorType

def generate : ∀ {Scope : Type m}, ConstructorType SortLabel VarLabel Token Boundary Scope → Written SortLabel VarLabel Token Scope
  | _, .result names type => .result names type.shape
  | _, .product I names fields body => .product I names (fun i => (fields i).shape) body.generate
  | _, .external I names branches => .external I names (fun i => (branches i).generate)

/-- Read the original type at exactly the branch selected by the
    generated raw declaration. Retained products consume no tags. -/
def resultAt : ∀ {Scope : Type m} (source : ConstructorType SortLabel VarLabel Token Boundary Scope),
    source.generate.Choice → CellType SortLabel VarLabel Boundary
  | _, .result _ type, _ => type
  | _, .product _ _ _ body, choice => body.resultAt choice
  | _, .external _ _ branches, choice => (branches choice.1).resultAt choice.2

variable (sorts : Names SortLabel J.Obj)

inductive Reads :
    ∀ {Scope : Type m}, ConstructorType SortLabel VarLabel Token Boundary Scope → (prior : Prefix J Scope) →
      (declaration : Telescope J prior.arity) → ExternalReader Token declaration → Prop where
  | result {Scope : Type m} {names : Names VarLabel Scope} {type : CellType SortLabel VarLabel Boundary}
      {prior : Prefix J Scope} {profile : J.Obj × Nat} :
      type.Reads sorts names prior profile → Reads (.result names type) prior (.result profile.1 profile.2) .result
  | product {Scope I : Type m} {names : Names VarLabel Scope} {fields : I → CellType SortLabel VarLabel Boundary}
      {body : ConstructorType SortLabel VarLabel Token Boundary (Scope ⊕ I)} {prior : Prefix J Scope}
      {profiles : I → J.Obj × Nat} {tail : Telescope J (prior.extend profiles).arity} {reader : ExternalReader Token tail} :
      (∀ i, (fields i).Reads sorts names prior (profiles i)) → Reads body (prior.extend profiles) tail reader →
        Reads (.product I names fields body) prior
          (.smallProduct I (fun i => (profiles i).1) (fun i => (profiles i).2) tail) (.product reader)
  | external {Scope I : Type m} {names : Names Token I}
      {branches : I → ConstructorType SortLabel VarLabel Token Boundary Scope} {prior : Prefix J Scope}
      {declarations : I → Telescope J prior.arity} {readers : ∀ i, ExternalReader Token (declarations i)} :
      (∀ i, Reads (branches i) prior (declarations i) (readers i)) →
        Reads (.external I names branches) prior (.external I declarations) (.external names readers)

theorem Reads.generated {source : ConstructorType SortLabel VarLabel Token Boundary Scope}
    {prior : Prefix J Scope} {declaration : Telescope J prior.arity} {reader : ExternalReader Token declaration}
    (read : Reads sorts source prior declaration reader) : Written.Reads sorts source.generate prior declaration reader := by
  induction read with
  | result named => exact .result ((CellType.shape_iff ..).mpr named)
  | product fields _ ih => exact .product (fun i => (CellType.shape_iff ..).mpr (fields i)) ih
  | external _ ih => exact .external ih

theorem generate_iff {source : ConstructorType SortLabel VarLabel Token Boundary Scope}
    {prior : Prefix J Scope} {declaration : Telescope J prior.arity} {reader : ExternalReader Token declaration} :
    Written.Reads sorts source.generate prior declaration reader ↔ Reads sorts source prior declaration reader := by
  refine ⟨?_, Reads.generated sorts⟩
  induction source with
  | result names type =>
    intro read
    cases read with
    | result named => exact .result ((CellType.shape_iff ..).mp named)
  | product I names fields body ih =>
    intro read
    cases read with
    | product named tail => exact .product (fun i => (CellType.shape_iff ..).mp (named i)) (ih tail)
  | external I names branches ih =>
    intro read
    cases read with
    | external read => exact .external (fun i => ih i (read i))

theorem Reads.result_at {source : ConstructorType SortLabel VarLabel Token Boundary Scope}
    {prior : Prefix J Scope} {declaration : Telescope J prior.arity} {reader : ExternalReader Token declaration}
    (read : Reads sorts source prior declaration reader) :
    ∀ (alignment : Alignment source.generate declaration reader) (selected : declaration.Instance),
      ∃ (scope : Type m) (names : Names VarLabel scope) (site : Prefix J scope),
        site.arity = (declaration.head selected).inputs ∧
        (source.resultAt (alignment.decode selected)).Reads sorts names site
          ((declaration.head selected).sort, (declaration.head selected).cube) := by
  induction read with
  | result named =>
    intro alignment selected
    cases alignment
    exact ⟨_, _, _, rfl, named⟩
  | product _ _ ih =>
    intro alignment selected
    cases alignment with
    | product next => exact ih next selected
  | external _ ih =>
    intro alignment selected
    cases alignment with
    | external branches => exact ih selected.1 (branches selected.1) selected.2

end ConstructorType

/-- The host interprets the declared universe names as sorts in a fixed
    sort category. This reading is independent of any algebra or rows. -/
structure UniverseDeclarations (SortLabel SortRoot : Type m) (J : SortCategory.{m,m}) where
  declared : Names SortLabel SortRoot
  interpret : SortRoot → J.Obj

namespace UniverseDeclarations

variable {SortRoot : Type m} (source : UniverseDeclarations SortLabel SortRoot J)

def names : Names SortLabel J.Obj where
  lookup name := (source.declared.lookup name).map source.interpret
  denotes name sort := ∃ root, source.declared.denotes name root ∧ source.interpret root = sort
  exact name sort := by
    rw [Option.map_eq_some_iff]
    exact ⟨fun ⟨root, read, same⟩ => ⟨root, (source.declared.exact _ _).mp read, same⟩,
      fun ⟨root, named, same⟩ => ⟨root, (source.declared.exact _ _).mpr named, same⟩⟩

end UniverseDeclarations

structure ConstructorTable (SortLabel VarLabel Token Root RootLabel : Type m) (Boundary : Type v) where
  names : Names RootLabel Root
  declare : Root → ConstructorType SortLabel VarLabel Token Boundary PEmpty

namespace ConstructorTable

variable {Root RootLabel : Type m} (source : ConstructorTable SortLabel VarLabel Token Root RootLabel Boundary)

def table : Table SortLabel VarLabel Token Root RootLabel :=
  ⟨source.names, fun root => (source.declare root).generate⟩

def resultAt (operation : source.table.RawOperation) : CellType SortLabel VarLabel Boundary :=
  (source.declare operation.1).resultAt operation.2

theorem check_iff (sorts : Names SortLabel J.Obj) (solver : Assembly.{m}) (complete : solver.Complete) :
    (Table.check sorts source.table solver).isSome ↔
      ∀ root, ∃ declaration, ∃ reader, (source.declare root).Reads sorts (Prefix.empty J) declaration reader := by
  rw [Table.check_iff sorts source.table solver complete]
  exact ⟨fun checked root => by
    obtain ⟨declaration, reader, read⟩ := checked root
    exact ⟨declaration, reader, (ConstructorType.generate_iff sorts).mp read⟩,
    fun derived root => by
      obtain ⟨declaration, reader, read⟩ := derived root
      exact ⟨declaration, reader, read.generated sorts⟩⟩

/-- The sort, cube dimension and full retained arity of a checked operation
    are determined by the original declaration at its actual raw address. -/
theorem checked_result {sorts : Names SortLabel J.Obj} (header : Table.Checked sorts source.table)
    (operation : header.signature.Operation) :
    ∃ (scope : Type m) (names : Names VarLabel scope) (site : Prefix J scope),
      site.arity = (header.signature.head operation).inputs ∧
      (source.resultAt (header.rawOperation operation)).Reads sorts names site
        ((header.signature.head operation).sort, (header.signature.head operation).cube) := by
  let picked := header.interleaved.decode operation
  have head : header.signature.head operation = header.interleaved.head picked :=
    (congrArg header.signature.head (header.interleaved.encode_decode operation)).symm.trans
      (header.interleaved.head_lower picked)
  rw [head]
  have declared := (ConstructorType.generate_iff sorts).mp (header.declarations picked.1).reads
  exact declared.result_at sorts (header.alignment picked.1) picked.2

end ConstructorTable

/-- A source combines symbolic universe declarations and constructor types. -/
structure Source (SortLabel VarLabel Token SortRoot Root RootLabel : Type m) (Boundary : Type v)
    (J : SortCategory.{m,m}) where
  sortDeclarations : UniverseDeclarations SortLabel SortRoot J
  constructors : ConstructorTable SortLabel VarLabel Token Root RootLabel Boundary

namespace Source

variable {SortRoot Root RootLabel : Type m}
  (source : Source SortLabel VarLabel Token SortRoot Root RootLabel Boundary J)

abbrev table := source.constructors.table

def check (solver : Assembly.{m}) : Option (Table.Checked source.sortDeclarations.names source.table) :=
  Table.check source.sortDeclarations.names source.table solver

theorem check_iff (solver : Assembly.{m}) (complete : solver.Complete) :
    (source.check solver).isSome ↔
      ∀ root, ∃ declaration, ∃ reader,
        (source.constructors.declare root).Reads source.sortDeclarations.names (Prefix.empty J) declaration reader :=
  source.constructors.check_iff source.sortDeclarations.names solver complete

end Source

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.GeneratedProfiles

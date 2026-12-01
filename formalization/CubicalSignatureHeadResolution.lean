import CubicalInterleavedDecodedConstructors

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.HeadResolution

universe m

/-- External token typing is a host judgement. This interface exposes
    exactly which external expression names which host value. -/
structure Names (A : Type m) where
  read : Nat → Option A
  denotes : Nat → A → Prop
  exact_read : ∀ token value, read token = some value ↔ denotes token value

variable {J : SortCategory.{m,m}}

/-- Each external binder has a host decoder at its actual source
    position. Small binders retain their argument slots. -/
inductive Reader : ∀ {prior : Arity J}, Telescope J prior → Type (m+1)
  | result {prior : Arity J} {sort : J.Obj} {cube : Nat} : Reader (.result (prior := prior) sort cube)
  | small {prior : Arity J} {sort : J.Obj} {cube : Nat} {next : Telescope J (prior.small sort cube)} :
      Reader next → Reader (.small sort cube next)
  | smallProduct {prior : Arity J} {index : Type m} {sort : index → J.Obj} {cube : index → Nat} {next : Telescope J (.extend prior index sort cube)} :
      Reader next → Reader (.smallProduct index sort cube next)
  | external {prior : Arity J} {index : Type m} {next : index → Telescope J prior} (resolve : Names index) :
      (∀ value, Reader (next value)) → Reader (.external index next)

namespace Reader

/-- Consume precisely the tags belonging to the selected external
    branch. Surplus tags are rejected at the actual result declaration. -/
def select : ∀ {prior : Arity J} {written : Telescope J prior}, Reader written →
    List Nat → Option written.Instance
  | _, .result _ _, .result, [] => some PUnit.unit
  | _, .result _ _, .result, _ :: _ => none
  | prior, .small sort cube branch, .small next, raw => @select (prior.small sort cube) branch next raw
  | prior, .smallProduct index sort cube branch, .smallProduct next, raw => @select (.extend prior index sort cube) branch next raw
  | _, .external _ _, .external _ _, [] => none
  | prior, .external _ branch, .external resolve next, token :: rest =>
    (resolve.read token).bind fun field => (@select prior (branch field) (next field) rest).map (Sigma.mk field)

/-- The declarative selection reads only external values at large
    binders. The type and number of later tags use the selected branch. -/
def Reads : ∀ {prior : Arity J} {written : Telescope J prior}, Reader written → List Nat → written.Instance → Prop
  | _, .result _ _, .result, raw, _ => raw = []
  | _, .small _ _ _, .small next, raw, value => Reads next raw value
  | _, .smallProduct _ _ _ _, .smallProduct next, raw, value => Reads next raw value
  | _, .external _ _, .external _ _, [], _ => False
  | _, .external _ _, .external resolve next, token :: rest, value =>
    resolve.denotes token value.1 ∧ Reads (next value.1) rest value.2

theorem select_iff {prior : Arity J} {written : Telescope J prior} (reader : Reader written) :
    ∀ raw value, reader.select raw = some value ↔ reader.Reads raw value := by
  induction reader with
  | result =>
    intro raw value
    cases value
    cases raw with
    | nil => change some PUnit.unit = some PUnit.unit ↔ ([] : List Nat) = []; simp
    | cons token rest => change (none : Option PUnit) = some PUnit.unit ↔ token :: rest = []; simp
  | small next ih =>
    intro raw value
    change next.select raw = some value ↔ next.Reads raw value
    exact ih raw value
  | smallProduct next ih =>
    intro raw value
    change next.select raw = some value ↔ next.Reads raw value
    exact ih raw value
  | external resolve next ih =>
    intro raw value
    cases raw with
    | nil =>
      change none = some value ↔ False
      simp
    | cons token rest =>
      rcases value with ⟨value, path⟩
      change (resolve.read token).bind (fun field => ((next field).select rest).map (Sigma.mk field)) =
          some (Sigma.mk value path) ↔ resolve.denotes token value ∧ Reads (next value) rest path
      rw [Option.bind_eq_some_iff]
      constructor
      · rintro ⟨field, read, chosen⟩
        obtain ⟨pathFound, reads, eq⟩ := Option.map_eq_some_iff.mp chosen
        cases eq
        exact ⟨(resolve.exact_read _ _).mp read, (ih _ _ _).mp reads⟩
      · rintro ⟨named, valid⟩
        exact ⟨value, (resolve.exact_read _ _).mpr named, Option.map_eq_some_iff.mpr
          ⟨path, (ih _ _ _).mpr valid, rfl⟩⟩

theorem rejects_iff {prior : Arity J} {written : Telescope J prior} (reader : Reader written) (raw : List Nat) :
    reader.select raw = none ↔ ∀ value, ¬ reader.Reads raw value := by
  constructor
  · intro refused value read
    have impossible := (reader.select_iff raw value).mpr read
    rw [refused] at impossible
    cases impossible
  · intro impossible
    cases check : reader.select raw with
    | none => rfl
    | some value => exact (impossible value ((reader.select_iff raw value).mp check)).elim

end Reader

structure Registry (signature : InterleavedSignature J) where
  constructors : Names signature.Constructor
  binders : ∀ name : signature.Constructor, Reader (signature.declare name)

namespace Registry

variable {signature : InterleavedSignature J} (registry : Registry signature)

def resolves (root : Nat) (arguments : List Nat) (operation : signature.Operation) : Prop :=
  registry.constructors.denotes root operation.1 ∧ (registry.binders operation.1).Reads arguments operation.2

def lookup (root : Nat) (arguments : List Nat) : Option signature.Operation :=
  (registry.constructors.read root).bind fun name =>
    ((registry.binders name).select arguments).map (Sigma.mk name)

theorem lookup_iff (root : Nat) (arguments : List Nat) (operation : signature.Operation) :
    registry.lookup root arguments = some operation ↔ registry.resolves root arguments operation := by
  cases operation with
  | mk name label =>
    change (registry.constructors.read root).bind
      (fun name => ((registry.binders name).select arguments).map (Sigma.mk name)) =
        some (Sigma.mk name label) ↔ _
    rw [Option.bind_eq_some_iff]
    constructor
    · rintro ⟨head, found, read⟩
      obtain ⟨instanceName, selected, same⟩ := Option.map_eq_some_iff.mp read
      cases same
      exact ⟨(registry.constructors.exact_read _ _).mp found, ((registry.binders _).select_iff _ _).mp selected⟩
    · rintro ⟨validHead, validArguments⟩
      exact ⟨name, (registry.constructors.exact_read _ _).mpr validHead, Option.map_eq_some_iff.mpr
        ⟨label, ((registry.binders name).select_iff _ _).mpr validArguments, rfl⟩⟩

/-- From raw head and external tags, return the actual generated
    operation together with its independently witnessed source lookup. -/
def check (root : Nat) (arguments : List Nat) :
    Option {operation : signature.lower.Operation // registry.resolves root arguments (signature.decode operation)} :=
  ((registry.lookup root arguments).attachWith _ (fun op => (registry.lookup_iff root arguments op).mp)).map
    fun op => ⟨signature.encode op.val, (signature.decode_encode op.val).symm ▸ op.property⟩

theorem check_rejects (root : Nat) (arguments : List Nat) :
    registry.check root arguments = none ↔ ∀ op, ¬ registry.resolves root arguments op := by
  unfold check
  rw [Option.map_eq_none_iff, Option.attachWith_eq_none_iff]
  constructor
  · intro missing operation accepted
    have found := (registry.lookup_iff root arguments operation).mpr accepted
    rw [missing] at found
    cases found
  · intro impossible
    cases found : registry.lookup root arguments with
    | none => rfl
    | some operation => exact (impossible operation ((registry.lookup_iff root arguments operation).mp found)).elim

theorem generated_profile {root : Nat} {arguments : List Nat}
    (checked : {operation : signature.lower.Operation // registry.resolves root arguments (signature.decode operation)}) :
    signature.lower.head checked.val = signature.head (signature.decode checked.val) :=
  (congrArg signature.lower.head (signature.encode_decode checked.val)).symm.trans
    (signature.head_lower (signature.decode checked.val))

end Registry

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.HeadResolution

import CubicalSignatureNamedRawTelescopes
import CubicalInterleavedDecodedConstructors

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler

open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)

universe m

variable {J : SortCategory.{m,m}} {SortLabel VarLabel Token Scope : Type m}

/-- The declared arity is synthesized from the source positions. The
    map records where each earlier source position lands. -/
structure Prefix (J : SortCategory.{m,m}) (Scope : Type m) where
  arity : Arity J
  position : Scope → arity.scope.Variable

namespace Prefix

def empty (J : SortCategory.{m,m}) : Prefix J PEmpty :=
  ⟨.empty, PEmpty.elim⟩

def extend (earlier : Prefix J Scope) {I : Type m} (fields : I → J.Obj × Nat) : Prefix J (Scope ⊕ I) where
  arity := .extend earlier.arity I (fun i => (fields i).1) (fun i => (fields i).2)
  position
    | .inl name => .inl (earlier.position name)
    | .inr name => .inr name

end Prefix

/-- A field can name a host sort or take its sort and dimension from an
    earlier retained argument, increasing the dimension by a written amount. -/
inductive Shape (SortLabel VarLabel : Type m) where
  | literal (sort : SortLabel) (cube : Nat)
  | fromArgument (name : VarLabel) (extra : Nat)

namespace Shape

variable (sorts : Names SortLabel J.Obj) (names : Names VarLabel Scope) (earlier : Prefix J Scope)

inductive Reads : Shape SortLabel VarLabel → J.Obj × Nat → Prop where
  | literal {token sort cube} : sorts.denotes token sort →
      Reads (.literal token cube) (sort, cube)
  | fromArgument {token address extra} : names.denotes token address →
      Reads (.fromArgument token extra) (earlier.arity.scope.sort (earlier.position address),
        earlier.arity.scope.cube (earlier.position address) + extra)

structure Checked (raw : Shape SortLabel VarLabel) : Type (m+1) where
  profile : J.Obj × Nat
  reads : Reads sorts names earlier raw profile

def check : (raw : Shape SortLabel VarLabel) → Option (Checked sorts names earlier raw)
  | .literal token cube =>
    match sorts.read token with
    | none => none
    | some sort => some ⟨(sort.val, cube), .literal sort.property⟩
  | .fromArgument token _extra =>
    match names.read token with
    | none => none
    | some address => some ⟨_, .fromArgument address.property⟩

theorem check_replay {raw : Shape SortLabel VarLabel} (accepted : Checked sorts names earlier raw) :
    check sorts names earlier raw = some accepted := by
  obtain ⟨profile, explained⟩ := accepted
  cases explained with
  | literal found =>
    rw [check, sorts.read_exact ⟨_, found⟩]
  | fromArgument found =>
    rw [check, names.read_exact ⟨_, found⟩]

end Shape

/-- Externally indexed branches keep their host name readings. A product
    binder retains the designated input slots rather than consuming tags. -/
inductive ExternalReader (Token : Type m) : ∀ {prior : Arity J}, Telescope J prior → Type (m+1)
  | result {prior : Arity J} {sort : J.Obj} {cube : Nat} : ExternalReader Token (.result (prior := prior) sort cube)
  | product {prior : Arity J} {I : Type m} {sort : I → J.Obj} {cube : I → Nat}
      {body : Telescope J (.extend prior I sort cube)} :
      ExternalReader Token body → ExternalReader Token (.smallProduct I sort cube body)
  | external {prior : Arity J} {I : Type m} {body : I → Telescope J prior} (names : Names Token I) :
      (∀ i, ExternalReader Token (body i)) → ExternalReader Token (.external I body)

namespace ExternalReader

def read : ∀ {prior : Arity J} {decl : Telescope J prior},
    ExternalReader Token decl → List Token → Option decl.Instance
  | _, .result _ _, .result, [] => some PUnit.unit
  | _, .result _ _, .result, _ :: _ => none
  | prior, .smallProduct index sort cube branch, .product body, tokens =>
    @read (.extend prior index sort cube) branch body tokens
  | _, .external _ _, .external _ _, [] => none
  | prior, .external _ branch, .external names body, token :: tail =>
    (names.lookup token).bind fun tag => (@read prior (branch tag) (body tag) tail).map (Sigma.mk tag)

def Reads : ∀ {prior : Arity J} {decl : Telescope J prior},
    ExternalReader Token decl → List Token → decl.Instance → Prop
  | _, .result _ _, .result, tokens, _ => tokens = []
  | _, .smallProduct _ _ _ _, .product body, tokens, slot => Reads body tokens slot
  | _, .external _ _, .external _ _, [], _ => False
  | _, .external _ _, .external names bodies, token :: tail, slot =>
    names.denotes token slot.1 ∧ Reads (bodies slot.1) tail slot.2

theorem read_iff {prior : Arity J} {decl : Telescope J prior} (reader : ExternalReader Token decl) :
    ∀ tokens slot, reader.read tokens = some slot ↔ reader.Reads tokens slot := by
  induction reader with
  | result =>
    intro tokens slot
    cases slot
    cases tokens with
    | nil => change some PUnit.unit = some PUnit.unit ↔ ([] : List Token) = []; simp
    | cons token rest => change (none : Option PUnit) = some PUnit.unit ↔ token :: rest = []; simp
  | product child ih =>
    intro tokens slot
    change child.read tokens = some slot ↔ child.Reads tokens slot
    exact ih tokens slot
  | external names bodies ih =>
    intro tokens slot
    cases tokens with
    | nil => change none = some slot ↔ False; simp
    | cons head rest =>
      rcases slot with ⟨tag, path⟩
      change (names.lookup head).bind (fun key => ((bodies key).read rest).map (Sigma.mk key)) =
        some ⟨tag, path⟩ ↔ names.denotes head tag ∧ (bodies tag).Reads rest path
      rw [Option.bind_eq_some_iff]
      constructor
      · rintro ⟨found, headRead, tailRead⟩
        obtain ⟨instanceFound, selected, equal⟩ := Option.map_eq_some_iff.mp tailRead
        cases equal
        exact ⟨(names.exact _ _).mp headRead, (ih _ _ _).mp selected⟩
      · rintro ⟨headRead, tailRead⟩
        exact ⟨tag, (names.exact _ _).mpr headRead, Option.map_eq_some_iff.mpr
          ⟨path, (ih _ _ _).mpr tailRead, rfl⟩⟩

end ExternalReader

/-- The argument shape uses the source position type alone. In
    particular, an arbitrary indexed product supplies written field
    expressions, not a preselected typed arity. -/
inductive Written (SortLabel VarLabel Token : Type m) : Type m → Type (m+1) where
  | result {Scope : Type m} (names : Names VarLabel Scope) (shape : Shape SortLabel VarLabel) :
      Written SortLabel VarLabel Token Scope
  | product {Scope : Type m} (Index : Type m) (names : Names VarLabel Scope)
      (fields : Index → Shape SortLabel VarLabel)
      (body : Written SortLabel VarLabel Token (Scope ⊕ Index)) :
      Written SortLabel VarLabel Token Scope
  | external {Scope : Type m} (Index : Type m) (names : Names Token Index)
      (branches : Index → Written SortLabel VarLabel Token Scope) :
      Written SortLabel VarLabel Token Scope

namespace Written

variable (sorts : Names SortLabel J.Obj)

inductive Reads :
    ∀ {Scope : Type m} (_raw : Written SortLabel VarLabel Token Scope) (earlier : Prefix J Scope)
      (decl : Telescope J earlier.arity), ExternalReader Token decl → Prop where
  | result {Scope : Type m} {earlier : Prefix J Scope} {names : Names VarLabel Scope}
      {shape : Shape SortLabel VarLabel} {profile : J.Obj × Nat} :
      shape.Reads sorts names earlier profile →
        Reads (.result names shape) earlier (.result profile.1 profile.2) .result
  | product {Scope : Type m} {I : Type m} {earlier : Prefix J Scope} {names : Names VarLabel Scope}
      {fields : I → Shape SortLabel VarLabel} {body : Written SortLabel VarLabel Token (Scope ⊕ I)}
      {profiles : I → J.Obj × Nat} {next : Telescope J (earlier.extend profiles).arity}
      {reader : ExternalReader Token next} :
      (∀ i, (fields i).Reads sorts names earlier (profiles i)) → Reads body (earlier.extend profiles) next reader →
        Reads (.product I names fields body) earlier
          (.smallProduct I (fun i => (profiles i).1) (fun i => (profiles i).2) next) (.product reader)
  | external {Scope : Type m} {I : Type m} {earlier : Prefix J Scope} {names : Names Token I}
      {branches : I → Written SortLabel VarLabel Token Scope} {decl : I → Telescope J earlier.arity}
      {readers : ∀ i, ExternalReader Token (decl i)} :
      (∀ i, Reads (branches i) earlier (decl i) (readers i)) →
        Reads (.external I names branches) earlier (.external I decl) (.external names readers)

structure Checked {Scope : Type m} (raw : Written SortLabel VarLabel Token Scope) (earlier : Prefix J Scope) where
  telescope : Telescope J earlier.arity
  reader : ExternalReader Token telescope
  reads : Reads sorts raw earlier telescope reader

variable (solver : Assembly.{m})

def check :
    ∀ {Scope : Type m} (raw : Written SortLabel VarLabel Token Scope) (earlier : Prefix J Scope),
      Option (Checked sorts raw earlier)
  | _, .result names shape, earlier =>
    (shape.check sorts names earlier).map fun found =>
      ⟨.result found.profile.1 found.profile.2, .result, .result found.reads⟩
  | _, .product I names fields body, earlier => do
    let chosen ← DeclarativeRaw.Named.Assembly.collect solver fun i => (fields i).check sorts names earlier
    let profiles := fun i => (chosen i).profile
    let tail ← check body (earlier.extend profiles)
    return ⟨.smallProduct I (fun i => (profiles i).1) (fun i => (profiles i).2) tail.telescope,
      .product tail.reader, .product (fun i => (chosen i).reads) tail.reads⟩
  | _, .external I names branches, earlier => do
    let chosen ← DeclarativeRaw.Named.Assembly.collect solver fun i => check (branches i) earlier
    return ⟨.external I (fun i => (chosen i).telescope), .external names (fun i => (chosen i).reader),
      .external (fun i => (chosen i).reads)⟩
termination_by structural _ raw _ => raw

theorem check_replay (complete : solver.Complete) {Scope : Type m} {raw : Written SortLabel VarLabel Token Scope}
    {earlier : Prefix J Scope} (accepted : Checked sorts raw earlier) :
    check sorts solver raw earlier = some accepted := by
  cases accepted with
  | mk decl reader proof =>
    induction proof with
    | result named =>
      rw [check, Shape.check_replay _ _ _ ⟨_, named⟩]
      rfl
    | @product Scope I earlier names fields body profiles next reader named tail ih =>
      have all := DeclarativeRaw.Named.Assembly.collect_of_exact solver complete
        (fun i => (⟨profiles i, named i⟩ : Shape.Checked sorts names earlier (fields i)))
        (fun i => Shape.check_replay _ _ _ ⟨profiles i, named i⟩)
      rw [check, all]
      change (check sorts solver body (earlier.extend profiles)).bind _ = _
      rw [ih]
      rfl
    | @external Scope I earlier names branches decl readers readEach ih =>
      have all := DeclarativeRaw.Named.Assembly.collect_of_exact solver complete
        (fun i => (⟨decl i, readers i, readEach i⟩ : Checked sorts (branches i) earlier)) ih
      rw [check, all]
      rfl

theorem check_iff (complete : solver.Complete) {Scope : Type m} (raw : Written SortLabel VarLabel Token Scope)
    (earlier : Prefix J Scope) :
    (check sorts solver raw earlier).isSome ↔ ∃ decl, ∃ reader, Reads sorts raw earlier decl reader := by
  constructor
  · intro yes
    let found := (check sorts solver raw earlier).get yes
    exact ⟨found.telescope, found.reader, found.reads⟩
  · rintro ⟨decl, reader, accepted⟩
    exact Option.isSome_of_eq_some (check_replay sorts solver complete ⟨decl, reader, accepted⟩)

end Written

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler

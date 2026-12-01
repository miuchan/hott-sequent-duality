import CubicalSignatureNamedRawSource

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors

open Signature
open DeclarativeRaw (PrefixPlan)
open DeclarativeRaw
open DeclarativeRaw.Named (Names Raw Reads Checked)
open GuardTransitivity.Local (PrefixSupport)

universe m u v

namespace FiniteNamedCompiler

/-- A finite traversal only needs every actual index to occur. Repeated
    entries are harmless, and equality of indices is unnecessary. -/
structure Cover (I : Type u) where
  entries : List I
  covers : ∀ i, i ∈ entries

namespace Cover

def empty : Cover (PEmpty : Type u) :=
  ⟨[], fun i => i.elim⟩

def singleton : Cover (PUnit : Type u) :=
  ⟨[PUnit.unit], fun i => by cases i; exact List.mem_cons_self⟩

def sum {A B : Type u} (left : Cover A) (right : Cover B) : Cover (A ⊕ B) where
  entries := left.entries.map Sum.inl ++ right.entries.map Sum.inr
  covers
    | .inl a => List.mem_append_left _ (List.mem_map.mpr ⟨a, left.covers a, rfl⟩)
    | .inr b => List.mem_append_right _ (List.mem_map.mpr ⟨b, right.covers b, rfl⟩)

def product {A B : Type u} (left : Cover A) (right : Cover B) : Cover (A × B) where
  entries := left.entries.flatMap fun a => right.entries.map (Prod.mk a)
  covers pair := List.mem_flatMap.mpr ⟨pair.1, left.covers pair.1,
    List.mem_map.mpr ⟨pair.2, right.covers pair.2, rfl⟩⟩

def subtype {A : Type u} (cover : Cover A) (P : A → Prop) (decide : DecidablePred P) : Cover {a // P a} where
  entries := cover.entries.filterMap fun a =>
    match decide a with
    | .isTrue holds => some ⟨a, holds⟩
    | .isFalse _ => none
  covers value := by
    apply List.mem_filterMap.mpr
    refine ⟨value.val, cover.covers value.val, ?_⟩
    cases decide value.val with
    | isTrue yes => rfl
    | isFalse no => exact (no value.property).elim

private def allListed {I : Type u} {P : I → Prop} (check : ∀ i, Decidable (P i)) :
    (entries : List I) → Decidable (∀ i, i ∈ entries → P i)
  | [] => .isTrue fun _ impossible => (List.not_mem_nil impossible).elim
  | first :: remaining =>
    match check first, allListed check remaining with
    | .isFalse no, _ => .isFalse fun all => no (all first List.mem_cons_self)
    | .isTrue _, .isFalse no => .isFalse fun all => no (fun i later => all i (List.mem_cons_of_mem _ later))
    | .isTrue firstOK, .isTrue laterOK =>
      .isTrue fun i present => by
        rcases List.mem_cons.mp present with rfl | later
        · exact firstOK
        · exact laterOK i later

def all {I : Type u} (cover : Cover I) {P : I → Prop} (check : ∀ i, Decidable (P i)) : Decidable (∀ i, P i) :=
  match allListed check cover.entries with
  | .isTrue yes => .isTrue fun i => yes i (cover.covers i)
  | .isFalse no => .isFalse fun all => no (fun i _ => all i)

/-- Collect the actual proof-producing pointwise checks. -/
def collect {I : Type u} {A : I → Type v} (cover : Cover I) (attempt : ∀ i, Option (A i)) : Option (∀ i, A i) :=
  match cover.all (P := fun i => (attempt i).isSome) (fun _ => inferInstance) with
  | .isTrue proof => some (fun i => (attempt i).get (proof i))
  | .isFalse _ => none

theorem collect_exact {I : Type u} {A : I → Type v} (cover : Cover I)
    {attempt : ∀ i, Option (A i)} {answer : ∀ i, A i} :
    cover.collect attempt = some answer ↔ ∀ i, attempt i = some (answer i) := by
  unfold collect
  cases cover.all (P := fun i => (attempt i).isSome) (fun _ => inferInstance) with
  | isTrue proof =>
    constructor
    · intro eq i
      cases Option.some.inj eq
      exact (Option.some_get (proof i)).symm
    · intro each
      exact congrArg some (funext fun i => Option.get_of_eq_some (proof i) (each i))
  | isFalse failure =>
    constructor
    · intro impossible
      cases impossible
    · intro each
      exact (failure (fun i => Option.isSome_of_eq_some (each i))).elim

def gather {I : Type u} {P : I → Prop} (cover : Cover I) (attempt : ∀ i, Option (PLift (P i))) :
    Option (PLift (∀ i, P i)) :=
  (cover.collect attempt).map fun all => ⟨fun i => (all i).down⟩

theorem gather_iff {I : Type u} {P : I → Prop} (cover : Cover I) (attempt : ∀ i, Option (PLift (P i))) :
    (cover.gather attempt).isSome ↔ ∀ i, (attempt i).isSome := by
  unfold gather
  rw [Option.isSome_map]
  constructor
  · intro someResult i
    let result := (cover.collect attempt).get someResult
    exact Option.isSome_of_eq_some ((cover.collect_exact).mp ((Option.some_get someResult).symm) i)
  · intro each
    exact Option.isSome_of_eq_some ((cover.collect_exact).mpr (fun i => (Option.some_get (each i)).symm))

end Cover

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J} {Var Label : Type m} {heads : Names Label sig.Operation}

inductive FiniteArity : Arity J → Type (m+1) where
  | empty : FiniteArity .empty
  | extend {prior I sort cube} : FiniteArity prior → Cover I → FiniteArity (.extend prior I sort cube)

namespace FiniteArity

def slots : ∀ {arity : Arity J}, FiniteArity arity → Cover arity.scope.Variable
  | _, .empty => Cover.empty
  | _, .extend before indices => (slots before).sum indices

/-- Guard positions are just the present fields at each covered prefix. -/
def guards : ∀ {arity : Arity J}, FiniteArity arity → (context : Context sig arity) → Cover context.Guard
  | _, .empty, .empty => Cover.empty
  | _, .extend finiteBefore indices, .extend before fields =>
    (guards finiteBefore before).sum (indices.subtype (fun i => (fields i).isSome) (fun _ => inferInstance))

end FiniteArity

section NamedTerm

variable {scope : DemandScope.{m,m,m} J} (variables : Names Var scope.Variable)
  (profiles : ∀ op, FiniteArity (sig.head op).inputs) (sortEq : DecidableEq J.Obj)

private def expected {raw : Raw Var heads} {i e} (read : Checked variables raw i e)
    (sort : J.Obj) (cube : Nat) : Option (Checked variables raw sort cube) :=
  letI := sortEq
  if r : i = sort then if n : e = cube then some (read.cast r n) else none else none

private theorem expected_replay {raw : Raw Var heads} {i e} (read : Checked variables raw i e) :
    expected variables sortEq read i e = some read := by
  simp [expected, Checked.cast]

def termCheck : (raw : Raw Var heads) → (i : J.Obj) → (e : Nat) → Option (Checked variables raw i e)
  | .var token, i, e =>
    (variables.read token).bind fun ref => expected variables sortEq ⟨.var ref.val, .var token ref.val ref.property⟩ i e
  | .restrict fromCube toCube face child, i, e =>
    if cube : toCube = e then
      (termCheck child i fromCube).map fun body =>
        (show Checked variables (.restrict fromCube toCube face child) i toCube from
          ⟨.restrict face body.code, .restrict face body.read⟩).cast rfl cube
    else none
  | .project fromSort toSort arrow child, i, e =>
    letI := sortEq
    if sort : toSort = i then
      (termCheck child fromSort e).map fun body =>
        (show Checked variables (.project fromSort toSort arrow child) toSort e from
          ⟨.project arrow body.code, .project arrow body.read⟩).cast sort rfl
    else none
  | .call label children, i, e =>
    (heads.read label).bind fun ref =>
      letI := sortEq
      if sort : (sig.head ref.val).sort = i then
        if cube : (sig.head ref.val).cube = e then
          (FiniteArity.slots (profiles ref.val)).collect (fun slot =>
            termCheck (children ref slot) ((sig.head ref.val).inputs.scope.sort slot)
              ((sig.head ref.val).inputs.scope.cube slot)) |>.map fun values =>
              (show Checked variables (.call label children) (sig.head ref.val).sort (sig.head ref.val).cube from
                ⟨.apply ref.val (fun slot => (values slot).code), .call ref (fun slot => (values slot).read)⟩).cast sort cube
        else none
      else none
termination_by structural raw => raw

theorem term_of_reads {raw : Raw Var heads} {i e} {code : Code sig scope i e}
    (reading : Reads variables raw code) :
    ∃ checked, termCheck variables profiles sortEq raw i e = some checked ∧ checked.code = code := by
  induction reading with
  | var token name found =>
    rw [termCheck, variables.read_exact ⟨name,found⟩]
    simp only [Option.bind_some, expected_replay]
    exact ⟨_, rfl, rfl⟩
  | restrict face _ ih =>
    obtain ⟨body, selected, same⟩ := ih
    rw [termCheck, dite_eq_left rfl, selected]
    exact ⟨_, rfl, congrArg (Code.restrict face) same⟩
  | project arrow _ ih =>
    obtain ⟨body, selected, same⟩ := ih
    rw [termCheck, dite_eq_left rfl, selected]
    exact ⟨_, rfl, congrArg (Code.project arrow) same⟩
  | @call label children ref codes _ ih =>
    let attempts := fun slot => termCheck variables profiles sortEq (children ref slot)
      ((sig.head ref.val).inputs.scope.sort slot) ((sig.head ref.val).inputs.scope.cube slot)
    have existsValue slot : (attempts slot).isSome := by
      obtain ⟨_, exact, _⟩ := ih slot
      exact Option.isSome_of_eq_some exact
    let values := fun slot => (attempts slot).get (existsValue slot)
    have output := ((FiniteArity.slots (profiles ref.val)).collect_exact).mpr
      (fun slot => (Option.some_get (existsValue slot)).symm)
    have codes_eq slot : (values slot).code = codes slot := by
      obtain ⟨value, exact, agrees⟩ := ih slot
      exact (congrArg Checked.code (Option.get_of_eq_some (existsValue slot) exact)).trans agrees
    rw [termCheck, heads.read_exact ref]
    change ∃ checked, (if p : (sig.head ref.val).sort = _ then _ else _) = some checked ∧ _
    rw [dite_eq_left rfl, dite_eq_left rfl, output]
    exact ⟨_, rfl, congrArg (Code.apply ref.val) (funext codes_eq)⟩

theorem term_replay {raw : Raw Var heads} {i e} (checked : Checked variables raw i e) :
    termCheck variables profiles sortEq raw i e = some checked := by
  obtain ⟨found, run, agrees⟩ := term_of_reads variables profiles sortEq checked.read
  rw [run]
  cases checked
  cases found
  cases agrees
  rfl

end NamedTerm

section Guards

variable (profiles : ∀ op, FiniteArity (sig.head op).inputs) (domains : Domains sig)
  {arity : Arity J} {earlier : Context sig arity} (support : PrefixSupport C earlier)

def codeGuards : ∀ {i e} (code : Code sig arity.scope i e), Option (PLift (LocalCode.Conditions domains support code))
  | _, _, .var _ => some ⟨True.intro⟩
  | _, _, .restrict _ child => codeGuards child
  | _, _, .project _ child => codeGuards child
  | _, _, .apply op operands =>
    Assembly.pair ((FiniteArity.slots (profiles op)).gather (fun slot => codeGuards (operands slot)))
      ((FiniteArity.guards (profiles op) (domains.context op)).gather (fun guard =>
        DeclarativeRaw.PrefixSupport.checkTest support
          (((domains.context op).test C guard).substitutePositive (fun slot => (operands slot).lower C))))

theorem codeGuards_iff {i e} (code : Code sig arity.scope i e) :
    (codeGuards profiles domains support code).isSome ↔ LocalCode.Conditions domains support code := by
  induction code with
  | var _ => exact ⟨fun _ => True.intro, fun _ => rfl⟩
  | restrict _ _ ih => exact ih
  | project _ _ ih => exact ih
  | apply op args ih =>
    rw [codeGuards]
    refine (Assembly.pair_iff _ _).trans ?_
    exact and_congr ((Cover.gather_iff _ _).trans (forall_congr' ih))
      ((Cover.gather_iff _ _).trans (forall_congr' fun guard => DeclarativeRaw.PrefixSupport.checkTest_iff support _))

end Guards

end FiniteNamedCompiler

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors

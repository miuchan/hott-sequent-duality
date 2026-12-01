import CubicalSignatureLocalRawSynthesis

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.DeclarativeRaw.Named

open Signature
open BoundSides (CubeSub)

universe m

/-- Host names may have an arbitrary small type. Lookup is exact for
    the declared reference relation, including for external indices. -/
structure Names (Token Address : Type m) where
  denotes : Token → Address → Prop
  lookup : Token → Option Address
  exact : ∀ token address, lookup token = some address ↔ denotes token address

namespace Names

variable {Token Address : Type m} (names : Names Token Address)

abbrev Reference (token : Token) := {address : Address // names.denotes token address}

def read (token : Token) : Option (names.Reference token) :=
  (names.lookup token).attach.map fun found => ⟨found.val, (names.exact token found.val).mp found.property⟩

theorem read_exact {token : Token} (value : names.Reference token) : names.read token = some value := by
  unfold read
  rw [Option.attach_eq_some _ ⟨value.val, (names.exact token value.val).mpr value.property⟩]
  rfl

end Names

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J} {scope : DemandScope.{m,m,m} J} {Var Head : Type m}

inductive Raw (Var : Type m) (heads : Names Head sig.Operation) : Type (m+1) where
  | var (token : Var)
  | restrict (d e : Nat) (sub : CubeSub d e) (body : Raw Var heads)
  | project (i k : J.Obj) (arrow : J.Hom i k) (body : Raw Var heads)
  | call (label : Head) (args : ∀ ref : heads.Reference label,
      (sig.head ref.val).inputs.scope.Variable → Raw Var heads)

variable {heads : Names Head sig.Operation} (variables : Names Var scope.Variable)

inductive Reads : Raw Var heads → ∀ {i d}, Code sig scope i d → Prop where
  | var (token : Var) (name : scope.Variable) :
      variables.denotes token name → Reads (.var token) (.var name)
  | restrict {i d e} (sub : CubeSub d e) {body} {code : Code sig scope i d} :
      Reads body code → Reads (.restrict d e sub body) (.restrict sub code)
  | project {i k d} (arrow : J.Hom i k) {body} {code : Code sig scope i d} :
      Reads body code → Reads (.project i k arrow body) (.project arrow code)
  | call {label : Head} {args : ∀ ref : heads.Reference label, (sig.head ref.val).inputs.scope.Variable → Raw Var heads}
      (ref : heads.Reference label) {codes : ∀ slot,
        Code sig scope ((sig.head ref.val).inputs.scope.sort slot) ((sig.head ref.val).inputs.scope.cube slot)} :
      (∀ slot, Reads (args ref slot) (codes slot)) → Reads (.call label args) (.apply ref.val codes)

structure Checked (raw : Raw Var heads) (i : J.Obj) (d : Nat) where
  code : Code sig scope i d
  read : Reads variables raw code

def Checked.cast {variables : Names Var scope.Variable} {raw : Raw Var heads} {i k d e} (accepted : Checked variables raw i d)
    (sort : i = k) (cube : d = e) : Checked variables raw k e :=
  sort ▸ cube ▸ accepted

variable (sortEq : DecidableEq J.Obj) (solver : Assembly.{m})

private def atExpected {raw : Raw Var heads} {i d} (accepted : Checked variables raw i d) (k : J.Obj) (e : Nat) :
    Option (Checked variables raw k e) :=
  letI := sortEq
  if sort : i = k then
    if cube : d = e then some (accepted.cast sort cube) else none
  else none

private theorem atExpected_ok {raw : Raw Var heads} {i d} (accepted : Checked variables raw i d) :
    atExpected variables sortEq accepted i d = some accepted := by
  simp [atExpected, Checked.cast]

/-- Resolve actual names and check the result sort and dimension.
    All retained operands of the resolved constructor are visited. -/
def check : (raw : Raw Var heads) → (i : J.Obj) → (d : Nat) → Option (Checked variables raw i d)
  | .var token, i, d =>
    match variables.read token with
    | none => none
    | some ref => atExpected variables sortEq ⟨.var ref.val, .var token ref.val ref.property⟩ i d
  | .restrict before after sub child, i, d => do
    if cube : after = d then
      let accepted ← check child i before
      return (show Checked variables (.restrict before after sub child) i after from
        ⟨.restrict sub accepted.code, .restrict sub accepted.read⟩).cast rfl cube
    else none
  | .project before after arrow child, i, d =>
    letI := sortEq
    if sort : after = i then do
      let accepted ← check child before d
      return (show Checked variables (.project before after arrow child) after d from
        ⟨.project arrow accepted.code, .project arrow accepted.read⟩).cast sort rfl
    else none
  | .call label children, i, d =>
    match heads.read label with
    | none => none
    | some ref =>
      letI := sortEq
      if sort : (sig.head ref.val).sort = i then
        if cube : (sig.head ref.val).cube = d then do
          let attempts := fun slot => check (children ref slot)
            ((sig.head ref.val).inputs.scope.sort slot) ((sig.head ref.val).inputs.scope.cube slot)
          let checked ← solver.supply attempts
          let operands := fun slot => (attempts slot).get (checked.atIndex slot)
          return (show Checked variables (.call label children) (sig.head ref.val).sort (sig.head ref.val).cube from
            ⟨.apply ref.val (fun slot => (operands slot).code), .call ref (fun slot => (operands slot).read)⟩).cast sort cube
        else none
      else none

termination_by structural raw => raw

theorem check_of_reads (complete : solver.Complete) {raw : Raw Var heads} {i d}
    {code : Code sig scope i d} (reading : Reads variables raw code) :
    ∃ accepted, check variables sortEq solver raw i d = some accepted ∧ accepted.code = code := by
  induction reading with
  | var token name found =>
    rw [check, variables.read_exact ⟨name, found⟩]
    simp only [atExpected_ok]
    exact ⟨_, rfl, rfl⟩
  | restrict sub _ ih =>
    obtain ⟨accepted, found, same⟩ := ih
    rw [check, dite_eq_left rfl, found]
    exact ⟨_, rfl, congrArg (Code.restrict sub) same⟩
  | project arrow _ ih =>
    obtain ⟨accepted, found, same⟩ := ih
    rw [check, dite_eq_left rfl, found]
    exact ⟨_, rfl, congrArg (Code.project arrow) same⟩
  | @call label children ref codes read ih =>
    let attempts := fun slot => check variables sortEq solver (children ref slot)
      ((sig.head ref.val).inputs.scope.sort slot) ((sig.head ref.val).inputs.scope.cube slot)
    have accepted : ∀ slot, (attempts slot).isSome := fun slot => by
      obtain ⟨_, found, _⟩ := ih slot
      exact Option.isSome_of_eq_some found
    obtain ⟨data, supplied⟩ := complete attempts ⟨⟨accepted⟩⟩
    have operands : ∀ slot, ((attempts slot).get (data.atIndex slot)).code = codes slot := by
      intro slot
      obtain ⟨read, found, same⟩ := ih slot
      exact (congrArg Checked.code (Option.get_of_eq_some (data.atIndex slot) found)).trans same
    rw [check, heads.read_exact ref]
    dsimp only
    rw [dite_eq_left (rfl : (sig.head ref.val).sort = _),
      dite_eq_left (rfl : (sig.head ref.val).cube = _)]
    dsimp only [attempts] at supplied
    rw [supplied]
    exact ⟨_, rfl, congrArg (Code.apply ref.val) (funext operands)⟩

theorem check_iff (complete : solver.Complete) (raw : Raw Var heads) (i : J.Obj) (d : Nat) :
    (∃ accepted, check variables sortEq solver raw i d = some accepted) ↔
      ∃ code : Code sig scope i d, Reads variables raw code := by
  constructor
  · rintro ⟨accepted, _⟩
    exact ⟨accepted.code, accepted.read⟩
  · rintro ⟨code, read⟩
    obtain ⟨accepted, found, _⟩ := check_of_reads variables sortEq solver complete read
    exact ⟨accepted, found⟩

/-- A named reading supplies the exact direct term for the certified
    raw presentation, retaining the name-reading derivation as well. -/
def Checked.direct {raw : Raw Var heads} {i d} (checked : Checked variables raw i d) : Expr sig scope :=
  Expr.erase checked.code

theorem Checked.direct_read {raw : Raw Var heads} {i d} (checked : Checked variables raw i d) :
    Expr.Reads checked.direct checked.code :=
  Expr.reads_erasure checked.code

section LocalGuards

variable {arity : Arity J} {earlier : Context sig arity}
  (lexical : Names Var arity.scope.Variable) (domains : Domains sig)
  (support : GuardTransitivity.Local.PrefixSupport C earlier)

structure LicensedTerm (raw : Raw Var heads) (i : J.Obj) (d : Nat) where
  shape : Checked lexical raw i d
  guards : LocalCode.Conditions domains support shape.code

def checkLicensed (raw : Raw Var heads) (i : J.Obj) (d : Nat) :
    Option (LicensedTerm lexical domains support raw i d) :=
  (check lexical sortEq solver raw i d).bind fun shape =>
    (LocalCode.run domains support solver shape.code).map fun guards => ⟨shape, guards.down⟩

theorem checkLicensed_of_reads (complete : solver.Complete) {raw : Raw Var heads} {i d}
    {code : Code sig arity.scope i d} (reads : Reads lexical raw code)
    (legal : LocalCode.Conditions domains support code) :
    ∃ accepted, checkLicensed sortEq solver lexical domains support raw i d = some accepted ∧
      accepted.shape.code = code := by
  obtain ⟨shape, selected, same⟩ := check_of_reads lexical sortEq solver complete reads
  have found := (LocalCode.run_iff domains support solver complete shape.code).mpr (same.symm ▸ legal)
  unfold checkLicensed
  rw [selected]
  change ∃ accepted, (LocalCode.run domains support solver shape.code).map _ = some accepted ∧ _
  cases result : LocalCode.run domains support solver shape.code with
  | none =>
    rw [result] at found
    cases found
  | some accepted =>
    exact ⟨_, rfl, same⟩

theorem checkLicensed_iff (complete : solver.Complete) (raw : Raw Var heads) (i : J.Obj) (d : Nat) :
    (checkLicensed sortEq solver lexical domains support raw i d).isSome ↔
      ∃ code : Code sig arity.scope i d, Reads lexical raw code ∧ LocalCode.Conditions domains support code := by
  constructor
  · intro accepted
    have result := (checkLicensed sortEq solver lexical domains support raw i d).get accepted
    exact ⟨result.shape.code, result.shape.read, result.guards⟩
  · rintro ⟨code, read, legal⟩
    obtain ⟨_, found, _⟩ := checkLicensed_of_reads sortEq solver lexical domains support complete read legal
    exact Option.isSome_of_eq_some found

/-- A named certificate feeds into the declarative source interface.
    The evidence about the name bindings is still in the shape field. -/
theorem LicensedTerm.typed {raw : Raw Var heads} {i d}
    (checked : LicensedTerm lexical domains support raw i d) :
    checked.shape.code.Licensed domains C
      (DemandTest.Entails (domains.templates C) (PrefixAssumptions C earlier)) :=
  LocalCode.checked_licensed domains support checked.guards

end LocalGuards

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.DeclarativeRaw.Named

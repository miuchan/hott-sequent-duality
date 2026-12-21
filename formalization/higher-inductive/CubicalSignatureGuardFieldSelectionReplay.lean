import CubicalSignatureOutputDomainLicensing
import CubicalSignatureNestedBasedMethod
import CubicalSignatureGuardSubstitution
import CubicalSignatureFormedGuardFieldReplay

namespace NatCubical.Glue.Sections.SignatureGuardFieldSelectionReplay

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent
open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureLexicalTypeClosure (Value)
open SignatureSurface (Synthesized)
open SignatureInferredParameters (PrefixState)
open SignatureInferredDomainGuards (Field Reifies Selection LicensedFields prefixNames select select_replay)
open SignatureIntrinsicBoundaries (Symbolic)
open SignatureNestedBasedMethod (Operands callAt)
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {SortLabel VarLabel Token Root RootLabel : Type m}
  {table : Table SortLabel VarLabel Token Root RootLabel} {sorts : Names SortLabel J.Obj}
  (header : Table.Checked sorts table)

/-- The index observation retains the particular written expected
term, along with its checked symbolic meaning in the earlier scope. -/
structure WrittenIndex (scope : PrefixState J VarLabel) (profile : J.Obj × Nat) where
  parent : J.Obj
  degree : Nat
  project : J.Hom profile.1 parent
  restrict : CubeSub profile.2 degree
  body : Symbolic header (prefixNames scope) parent degree

namespace WrittenIndex

variable {header} {scope : PrefixState J VarLabel} {profile : J.Obj × Nat}
  (selected : WrittenIndex header scope profile)

def field : Field table profile :=
  .index selected.parent selected.degree selected.project selected.restrict selected.body.term

def scopedRead : selected.field.Scoped header scope :=
  ⟨some ⟨selected.parent, selected.degree, selected.project, selected.restrict, selected.body.code⟩,
    .present _ selected.body.read⟩

theorem scopeCheck_replays (sortEq : DecidableEq J.Obj) :
    ∃ actual, selected.field.scopeCheck header sortEq scope = some actual ∧
      actual.decoded = selected.scopedRead.decoded :=
  DeclarativeRaw.Named.Telescope.readField_of_reads (prefixNames scope) sortEq Assembly.classical
    Assembly.classical_complete selected.scopedRead.reads

variable {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  (domains : Signature.Domains header.signature) (before : Signature.Context header.signature scope.prior.arity)

theorem licensed (proof : selected.body.code.Licensed domains C (AdaptiveGuards.Writer before)) :
    selected.field.Licensed (C := C) header domains scope before selected.scopedRead := by
  intro present
  exact proof

end WrittenIndex

section Constructor

variable (scope : PrefixState J VarLabel) {profile : J.Obj × Nat}
  {name : Table.HeadName (RootLabel := RootLabel) (Token := Token)}
  (reference : header.names.Reference name) (arguments : Operands (names := prefixNames scope) header reference)
  (project : J.Hom profile.1 (header.signature.head reference.val).sort)
  (restrict : CubeSub profile.2 (header.signature.head reference.val).cube)

/-- A prior constructor index preserves the original head name and
every actual dependent operand of that reference. -/
def constructorIndex : WrittenIndex header scope profile :=
  ⟨_, _, project, restrict, callAt header reference arguments⟩

theorem constructorIndex_term :
    (constructorIndex header scope reference arguments project restrict).body.term =
      .call name (SignatureLexicalBoundaryLowering.callArguments header reference (fun slot => (arguments slot).term)) :=
  rfl

variable {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  (domains : Signature.Domains header.signature) (before : Signature.Context header.signature scope.prior.arity)

theorem constructorIndex_licensed
    (operands : AdaptiveGuards.GuardedSubstitution (C := C) domains (domains.context reference.val) before)
    (exactOperands : operands.values = fun slot => (arguments slot).code) :
    let selected := constructorIndex header scope reference arguments project restrict
    selected.field.Licensed (C := C) header domains scope before selected.scopedRead := by
  apply WrittenIndex.licensed _ domains before
  change (Signature.Code.apply reference.val (fun slot => (arguments slot).code)).Licensed domains C (AdaptiveGuards.Writer before)
  rw [← exactOperands]
  exact AdaptiveGuards.GuardedSubstitution.licenses_call operands

end Constructor

section Projection

variable (scope : PrefixState J VarLabel) {profile : J.Obj × Nat} {target : J.Obj}
  (slot : scope.prior.arity.scope.Variable) (token : VarLabel)
  (named : (prefixNames scope).denotes token slot)
  (projection : J.Hom (scope.prior.arity.scope.sort slot) target)
  (observe : J.Hom profile.1 target) (restrict : CubeSub profile.2 (scope.prior.arity.scope.cube slot))

def projectedEarlier : WrittenIndex header scope profile :=
  ⟨target, _, observe, restrict, (Symbolic.ofVariable token slot named).project projection⟩

theorem projectedEarlier_term :
    (projectedEarlier header scope slot token named projection observe restrict).body.term =
      .project (scope.prior.arity.scope.sort slot) target projection (.var token) :=
  rfl

variable {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  (domains : Signature.Domains header.signature) (before : Signature.Context header.signature scope.prior.arity)

theorem projectedEarlier_licensed :
    let selected := projectedEarlier header scope slot token named projection observe restrict
    selected.field.Licensed (C := C) header domains scope before selected.scopedRead :=
  WrittenIndex.licensed _ domains before (.project projection (.var slot))

end Projection

section Selection

variable {Γ : Context.{u}}

/-- The prior source lookup may choose a written index at each
retained lexical origin, including its exact original reference. -/
abbrev WrittenReader :=
  ∀ (scope : PrefixState J VarLabel) (_index : Nat) (_value : Value Γ) (_core : Synthesized Γ)
    (profile : J.Obj × Nat), Option (WrittenIndex header scope profile)

variable (read : WrittenReader header (Γ := Γ))

def reifies : Reifies (J := J) table Γ :=
  fun scope index value core profile field =>
    ∃ written : WrittenIndex header scope profile, read scope index value core profile = some written ∧ field = written.field

theorem select_written {scope : PrefixState J VarLabel} {index : Nat} {value : Value Γ} {core : Synthesized Γ}
    {profile : J.Obj × Nat} {written : WrittenIndex header scope profile}
    (found : read scope index value core profile = some written) :
    ∃ selected : Selection (reifies header read) scope index value core profile,
      select (reifies header read) scope index value core profile = some selected ∧ selected.val = written.field := by
  let selected : Selection (reifies header read) scope index value core profile :=
    ⟨written.field, ⟨written, found, rfl⟩, fun other ⟨chosen, seen, raw⟩ =>
      raw.trans (congrArg WrittenIndex.field (Option.some.inj (seen.symm.trans found)))⟩
  exact ⟨selected, select_replay (reifies header read) selected, rfl⟩

/-- The external written reader and the actual domain selector agree
on the literal field, including when the reader declines. -/
theorem selected_exact (scope : PrefixState J VarLabel) (index : Nat) (value : Value Γ)
    (core : Synthesized Γ) (grade : J.Obj × Nat) :
    (select (reifies header read) scope index value core grade).map Subtype.val =
      (read scope index value core grade).map WrittenIndex.field := by
  cases found : read scope index value core grade with
  | none =>
    classical
    have unavailable : ¬ Nonempty (Selection (reifies header read) scope index value core grade) := by
      rintro ⟨chosen⟩
      obtain ⟨_, readback, _⟩ := chosen.property.1
      rw [found] at readback
      cases readback
    unfold select
    rw [dite_eq_right unavailable]
    rfl
  | some written =>
    obtain ⟨chosen, readback, literal⟩ := select_written header read found
    rw [readback]
    exact congrArg some literal

variable {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J} (domains : Signature.Domains header.signature)

theorem licensedFields
    (licenses : ∀ scope index value core profile (written : WrittenIndex header scope profile),
      read scope index value core profile = some written →
      ∀ before : Signature.Context header.signature scope.prior.arity,
        written.body.code.Licensed domains C (AdaptiveGuards.Writer before)) :
    LicensedFields (C := C) header domains (reifies header read) := by
  intro scope index value core profile field found before
  obtain ⟨written, present, rfl⟩ := found
  exact ⟨written.scopedRead, written.licensed domains before (licenses scope index value core profile written present before)⟩

end Selection

section AcrossTables

open SignatureInferredDomainPlanReindex (NamedTable carryField carryReifies carryReifies_exact)
open SignatureComputationScopes (State)
open SignatureComputationScopeReindex (ScopeMap)
open SignatureFormedValueReplay (ValueChart)
open SignatureFormedGuardFieldReplay (AcrossReifierIff ReachedRead)

variable {firstTable nextTable : NamedTable SortLabel VarLabel Token}
  (same : firstTable = nextTable)
  {firstHeader : Table.Checked sorts firstTable.2.2} (nextHeader : Table.Checked sorts nextTable.2.2)

private theorem header_unique {chosen : NamedTable SortLabel VarLabel Token}
    (first next : Table.Checked sorts chosen.2.2) : first = next :=
  Option.some.inj ((Table.check_replay sorts chosen.2.2 Assembly.classical Assembly.classical_complete first).symm.trans
    (Table.check_replay sorts chosen.2.2 Assembly.classical Assembly.classical_complete next))

namespace WrittenIndex

variable {scope : PrefixState J VarLabel} {grade : J.Obj × Nat}

/-- Retag the exact checked term and the observation, using the
actual target checked header on the same named table. -/
def carry (written : WrittenIndex firstHeader scope grade) : WrittenIndex nextHeader scope grade := by
  cases same
  cases header_unique firstHeader nextHeader
  exact written

theorem carry_field (written : WrittenIndex firstHeader scope grade) :
    (carry same nextHeader written).field = carryField same written.field := by
  cases same
  cases header_unique firstHeader nextHeader
  rfl

theorem carry_emit (written : WrittenIndex firstHeader scope grade) :
    HEq (carry same nextHeader written).field.emit written.field.emit := by
  cases same
  cases header_unique firstHeader nextHeader
  rfl

theorem carry_body (written : WrittenIndex firstHeader scope grade) :
    HEq (carry same nextHeader written).body.term written.body.term := by
  cases same
  cases header_unique firstHeader nextHeader
  rfl

theorem carry_scopeCheck (sortEq : DecidableEq J.Obj) (written : WrittenIndex firstHeader scope grade) :
    HEq ((carry same nextHeader written).field.scopeCheck nextHeader sortEq scope)
      (written.field.scopeCheck firstHeader sortEq scope) := by
  cases same
  cases header_unique firstHeader nextHeader
  rfl

end WrittenIndex

variable {Γ : Context.{u}} {Δ : Context.{u}}

theorem reifies_iff_field (read : WrittenReader header (Γ := Γ)) (scope : PrefixState J VarLabel)
    (index : Nat) (value : Value Γ) (core : Synthesized Γ) (grade : J.Obj × Nat) (field : Field table grade) :
    reifies header read scope index value core grade field ↔
      (read scope index value core grade).map WrittenIndex.field = some field := by
  constructor
  · rintro ⟨written, found, same⟩
    exact Option.map_eq_some_iff.mpr ⟨written, found, same.symm⟩
  · intro found
    obtain ⟨written, readback, same⟩ := Option.map_eq_some_iff.mp found
    exact ⟨written, readback, same.symm⟩

variable (firstReader : WrittenReader firstHeader (Γ := Γ)) (nextReader : WrittenReader nextHeader (Γ := Δ))
  (scope : PrefixState J VarLabel) (index : Nat) (oldValue : Value Γ) (newValue : Value Δ)
  (oldCore : Synthesized Γ) (newCore : Synthesized Δ) (grade : J.Obj × Nat)

set_option hygiene false in
local notation "OldChoice" => firstReader scope index oldValue oldCore grade
set_option hygiene false in
local notation "NewChoice" => nextReader scope index newValue newCore grade
set_option hygiene false in
local notation "Carried" => WrittenIndex.carry same nextHeader

/-- Only the reached literal option is compared. Projecting it
retains the raw expected term of constructors and projections. -/
theorem field_lookup_across (replayed : NewChoice = (OldChoice).map (Carried)) :
    (NewChoice).map WrittenIndex.field = ((OldChoice).map WrittenIndex.field).map (carryField same) := by
  rw [replayed, Option.map_map, Option.map_map]
  apply congrArg (fun predicate => (OldChoice).map predicate)
  funext written
  exact WrittenIndex.carry_field same nextHeader written

private theorem carryField_injective {grade : J.Obj × Nat} :
    Function.Injective (carryField same (grade := grade)) := by
  cases same
  exact fun _ _ equal => equal

/-- A replayed written lookup gives both directions of native
reification at the actual retained field. -/
theorem reifies_across_iff (replayed : NewChoice = (OldChoice).map (Carried))
    (field : Field firstTable.2.2 grade) :
    reifies firstHeader firstReader scope index oldValue oldCore grade field ↔
      reifies nextHeader nextReader scope index newValue newCore grade (carryField same field) := by
  rw [reifies_iff_field, reifies_iff_field,
    field_lookup_across same nextHeader firstReader nextReader scope index oldValue newValue oldCore newCore grade replayed]
  constructor
  · intro found
    exact congrArg (Option.map (carryField same)) found
  · intro found
    obtain ⟨original, selected, exactField⟩ := Option.map_eq_some_iff.mp found
    exact (carryField_injective same exactField) ▸ selected

theorem carried_reifies_iff (replayed : NewChoice = (OldChoice).map (Carried))
    (field : Field firstTable.2.2 grade) :
    carryReifies same (reifies firstHeader firstReader) scope index oldValue oldCore grade (carryField same field) ↔
      reifies nextHeader nextReader scope index newValue newCore grade (carryField same field) :=
  (carryReifies_exact same (reifies firstHeader firstReader) scope index oldValue oldCore grade field).trans
    (reifies_across_iff same nextHeader firstReader nextReader scope index oldValue newValue oldCore newCore grade replayed field)

theorem selected_across (replayed : NewChoice = (OldChoice).map (Carried)) :
    ((select (reifies firstHeader firstReader) scope index oldValue oldCore grade).map Subtype.val).map (carryField same) =
      (select (reifies nextHeader nextReader) scope index newValue newCore grade).map Subtype.val := by
  rw [selected_exact, selected_exact]
  exact (field_lookup_across same nextHeader firstReader nextReader scope index oldValue newValue oldCore newCore grade replayed).symm

section AtSite

variable {old next : State.{u} Value} (reached : ScopeMap ValueChart old next)
  (oldKeep : Nat → Synthesized old.context → Bool) (nextKeep : Nat → Synthesized next.context → Bool)
  (oldReader : WrittenReader firstHeader (Γ := old.context))
  (targetReader : WrittenReader nextHeader (Γ := next.context))

/-- At each actual retained read, a replay of its written option
supplies the corresponding public field query. -/
theorem across_of_lookup
    (source : ∀ (earlier : PrefixState J VarLabel) (index : Nat) {oldValue newValue oldCore newCore},
      ReachedRead reached index oldValue newValue oldCore newCore →
      oldKeep index oldCore = true → nextKeep index newCore = true →
      ∀ grade, targetReader earlier index newValue newCore grade =
        (oldReader earlier index oldValue oldCore grade).map (WrittenIndex.carry same nextHeader)) :
    AcrossReifierIff reached same oldKeep nextKeep
      (reifies firstHeader oldReader) (reifies nextHeader targetReader) := by
  intro earlier index oldValue newValue oldCore newCore read kept nextKept grade field
  exact reifies_across_iff same nextHeader oldReader targetReader earlier index oldValue newValue oldCore newCore grade
    (source earlier index read kept nextKept grade) field

end AtSite

/-- A written policy may depend on the reached prefix and lexical
origin, without comparing the newly checked native term syntax. -/
abbrev Policy (header : Table.Checked sorts table) :=
  ∀ (scope : PrefixState J VarLabel) (_index : Nat) (grade : J.Obj × Nat), Option (WrittenIndex header scope grade)

namespace Policy

def reader (policy : Policy header) : WrittenReader header (Γ := Γ) :=
  fun scope index _ _ grade => policy scope index grade

def carry (policy : Policy firstHeader) : Policy nextHeader :=
  fun scope index grade => (policy scope index grade).map (WrittenIndex.carry same nextHeader)

theorem across {old next : State.{u} Value} (reached : ScopeMap ValueChart old next)
    (oldKeep : Nat → Synthesized old.context → Bool) (nextKeep : Nat → Synthesized next.context → Bool)
    (policy : Policy firstHeader) :
    AcrossReifierIff reached same oldKeep nextKeep
      (reifies firstHeader (policy.reader (Γ := old.context)))
      (reifies nextHeader ((carry same nextHeader policy).reader (Γ := next.context))) :=
  across_of_lookup same nextHeader reached oldKeep nextKeep (policy.reader (Γ := old.context))
    ((carry same nextHeader policy).reader (Γ := next.context)) (by
      intro earlier index oldValue newValue oldCore newCore retained firstKept nextKept grade
      rfl)

end Policy

end AcrossTables

section Ambiguity

variable {Γ : Context.{u}} (candidate : Reifies (J := J) table Γ) (scope : PrefixState J VarLabel)
  (index : Nat) (value : Value Γ) (core : Synthesized Γ)

theorem select_rejects_ambiguous {profile : J.Obj × Nat} {first next : Field table profile}
    (distinct : first ≠ next) (left : candidate scope index value core profile first)
    (right : candidate scope index value core profile next) :
    select candidate scope index value core profile = none := by
  classical
  unfold select
  apply dite_eq_right
  rintro ⟨selected⟩
  exact distinct ((selected.property.2 first left).trans (selected.property.2 next right).symm)

variable (slot : scope.prior.arity.scope.Variable) (token : VarLabel)
  (named : (prefixNames scope).denotes token slot)

set_option hygiene false in
local notation "Profile" => (scope.prior.arity.scope.sort slot, scope.prior.arity.scope.cube slot)

private def earlierIndex : WrittenIndex header scope (Profile) :=
  ⟨_, _, J.id (Profile).1, CubeSub.identity, Symbolic.ofVariable token slot named⟩

private def projectedIndex : WrittenIndex header scope (Profile) :=
  projectedEarlier header scope slot token named (J.id (Profile).1) (J.id (Profile).1) CubeSub.identity

theorem earlier_is_fromEarlier :
    (earlierIndex header scope slot token named).field =
      Field.fromEarlier (table := table) scope slot token (J.id (Profile).1) CubeSub.identity :=
  rfl

private theorem projected_distinct :
    (earlierIndex header scope slot token named).field ≠ (projectedIndex header scope slot token named).field := by
  intro same
  cases same

variable {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  (domains : Signature.Domains header.signature) (before : Signature.Context header.signature scope.prior.arity)
  {Y : Diagram.{m,m,m} J}
  (rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (header.signature.profile C) Y)
  (earlier : scope.prior.arity.scope.Env Y)

set_option hygiene false in
local notation "Observed" chosen:arg =>
  (Y.arrow (chosen).project).apply ((Y.carrier (Profile).1).restrict (earlier slot) (chosen).restrict)

private theorem earlier_matches :
    DemandTerm.Eval rows earlier ((earlierIndex header scope slot token named).body.code.lower C)
      (Observed (earlierIndex header scope slot token named)) := by
  change DemandTerm.Eval rows earlier (.var slot)
    ((Y.arrow (J.id (Profile).1)).apply ((Y.carrier (Profile).1).restrict (earlier slot) CubeSub.identity))
  rw [Y.identity, (Y.carrier _).identity]
  exact .var slot

private theorem projected_matches :
    DemandTerm.Eval rows earlier ((projectedIndex header scope slot token named).body.code.lower C)
      (Observed (projectedIndex header scope slot token named)) := by
  change DemandTerm.Eval rows earlier (.project (J.id (Profile).1) (.var slot))
    ((Y.arrow (J.id (Profile).1)).apply ((Y.carrier (Profile).1).restrict (earlier slot) CubeSub.identity))
  rw [(Y.carrier _).identity]
  exact .project (J.id (Profile).1) (.var slot)

include named in
/-- Even at the same earlier valuation, a policy that admits every
licensed index explaining the selected cube cannot select a unique
written field. A variable and its written identity projection already
give two distinct native readings. -/
theorem select_rejects_semantic_aliases
    (accepts : ∀ written : WrittenIndex header scope (Profile),
      written.body.code.Licensed domains C (AdaptiveGuards.Writer before) →
      DemandTerm.Eval rows earlier (written.body.code.lower C) (Observed written) →
      candidate scope index value core (Profile) written.field) :
    select candidate scope index value core (Profile) = none :=
  select_rejects_ambiguous candidate scope index value core
    (projected_distinct header scope slot token named)
    (accepts (earlierIndex header scope slot token named) (.var slot) (earlier_matches header scope slot token named rows earlier))
    (accepts (projectedIndex header scope slot token named) (.project _ (.var slot))
      (projected_matches header scope slot token named rows earlier))

end Ambiguity

end
end NatCubical.Glue.Sections.SignatureGuardFieldSelectionReplay

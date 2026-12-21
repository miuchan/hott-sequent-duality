import CubicalSignatureCheckedOperationTransport
import CubicalSignatureAdaptiveGuardReadings
import CubicalSignatureExternalBranchScopedTransport

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.CheckedOperationTransport

open Signature LedgerIteration ConstructorCharts DeclarativeRaw
open DemandComparison (Packed pack)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {source target : Signature J} (move : CheckedOperationTransport source target)

def oldGuard : ∀ {arity} (ctx : Context source arity), (move.context ctx).Guard → ctx.Guard
  | _, .empty, guard => guard.elim
  | _, .extend earlier fields, guard =>
    match (show Sum (move.context earlier).Guard {slot // ((fields slot).map move.index).isSome} from guard) with
    | .inl old => .inl (oldGuard earlier old)
    | .inr given => .inr ⟨given.val, by simpa only [Option.isSome_map] using given.property⟩

theorem oldGuard_onto {arity} (ctx : Context source arity) :
    ∀ old : ctx.Guard, ∃ next : (move.context ctx).Guard, move.oldGuard ctx next = old := by
  induction ctx with
  | empty => exact fun guard => guard.elim
  | extend earlier fields ih =>
    rintro (old | ⟨slot, present⟩)
    · obtain ⟨next, same⟩ := ih old
      exact ⟨.inl next, congrArg Sum.inl same⟩
    · exact ⟨.inr ⟨slot, by simpa only [Option.isSome_map] using present⟩, rfl⟩

theorem context_test {arity} (ctx : Context source arity) (guard : (move.context ctx).Guard) :
    (move.context ctx).test C guard = move.test C (ctx.test C (move.oldGuard ctx guard)) := by
  induction ctx with
  | empty => exact guard.elim
  | @extend prior I sort cube earlier fields ih =>
    let scope := (Arity.extend prior I sort cube).scope
    let weaken : DemandSubstitution (source.profile C) prior.scope scope :=
      fun name => DemandTerm.var (scope := scope) (.inl name)
    rcases guard with before | written
    · simp only [context, Context.test, oldGuard]
      rw [ih before]
      exact (move.test_substitute C weaken (earlier.test C (move.oldGuard earlier before))).symm
    · let present : (fields written.val).isSome := by simpa only [Option.isSome_map] using written.property
      let old := (fields written.val).get present
      have exactField : ((fields written.val).map move.index).get written.property = move.index old := Option.get_map
      let weakenNew : DemandSubstitution (target.profile C) prior.scope scope :=
        fun name => DemandTerm.var (scope := scope) (.inl name)
      let request (fibre : IndexAt target prior.scope (sort written.val) (cube written.val)) : DemandTest (target.profile C) scope :=
        .equal (.project fibre.project (.restrict fibre.restrict (DemandTerm.var (scope := scope) (.inr written.val))))
          ((fibre.expected.lower C).substitutePositive weakenNew)
      change request (((fields written.val).map move.index).get written.property) = _
      rw [exactField]
      simp only [request, index, Context.test, oldGuard, test, term]
      apply congrArg (DemandTest.equal
        (.project old.project (.restrict old.restrict (DemandTerm.var (scope := scope) (.inr written.val)))))
      exact (congrArg (fun value => value.substitutePositive weakenNew) (move.lower_code C old.expected)).trans
        (move.term_substitute C weaken (old.expected.lower C)).symm

theorem assumption {arity} (ctx : Context source arity)
    {query : DemandTest (source.profile C) arity.scope} (written : PrefixAssumptions C ctx query) :
    PrefixAssumptions C (move.context ctx) (move.test C query) := by
  obtain ⟨old, rfl⟩ := written
  obtain ⟨next, same⟩ := move.oldGuard_onto ctx old
  exact ⟨next, (move.context_test ctx next).trans (congrArg (fun guard => move.test C (ctx.test C guard)) same)⟩

def packed {scope : DemandScope.{m,m,m} J} (point : Packed (source.profile C) scope) : Packed (target.profile C) scope :=
  ⟨point.1, point.2.1, move.term C point.2.2⟩

theorem known_reindex {scope : DemandScope.{m,m,m} J}
    {old : DemandTest (source.profile C) scope → Prop} {new : DemandTest (target.profile C) scope → Prop}
    (keeps : ∀ query, old query → new (move.test C query))
    {query : DemandTest (source.profile C) scope} (found : AdaptiveGuards.Known old query) :
    AdaptiveGuards.Known new (move.test C query) := by
  have paths {one next : Packed (source.profile C) scope}
      (path : FiniteGuardPaths.Path (AdaptiveGuards.Edge old) one next) :
      FiniteGuardPaths.Path (AdaptiveGuards.Edge new) (move.packed one) (move.packed next) := by
    induction path with
    | edge entry =>
      obtain ⟨query, written, ends⟩ := entry
      have translate := keeps query written
      cases query with
      | defined value => cases ends with | inl impossible => cases impossible | inr impossible => cases impossible
      | equal lhs rhs =>
        rcases ends with forward | backward
        · cases Option.some.inj forward
          exact .edge ⟨_, translate, Or.inl rfl⟩
        · cases Option.some.inj backward
          exact .edge ⟨_, translate, Or.inr rfl⟩
    | trans _ _ first next => exact .trans first next
  cases query with
  | defined _ => exact keeps _ found
  | equal _ _ => exact paths found

theorem written_reindex {arity} (ctx : Context source arity)
    {query : DemandTest (source.profile C) arity.scope}
    (found : AdaptiveGuards.Writer ctx query) : AdaptiveGuards.Writer (move.context ctx) (move.test C query) :=
  move.known_reindex (fun _ => move.assumption ctx) found

private theorem application_licensed (domains : Domains target) {scope : DemandScope.{m,m,m} J}
    {known : DemandTest (target.profile C) scope → Prop} (op : target.Operation)
    {head : Head J} (same : target.head op = head) (args : Arguments head (Code target scope))
    (ctx : Context target head.inputs)
    (context_eq : domains.context op = cast (congrArg (fun head => Context target head.inputs) same.symm) ctx)
    (entries : ∀ slot, (args slot).Licensed domains C known)
    (guards : ∀ guard : ctx.Guard, known ((ctx.test C guard).substitutePositive (fun slot => (args slot).lower C))) :
    (codeApplication op same args).Licensed domains C known := by
  cases same
  apply Code.Licensed.apply op args entries
  rw [context_eq]
  exact guards

section Domains

variable (original : Domains source) (translated : Domains target)
  (domain_eq : ∀ op, translated.context (move.operation op) = move.targetContext op (original.context op))

include domain_eq in
theorem licensed {scope : DemandScope.{m,m,m} J}
    {old : DemandTest (source.profile C) scope → Prop} {new : DemandTest (target.profile C) scope → Prop}
    (keeps : ∀ query, old query → new (move.test C query))
    {i d} {written : Code source scope i d} (found : written.Licensed original C old) :
    (move.code written).Licensed translated C new := by
  induction found with
  | var name => exact .var name
  | restrict face _ ih => exact .restrict face ih
  | project arrow _ ih => exact .project arrow ih
  | apply op args _ required ih =>
    apply application_licensed translated (move.operation op) (move.head_eq op) (fun slot => move.code (args slot))
      (move.context (original.context op)) (domain_eq op) ih
    intro guard
    have sameInputs : (fun slot => (move.code (args slot)).lower C) = (fun slot => move.term C ((args slot).lower C)) :=
      funext (fun slot => move.lower_code C (args slot))
    rw [sameInputs, move.context_test (original.context op) guard, ← move.test_substitute C]
    exact keeps _ (required (move.oldGuard (original.context op) guard))

include domain_eq in
theorem prefixes {arity} (ctx : Context source arity) (found : AdaptiveGuards.PrefixReads (C := C) original ctx) :
    AdaptiveGuards.PrefixReads (C := C) translated (move.context ctx) := by
  induction ctx with
  | empty => exact True.intro
  | @extend prior I sort cube earlier fields ih =>
    refine ⟨ih found.1, ?_⟩
    intro slot
    let oldSlot : {i // (fields i).isSome} := ⟨slot.val, by simpa only [Option.isSome_map] using slot.property⟩
    let old := (fields oldSlot.val).get oldSlot.property
    have exactField : ((fields slot.val).map move.index).get slot.property = move.index old := Option.get_map
    change (((fields slot.val).map move.index).get slot.property).expected.Licensed translated C
      (AdaptiveGuards.Writer (move.context earlier))
    rw [exactField]
    exact move.licensed original translated domain_eq (fun _ => move.written_reindex earlier) (found.2 oldSlot)

private theorem cast_prefixes {before after : Arity J} (same : before = after) (ctx : Context target before)
    (found : AdaptiveGuards.PrefixReads (C := C) translated ctx) :
    AdaptiveGuards.PrefixReads (C := C) translated (cast (congrArg (Context target) same) ctx) := by
  cases same
  exact found

private theorem cast_licensed {before after : Arity J} (same : before = after) (ctx : Context target before)
    {i d} (value : Code target before.scope i d) (found : value.Licensed translated C (AdaptiveGuards.Writer ctx)) :
    (cast (congrArg (fun arity => Code target arity.scope i d) same) value).Licensed translated C
      (AdaptiveGuards.Writer (cast (congrArg (Context target) same) ctx)) := by
  cases same
  exact found

private theorem cast_cell_licensed {before after : Head J} (same : before = after) (ctx : Context target before.inputs)
    {d} (value : Code target before.inputs.scope before.sort d) (found : value.Licensed translated C (AdaptiveGuards.Writer ctx)) :
    (cast (congrArg (fun head => Code target head.inputs.scope head.sort d) same) value).Licensed translated C
      (AdaptiveGuards.Writer (cast (congrArg (fun head => Context target head.inputs) same) ctx)) := by
  cases same
  exact found

include domain_eq in
theorem target_prefixes (op : source.Operation)
    (found : AdaptiveGuards.PrefixReads (C := C) original (original.context op)) :
    AdaptiveGuards.PrefixReads (C := C) translated (translated.context (move.operation op)) := by
  rw [domain_eq op]
  exact cast_prefixes translated (congrArg Head.inputs (move.head_eq op).symm) _
    (move.prefixes original translated domain_eq (original.context op) found)

include domain_eq in
theorem target_code_licensed (op : source.Operation) {i d}
    (written : Code source (source.head op).inputs.scope i d)
    (found : written.Licensed original C (AdaptiveGuards.Writer (original.context op))) :
    (move.targetCode op written).Licensed translated C (AdaptiveGuards.Writer (translated.context (move.operation op))) := by
  rw [domain_eq op]
  exact cast_licensed translated (congrArg Head.inputs (move.head_eq op).symm) _ _
    (move.licensed original translated domain_eq (fun _ => move.written_reindex (original.context op)) found)

include domain_eq in
theorem target_cell_code_licensed (op : source.Operation) {d}
    (written : Code source (source.head op).inputs.scope (source.head op).sort d)
    (found : written.Licensed original C (AdaptiveGuards.Writer (original.context op))) :
    (move.targetCellCode op written).Licensed translated C (AdaptiveGuards.Writer (translated.context (move.operation op))) := by
  rw [domain_eq op]
  exact cast_cell_licensed translated (move.head_eq op).symm _ _
    (move.licensed original translated domain_eq (fun _ => move.written_reindex (original.context op)) found)

end Domains

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.CheckedOperationTransport

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.BodyReassociation.ScopedAlignment

open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open Signature ConstructorCharts

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Old New OldLabel NewLabel : Type m}
  {old : Table SortLabel VarLabel Token Old OldLabel} {new : Table SortLabel VarLabel Token New NewLabel}
  {sorts : Names SortLabel J.Obj} {oldHeader : Table.Checked sorts old} {newHeader : Table.Checked sorts new}
  {addresses : Addresses old new} {alignment : CheckedAlignment addresses oldHeader newHeader}
  (move : ScopedAlignment alignment)

/-- The actual transported scope retains every adaptive guard, including
all constructor prefixes, index laws and both signed cell endpoints. -/
theorem adaptive_conditions {source : DeclarativeRaw.Named.Source VarLabel oldHeader.names} (original : source.Scoped)
    (checked : AdaptiveGuards.Scoped.Conditions original.directShape C) :
    AdaptiveGuards.Scoped.Conditions (move.transportScope original).directShape C := by
  have domains := move.scoped_domain_on_forward original
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro op
    have found := move.forward.target_prefixes original.domains (move.transportScope original).domains domains
      (alignment.operation op) (checked.1 (alignment.operation op))
    rw [move.forward_back op] at found
    exact found
  · intro address
    exact move.forward.target_code_licensed original.domains (move.transportScope original).domains domains
      (original.indices address).op.val (original.indices address).body.code (checked.2.1 address)
  · intro name
    change (newHeader.signature.head (move.forward.operation (original.cells name).op.val)).cube = source.dimension name + 1
    rw [move.forward.head_eq]
    exact checked.2.2.1 name
  · rintro ⟨name, side⟩
    exact move.forward.target_cell_code_licensed original.domains (move.transportScope original).domains domains
      (original.cells name).op.val ((original.cells name).ends side).code (checked.2.2.2 (name, side))

theorem adaptive_check_replays {source : DeclarativeRaw.Named.Source VarLabel oldHeader.names} (original : source.Scoped)
    (solver : Assembly.{m}) (complete : solver.Complete) (checked : AdaptiveGuards.Scoped.Conditions original.directShape C) :
    AdaptiveGuards.Scoped.check (move.transportScope original).directShape C solver =
      some (AdaptiveGuards.Scoped.certify (move.transportScope original).directShape (move.adaptive_conditions original checked)) :=
  AdaptiveGuards.Scoped.check_replay _ solver complete (move.adaptive_conditions original checked)

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.BodyReassociation.ScopedAlignment

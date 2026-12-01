import CubicalSignatureAppendGuardSplit
import CubicalSignatureAcceptedAppendRelative

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction

open DeclarativeRaw (Assembly)
open DeclarativeRaw
open DeclarativeRaw.Named (Names)
open GuardTransitivity.Local (PrefixSupport)
open Independent.AppendCommutation
open Signature

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Old New OldLabel NewLabel : Type m}
  {old : Table SortLabel VarLabel Token Old OldLabel} {new : Table SortLabel VarLabel Token New NewLabel}
  {sorts : Names SortLabel J.Obj} (before : Table.Checked sorts old) (after : Table.Checked sorts new)

local notation "Joined" => Table.appendChecked old new sorts before after
local notation "Inject" => Table.oldTyped old new sorts before after
local notation "OriginalRows" => before.signature.profile C
set_option quotPrecheck false in
local notation "JoinedRows" => (Joined).signature.profile C

section GuardSyntax

variable {scope : DemandScope.{m,m,m} J}

def widenedTerm (C : DiagramChain.{m,m,m,m} S J) :
    ∀ {i d}, DemandTerm (OriginalRows) scope i d → DemandTerm (JoinedRows) scope i d
  | _, _, .var name => .var name
  | _, _, .restrict face term => .restrict face (widenedTerm C term)
  | _, _, .project arrow term => .project arrow (widenedTerm C term)
  | _, _, .call op args =>
    DemandTerm.call (R := JoinedRows) (Inject op) (fun (slot : (OriginalRows).Slot op) => widenedTerm C (args slot))

def widenedTest (C : DiagramChain.{m,m,m,m} S J) :
    DemandTest (OriginalRows) scope → DemandTest (JoinedRows) scope
  | .defined term => .defined (widenedTerm before after C term)
  | .equal first next => .equal (widenedTerm before after C first) (widenedTerm before after C next)

theorem widened_code_lower {i d} (written : Code before.signature scope i d) :
    (code before after written).lower C = widenedTerm before after C (written.lower C) := by
  induction written with
  | var _ => rfl
  | restrict face _ ih => exact congrArg (DemandTerm.restrict face) ih
  | project arrow _ ih => exact congrArg (DemandTerm.project arrow) ih
  | apply op _ ih =>
    exact congrArg (DemandTerm.call (R := JoinedRows) (Inject op)) (funext ih)

theorem widened_term_substitute {target : DemandScope.{m,m,m} J}
    (entries : DemandSubstitution (OriginalRows) scope target) {i d} (term : DemandTerm (OriginalRows) scope i d) :
    widenedTerm before after C (term.substitutePositive entries) =
      (widenedTerm before after C term).substitutePositive (fun place => widenedTerm before after C (entries place)) := by
  induction term with
  | var _ => rfl
  | restrict face _ ih => exact congrArg (DemandTerm.restrict face) ih
  | project arrow _ ih => exact congrArg (DemandTerm.project arrow) ih
  | call op _ ih =>
    exact congrArg (DemandTerm.call (R := JoinedRows) (Inject op)) (funext ih)

theorem widened_test_substitute {target : DemandScope.{m,m,m} J}
    (entries : DemandSubstitution (OriginalRows) scope target) (test : DemandTest (OriginalRows) scope) :
    widenedTest before after C (test.substitutePositive entries) =
      (widenedTest before after C test).substitutePositive (fun place => widenedTerm before after C (entries place)) := by
  cases test <;> simp only [DemandTest.substitutePositive, widenedTest, widened_term_substitute]

end GuardSyntax

def originalGuard : ∀ {arity : Arity J} (context : Context before.signature arity),
    (typedContext before after context).Guard → context.Guard
  | _, .empty, impossible => impossible.elim
  | _, .extend earlier fields, guard =>
    match (show Sum (typedContext before after earlier).Guard
        {tag // ((fields tag).map (typedIndex before after)).isSome} from guard) with
    | Sum.inl inherited => Sum.inl (originalGuard earlier inherited)
    | Sum.inr actual => Sum.inr ⟨actual.val, by simpa only [Option.isSome_map] using actual.property⟩

/-- Every guard of an inherited domain reads exactly the widening of
    the old test, including its lexical substitutions. -/
theorem context_test {arity : Arity J} (context : Context before.signature arity)
    (guard : (typedContext before after context).Guard) :
    (typedContext before after context).test C guard =
      widenedTest before after C (context.test C (originalGuard before after context guard)) := by
  induction context with
  | empty => exact guard.elim
  | @extend prior I sort cube earlier fields ih =>
    let weaken : DemandSubstitution (OriginalRows) prior.scope (Arity.extend prior I sort cube).scope :=
      fun name => DemandTerm.var (scope := (Arity.extend prior I sort cube).scope) (Sum.inl name)
    rcases guard with (old | new)
    · simp only [typedContext, Context.test, originalGuard]
      rw [ih old]
      exact (widened_test_substitute before after weaken (earlier.test C (originalGuard before after earlier old))).symm
    · let present : (fields new.val).isSome := by simpa only [Option.isSome_map] using new.property
      let field := (fields new.val).get present
      let checked : IndexAt (Joined).signature prior.scope (sort new.val) (cube new.val) :=
        ((fields new.val).map (typedIndex before after)).get new.property
      have observed : checked = typedIndex before after field := Option.get_map
      let weakenNew : DemandSubstitution (JoinedRows) prior.scope (Arity.extend prior I sort cube).scope :=
        fun name => DemandTerm.var (scope := (Arity.extend prior I sort cube).scope) (Sum.inl name)
      let request (fibre : IndexAt (Joined).signature prior.scope (sort new.val) (cube new.val)) :
          DemandTest (JoinedRows) (Arity.extend prior I sort cube).scope :=
        .equal (.project fibre.project (.restrict fibre.restrict (DemandTerm.var (scope := (Arity.extend prior I sort cube).scope) (Sum.inr new.val))))
          ((fibre.expected.lower C).substitutePositive weakenNew)
      change request checked = _
      calc
        _ = request (typedIndex before after field) := congrArg request observed
        _ = _ := by
          simp only [Context.test, originalGuard, widenedTest, widenedTerm]
          apply congrArg (DemandTest.equal
            (.project field.project (.restrict field.restrict (DemandTerm.var (scope := (Arity.extend prior I sort cube).scope) (Sum.inr new.val)))))
          exact (congrArg (fun body => body.substitutePositive weakenNew) (widened_code_lower before after field.expected)).trans
            (widened_term_substitute before after weaken (field.expected.lower C)).symm

section Supports

variable {arity : Arity J} {oldContext : Context before.signature arity} {newContext : Context (Table.appendChecked old new sorts before after).signature arity}
  (original : PrefixSupport C oldContext) (enlarged : PrefixSupport C newContext)

/-- A semantic morphism of local policies transports any certified
    query, independently of the position of a particular occurrence. -/
def PreservesQueries : Prop :=
  ∀ query, original.CertifiedQuery query → enlarged.CertifiedQuery (widenedTest before after C query)

open DemandComparison (Packed pack)

private def widenedPoint (C : DiagramChain.{m,m,m,m} S J) (value : Packed (OriginalRows) arity.scope) :
    Packed (JoinedRows) arity.scope :=
  ⟨value.1, value.2.1, widenedTerm before after C value.2.2⟩

variable (premises : ∀ q, q ∈ original.basis → widenedTest before after C q ∈ enlarged.basis)

include premises in
private theorem edge_forward {x y : Packed (OriginalRows) arity.scope}
    (read : (x,y) ∈ GuardTransitivity.edges original.basis) :
    (widenedPoint (arity := arity) before after C x, widenedPoint (arity := arity) before after C y) ∈
      GuardTransitivity.edges enlarged.basis := by
  obtain ⟨test, present, found⟩ := List.mem_filterMap.mp read
  cases test with
  | defined term => cases found
  | equal lhs rhs =>
    cases found
    exact List.mem_filterMap.mpr ⟨_, premises _ present, rfl⟩

include premises in
private theorem path_forward {x y : Packed (OriginalRows) arity.scope}
    (read : FiniteGuardPaths.Path (GuardTransitivity.Edge original.basis) x y) :
    FiniteGuardPaths.Path (GuardTransitivity.Edge enlarged.basis)
      (widenedPoint (arity := arity) before after C x) (widenedPoint (arity := arity) before after C y) := by
  induction read with
  | edge allowed =>
    refine .edge ?_
    rcases allowed with forward | backward
    · exact Or.inl (edge_forward before after original enlarged premises forward)
    · exact Or.inr (edge_forward before after original enlarged premises backward)
  | trans _ _ preceding following => exact .trans preceding following

include premises in
/-- It suffices to retain all translated written premises and the
    comparisons on translated queries. The finite path proof is
    transported here rather than supplied by the policy. -/
theorem preserves_of_basis
    (comparison : ∀ q, (original.comparison q).isSome →
      (enlarged.comparison (widenedTest before after C q)).isSome) :
    PreservesQueries before after original enlarged := by
  intro query evidence
  refine ⟨comparison query evidence.1, ?_⟩
  cases query with
  | defined term => exact premises _ evidence.2
  | equal lhs rhs =>
    exact path_forward before after original enlarged premises evidence.2

end Supports

section Codes

variable (original : Signature.Domains before.signature)
  (enlarged : Signature.Domains (Table.appendChecked old new sorts before after).signature)
  (domainEq : ∀ op, enlarged.context (Table.oldTyped old new sorts before after op) =
    typedContext before after (original.context op))

include domainEq in
private theorem guard_reads {op : before.signature.Operation}
    (tag : (enlarged.context (Inject op)).Guard) :
    ∃ oldTag : (original.context op).Guard,
      (enlarged.context (Inject op)).test C tag =
        widenedTest before after C ((original.context op).test C oldTag) := by
  revert tag
  rw [domainEq op]
  intro tag
  exact ⟨originalGuard before after (original.context op) tag, context_test before after (original.context op) tag⟩

include domainEq in
/-- Guard transport is structural in the typed expression, with all
    actual indexed operands and guards kept at every application. -/
theorem code_conditions {arity : Arity J}
    {first : Context before.signature arity} {next : Context (Joined).signature arity}
    (firstPolicy : PrefixSupport C first) (nextPolicy : PrefixSupport C next)
    (policy : PreservesQueries before after firstPolicy nextPolicy)
    {i d} (written : Code before.signature arity.scope i d)
    (read : LocalCode.Conditions original firstPolicy written) :
    LocalCode.Conditions enlarged nextPolicy (code before after written) := by
  induction written with
  | var _ => exact True.intro
  | restrict face _ ih => exact ih read
  | project arrow _ ih => exact ih read
  | apply op args ih =>
    refine ⟨fun slot => ih slot (read.1 slot), ?_⟩
    intro tag
    obtain ⟨beforeTag, profile⟩ := guard_reads before after original enlarged domainEq tag
    let tuple : DemandSubstitution (OriginalRows) (before.signature.head op).inputs.scope arity.scope :=
      fun slot => (args slot).lower C
    let query := (original.context op).test C beforeTag
    have exactRead : LocalCode.Conditions original firstPolicy (.apply op args) := read
    have renamed := policy (query.substitutePositive tuple) (exactRead.2 beforeTag)
    have same :
        ((enlarged.context (Inject op)).test C tag).substitutePositive
          (fun slot => (code before after (args slot)).lower C) =
        widenedTest before after C (query.substitutePositive tuple) := by
      have argsEq : (fun slot => (code before after (args slot)).lower C) =
          (fun slot => widenedTerm before after C (tuple slot)) :=
        funext fun slot => widened_code_lower before after (args slot)
      exact (congrArg (fun test => test.substitutePositive (fun slot => (code before after (args slot)).lower C)) profile).trans
        ((congrArg ((widenedTest before after C query).substitutePositive) argsEq).trans
          (widened_test_substitute before after tuple query).symm)
    exact same.symm ▸ renamed

/-- The proper prefixes that can actually be queried when the final
    dependent telescope is checked. -/
inductive ProperPrefix {arity : Arity J} (earlier : Context before.signature arity) :
    ∀ {later : Arity J}, Context before.signature later → Prop where
  | immediate {I : Type m} {sort : I → J.Obj} {cube : I → Nat}
      (fields : ∀ slot, Option (IndexAt before.signature arity.scope (sort slot) (cube slot))) :
      ProperPrefix earlier (.extend earlier fields)
  | step {bound : Arity J} {context : Context before.signature bound}
      {I : Type m} {sort : I → J.Obj} {cube : I → Nat}
      (fields : ∀ slot, Option (IndexAt before.signature bound.scope (sort slot) (cube slot))) :
      ProperPrefix earlier context → ProperPrefix earlier (.extend context fields)

variable (firstPolicy : Named.Source.GuardPolicy (sig := before.signature) C)
  (nextPolicy : Named.Source.GuardPolicy (sig := (Table.appendChecked old new sorts before after).signature) C)

include domainEq in
theorem prefix_conditions {arity : Arity J} (context : Context before.signature arity)
    (carry : ∀ {prefixArity : Arity J} (earlier : Context before.signature prefixArity),
      ProperPrefix before earlier context →
      PreservesQueries before after (firstPolicy.earlier earlier)
        (nextPolicy.earlier (typedContext before after earlier)))
    (read : PrefixPlan.Conditions original (firstPolicy.planPrefix context)) :
    PrefixPlan.Conditions enlarged (nextPolicy.planPrefix (typedContext before after context)) := by
  induction context with
  | empty => exact True.intro
  | @extend prior I sort cube earlier fields ih =>
    refine ⟨ih (fun preceding present => carry preceding (.step fields present)) read.1, ?_⟩
    intro tag
    let beforeTag : {i // (fields i).isSome} := ⟨tag.val, by simpa only [Option.isSome_map] using tag.property⟩
    let oldIndex := (fields beforeTag.val).get beforeTag.property
    have same : ((fields tag.val).map (typedIndex before after)).get tag.property =
        typedIndex before after oldIndex := Option.get_map
    change LocalCode.Conditions enlarged (nextPolicy.earlier (typedContext before after earlier))
      (((fields tag.val).map (typedIndex before after)).get tag.property).expected
    rw [same]
    exact code_conditions before after original enlarged domainEq
      (firstPolicy.earlier earlier) (nextPolicy.earlier (typedContext before after earlier))
      (carry earlier (.immediate fields)) oldIndex.expected (read.2 beforeTag)

/-- A uniform morphism of policies on the old scope. It supplies a
    query-level preservation rule at corresponding prefixes and full
    law scopes, independently of their actual expression positions. -/
structure PolicyMorphism where
  atPrefix : ∀ (op : before.signature.Operation) {arity : Arity J} (earlier : Context before.signature arity),
    ProperPrefix before earlier (original.context op) →
      PreservesQueries before after (firstPolicy.earlier earlier)
        (nextPolicy.earlier (typedContext before after earlier))
  law : ∀ op : before.signature.Operation,
    PreservesQueries before after (firstPolicy.law op (original.context op))
      (nextPolicy.law (Inject op) (typedContext before after (original.context op)))

variable (sortEq : DecidableEq J.Obj) (solver : Assembly.{m})

include domainEq sortEq in
private theorem equation_conditions (complete : solver.Complete)
    (policy : PolicyMorphism before after original firstPolicy nextPolicy)
    {i : J.Obj} {d : Nat}
    {early : Named.Equation VarLabel before.names i d}
    {later : Named.Equation VarLabel (Joined).names i d}
    (same : later = namedEquation before after early)
    (oldLaw : early.Checked) (laterLaw : later.Checked)
    (read : LocalCode.Conditions original (firstPolicy.law oldLaw.op.val (original.context oldLaw.op.val)) oldLaw.body.code) :
    LocalCode.Conditions enlarged (nextPolicy.law laterLaw.op.val (enlarged.context laterLaw.op.val)) laterLaw.body.code := by
  subst later
  have exactLaw := scoped_equation_exact before after sortEq solver complete oldLaw laterLaw
  subst laterLaw
  change LocalCode.Conditions enlarged
    (nextPolicy.law (Inject oldLaw.op.val) (enlarged.context (Inject oldLaw.op.val)))
    (code before after oldLaw.body.code)
  rw [domainEq oldLaw.op.val]
  exact code_conditions before after original enlarged domainEq _ _ (policy.law oldLaw.op.val) _ read

include domainEq sortEq in
private theorem endpoint_conditions (complete : solver.Complete)
    (policy : PolicyMorphism before after original firstPolicy nextPolicy)
    {d : Nat} {early : Named.Cell VarLabel before.names d}
    {later : Named.Cell VarLabel (Joined).names d}
    (same : later = namedCell before after early)
    (oldCell : early.Checked) (laterCell : later.Checked)
    (dimension : (before.signature.head oldCell.op.val).cube = d + 1)
    (read : ∀ side, LocalCode.Conditions original
      (firstPolicy.law oldCell.op.val (original.context oldCell.op.val)) (oldCell.ends side).code) :
    ((Joined).signature.head laterCell.op.val).cube = d + 1 ∧
      ∀ side, LocalCode.Conditions enlarged
        (nextPolicy.law laterCell.op.val (enlarged.context laterCell.op.val)) (laterCell.ends side).code := by
  subst later
  have exactCell := scoped_cell_exact before after sortEq solver complete oldCell laterCell
  subst laterCell
  refine ⟨dimension, ?_⟩
  intro side
  change LocalCode.Conditions enlarged
    (nextPolicy.law (Inject oldCell.op.val) (enlarged.context (Inject oldCell.op.val)))
    (code before after (oldCell.ends side).code)
  rw [domainEq oldCell.op.val]
  exact code_conditions before after original enlarged domainEq _ _ (policy.law oldCell.op.val) _ (read side)

end Codes

section EntireSource

variable (sortEq : DecidableEq J.Obj) (solver : Assembly.{m})
  (raw : Body (J := J) old) (additions : Additions (J := J) old new)
  (widePolicy : ∀ header : Table.Checked sorts (Table.append old new),
    Named.Source.GuardPolicy (sig := header.signature) C)

/-- The inherited obligations follow from actual original acceptance and
    a single uniform policy morphism. No inherited position checks are
    assumed separately. -/
theorem inherited_from_checked (complete : solver.Complete)
    {oldNamed : Named.Source VarLabel before.names}
    (oldRead : raw.lower before sortEq solver = some oldNamed)
    (firstPolicy : Named.Source.GuardPolicy (sig := before.signature) C)
    (accepted : oldNamed.Accepted firstPolicy)
    (whole : ScopedPackage before after additions sortEq solver raw)
    (carry : PolicyMorphism before after accepted.named.domains firstPolicy (widePolicy (Joined))) :
    InheritedGuards whole widePolicy := by
  obtain ⟨widened, readWide, wideScope⟩ := whole
  have domainEq (op : before.signature.Operation) :
      wideScope.domains.context (Inject op) = typedContext before after (accepted.named.domains.context op) :=
    original_domains before after sortEq solver complete raw additions oldRead readWide accepted.named wideScope op
  obtain ⟨originalArgs, originalLaws, _, originalLaw, oldEq⟩ := raw.lower_exact before sortEq solver oldRead
  obtain ⟨wideArgs, wideLaws, _, wideLaw, wideEq⟩ :=
    (Body.append old new raw additions).lower_exact (Joined) sortEq solver readWide
  subst oldNamed
  subst widened
  refine ⟨?_, ?_, ?_⟩
  · intro op
    change PrefixPlan.Conditions wideScope.domains
      ((widePolicy (Joined)).planPrefix (wideScope.domains.context (Inject op)))
    rw [domainEq op]
    exact prefix_conditions before after accepted.named.domains wideScope.domains domainEq firstPolicy
      (widePolicy (Joined)) (accepted.named.domains.context op) (carry.atPrefix op) (accepted.guards.1 op)
  · intro i d law
    let oldRule := originalLaws ⟨i,d,law⟩
    let wideRule := wideLaws ⟨i,d,Sum.inl law⟩
    have same : wideRule = namedEquation before after oldRule :=
      Option.some.inj ((wideLaw ⟨i,d,Sum.inl law⟩).symm.trans
        (equation_lower_replay before after sortEq (raw.index law) oldRule (originalLaw ⟨i,d,law⟩)))
    let oldChecked := accepted.named.indices ⟨i,d,law⟩
    let newChecked := wideScope.indices ⟨i,d,Sum.inl law⟩
    exact equation_conditions before after accepted.named.domains wideScope.domains domainEq firstPolicy
      (widePolicy (Joined)) sortEq solver complete carry same oldChecked newChecked (accepted.guards.2.1 ⟨i,d,law⟩)
  · intro cell
    have same := cell_lower_commutes before after (raw.identity cell)
    exact endpoint_conditions before after accepted.named.domains wideScope.domains domainEq firstPolicy
      (widePolicy (Joined)) sortEq solver complete carry same (accepted.named.cells cell)
      (wideScope.cells (Sum.inl cell)) (accepted.guards.2.2.1 cell) (fun side => accepted.guards.2.2.2 (cell,side))

/-- Given original acceptance and a policy morphism, the checker of the
    independently assembled widened scope tests exactly the new guards. -/
theorem acceptance_iff_added_via_policy (complete : solver.Complete)
    {oldNamed : Named.Source VarLabel before.names}
    (oldRead : raw.lower before sortEq solver = some oldNamed)
    (firstPolicy : Named.Source.GuardPolicy (sig := before.signature) C)
    (accepted : oldNamed.Accepted firstPolicy)
    (whole : ScopedPackage before after additions sortEq solver raw)
    (carry : PolicyMorphism before after accepted.named.domains firstPolicy (widePolicy (Joined))) :
    (Independent.check (Body.append old new raw additions) sortEq solver widePolicy).isSome ↔
      AddedGuards whole widePolicy :=
  acceptance_iff_added whole widePolicy complete
    (inherited_from_checked before after sortEq solver raw additions widePolicy complete oldRead firstPolicy accepted whole carry)

/-- Assemble the joined scope from a compiled original package and
    independent new readings, before any guard check of the whole
    widened source. Each successful added check gives the actual
    compiler result at the assembled scope. -/
theorem append_from_checked_original (complete : solver.Complete)
    (firstPolicy : ∀ header : Table.Checked sorts old, Named.Source.GuardPolicy (sig := header.signature) C)
    (accepted : Compiled raw sortEq solver firstPolicy)
    (newRead : (NewRead.check accepted.headers after additions sortEq solver).isSome)
    (carry : PolicyMorphism accepted.headers after accepted.result.named.domains (firstPolicy accepted.headers)
      (widePolicy (Table.appendChecked old new sorts accepted.headers after))) :
    ∃ whole : ScopedPackage accepted.headers after additions sortEq solver raw,
      ((Independent.check (Body.append old new raw additions) sortEq solver widePolicy).isSome ↔
        AddedGuards whole widePolicy) ∧
      ∀ _ : AddedGuards whole widePolicy, ∃ guards,
        Independent.check (Body.append old new raw additions) sortEq solver widePolicy =
          some (whole.accept widePolicy guards) := by
  obtain ⟨whole⟩ := scope_from_checked_fragments accepted.headers after additions sortEq solver raw complete
    firstPolicy accepted rfl newRead
  have inherited := inherited_from_checked accepted.headers after sortEq solver raw additions widePolicy complete
    accepted.bodyRead (firstPolicy accepted.headers) accepted.result whole carry
  refine ⟨whole, acceptance_iff_added whole widePolicy complete inherited, ?_⟩
  intro added
  let guards := (guards_iff whole widePolicy).mpr ⟨inherited, added⟩
  exact ⟨guards, whole.accept_replay widePolicy complete guards⟩

end EntireSource

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction

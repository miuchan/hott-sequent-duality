import CubicalSignatureAdaptiveGuardReadings

namespace NatCubical.Glue.Sections.PrincipalMatching

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {R : SupportBoundRowChain.{m,m,m,m,m,m,m} C}
  {source middle target : DemandScope.{m,m,m} J}

namespace DemandTerm

theorem substitutePositive_variables {i d} (term : DemandTerm R source i d) :
    term.substitutePositive (fun slot => .var slot) = term := by
  induction term with
  | var => rfl
  | restrict sub _ body => exact congrArg (DemandTerm.restrict sub) body
  | project arrow _ body => exact congrArg (DemandTerm.project arrow) body
  | call op _ bodies => exact congrArg (DemandTerm.call (R := R) (scope := source) op) (funext bodies)

theorem substitutePositive_compose (first : DemandSubstitution R source middle) (next : DemandSubstitution R middle target)
    {i d} (term : DemandTerm R source i d) :
    (term.substitutePositive first).substitutePositive next =
      term.substitutePositive (fun slot => (first slot).substitutePositive next) := by
  induction term with
  | var => rfl
  | restrict sub _ body => exact congrArg (DemandTerm.restrict sub) body
  | project arrow _ body => exact congrArg (DemandTerm.project arrow) body
  | call op _ bodies => exact congrArg (DemandTerm.call (R := R) (scope := target) op) (funext bodies)

end DemandTerm

namespace DemandTest

theorem substitutePositive_variables (query : DemandTest R source) :
    query.substitutePositive (fun slot => .var slot) = query := by
  cases query <;> simp only [DemandTest.substitutePositive, DemandTerm.substitutePositive_variables]

theorem substitutePositive_compose (first : DemandSubstitution R source middle) (next : DemandSubstitution R middle target)
    (query : DemandTest R source) :
    (query.substitutePositive first).substitutePositive next =
      query.substitutePositive (fun slot => (first slot).substitutePositive next) := by
  cases query <;> simp only [DemandTest.substitutePositive, DemandTerm.substitutePositive_compose]

end DemandTest

namespace DecodedConstructors.AdaptiveGuards

open DemandComparison (Packed pack)

variable (entries : DemandSubstitution R source target)

private def substituteVertex (vertex : Packed R source) : Packed R target :=
  pack (vertex.2.2.substitutePositive entries)

private theorem reverse_path {written : DemandTest R target → Prop}
    {first next : Packed R target} (proof : FiniteGuardPaths.Path (Edge written) first next) :
    FiniteGuardPaths.Path (Edge written) next first := by
  induction proof with
  | edge read =>
    obtain ⟨query, present, orientation⟩ := read
    exact .edge ⟨query, present, orientation.symm⟩
  | trans _ _ first next => exact .trans next first

/-- Each written source premise may be discharged by any legitimate
    target proof at its substituted expression. A source chain of
    equalities therefore becomes a target chain, with its actual edges. -/
theorem known_substitute {before : DemandTest R source → Prop} {after : DemandTest R target → Prop}
    (premises : ∀ query, before query → Known after (query.substitutePositive entries))
    {query : DemandTest R source} (checked : Known before query) :
    Known after (query.substitutePositive entries) := by
  have move {first next : Packed R source} (path : FiniteGuardPaths.Path (Edge before) first next) :
      FiniteGuardPaths.Path (Edge after) (substituteVertex entries first) (substituteVertex entries next) := by
    induction path with
    | edge step =>
      obtain ⟨original, written, orientation⟩ := step
      have accepted := premises original written
      cases original with
      | defined term =>
        rcases orientation with impossible | impossible <;> cases impossible
      | equal lhs rhs =>
        change FiniteGuardPaths.Path (Edge after) (substituteVertex entries (pack lhs))
          (substituteVertex entries (pack rhs)) at accepted
        rcases orientation with forward | backward
        · have selected := Prod.mk.inj (Option.some.inj forward)
          cases selected.1
          cases selected.2
          exact accepted
        · have selected := Prod.mk.inj (Option.some.inj backward)
          cases selected.1
          cases selected.2
          exact reverse_path accepted
    | trans _ _ first next => exact .trans first next
  cases query with
  | defined term => exact premises (.defined term) checked
  | equal lhs rhs => exact move checked

end DecodedConstructors.AdaptiveGuards

namespace DecodedConstructors.Signature.Code.Licensed

variable {sig : DecodedConstructors.Signature J} {domains : DecodedConstructors.Signature.Domains sig}
  {before : DemandTest (sig.profile C) source → Prop} {after : DemandTest (sig.profile C) target → Prop}
  (entries : Substitution sig source target)

/-- A typed substitution preserves constructor licenses when its entries
    have licenses and each demanded guard transports to the actual target. -/
theorem substitute
    (values : ∀ slot, (entries slot).Licensed domains C after)
    (premises : ∀ query, before query → after (query.substitutePositive (fun slot => (entries slot).lower C)))
    {i d} {body : Code sig source i d} (licensed : body.Licensed domains C before) :
    (body.substitute entries).Licensed domains C after := by
  induction licensed with
  | var slot => exact values slot
  | restrict sub _ child => exact .restrict sub child
  | project arrow _ child => exact .project arrow child
  | apply op children _ tests licenses =>
    refine .apply op (fun slot => (children slot).substitute entries) licenses (fun guard => ?_)
    have moved := premises _ (tests guard)
    rw [DemandTest.substitutePositive_compose] at moved
    simpa only [Code.lower_substitute] using moved

end DecodedConstructors.Signature.Code.Licensed

namespace DecodedConstructors.AdaptiveGuards

open Signature (Context Code Domains)
open DeclarativeRaw (PrefixAssumptions)

section Assignments

variable {sig : DecodedConstructors.Signature J} (domains : Domains sig)
  {a b c : Arity J} (before : Context sig a) (after : Context sig b)

/-- All source guards are checked once at their actual substituted
    expressions. Every use in a licensed body follows from this data. -/
structure GuardedSubstitution where
  values : Code.Substitution sig a.scope b.scope
  licenses : ∀ slot, (values slot).Licensed domains C (Writer after)
  premises : ∀ guard : before.Guard,
    Writer after ((before.test C guard).substitutePositive (fun slot => (values slot).lower C))

namespace GuardedSubstitution

variable {domains before after} (entry : GuardedSubstitution (C := C) domains before after)

theorem transports {query : DemandTest (sig.profile C) a.scope} (known : Writer before query) :
    Writer after (query.substitutePositive (fun slot => (entry.values slot).lower C)) := by
  apply known_substitute _ _ known
  rintro _ ⟨guard, rfl⟩
  exact entry.premises guard

theorem licenses_cut {i d} {body : Code sig a.scope i d} (licensed : body.Licensed domains C (Writer before)) :
    (body.substitute entry.values).Licensed domains C (Writer after) :=
  licensed.substitute entry.values entry.licenses (fun _ => entry.transports)

/-- A saturated constructor call consumes the guards supplied by its
    actual input assignment, including all externally indexed slots. -/
theorem licenses_call {op : sig.Operation}
    (operands : GuardedSubstitution (C := C) domains (domains.context op) after) :
    (Code.apply op operands.values).Licensed domains C (Writer after) :=
  .apply op operands.values operands.licenses operands.premises

/-- The assignment of a licensed call has exactly the same body and
    dictated dependent slots as the call whose guards it supplies. -/
theorem licensed_call_iff {op : sig.Operation}
    (values : Code.Substitution sig (sig.head op).inputs.scope b.scope) :
    (Code.apply op values).Licensed domains C (Writer after) ↔
      ∃ operands : GuardedSubstitution (C := C) domains (domains.context op) after, operands.values = values := by
  constructor
  · intro proof
    have expose {i d} {body : Code sig b.scope i d} (licensed : body.Licensed domains C (Writer after)) :
        match body with
        | .apply op arguments =>
          ∃ operands : GuardedSubstitution (C := C) domains (domains.context op) after, operands.values = arguments
        | _ => True := by
      cases licensed with
      | apply _ arguments children premises => exact ⟨⟨arguments, children, premises⟩, rfl⟩
      | _ => exact True.intro
    exact expose proof
  · rintro ⟨operands, rfl⟩
    exact licenses_call operands

/-- Exact matches with written target guards provide the substitution
    premises directly, without a separate per-application witness. -/
def ofWritten (values : Code.Substitution sig a.scope b.scope)
    (licenses : ∀ slot, (values slot).Licensed domains C (Writer after))
    (guardNames : ∀ original : before.Guard, ∃ actual : after.Guard,
      after.test C actual = (before.test C original).substitutePositive (fun slot => (values slot).lower C)) :
    GuardedSubstitution (C := C) domains before after where
  values := values
  licenses := licenses
  premises guard := written_known _ _ (guardNames guard)

def identity (context : Context sig a) : GuardedSubstitution (C := C) domains context context :=
  ofWritten (fun slot => .var slot) (fun slot => .var slot)
    (fun guard => ⟨guard, (DemandTest.substitutePositive_variables _).symm⟩)

def empty : GuardedSubstitution (C := C) domains (.empty : Context sig .empty) after where
  values slot := slot.elim
  licenses slot := slot.elim
  premises guard := guard.elim

section Extend

variable {I : Type m} {sort : I → J.Obj} {cube : I → Nat}
  (fields : ∀ tag, Option (Signature.IndexAt sig a.scope (sort tag) (cube tag)))

/-- Add a family of actual arguments to the checked earlier inputs.
    Each new index comparison is made in that already substituted
    telescope. All inherited guard proofs are generated by weakening. -/
def extend (arguments : ∀ tag, Code sig b.scope (sort tag) (cube tag))
    (licensed : ∀ tag, (arguments tag).Licensed domains C (Writer after))
    (indices : ∀ entryTag : {tag // (fields tag).isSome},
      let index := (fields entryTag.val).get entryTag.property
      Writer after (.equal
        (.project index.project (.restrict index.restrict ((arguments entryTag.val).lower C)))
        ((index.expected.substitute entry.values).lower C))) :
    GuardedSubstitution (C := C) domains (.extend before fields) after where
  values := fun slot => match slot with
    | .inl old => entry.values old
    | .inr tag => arguments tag
  licenses := fun slot => match slot with
    | .inl old => entry.licenses old
    | .inr tag => licensed tag
  premises := by
    intro guard
    cases guard with
    | inl inherited =>
      simp only [Signature.Context.test]
      rw (config := { transparency := .default }) [DemandTest.substitutePositive_compose]
      exact entry.premises inherited
    | inr tag =>
      simp only [Signature.Context.test, DemandTest.substitutePositive, DemandTerm.substitutePositive]
      rw (config := { transparency := .default }) [DemandTerm.substitutePositive_compose]
      have checked := indices tag
      dsimp only at checked
      rw [Code.lower_substitute] at checked
      exact checked

/-- A real lexical binder keeps old guards by the inclusion of their
    positions. No guards of the extra fields are required for weakening. -/
def weaken : GuardedSubstitution (C := C) domains before (.extend before fields) := by
  let includeSlot : Code.Substitution sig a.scope (Arity.extend a I sort cube).scope :=
    fun slot => Code.var (scope := (Arity.extend a I sort cube).scope) (Sum.inl slot)
  exact ofWritten (before := before) (after := .extend before fields) includeSlot
    (fun slot => Code.Licensed.var (scope := (Arity.extend a I sort cube).scope) (Sum.inl slot))
    (fun guard => ⟨.inl guard, rfl⟩)

end Extend

/-- Composed captures obtain their guards from the checked intermediate
    substitution, even when it used a different chain for a premise. -/
def thenSubstitute {last : Context sig c} (next : GuardedSubstitution (C := C) domains after last) :
    GuardedSubstitution (C := C) domains before last where
  values := fun slot => (entry.values slot).substitute next.values
  licenses := fun slot => next.licenses_cut (entry.licenses slot)
  premises guard := by
    have transported := next.transports (entry.premises guard)
    rw [DemandTest.substitutePositive_compose] at transported
    simpa only [Code.lower_substitute] using transported

end GuardedSubstitution

end Assignments

end DecodedConstructors.AdaptiveGuards

end NatCubical.Glue.Sections.PrincipalMatching

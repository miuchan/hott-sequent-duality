import CubicalSignatureAppendPolicyConstruction
import CubicalSignatureNamedLocalExample

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction

open DeclarativeRaw (Assembly)
open DeclarativeRaw
open DeclarativeRaw.Named (Names)
open GuardTransitivity.Local (PrefixSupport Vertex)
open DemandComparison (Packed pack)
open Signature

universe m

namespace LocalOverlay

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J} {arity : Arity J} {context : Context sig arity}

local notation "Test" => DemandTest (sig.profile C) arity.scope

private theorem edge_monotone {first next : List Test}
    (includes : ∀ query, query ∈ first → query ∈ next)
    {x y : Packed (sig.profile C) arity.scope} (old : (x,y) ∈ GuardTransitivity.edges first) :
    (x,y) ∈ GuardTransitivity.edges next := by
  obtain ⟨witness, listed, ends⟩ := List.mem_filterMap.mp old
  exact List.mem_filterMap.mpr ⟨witness, includes witness listed, ends⟩

private theorem path_monotone {first next : List Test}
    (includes : ∀ query, query ∈ first → query ∈ next)
    {x y : Packed (sig.profile C) arity.scope}
    (old : FiniteGuardPaths.Path (GuardTransitivity.Edge first) x y) :
    FiniteGuardPaths.Path (GuardTransitivity.Edge next) x y := by
  induction old with
  | edge edge =>
    rcases edge with forward | backward
    · exact .edge (Or.inl (edge_monotone includes forward))
    · exact .edge (Or.inr (edge_monotone includes backward))
  | trans _ _ preceding following => exact .trans preceding following

theorem known_monotone {first next : List Test}
    (includes : ∀ query, query ∈ first → query ∈ next) {query : Test}
    (old : GuardTransitivity.Known first query) : GuardTransitivity.Known next query := by
  cases query with
  | defined term => exact includes _ old
  | equal lhs rhs => exact path_monotone includes old

/-- The additional written premises have a common scope with the old
    policy. Comparisons cover the actual finite union vocabulary of a
    given query, including formerly certified queries. -/
structure Extension (original : PrefixSupport C context) where
  added : List Test
  written : ∀ query, query ∈ added → DeclarativeRaw.PrefixAssumptions C context query
  comparison : ∀ query, Option (DecidableEq (Vertex (original.basis ++ added) query))
  coversOriginal : ∀ query, original.CertifiedQuery query → (comparison query).isSome

variable (original : PrefixSupport C context) (extra : Extension original)
  (gate : DemandTest (sig.profile C) arity.scope → Bool)

private def localComparison (query : Test) : Option (DecidableEq (Vertex (original.basis ++ extra.added) query)) :=
  if gate query then
    match original.decides query with
    | .isTrue _ => extra.comparison query
    | .isFalse _ => none
  else extra.comparison query

/-- At a protected query, consult the original certification before
    offering the merged comparison. Other queries use the union. -/
def support : PrefixSupport C context where
  basis := original.basis ++ extra.added
  written query present := by
    rcases List.mem_append.mp present with old | new
    · exact original.written query old
    · exact extra.written query new
  comparison := localComparison original extra gate

theorem retains_original {query : Test} (read : original.CertifiedQuery query) :
    (support original extra gate).CertifiedQuery query := by
  constructor
  · have available := extra.coversOriginal query read
    change (localComparison original extra gate query).isSome = true
    unfold localComparison
    split
    · cases original.decides query with
      | isTrue _ => exact available
      | isFalse impossible => exact (impossible read).elim
    · exact available
  · exact known_monotone (fun _ old => List.mem_append_left _ old) read.2

/-- Protected queries have exactly the old certification, even if extra
    premises would give a new path between old terms. -/
theorem protected_exact (query : Test) (kept : gate query = true) :
    (support original extra gate).CertifiedQuery query ↔ original.CertifiedQuery query := by
  constructor
  · intro checked
    have available := checked.1
    change (localComparison original extra gate query).isSome = true at available
    unfold localComparison at available
    rw [ite_eq_left kept] at available
    cases decided : original.decides query with
    | isTrue proof => exact proof
    | isFalse _ =>
      rw [decided] at available
      cases available
  · exact retains_original original extra gate

/-- Outside the protected part there is no further restriction on a
    union derivation or on its supplied local comparison. -/
theorem unprotected_exact (query : Test) (fresh : gate query = false) :
    (support original extra gate).CertifiedQuery query ↔
      (extra.comparison query).isSome ∧ GuardTransitivity.Known (original.basis ++ extra.added) query := by
  have comparison : localComparison original extra gate query = extra.comparison query := by
    unfold localComparison
    rw [ite_eq_right (by simp [fresh])]
  exact and_congr (Iff.of_eq (congrArg (fun choice => choice.isSome = true) comparison)) Iff.rfl

/-- A caller can leave a particular shared prefix unchanged. -/
def unchanged : Extension original where
  added := []
  written _ cannot := by cases cannot
  comparison query := (original.comparison query).map
    (fun compare => (List.append_nil original.basis).symm ▸ compare)
  coversOriginal query found := Option.isSome_map.trans found.1

end LocalOverlay

namespace SharedPolicy

open PolicyConstruction
open AppendCommutation (typedContext)

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Old New OldLabel NewLabel : Type m}
  {old : Table SortLabel VarLabel Token Old OldLabel} {new : Table SortLabel VarLabel Token New NewLabel}
  {sorts : Names SortLabel J.Obj} (before : Table.Checked sorts old) (after : Table.Checked sorts new)
  (solver : Assembly.{m}) (complete : solver.Complete)

local notation "Joined" => Table.appendChecked old new sorts before after
local notation "Inject" => Table.oldTyped old new sorts before after

variable (oldPolicy : Named.Source.GuardPolicy (sig := before.signature) C)
    (addedPolicy : Named.Source.GuardPolicy (sig := (Table.appendChecked old new sorts before after).signature) C)

local notation "Base" => PolicyConstruction.synthesize before after solver complete oldPolicy addedPolicy

/-- Extra support at shared prefixes is provided against the canonical
    lifted policy at their old reading. -/
abbrev SharedSupport :=
  ∀ {arity : Arity J} (context : Context before.signature arity),
    LocalOverlay.Extension (widenSupport before after solver complete (oldPolicy.earlier context))

variable (shared : SharedSupport before after solver complete oldPolicy)

/-- By default protect all old-shaped queries. The second policy
    admits union comparisons at previously unsupported queries while
    retaining every verdict the old comparison could give. -/
inductive Coverage
  | allOriginal
  | previouslyCompared

private def gate {arity : Arity J} {context : Context (Joined).signature arity}
    (coverage : Coverage) (base : PrefixSupport C context)
    (query : DemandTest ((Joined).signature.profile C) arity.scope) : Bool :=
  match coverage with
  | .allOriginal => (narrowTest before after solver query).isSome
  | .previouslyCompared => (base.comparison query).isSome

private def earlierAt (coverage : Coverage) {arity : Arity J} (context : Context (Joined).signature arity)
    (candidate : Option (NarrowedContext before after context)) : PrefixSupport C context :=
  match candidate with
  | none => addedPolicy.earlier context
  | some read =>
    let base := widenSupport before after solver complete (oldPolicy.earlier read.original)
    read.exact ▸ LocalOverlay.support base (shared read.original) (gate before after solver coverage base)

/-- Keep the known exact law routing. At shared prefixes add the
    supplied support with the specified protection of old queries. -/
def synthesize (coverage : Coverage) : Named.Source.GuardPolicy (sig := (Joined).signature) C where
  earlier context := earlierAt before after solver complete oldPolicy addedPolicy shared coverage context
    (narrowContext before after solver context)
  law := (Base).law

private theorem earlier_old (coverage : Coverage) {arity : Arity J} (context : Context before.signature arity) :
    (synthesize before after solver complete oldPolicy addedPolicy shared coverage).earlier (typedContext before after context) =
      LocalOverlay.support (widenSupport before after solver complete (oldPolicy.earlier context))
        (shared context) (gate before after solver coverage
          (widenSupport before after solver complete (oldPolicy.earlier context))) :=
  congrArg (earlierAt before after solver complete oldPolicy addedPolicy shared coverage (typedContext before after context))
    (narrowContext_round_trip before after solver complete context)

private theorem old_prefix_exact_at_gate (coverage : Coverage) {arity : Arity J} (context : Context before.signature arity)
    (query : DemandTest (before.signature.profile C) arity.scope)
    (kept : gate before after solver coverage (widenSupport before after solver complete (oldPolicy.earlier context))
      (widenedTest before after C query) = true) :
    ((synthesize before after solver complete oldPolicy addedPolicy shared coverage).earlier
      (typedContext before after context)).CertifiedQuery (widenedTest before after C query) ↔
      (oldPolicy.earlier context).CertifiedQuery query := by
  have rewriting := congrArg (fun (support : PrefixSupport C (typedContext before after context)) =>
    support.CertifiedQuery (widenedTest before after C query))
    (earlier_old before after solver complete oldPolicy addedPolicy shared coverage context)
  exact (Iff.of_eq rewriting).trans
    ((LocalOverlay.protected_exact _ _ _ _ kept).trans
      (widenSupport_exact before after solver complete (oldPolicy.earlier context) query))

/-- Complete old-query protection retains every original verdict. -/
theorem old_prefix_exact {arity : Arity J} (context : Context before.signature arity)
    (query : DemandTest (before.signature.profile C) arity.scope) :
    ((synthesize before after solver complete oldPolicy addedPolicy shared .allOriginal).earlier
      (typedContext before after context)).CertifiedQuery (widenedTest before after C query) ↔
      (oldPolicy.earlier context).CertifiedQuery query :=
  old_prefix_exact_at_gate before after solver complete oldPolicy addedPolicy shared .allOriginal context query
    (Option.isSome_of_eq_some (narrowTest_round_trip before after solver complete query))

/-- Extending the comparison coverage retains the old success or
    failure at every query which already had a comparison. -/
theorem comparable_prefix_exact {arity : Arity J} (context : Context before.signature arity)
    (query : DemandTest (before.signature.profile C) arity.scope)
    (compared : ((oldPolicy.earlier context).comparison query).isSome) :
    ((synthesize before after solver complete oldPolicy addedPolicy shared .previouslyCompared).earlier
      (typedContext before after context)).CertifiedQuery (widenedTest before after C query) ↔
      (oldPolicy.earlier context).CertifiedQuery query :=
  old_prefix_exact_at_gate before after solver complete oldPolicy addedPolicy shared .previouslyCompared context query
    ((widened_comparison_availability before after solver complete (oldPolicy.earlier context) query).trans compared)

/-- The opt-in coverage extension tests a previously unsupported
    query against the combined finite vocabulary and premises. -/
theorem uncompared_prefix_exact {arity : Arity J} (context : Context before.signature arity)
    (query : DemandTest (before.signature.profile C) arity.scope)
    (unsupported : ((oldPolicy.earlier context).comparison query).isSome = false) :
    let source := widenSupport before after solver complete (oldPolicy.earlier context)
    let widened := widenedTest before after C query
    ((synthesize before after solver complete oldPolicy addedPolicy shared .previouslyCompared).earlier
      (typedContext before after context)).CertifiedQuery widened ↔
      ((shared context).comparison widened).isSome ∧
        GuardTransitivity.Known (source.basis ++ (shared context).added) widened := by
  have rewriting := congrArg (fun (support : PrefixSupport C (typedContext before after context)) =>
    support.CertifiedQuery (widenedTest before after C query))
    (earlier_old before after solver complete oldPolicy addedPolicy shared .previouslyCompared context)
  exact (Iff.of_eq rewriting).trans (LocalOverlay.unprotected_exact _ _ _ _
    ((widened_comparison_availability before after solver complete (oldPolicy.earlier context) query).trans unsupported))

theorem shared_morphism (coverage : Coverage) (domains : Signature.Domains before.signature) :
    PolicyMorphism before after domains oldPolicy
      (synthesize before after solver complete oldPolicy addedPolicy shared coverage) where
  atPrefix := by
    intro _ arity context _ query certified
    have range := congrArg (fun (support : PrefixSupport C (typedContext before after context)) =>
      support.CertifiedQuery (widenedTest before after C query))
      (earlier_old before after solver complete oldPolicy addedPolicy shared coverage context)
    exact range.symm ▸ LocalOverlay.retains_original _ _ _
      (widenSupport_preserves before after solver complete (oldPolicy.earlier context) query certified)
  law op :=
    (PolicyConstruction.synthesized_morphism before after solver complete oldPolicy addedPolicy domains).law op

include complete in
private theorem header_eq (header : Table.Checked sorts (Table.append old new)) : (Joined) = header :=
  Option.some.inj ((Table.check_replay sorts (Table.append old new) solver complete (Joined)).symm.trans
    (Table.check_replay sorts (Table.append old new) solver complete header))

def compilerPolicy (coverage : Coverage) (header : Table.Checked sorts (Table.append old new)) :
    Named.Source.GuardPolicy (sig := header.signature) C :=
  header_eq before after solver complete header ▸ synthesize before after solver complete oldPolicy addedPolicy shared coverage

theorem compiler_morphism (coverage : Coverage) (domains : Signature.Domains before.signature) :
    PolicyMorphism before after domains oldPolicy
      (compilerPolicy before after solver complete oldPolicy addedPolicy shared coverage (Joined)) :=
  shared_morphism before after solver complete oldPolicy addedPolicy shared coverage domains

section Compiler

variable {sortEq : DecidableEq J.Obj} {raw : Body (J := J) old}
  (additions : Additions (J := J) old new)
  (firstPolicy : ∀ header : Table.Checked sorts old, Named.Source.GuardPolicy (sig := header.signature) C)
  (accepted : Compiled raw sortEq solver firstPolicy)
  (newPolicy : Named.Source.GuardPolicy
    (sig := (Table.appendChecked old new sorts accepted.headers after).signature) C)
  (overlays : SharedSupport accepted.headers after solver complete (firstPolicy accepted.headers))
  (coverage : Coverage)

local notation "CompiledPolicy" => compilerPolicy accepted.headers after solver complete
  (firstPolicy accepted.headers) newPolicy overlays coverage
local notation "Appended" => Body.append old new raw additions

/-- The original checked package and the independently checked new
    reads assemble the whole widened scope. Its synthesized shared
    policy leaves exactly the added guards to be discharged. -/
theorem compile_iff_added
    (readNew : (NewRead.check accepted.headers after additions sortEq solver).isSome) :
    ∃ scope : ScopedPackage accepted.headers after additions sortEq solver raw,
      ((Independent.check (Appended) sortEq solver CompiledPolicy).isSome ↔ AddedGuards scope CompiledPolicy) ∧
      ∀ _ : AddedGuards scope CompiledPolicy, ∃ guards,
        Independent.check (Appended) sortEq solver CompiledPolicy = some (scope.accept CompiledPolicy guards) :=
  append_from_checked_original after sortEq solver raw additions CompiledPolicy complete firstPolicy accepted readNew
    (compiler_morphism accepted.headers after solver complete (firstPolicy accepted.headers) newPolicy overlays coverage
      accepted.result.named.domains)

end Compiler

end SharedPolicy

namespace VerifiedOverlap

open DeclarativeRaw.NamedLocalExample

private def fromFailure {J : SortCategory.{m,m}} {S : DirectedStages.{m}}
    {C : DiagramChain.{m,m,m,m} S J} {signature : Signature J} {arity} {context : Context signature arity}
    {support : PrefixSupport C context} {query : DemandTest (signature.profile C) arity.scope}
    (_ : DeclarativeRaw.PrefixSupport.checkTest support query = none) := support

private def failureQuery {J : SortCategory.{m,m}} {S : DirectedStages.{m}}
    {C : DiagramChain.{m,m,m,m} S J} {signature : Signature J} {arity} {context : Context signature arity}
    {support : PrefixSupport C context} {query : DemandTest (signature.profile C) arity.scope}
    (_ : DeclarativeRaw.PrefixSupport.checkTest support query = none) := query

private def fromSuccess {J : SortCategory.{m,m}} {S : DirectedStages.{m}}
    {C : DiagramChain.{m,m,m,m} S J} {signature : Signature J} {arity} {context : Context signature arity}
    {support : PrefixSupport C context} {query : DemandTest (signature.profile C) arity.scope}
    (_ : (DeclarativeRaw.PrefixSupport.checkTest support query).isSome) := support

private abbrev original := fromFailure missing_guard_fails
private abbrev completeBasis := fromSuccess transitive_guard_resolves
private abbrev query := failureQuery missing_guard_fails

private noncomputable def overlay : LocalOverlay.Extension original where
  added := completeBasis.basis
  written := completeBasis.written
  comparison _ := some (Classical.typeDecidableEq _)
  coversOriginal _ _ := rfl

theorem original_query_comparable : (original.comparison query).isSome := by decide

/-- At the actual three-variable typed prefix, the new written premise
    completes the path when union certification is enabled. -/
theorem union_certifies_added_path :
    (LocalOverlay.support original overlay (fun _ => false)).CertifiedQuery query := by
  have available := (DeclarativeRaw.PrefixSupport.checkTest_iff completeBasis query).mp transitive_guard_resolves
  exact (LocalOverlay.unprotected_exact original overlay (fun _ => false) query rfl).mpr
    ⟨rfl, LocalOverlay.known_monotone (fun _ premise => List.mem_append_right _ premise) available.2⟩

/-- The same union retains the negative result when that actual
    original query is protected. -/
theorem protected_query_retains_rejection :
    ¬ (LocalOverlay.support original overlay (fun _ => true)).CertifiedQuery query := by
  intro got
  have old := (LocalOverlay.protected_exact original overlay (fun _ => true) query rfl).mp got
  have accepted := (DeclarativeRaw.PrefixSupport.checkTest_iff original query).mpr old
  have absent : DeclarativeRaw.PrefixSupport.checkTest original query = none := missing_guard_fails
  have impossible : false = true := (congrArg Option.isSome absent).symm.trans accepted
  cases impossible

end VerifiedOverlap

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction

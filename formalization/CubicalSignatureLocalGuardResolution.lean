import CubicalSignatureDeclarativeRaw
import CubicalSignatureGuardTransitivity

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.GuardTransitivity.Local

open DemandComparison (Packed pack)
open LedgerIteration

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {R : SupportBoundRowChain.{m,m,m,m,m,m,m} C} {scope : DemandScope.{m,m,m} J}

def definedTerm : DemandTest R scope → Option (Packed R scope)
  | .defined term => some (pack term)
  | .equal _ _ => none

def mentioned : DemandTest R scope → List (Packed R scope)
  | .defined term => [pack term]
  | .equal first next => [pack first, pack next]

variable (basis : List (DemandTest R scope)) (query : DemandTest R scope)

/-- A query compares full typed terms only at points that actually
    occur in the hypotheses or in that query. -/
def vocabulary := mentioned query ++ basis.flatMap mentioned

abbrev Vertex := {x : Packed R scope // x ∈ vocabulary basis query}

private theorem listed {test : DemandTest R scope} (fits : test ∈ basis) {x : Packed R scope}
    (mentionedHere : x ∈ mentioned test) : x ∈ vocabulary basis query :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨test, fits, mentionedHere⟩)

private theorem in_vocabulary {x : Packed R scope} (hits : x ∈ pivots basis) :
    x ∈ vocabulary basis query := by
  obtain ⟨⟨first, next⟩, edge, inPair⟩ := List.mem_flatMap.mp hits
  obtain ⟨test, premise, read⟩ := List.mem_filterMap.mp edge
  cases test with
  | defined _ => cases read
  | equal lhs rhs =>
    cases read
    exact listed basis query premise inPair

private def vertices (list : List (Packed R scope))
    (covered : ∀ x, x ∈ list → x ∈ vocabulary basis query) : List (Vertex basis query) :=
  list.attach.map fun item => ⟨item.val, covered item.val item.property⟩

private theorem vertex_mem (list : List (Packed R scope))
    (covered : ∀ x, x ∈ list → x ∈ vocabulary basis query) (x : Vertex basis query) :
    x ∈ vertices basis query list covered ↔ x.val ∈ list := by
  constructor
  · intro member
    obtain ⟨point, _, same⟩ := List.mem_map.mp member
    exact (congrArg Subtype.val same) ▸ point.property
  · intro member
    exact List.mem_map.mpr ⟨⟨x.val, member⟩, List.mem_attach _ _, rfl⟩

private def LocalEdge (x y : Vertex basis query) : Prop := Edge basis x.val y.val

private def edgeVertex (item : {pair // pair ∈ edges basis}) :
    Vertex basis query × Vertex basis query :=
  let known := edge_in_pivots basis item.val.1 item.val.2 (Or.inl item.property)
  (⟨item.val.1, in_vocabulary basis query known.1⟩, ⟨item.val.2, in_vocabulary basis query known.2⟩)

private theorem local_edge_membership (x y : Vertex basis query) :
    (x,y) ∈ (edges basis).attach.map (edgeVertex basis query) ↔ (x.val,y.val) ∈ edges basis := by
  constructor
  · intro present
    obtain ⟨actual, _, equal⟩ := List.mem_map.mp present
    have same := congrArg (fun pair : Vertex basis query × Vertex basis query => (pair.1.val, pair.2.val)) equal
    exact same ▸ actual.property
  · intro present
    exact List.mem_map.mpr ⟨⟨(x.val,y.val), present⟩, List.mem_attach _ _, rfl⟩

private def local_decision (comparison : DecidableEq (Vertex basis query)) (x y : Vertex basis query) :
    Decidable (LocalEdge basis query x y) :=
  letI := comparison
  decidable_of_iff
    ((x,y) ∈ (edges basis).attach.map (edgeVertex basis query) ∨
      (y,x) ∈ (edges basis).attach.map (edgeVertex basis query))
    (or_congr (local_edge_membership basis query x y) (local_edge_membership basis query y x))

private def localPivots : List (Vertex basis query) :=
  vertices basis query (pivots basis) (fun _ => in_vocabulary basis query)

private theorem local_closed (x y : Vertex basis query) (edge : LocalEdge basis query x y) :
    x ∈ localPivots basis query ∧ y ∈ localPivots basis query := by
  obtain ⟨first, next⟩ := edge_in_pivots basis x.val y.val edge
  exact ⟨(vertex_mem basis query _ _ x).mpr first, (vertex_mem basis query _ _ y).mpr next⟩

private theorem forget_path {x y : Vertex basis query}
    (path : FiniteGuardPaths.Path (LocalEdge basis query) x y) :
    FiniteGuardPaths.Path (Edge basis) x.val y.val := by
  induction path with
  | edge edge => exact .edge edge
  | trans _ _ first next => exact .trans first next

private theorem keep_path {x y : Packed R scope}
    (path : FiniteGuardPaths.Path (Edge basis) x y)
    (xin : x ∈ vocabulary basis query) (yin : y ∈ vocabulary basis query) :
    FiniteGuardPaths.Path (LocalEdge basis query) ⟨x, xin⟩ ⟨y, yin⟩ := by
  induction path with
  | edge edge => exact .edge edge
  | trans first _ before after =>
    have join := (FiniteGuardPaths.endpoints (Edge basis) (pivots basis) (edge_in_pivots basis) first).2
    have included := in_vocabulary basis query join
    exact .trans (before xin included) (after included yin)

private theorem listed_defs {x : Packed R scope} (present : x ∈ basis.filterMap definedTerm) :
    x ∈ vocabulary basis query := by
  obtain ⟨test, premise, equal⟩ := List.mem_filterMap.mp present
  cases test with
  | equal _ _ => cases equal
  | defined term =>
    cases equal
    exact listed basis query premise (by simp [mentioned])

private theorem defined_mem {i d} (term : DemandTerm R scope i d) :
    pack term ∈ basis.filterMap definedTerm ↔ DemandTest.defined term ∈ basis := by
  constructor
  · intro inList
    obtain ⟨written, premise, equal⟩ := List.mem_filterMap.mp inList
    cases written with
    | equal _ _ => cases equal
    | defined other =>
      dsimp [definedTerm] at equal
      cases (Option.some.inj equal)
      exact premise
  · intro belongs
    exact List.mem_filterMap.mpr ⟨.defined term, belongs, rfl⟩

/-- The decision is exact for the independent nonempty equality-path
    calculus, using equality only on the declared local vocabulary. -/
def decide : (query : DemandTest R scope) → DecidableEq (Vertex basis query) → Decidable (Known basis query)
  | .defined term, comparison =>
    letI := comparison
    let observed : Vertex basis (.defined term) := ⟨pack term, List.mem_append_left _ (by simp [mentioned])⟩
    let definitions := basis.filterMap definedTerm
    let supported := fun _ => listed_defs basis (.defined term)
    decidable_of_iff (observed ∈ vertices basis (.defined term) definitions supported)
      ((vertex_mem basis (.defined term) definitions supported observed).trans (defined_mem basis term))
  | .equal lhs rhs, comparison =>
    let query := DemandTest.equal lhs rhs
    let first : Vertex basis query := ⟨pack lhs, List.mem_append_left _ (by simp [mentioned, query])⟩
    let next : Vertex basis query := ⟨pack rhs, List.mem_append_left _ (by simp [mentioned, query])⟩
    let supported := localPivots basis query
    let paths := FiniteGuardPaths.via_iff (LocalEdge basis query) supported (local_closed basis query) (x := first) (y := next)
    match FiniteGuardPaths.decideVia (LocalEdge basis query) (local_decision basis query comparison) supported first next with
    | .isTrue proved => .isTrue (forget_path basis query (paths.mp proved))
    | .isFalse missed => .isFalse fun known =>
      missed (paths.mpr (keep_path basis query known first.property next.property))

/-- The selected basis consists of actual guards from one typed prefix.
    Its comparisons are indexed by the particular demand. -/
structure PrefixSupport (C : DiagramChain.{m,m,m,m} S J) {sig : Signature J} {arity : Arity J}
    (earlier : Signature.Context sig arity) where
  basis : List (DemandTest (sig.profile C) arity.scope)
  written : ∀ test, test ∈ basis → DeclarativeRaw.PrefixAssumptions C earlier test
  comparison : ∀ query, Option (DecidableEq (Vertex basis query))

namespace PrefixSupport

variable {sig : Signature J} {arity : Arity J} {earlier : Signature.Context sig arity}
  (support : PrefixSupport C earlier) (domains : Signature.Domains sig)

def CertifiedQuery (query : DemandTest (sig.profile C) arity.scope) : Prop :=
  (support.comparison query).isSome ∧ Known support.basis query

def decides (query : DemandTest (sig.profile C) arity.scope) : Decidable (support.CertifiedQuery query) := by
  unfold CertifiedQuery
  cases assumed : support.comparison query with
  | none => exact .isFalse fun rejected => by cases rejected.1
  | some data =>
    letI := decide support.basis query data
    exact decidable_of_iff (Known support.basis query) ⟨fun accept => ⟨rfl, accept⟩, And.right⟩

theorem entails {query : DemandTest (sig.profile C) arity.scope} (proved : support.CertifiedQuery query) :
    DemandTest.Entails (domains.templates C) (DeclarativeRaw.PrefixAssumptions C earlier) query :=
  GuardTransitivity.entails_of support.basis support.written proved.2

end PrefixSupport

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.GuardTransitivity.Local

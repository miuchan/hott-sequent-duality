import CubicalSignatureMixedHistoryGuards

namespace NatCubical.Glue.Sections.SignatureMixedDependentChoices

open SignatureIdentityCompiler (Context)
open SignatureLexicalTypeClosure (TypeAt TypeForm)
open SignatureDeclaredVariableReplay (hereMap)
open SignatureKaposiKovacsLargeGuardedFields (Graph Boundary BoundaryPolicy AcceptedLarge Satisfies choose choose_replays History)
open SignatureMixedHistoryGuards (projection)

universe u v m w

noncomputable section

variable {A B X Y : Context.{u}} {formed : TypeForm A} {parameter : Map X A}

/-- A map into the literal target context with its specified projection. -/
abbrev OverMap (projection : Map B A) (parameter : Map X A) :=
  {map : Map X B // map.thenMap projection = parameter}

def OverMap.pull {projection : Map B A} (map : OverMap projection parameter) (along : Map Y X) :
    OverMap projection (along.thenMap parameter) :=
  ⟨along.thenMap map.val, congrArg along.thenMap map.property⟩

set_option hygiene false in
local notation "Binder" => (TypeAt.here formed).atCurrent

section Split

variable (tail : Map B (Binder).total)

private def splitGraph (map : OverMap (tail.thenMap (Binder).projection) parameter) : Graph formed parameter :=
  ⟨map.val.thenMap (tail.thenMap (hereMap formed).value),
    (Map.equal_of_apply_eq fun point => (hereMap formed).over (tail.apply (map.val.apply point))).trans map.property⟩

private theorem splitGraph_lift (map : OverMap (tail.thenMap (Binder).projection) parameter) :
    (splitGraph tail map).lift = map.val.thenMap tail :=
  ((splitGraph tail map).lift_unique (map.val.thenMap tail) map.property rfl).symm

/-- Split a map at a real binder into its field graph and a dependent
    continuation at the native lift of that graph. -/
def split (map : OverMap (tail.thenMap (Binder).projection) parameter) :
    (graph : Graph formed parameter) × OverMap tail graph.lift :=
  ⟨splitGraph tail map, ⟨map.val, (splitGraph_lift tail map).symm⟩⟩

def join (graph : Graph formed parameter) (map : OverMap tail graph.lift) :
    OverMap (tail.thenMap (Binder).projection) parameter :=
  ⟨map.val, (congrArg (fun selected => selected.thenMap (Binder).projection) map.property).trans graph.lift_over⟩

theorem join_split (map : OverMap (tail.thenMap (Binder).projection) parameter) :
    join tail (split tail map).1 (split tail map).2 = map :=
  Subtype.ext rfl

private theorem pair_eq_of_maps {first next : Graph formed parameter} (same : first = next)
    {before : OverMap tail first.lift} {after : OverMap tail next.lift} (values : before.val = after.val) :
    (⟨first, before⟩ : (graph : Graph formed parameter) × OverMap tail graph.lift) = ⟨next, after⟩ := by
  cases same
  exact congrArg (Sigma.mk first) (Subtype.ext values)

theorem split_join (graph : Graph formed parameter) (map : OverMap tail graph.lift) :
    split tail (join tail graph map) = ⟨graph, map⟩ := by
  let parts := split tail (join tail graph map)
  refine pair_eq_of_maps tail (first := parts.1) (next := graph) (before := parts.2) (after := map) ?_ rfl
  apply Graph.ext
  exact (congrArg (fun selected => selected.thenMap (hereMap formed).value) map.property).trans graph.lift_value

theorem split_pull_graph (map : OverMap (tail.thenMap (Binder).projection) parameter) (along : Map Y X) :
    (split tail (map.pull along)).1 = (split tail map).1.pull along :=
  Graph.ext rfl

end Split

section GuardedLarge

open SignatureKaposiKovacsSyntax (Host Scope RawType)

variable {host : Host.{u}} {scope : Scope.{u}} {written : RawType} {policy : BoundaryPolicy.{u,v} host scope written}
  (accepted : AcceptedLarge host scope written policy)
  {parameter : Map X scope.total} (graph : Graph accepted.formed parameter)

/-- The original accepted boundary is pulled back along the chosen
    field's actual map into the native binder. -/
def pulledBoundaries (address : (policy accepted.formed accepted.native).1) : Boundary accepted.formed parameter :=
  graph.lift_over ▸ ((policy accepted.formed accepted.native).2 address).pull graph.lift

private theorem retag_checks {p q : Map X A} (same : p = q) (f : Graph formed p) {Index : Type v}
    (clauses : Index → Boundary formed p) (checks : Satisfies f clauses) :
    Satisfies (same ▸ f : Graph formed q) (fun index => same ▸ clauses index) := by
  cases same
  exact checks

private theorem retag_name {p q : Map X A} (same : p = q) (f : Graph formed p) :
    (show Graph formed q from same ▸ f).value = f.value := by
  cases same
  rfl

theorem preservesLarge : Satisfies graph (pulledBoundaries accepted graph) := by
  let original := (Graph.generic accepted.formed).pull graph.lift
  let exactParameter := graph.lift_over
  let reindexed : Graph accepted.formed parameter := exactParameter ▸ original
  have name : reindexed.value = graph.value :=
    (retag_name exactParameter original).trans graph.lift_value
  have moved : Satisfies reindexed (pulledBoundaries accepted graph) :=
    retag_checks exactParameter original _ (accepted.guards.pull graph.lift)
  exact Eq.mp (congrArg (fun selected => Satisfies selected (pulledBoundaries accepted graph)) (Graph.ext name)) moved

/-- Preserve the actual accepted guard selections at the non-generic
    chosen graph, rather than supplying independent guard evidence. -/
abbrev GuardedGraph (parameter : Map X scope.total) :=
  {graph : Graph accepted.formed parameter // Satisfies graph (pulledBoundaries accepted graph)}

def guarded : GuardedGraph accepted parameter := ⟨graph, preservesLarge accepted graph⟩

theorem selectLarge_replays :
    choose graph (pulledBoundaries accepted graph) = some ⟨graph, rfl, (guarded accepted graph).property⟩ :=
  choose_replays _ _ (guarded accepted graph).property

end GuardedLarge

section History

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawSignature)
open SignatureCompleteSignature (TypeHost)

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {native : Host.{u}} {TermSyntax : Type w} {lexical : TypeHost.{u,w} TermSyntax} {translate : RawTerm → TermSyntax}

set_option hygiene false in
local notation "Stage" => AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq
set_option hygiene false in
local notation "Mixed" => History.{u,v,m,w} native lexical translate

/-- A family's next choice is over the actual lift of its preceding
    choice into the original declared context. Large choices keep
    the boundary restrictions pulled along that very lift. -/
def Choices : ∀ {scope finish : Scope.{u}} {earlier terminal : Stage} {written : RawSignature},
    Mixed scope earlier written finish terminal → Map X scope.total → Type (u + 1)
  | _, _, _, _, _, .empty _ _, _ => PUnit
  | _, _, _, _, _, .ordinary _ field rest, parameter =>
    (graph : Graph field.formed parameter) × Choices rest graph.lift
  | _, _, _, _, _, .large accepted rest, parameter =>
    (graph : GuardedGraph accepted parameter) × Choices rest graph.val.lift

namespace Choices

def assemble : ∀ {scope finish : Scope.{u}} {earlier terminal : Stage} {written : RawSignature}
    (history : Mixed scope earlier written finish terminal) {parameter : Map X scope.total},
    Choices history parameter → OverMap (projection history) parameter
  | _, _, _, _, _, .empty _ _, parameter, _ => ⟨parameter, rfl⟩
  | _, _, _, _, _, .ordinary _ field rest, parameter, choices =>
    let parts : (graph : Graph field.formed parameter) × Choices rest graph.lift := choices
    join (projection rest) parts.1 (assemble rest parts.2)
  | _, _, _, _, _, .large accepted rest, parameter, choices =>
    let parts : (graph : GuardedGraph accepted parameter) × Choices rest graph.val.lift := choices
    join (projection rest) parts.1.val (assemble rest parts.2)

def disassemble : ∀ {scope finish : Scope.{u}} {earlier terminal : Stage} {written : RawSignature}
    (history : Mixed scope earlier written finish terminal) {parameter : Map X scope.total},
    OverMap (projection history) parameter → Choices history parameter
  | _, _, _, _, _, .empty _ _, _, _ => PUnit.unit
  | _, _, _, _, _, .ordinary _ _ rest, _, map =>
    let parts := split (projection rest) map
    ⟨parts.1, disassemble rest parts.2⟩
  | _, _, _, _, _, .large accepted rest, _, map =>
    let parts := split (projection rest) map
    ⟨guarded accepted parts.1, disassemble rest parts.2⟩

variable {scope finish : Scope.{u}} {earlier terminal : Stage} {written : RawSignature}
  (history : Mixed scope earlier written finish terminal) {parameter : Map X scope.total}

theorem assemble_disassemble (map : OverMap (projection history) parameter) :
    assemble history (disassemble history map) = map := by
  induction history with
  | empty => exact Subtype.ext map.property.symm
  | ordinary decoded field rest ih =>
    let parts := split (projection rest) map
    exact (congrArg (join (projection rest) parts.1) (ih parts.2)).trans (join_split _ _)
  | large accepted rest ih =>
    let parts := split (projection rest) map
    exact (congrArg (join (projection rest) parts.1) (ih parts.2)).trans (join_split _ _)

theorem disassemble_assemble (choices : Choices history parameter) :
    disassemble history (assemble history choices) = choices := by
  induction history with
  | empty => cases choices; rfl
  | ordinary decoded field rest ih =>
    rcases choices with ⟨graph, tail⟩
    let parts := split (projection rest) (join (projection rest) graph (assemble rest tail))
    change (⟨parts.1, disassemble rest parts.2⟩ : Choices (.ordinary decoded field rest) parameter) = ⟨graph, tail⟩
    have same : parts = ⟨graph, assemble rest tail⟩ := split_join _ _ _
    rw [same]
    exact congrArg (Sigma.mk graph) (ih tail)
  | large accepted rest ih =>
    rcases choices with ⟨graph, tail⟩
    let parts := split (projection rest) (join (projection rest) graph.val (assemble rest tail))
    change (⟨guarded accepted parts.1, disassemble rest parts.2⟩ : Choices (.large accepted rest) parameter) = ⟨graph, tail⟩
    have same : parts = ⟨graph.val, assemble rest tail⟩ := split_join _ _ _
    rw [same]
    exact congrArg (Sigma.mk graph) (ih tail)

theorem assemble_injective : Function.Injective (assemble history (parameter := parameter)) :=
  fun _ _ same => (disassemble_assemble history _).symm.trans ((congrArg (disassemble history) same).trans (disassemble_assemble history _))

/-- Pull all dependent graph choices back simultaneously. The
    reckoned parameter of each later field uses the new earlier lift. -/
def pull (choices : Choices history parameter) (along : Map Y X) : Choices history (along.thenMap parameter) :=
  disassemble history ((assemble history choices).pull along)

theorem assemble_pull (choices : Choices history parameter) (along : Map Y X) :
    assemble history (pull history choices along) = (assemble history choices).pull along :=
  assemble_disassemble history _

theorem pull_identity (choices : Choices history parameter) :
    pull history choices (Map.identityMap X) = choices := by
  apply assemble_injective history
  rw [assemble_pull]
  rfl

theorem pull_compose {Z : Context.{u}} (choices : Choices history parameter) (first : Map Y X) (next : Map Z Y) :
    pull history (pull history choices first) next = pull history choices (next.thenMap first) := by
  apply assemble_injective history
  rw (config := { transparency := .default }) [assemble_pull, assemble_pull, assemble_pull]
  rfl

/-- A parameter comparison preserves the dependent choices precisely
    when it commutes with their actual maps into the native record. -/
theorem pull_eq_iff {moved : Map Y scope.total} (choices : Choices history parameter) (shifted : Choices history moved)
    (along : Map Y X) (base : along.thenMap parameter = moved) :
    (show Choices history moved from base ▸ pull history choices along) = shifted ↔
      (assemble history shifted).val = along.thenMap (assemble history choices).val := by
  cases base
  constructor
  · intro preserves
    rw [← preserves, assemble_pull]
    rfl
  · intro determined
    apply assemble_injective history
    rw [assemble_pull]
    exact Subtype.ext determined.symm

/-- The native accepted record carries its own generic tuple of
    choices, including all of its accepted large boundaries. -/
def generic : Choices history (projection history) :=
  disassemble history ⟨Map.identityMap finish.total, rfl⟩

theorem assemble_generic : assemble history (generic history) = ⟨Map.identityMap finish.total, rfl⟩ :=
  assemble_disassemble history _

theorem generic_universal (choices : Choices history parameter) :
    (show Choices history parameter from (assemble history choices).property ▸
      pull history (generic history) (assemble history choices).val) = choices := by
  apply (pull_eq_iff history (generic history) choices _ (assemble history choices).property).mpr
  rw [assemble_generic]
  rfl

section Observations

open SignatureMixedHistoryGuards (LargeSite largeAt)

abbrev OriginalLarge (index : Fin written.length) :=
  {site : LargeSite.{u,v} native finish // largeAt history index = some site}

variable {index : Fin written.length} (site : OriginalLarge history index) (choices : Choices history parameter)

/-- Observe the chosen field in its original native binder, using that
    declaration's own suffix map and no independent parameter choice. -/
def largeMap : Map X (site.val.scope.bind site.val.accepted.formed).total :=
  (assemble history choices).val.thenMap site.val.suffix

def largeGraph : Graph site.val.accepted.formed ((largeMap history site choices).thenMap
    (TypeAt.here site.val.accepted.formed).atCurrent.projection) :=
  (Graph.generic site.val.accepted.formed).pull (largeMap history site choices)

theorem largeGraph_lift : (largeGraph history site choices).lift = largeMap history site choices := by
  unfold largeGraph
  exact (Graph.lift_pull _ _).trans
    (congrArg (largeMap history site choices).thenMap (Graph.generic_lift site.val.accepted.formed))

theorem largeGraph_guard : Satisfies (largeGraph history site choices)
    (fun index => ((site.val.policy site.val.accepted.formed site.val.accepted.native).2 index).pull (largeMap history site choices)) :=
  site.val.accepted.guards.pull _

theorem largeMap_pull (along : Map Y X) :
    largeMap history site (pull history choices along) = along.thenMap (largeMap history site choices) := by
  unfold largeMap
  rw [assemble_pull]
  rfl

theorem largeGraph_value_pull (along : Map Y X) :
    (largeGraph history site (pull history choices along)).value = along.thenMap (largeGraph history site choices).value := by
  exact congrArg (fun map => map.thenMap (hereMap site.val.accepted.formed).value) (largeMap_pull history site choices along)

theorem largeGraph_value_preserved {moved : Map Y scope.total} (shifted : Choices history moved)
    (along : Map Y X) (square : (assemble history shifted).val = along.thenMap (assemble history choices).val) :
    (largeGraph history site shifted).value = along.thenMap (largeGraph history site choices).value :=
  congrArg (fun map => map.thenMap (site.val.suffix.thenMap (hereMap site.val.accepted.formed).value)) square

end Observations

section HeadObservation

open SignatureKaposiKovacsSyntax (RawType)

variable {first : RawType} {policy : BoundaryPolicy.{u,v} native scope first}
  (accepted : AcceptedLarge native scope first policy)
  (rest : Mixed (scope.bind accepted.formed) earlier written finish terminal)

set_option hygiene false in
local notation "Extended" => History.large accepted rest

def firstLargeSite : OriginalLarge (Extended) ⟨0, Nat.zero_lt_succ _⟩ :=
  ⟨⟨scope, first, policy, accepted, projection rest⟩, rfl⟩

variable (graph : GuardedGraph accepted parameter) (tail : Choices rest graph.val.lift)

/-- Reading back the assembled tuple at an original large head gives
    exactly the lift and name of the graph supplied to the tuple. -/
theorem largeMap_head : largeMap (Extended) (firstLargeSite accepted rest) ⟨graph, tail⟩ = graph.val.lift :=
  (assemble rest tail).property

theorem largeGraph_value_head : (largeGraph (Extended) (firstLargeSite accepted rest) ⟨graph, tail⟩).value = graph.val.value :=
  (congrArg (fun binder => binder.thenMap (hereMap accepted.formed).value) (largeMap_head accepted rest graph tail)).trans
    graph.val.lift_value

end HeadObservation

end Choices

end History

end
end NatCubical.Glue.Sections.SignatureMixedDependentChoices

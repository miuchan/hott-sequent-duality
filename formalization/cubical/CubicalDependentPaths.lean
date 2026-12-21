import CubicalHeterogeneousConversion
import CubicalScheduledLocalEvaluation

namespace NatCubical.DependentVectors

open BoundSides (CubeSub Dimension Eqn Expr Profile Typed)
open SimpleFunctions (RelatedValuationsWith SymbolicValuation Ty singleChart)

/-- Supply the new path dimension and preserve all the exterior names. -/
def pathArgument (argument : Dimension d) : CubeSub (d+1) d :=
  Fin.cases argument CubeSub.identity

def endpointArgument (endpoint : Bool) : Dimension d :=
  if endpoint then .top else .bottom

theorem pathArgument_endpoint (endpoint : Bool) :
    pathArgument (endpointArgument (d := d) endpoint) = CubeSub.close endpoint := rfl

theorem pathArgument_natural (argument : Dimension d) (sub : CubeSub d e) :
    sub.lift.thenDo (pathArgument (argument.subst sub)) = (pathArgument argument).thenDo sub := by
  funext name
  refine Fin.cases ?_ (fun outer => ?_) name
  · rfl
  · change ((sub outer).subst CubeSub.weaken).subst (pathArgument (argument.subst sub)) = sub outer
    rw [Dimension.subst_compose]
    have deletesWeakening : CubeSub.weaken.thenDo (pathArgument (argument.subst sub)) =
        (CubeSub.identity : CubeSub e e) := rfl
    rw [deletesWeakening, Dimension.subst_identity]

/-- On native terms the two routes through a signed application give
    the same source equation, with the actual reindexed open box sides. -/
theorem nativePathApplication_natural (line : Expr v (d+1)) (typed : Typed line)
    (argument : Dimension d) (sub : CubeSub d e) (chart : Profile e) :
    Eqn chart
      (BoundSides.substituteCube sub (BoundSides.substituteCube (pathArgument argument) line))
      (BoundSides.substituteCube (pathArgument (argument.subst sub)) (BoundSides.substituteCube sub.lift line)) := by
  have first := BoundSides.substituteCube_compose_eqn line typed (pathArgument argument) sub chart
  have next := BoundSides.substituteCube_compose_eqn line typed sub.lift (pathArgument (argument.subst sub)) chart
  rw [pathArgument_natural] at next
  exact first.trans next.symm

/-- Endpoint application is a basic cube substitution. Thus this
    specialization commutes literally with reindexing for native code. -/
theorem nativePathEndpoint_natural (line : Expr v (d+1)) (side : Bool) (sub : CubeSub d e) :
    BoundSides.substituteCube (CubeSub.close side) (BoundSides.substituteCube sub.lift line) =
      BoundSides.substituteCube sub (BoundSides.substituteCube (CubeSub.close side) line) := by
  simpa only [BoundSides.closeAt, ← BoundSides.substituteCube_fromBasic, CubeSub.close_fromBasic]
    using BoundSides.closeAt_cube side line sub

theorem Family.reindex_endpoint_natural (family : Family Γ (d+1)) (side : Bool) (sub : CubeSub d e) :
    (family.reindex sub.lift).reindex (CubeSub.close side) = (family.reindex (CubeSub.close side)).reindex sub :=
  family.reindex_pair sub.lift (CubeSub.close side) (CubeSub.close side) sub
    (fun code => nativePathEndpoint_natural code side sub)

theorem LocalContext.reindex_endpoint_natural (context : LocalContext Γ (d+1)) (side : Bool) (sub : CubeSub d e) :
    (context.reindex sub.lift).reindex (CubeSub.close side) = (context.reindex (CubeSub.close side)).reindex sub :=
  context.reindex_pair sub.lift (CubeSub.close side) (CubeSub.close side) sub
    (fun code => nativePathEndpoint_natural code side sub)

theorem LocalTerm.reindex_endpoint_natural (term : LocalTerm Γ (d+1) ctx family)
    (side : Bool) (sub : CubeSub d e) :
    HEq ((term.reindex sub.lift).reindex (CubeSub.close side)) ((term.reindex (CubeSub.close side)).reindex sub) :=
  term.reindex_pair sub.lift (CubeSub.close side) (CubeSub.close side) sub
    (fun code => nativePathEndpoint_natural code side sub)

/-- The actual endpoint families are the restrictions of a family in the
    fresh dimension. The line telescope also restricts at each endpoint. -/
structure PathBoundary (lineContext : LocalContext Γ (d+1)) (family : Family Γ (d+1)) where
  endpoint : (side : Bool) → LocalTerm Γ d (lineContext.reindex (CubeSub.close side)) (family.reindex (CubeSub.close side))

structure DependentPath {Γ : List Ty} {d : Nat} {lineContext : LocalContext Γ (d+1)}
    {family : Family Γ (d+1)} (boundary : PathBoundary lineContext family) where
  line : LocalTerm Γ (d+1) lineContext family
  endpointEq : ∀ side : Bool, LocalDirectedConversion (line.reindex (CubeSub.close side)) (boundary.endpoint side)

section Paths

variable {Γ : List Ty} {d : Nat} {lineContext : LocalContext Γ (d+1)} {family : Family Γ (d+1)}

/-- Dependent path application, including arbitrary connection terms. -/
def DependentPath.apply {boundary : PathBoundary lineContext family} (path : DependentPath boundary)
    (argument : Dimension d) :
    LocalTerm Γ d (lineContext.reindex (pathArgument argument)) (family.reindex (pathArgument argument)) :=
  path.line.reindex (pathArgument argument)

theorem DependentPath.apply_endpoint {boundary : PathBoundary lineContext family} (path : DependentPath boundary)
    (side : Bool) :
    LocalDirectedConversion (path.apply (endpointArgument side)) (boundary.endpoint side) :=
  path.endpointEq side

theorem DependentPath.apply_endpoint_normalForms_eq {boundary : PathBoundary lineContext family}
    (path : DependentPath boundary) (side : Bool) :
    (normalizeLocalContext (path.apply (endpointArgument side))).result =
      (normalizeLocalContext (boundary.endpoint side)).result :=
  (localDirectedConversion_iff_normalForms_eq _ _).mp (path.apply_endpoint side)

theorem DependentPath.apply_endpoint_eval {boundary : PathBoundary lineContext family}
    (path : DependentPath boundary) (side : Bool) (numbers : Fin v → Nat)
    (ordinary : SymbolicValuation v d Γ)
    (locals : LocalValuation numbers ordinary (lineContext.reindex (CubeSub.close side))) :
    (path.apply (endpointArgument side)).eval numbers ordinary locals =
      (boundary.endpoint side).eval numbers ordinary locals := by
  obtain ⟨joint, fromApplication, fromEndpoint⟩ :=
    (localDirectedConversion_iff_join _ _).mp (path.apply_endpoint side)
  exact (localContextSteps_eval_eq fromApplication numbers ordinary locals).trans
    (localContextSteps_eval_eq fromEndpoint numbers ordinary locals).symm

theorem DependentPath.apply_endpoint_terminal {boundary : PathBoundary lineContext family}
    (path : DependentPath boundary) (side : Bool) (numbers : Fin v → Nat)
    {state : ReadyCuts.State (compileLocalFields numbers (path.apply (endpointArgument side))).program}
    (reached : ReadyCuts.Reaches
      (ReadyCuts.initial (compileLocalFields numbers (path.apply (endpointArgument side))).program) state)
    (terminal : ReadyCuts.Terminal state) :
    let graph := compileLocalFields numbers (path.apply (endpointArgument side))
    (state.values graph.root).map (cast graph.resultType) =
      some (fun ordinary locals => (boundary.endpoint side).eval numbers ordinary locals) := by
  refine (compileLocalFields_terminal numbers (path.apply (endpointArgument side)) reached terminal).trans ?_
  apply congrArg some
  funext ordinary locals
  exact path.apply_endpoint_eval side numbers ordinary locals

/-- Executable abstraction checks both actual endpoint restrictions. -/
def checkPathAbstraction (boundary : PathBoundary lineContext family) (line : LocalTerm Γ (d+1) lineContext family) :
    Option (DependentPath boundary) :=
  if first : checkLocalDirectedConversion (line.reindex (CubeSub.close false)) (boundary.endpoint false) = true then
    if next : checkLocalDirectedConversion (line.reindex (CubeSub.close true)) (boundary.endpoint true) = true then
      some ⟨line, fun side => by
        cases side
        · exact (checkLocalDirectedConversion_iff _ _).mp first
        · exact (checkLocalDirectedConversion_iff _ _).mp next⟩
    else none
  else none

theorem checkPathAbstraction_isSome_iff (boundary : PathBoundary lineContext family)
    (line : LocalTerm Γ (d+1) lineContext family) :
    (checkPathAbstraction boundary line).isSome = true ↔
      ∀ side : Bool, LocalDirectedConversion (line.reindex (CubeSub.close side)) (boundary.endpoint side) := by
  unfold checkPathAbstraction
  split
  · rename_i first
    split
    · rename_i next
      constructor
      · intro _ side
        cases side
        · exact (checkLocalDirectedConversion_iff _ _).mp first
        · exact (checkLocalDirectedConversion_iff _ _).mp next
      · intro _
        rfl
    · rename_i rejected
      constructor
      · intro impossible
        cases impossible
      · intro accepted
        exact (rejected ((checkLocalDirectedConversion_iff _ _).mpr (accepted true))).elim
  · rename_i rejected
    constructor
    · intro impossible
      cases impossible
    · intro accepted
      exact (rejected ((checkLocalDirectedConversion_iff _ _).mpr (accepted false))).elim

def checkPathEquality {boundary : PathBoundary lineContext family} (left right : DependentPath boundary) : Bool :=
  checkLocalDirectedConversion left.line right.line

theorem checkPathEquality_iff {boundary : PathBoundary lineContext family} (left right : DependentPath boundary) :
    checkPathEquality left right = true ↔ LocalDirectedConversion left.line right.line :=
  checkLocalDirectedConversion_iff left.line right.line

theorem checkPathEquality_apply {boundary : PathBoundary lineContext family} {left right : DependentPath boundary}
    (accepted : checkPathEquality left right = true) (argument : Dimension d) :
    LocalDirectedConversion (left.apply argument) (right.apply argument) :=
  ((checkPathEquality_iff left right).mp accepted).reindex (pathArgument argument)

end Paths

/-- The expected endpoint family may instead be presented by another
    chart-equal type on the same local telescope. -/
structure ChartPathEndpoint (lineContext : LocalContext Γ (d+1)) (side : Bool) where
  chart : Profile d
  family : Family Γ d
  term : LocalTerm Γ d (lineContext.reindex (CubeSub.close side)) family

structure ChartCheckedPath {Γ : List Ty} {d : Nat} {lineContext : LocalContext Γ (d+1)}
    (family : Family Γ (d+1)) (boundary : (side : Bool) → ChartPathEndpoint lineContext side) where
  line : LocalTerm Γ (d+1) lineContext family
  comparison : ∀ side, LocalChartComparison (boundary side).chart
    (line.reindex (CubeSub.close side)) (boundary side).term

section ChartPaths

variable {Γ : List Ty} {d : Nat} {lineContext : LocalContext Γ (d+1)} {family : Family Γ (d+1)}
variable {boundary : (side : Bool) → ChartPathEndpoint lineContext side}

def ChartCheckedPath.apply (path : ChartCheckedPath family boundary) (argument : Dimension d) :
    LocalTerm Γ d (lineContext.reindex (pathArgument argument)) (family.reindex (pathArgument argument)) :=
  path.line.reindex (pathArgument argument)

def ChartCheckedPath.checkedEndpoint (path : ChartCheckedPath family boundary) (side : Bool) :
    ConvertedLocalTerm (boundary side).chart (lineContext.reindex (CubeSub.close side)) (boundary side).family :=
  (path.comparison side).castLeft

theorem ChartCheckedPath.endpoint_eval (path : ChartCheckedPath family boundary) (side : Bool)
    (valid : CCHMGeometry.Consistent (BoundSides.signed (boundary side).chart))
    (numbers : Fin v → Nat) (ordinary : SymbolicValuation v d Γ)
    (locals : LocalValuation numbers ordinary (lineContext.reindex (CubeSub.close side)))
    (stable : RelatedValuationsWith (singleChart d) (boundary side).chart ordinary ordinary) :
    (path.checkedEndpoint side).eval valid numbers ordinary locals stable =
      (boundary side).term.eval numbers ordinary locals :=
  (path.comparison side).eval_castLeft_eq valid numbers ordinary locals stable

/-- Check the endpoints at their requested families and charts. A
    successful check carries both semantic transports. -/
def checkChartPathAbstraction (context : NatContext Γ)
    (boundary : (side : Bool) → ChartPathEndpoint lineContext side) (line : LocalTerm Γ (d+1) lineContext family) :
    Option (ChartCheckedPath family boundary) := do
  let zero ← checkLocalChartConversion context (boundary false).chart
    (line.reindex (CubeSub.close false)) (boundary false).term
  let one ← checkLocalChartConversion context (boundary true).chart
    (line.reindex (CubeSub.close true)) (boundary true).term
  return ⟨line, fun side => by
    cases side
    · exact zero.down
    · exact one.down⟩

end ChartPaths

namespace Examples

private def lengthBox (d : Nat) : Expr 1 (d+1) :=
  .box (.var 0) (.cons [(0, true)] (.var 0) .empty)

private theorem lengthBoxTyped (d : Nat) : Typed (lengthBox d) :=
  Typed.singletonBox [(0, true)] (.var 0) (.var 0) (.var 0) (.var 0) (.refl (.var 0))

private def guardedLength (d : Nat) : NatIndex [.nat] (d+1) :=
  .natOp (lengthBox d) (lengthBoxTyped d) (fun _ => .var .here)

private def vectorLine (d : Nat) : LocalTerm [.nat] (d+1) [] (.vec (guardedLength d)) :=
  .replicate (guardedLength d) (.inherited (.base (.var .here)))

private def exactBoundary (d : Nat) : PathBoundary [] (.vec (guardedLength d)) :=
  ⟨fun side => (vectorLine d).reindex (CubeSub.close side)⟩

private def checkedPath (d : Nat) : DependentPath (exactBoundary d) :=
  ⟨vectorLine d, fun _ => .refl _⟩

#guard (checkPathAbstraction (exactBoundary 0) (vectorLine 0)).isSome
#guard checkPathEquality (checkedPath 0) (checkedPath 0)

private def otherBoundary : PathBoundary [] (.vec (guardedLength 0)) :=
  ⟨fun side => match side with
    | false => .replicate ((guardedLength 0).reindex (CubeSub.close false)) (.inherited (.base natZero))
    | true => (vectorLine 0).reindex (CubeSub.close true)⟩

#guard !(checkPathAbstraction otherBoundary (vectorLine 0)).isSome

private def mixedBoundary : (side : Bool) → ChartPathEndpoint ([] : LocalContext [.nat] 1) side
  | false => ⟨[], _, (vectorLine 0).reindex (CubeSub.close false)⟩
  | true => ⟨[], .vec (.var .here), .replicate (.var .here) (.inherited (.base (.var .here)))⟩

#guard (checkChartPathAbstraction (.extend .empty) mixedBoundary (vectorLine 0)).isSome

example : (Family.vec (guardedLength 0)).reindex (CubeSub.close true) ≠ (mixedBoundary true).family := by
  intro equal
  have indices := Family.vec.inj equal
  cases indices

private def signedConnection : Dimension 2 := .meet (.literal 0 true) (.literal 1 false)

example : LocalTerm [.nat] 2 [] (.vec ((guardedLength 2).reindex (pathArgument signedConnection))) :=
  (checkedPath 2).apply signedConnection

end Examples

end NatCubical.DependentVectors

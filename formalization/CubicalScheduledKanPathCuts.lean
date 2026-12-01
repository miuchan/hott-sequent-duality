import CubicalHeterogeneousPathCuts
import CubicalNativePathKan
import CubicalScheduledTowerFields

namespace NatCubical.DependentVectors.ScheduledKanPathCuts

open BoundSides (CubeSub Eqn Expr NatPathKanInput NatPathKanResult Profile Typed checkNatPathKan)
open SimpleFunctions (ChartImage OpenNativeCode SymbolicValuation Ty)
open HeterogeneousPathCuts (Assignment Batch MixedArrow NormalBatch PathHead Request Results Signature Slot)

abbrev NatContext (v : Nat) := List.replicate v Ty.nat

/-- A local input and its actual typed ordinary and local environments.
    The shared symbolic Nat context is used by the native kernel. -/
structure LocalNatField (numbers : Fin v → Nat) (d : Nat) where
  ordinaryContext : List Ty
  context : LocalContext ordinaryContext d
  term : LocalTerm ordinaryContext d context (.base .nat)
  ordinary : SymbolicValuation v d ordinaryContext
  locals : LocalValuation numbers ordinary context

def LocalNatField.value {numbers : Fin v → Nat} (field : LocalNatField numbers d) : OpenNativeCode v d :=
  field.term.eval numbers field.ordinary field.locals

def LocalNatField.compile {numbers : Fin v → Nat} (field : LocalNatField numbers d) :
    ReadyCuts.Rooted (OpenNativeCode v d) :=
  (compileLocalFields numbers field.term).map (fun evaluate => evaluate field.ordinary field.locals)

theorem LocalNatField.compile_correct {numbers : Fin v → Nat} (field : LocalNatField numbers d) :
    field.compile.canonical = field.value := by
  unfold LocalNatField.compile LocalNatField.value
  erw [ReadyCuts.Rooted.canonical_map, compileLocalFields_correct]

structure LocalPathTube (numbers : Fin v → Nat) (d : Nat) where
  cap : LocalNatField numbers (d+1)
  walls : List (Profile d × LocalNatField numbers (d+2))
  endpoints : Bool → LocalNatField numbers (d+1)

private def wallCodes {numbers : Fin v → Nat} (walls : List (Profile d × LocalNatField numbers (d+2))) :
    List (Profile d × Expr v (d+2)) :=
  walls.map fun row => (row.1, row.2.value.code)

private def compileWalls {numbers : Fin v → Nat} :
    List (Profile d × LocalNatField numbers (d+2)) → ReadyCuts.Rooted (List (Profile d × Expr v (d+2)))
  | [] => .atom []
  | (face, line) :: rest =>
    line.compile.map₂ (compileWalls rest) (fun value tail => (face, value.code) :: tail)

private theorem compileWalls_correct {numbers : Fin v → Nat}
    (walls : List (Profile d × LocalNatField numbers (d+2))) :
    (compileWalls walls).canonical = wallCodes walls := by
  induction walls with
  | nil => simp [compileWalls, wallCodes]
  | cons row rest ih =>
    obtain ⟨face, line⟩ := row
    simp only [compileWalls, ReadyCuts.Rooted.canonical_map₂, LocalNatField.compile_correct,
      wallCodes, List.map_cons, ih]

def LocalPathTube.input {numbers : Fin v → Nat} (tube : LocalPathTube numbers d) : NatPathKanInput v d :=
  ⟨tube.cap.value.code, wallCodes tube.walls, fun side =>
    if side then (tube.endpoints true).value.code else (tube.endpoints false).value.code⟩

/-- Compile proper subterms of each field, before assembling the
    augmented native path box. The cap, exterior rows, and two endpoint
    computations are separate dependencies. -/
def LocalPathTube.compile {numbers : Fin v → Nat} (tube : LocalPathTube numbers d) :
    ReadyCuts.Rooted (NatPathKanInput v d) :=
  let endpoints := (tube.endpoints false).compile.map₂ (tube.endpoints true).compile
    (fun first next side => if side then next.code else first.code)
  let outside := tube.cap.compile.map₂ (compileWalls tube.walls) (fun cap rows => (cap.code, rows))
  outside.map₂ endpoints (fun fields ends => ⟨fields.1, fields.2, ends⟩)

theorem LocalPathTube.compile_correct {numbers : Fin v → Nat} (tube : LocalPathTube numbers d) :
    tube.compile.canonical = tube.input := by
  simp only [LocalPathTube.compile, ReadyCuts.Rooted.canonical_map₂, LocalNatField.compile_correct,
    compileWalls_correct, LocalPathTube.input]

def outputSignature {lineContext : LocalContext (NatContext v) (d+1)}
    (boundary : PathBoundary lineContext (.base .nat)) : Signature :=
  ⟨NatContext v, d, lineContext, .base .nat, boundary⟩

def resultLine {input : NatPathKanInput v d} (result : NatPathKanResult input)
    (lineContext : LocalContext (NatContext v) (d+1)) :
    LocalTerm (NatContext v) (d+1) lineContext (.base .nat) :=
  .inherited (.base (OpenNativeCode.term ⟨result.line, result.typed⟩))

structure CheckedKanPath (input : NatPathKanInput v d)
    {lineContext : LocalContext (NatContext v) (d+1)}
    (boundary : PathBoundary lineContext (.base .nat)) where
  native : NatPathKanResult input
  path : DependentPath boundary
  actual : path.line = resultLine native lineContext

private theorem checkPath_line {lineContext : LocalContext Γ (d+1)} {family : Family Γ (d+1)}
    {boundary : PathBoundary lineContext family} {term : LocalTerm Γ (d+1) lineContext family}
    {path : DependentPath boundary} (found : checkPathAbstraction boundary term = some path) :
    path.line = term := by
  unfold checkPathAbstraction at found
  split at found
  · split at found
    · cases found
      rfl
    · cases found
  · cases found

/-- Native checking consumes the actual generated box. A separate
    directed check authenticates its output against the independently
    prescribed endpoint terms used by the heterogeneous continuation. -/
def checkKanPath (input : NatPathKanInput v d)
    {lineContext : LocalContext (NatContext v) (d+1)}
    (boundary : PathBoundary lineContext (.base .nat)) : Option (CheckedKanPath input boundary) :=
  match checkNatPathKan input with
  | none => none
  | some native =>
    match found : checkPathAbstraction boundary (resultLine native lineContext) with
    | none => none
    | some path => some ⟨native, path, checkPath_line found⟩

private theorem checkKanPath_endpointGate {input : NatPathKanInput v d}
    {lineContext : LocalContext (NatContext v) (d+1)}
    (boundary : PathBoundary lineContext (.base .nat))
    {native : NatPathKanResult input} (computed : checkNatPathKan input = some native) :
    (checkKanPath input boundary).isSome = true ↔
      (checkPathAbstraction boundary (resultLine native lineContext)).isSome = true := by
  unfold checkKanPath
  rw [computed]
  change (match found : checkPathAbstraction boundary (resultLine native lineContext) with
    | none => none
    | some path => some (⟨native, path, checkPath_line found⟩ : CheckedKanPath input boundary)).isSome = true ↔ _
  split
  · rename_i empty
    constructor
    · intro impossible
      cases impossible
    · intro valid
      exact Bool.noConfusion (valid.symm.trans (congrArg Option.isSome empty))
  · rename_i found
    exact ⟨fun _ => congrArg Option.isSome found, fun _ => rfl⟩

theorem checkKanPath_isSome_iff (input : NatPathKanInput v d)
    {lineContext : LocalContext (NatContext v) (d+1)}
    (boundary : PathBoundary lineContext (.base .nat)) :
    (checkKanPath input boundary).isSome = true ↔
      ∃ native, checkNatPathKan input = some native ∧
        ∀ side, LocalDirectedConversion ((resultLine native lineContext).reindex (CubeSub.close side))
          (boundary.endpoint side) := by
  constructor
  · intro accepted
    cases fromNative : checkNatPathKan input with
    | none => simp [checkKanPath, fromNative] at accepted
    | some native =>
      exact ⟨native, rfl, (checkPathAbstraction_isSome_iff _ _).mp
        ((checkKanPath_endpointGate boundary fromNative).mp accepted)⟩
  · rintro ⟨native, fromNative, endpoints⟩
    exact (checkKanPath_endpointGate boundary fromNative).mpr
      ((checkPathAbstraction_isSome_iff _ _).mpr endpoints)

theorem CheckedKanPath.endpoint_native {input : NatPathKanInput v d}
    {lineContext : LocalContext (NatContext v) (d+1)}
    {boundary : PathBoundary lineContext (.base .nat)} (computed : CheckedKanPath input boundary) (side : Bool) :
    Eqn [] (BoundSides.closeAt side computed.native.line) (BoundSides.closeAt true (input.endpointLine side)) :=
  computed.native.endpoints side

theorem CheckedKanPath.wall_native {input : NatPathKanInput v d}
    {lineContext : LocalContext (NatContext v) (d+1)}
    {boundary : PathBoundary lineContext (.base .nat)} (computed : CheckedKanPath input boundary)
    {face chart : Profile d} {line : Expr v (d+2)} (member : (face, line) ∈ input.walls)
    (enabled : BoundSides.Covers chart face) :
    Eqn (BoundSides.liftProfile chart) computed.native.line (BoundSides.closeAt true line) :=
  computed.native.wall member enabled

/-- Transport between independently authenticated computations. Native
    equality compares the actual codes after arbitrary exterior reindexing. -/
theorem CheckedKanPath.reindex_native {input : NatPathKanInput v d}
    {lineContext : LocalContext (NatContext v) (d+1)}
    {boundary : PathBoundary lineContext (.base .nat)} (computed : CheckedKanPath input boundary)
    (sub : CubeSub d e) {nextContext : LocalContext (NatContext v) (e+1)}
    {nextBoundary : PathBoundary nextContext (.base .nat)}
    (moved : CheckedKanPath (input.reindex sub) nextBoundary) (chart : Profile (e+1)) :
    Eqn chart (BoundSides.substituteCube sub.lift computed.native.line) moved.native.line := by
  have full : ChartImage sub.lift [] chart := ⟨[], List.mem_cons_self, BoundSides.covers_empty _⟩
  have origin := computed.native.represents.substituteCube sub.lift full
  have target := moved.native.represents.restrict (BoundSides.covers_empty chart)
  rw [input.box_reindex sub] at target
  exact origin.symm.trans target

def eliminateKanCut {numbers : Fin v → Nat} (tube : LocalPathTube numbers d)
    {lineContext : LocalContext (NatContext v) (d+1)}
    (boundary : PathBoundary lineContext (.base .nat))
    (body : Batch (outputSignature boundary :: scope) requests) : Option (NormalBatch scope requests) :=
  (checkKanPath tube.input boundary).map (fun result => body.eliminate
    (Assignment.extend PathHead.hyp (.ready result.path)))

/-- The cut node reads the checked Kan output and the already compiled
    heterogeneous continuation. Rejection propagates through the graph. -/
def compileKanCut {numbers : Fin v → Nat} (tube : LocalPathTube numbers d)
    {lineContext : LocalContext (NatContext v) (d+1)}
    (boundary : PathBoundary lineContext (.base .nat))
    (body : Batch (outputSignature boundary :: scope) requests) : ReadyCuts.Rooted (Option (NormalBatch scope requests)) :=
  let kan := tube.compile.map (fun input => (checkKanPath input boundary).map CheckedKanPath.path)
  kan.map₂ (body.compile scope) (fun checked continuation => checked.map (fun path =>
    continuation (Assignment.extend PathHead.hyp (.ready (sig := outputSignature boundary) path))))

theorem compileKanCut_canonical {numbers : Fin v → Nat} (tube : LocalPathTube numbers d)
    {lineContext : LocalContext (NatContext v) (d+1)}
    (boundary : PathBoundary lineContext (.base .nat))
    (body : Batch (outputSignature boundary :: scope) requests) :
    (compileKanCut tube boundary body).canonical = eliminateKanCut tube boundary body := by
  simp only [compileKanCut, eliminateKanCut, ReadyCuts.Rooted.canonical_map₂, ReadyCuts.Rooted.canonical_map,
    Batch.compile_canonical]
  have same := congrArg (fun input : NatPathKanInput v d =>
    ((checkKanPath input boundary).map CheckedKanPath.path).map (fun path : DependentPath boundary =>
      body.eliminate (Assignment.extend PathHead.hyp (.ready (sig := outputSignature boundary) path))))
    tube.compile_correct
  exact same.trans (by cases checkKanPath tube.input boundary <;> rfl)

theorem compileKanCut_terminal {numbers : Fin v → Nat} (tube : LocalPathTube numbers d)
    {lineContext : LocalContext (NatContext v) (d+1)}
    (boundary : PathBoundary lineContext (.base .nat))
    (body : Batch (outputSignature boundary :: scope) requests)
    {state : ReadyCuts.State (compileKanCut tube boundary body).program}
    (reached : ReadyCuts.Reaches (ReadyCuts.initial (compileKanCut tube boundary body).program) state)
    (terminal : ReadyCuts.Terminal state) :
    (state.values (compileKanCut tube boundary body).root).map (cast (compileKanCut tube boundary body).resultType) =
      some (eliminateKanCut tube boundary body) :=
  ((compileKanCut tube boundary body).terminal_value reached terminal).trans
    (congrArg some (compileKanCut_canonical tube boundary body))

theorem eliminateKanCut_sound {numbers : Fin v → Nat} {tube : LocalPathTube numbers d}
    {lineContext : LocalContext (NatContext v) (d+1)}
    {boundary : PathBoundary lineContext (.base .nat)}
    {body : Batch (outputSignature boundary :: scope) requests}
    {result : CheckedKanPath tube.input boundary} (checked : checkKanPath tube.input boundary = some result)
    {normal : NormalBatch scope requests} (computed : eliminateKanCut tube boundary body = some normal)
    (paths : Assignment scope Signature.Path) :
    Results.Equivalent (body.eval (paths.extend result.path)) (normal.eval paths) := by
  let ready : PathHead scope (outputSignature boundary) := .ready result.path
  let assigned : Assignment (outputSignature boundary :: scope) (PathHead scope) := Assignment.extend (PathHead.hyp : Assignment scope (PathHead scope)) ready
  have sameAssignments : @Eq (Assignment (outputSignature boundary :: scope) Signature.Path)
      (fun slot => (assigned slot).eval paths) (paths.extend result.path) := by
    funext sig slot
    cases slot <;> rfl
  have head := body.eliminate_sound assigned paths
  have represents : Results.Equivalent (body.eval (paths.extend result.path)) ((body.eliminate assigned).eval paths) :=
    sameAssignments ▸ head
  unfold eliminateKanCut at computed
  rw [checked, Option.map_some, Option.some.injEq] at computed
  exact computed ▸ represents

def firstResult : Results (request :: rest) → request.Term
  | .cons value _ => value

theorem equivalentFirst {first next : Results (request :: rest)} (same : Results.Equivalent first next) :
    LocalDirectedConversion (firstResult first) (firstResult next) := by
  cases same with
  | cons equal _ => exact equal

section Observation

variable {lineContext : LocalContext (NatContext v) (d+1)}
  (boundary : PathBoundary lineContext (.base .nat)) (argument : BoundSides.Dimension d)

def nativeRequest : Request := ⟨outputSignature boundary, argument⟩

variable (paths : Assignment scope Signature.Path)
  (tail : ObservationTower (.nat :: NatContext v) d (lineContext.reindex (pathArgument argument)).weakenNat)

def consumeFirst (batch : NormalBatch scope (nativeRequest boundary argument :: requests)) :
    ObservationTower (NatContext v) d (lineContext.reindex (pathArgument argument)) :=
  .bind (firstResult (batch.eval paths)) tail

/-- The supplied path's first application is cut into the actual Nat
    telescope, so the resulting type may depend on that computed value. -/
theorem consumeFirst_sound {numbers : Fin v → Nat} {tube : LocalPathTube numbers d}
    {body : Batch (outputSignature boundary :: scope) (nativeRequest boundary argument :: requests)}
    {result : CheckedKanPath tube.input boundary} (checked : checkKanPath tube.input boundary = some result)
    {normal : NormalBatch scope (nativeRequest boundary argument :: requests)}
    (computed : eliminateKanCut tube boundary body = some normal) :
    (normalizeObservationTower (consumeFirst boundary argument paths tail normal)).result =
      (normalizeObservationTower (.bind (firstResult (body.eval (paths.extend result.path))) tail)).result := by
  have indexEq := equivalentFirst (eliminateKanCut_sound (body := body) checked computed paths)
  have same : ObservationTowerDirectedConversion
      (.bind (firstResult (body.eval (paths.extend result.path))) tail)
      (consumeFirst boundary argument paths tail normal) :=
    indexEq.map (fun term => ObservationTower.bind term tail) (fun step => .index step tail rfl)
  exact ((observationTowerDirectedConversion_iff_normalForms_eq _ _).mp same).symm

def compileKanObservation {numbers : Fin v → Nat} (tube : LocalPathTube numbers d)
    (body : Batch (outputSignature boundary :: scope) (nativeRequest boundary argument :: requests))
    (targetNumbers : Fin w → Nat) (ordinary : SymbolicValuation w d (NatContext v))
    (locals : LocalValuation targetNumbers ordinary (lineContext.reindex (pathArgument argument))) :
    ReadyCuts.Rooted (Option TowerValue) :=
  (compileKanCut tube boundary body).lift.map₂ (compileTowerFields targetNumbers tail)
    (fun normalized rest => normalized.down.map fun (batch : NormalBatch scope (nativeRequest boundary argument :: requests)) =>
      let term : LocalTerm (NatContext v) d (lineContext.reindex (pathArgument argument)) (.base .nat) :=
        firstResult (batch.eval paths)
      let index : OpenNativeCode w d := term.eval targetNumbers ordinary locals
      rest (ordinary.extend (A := .nat) index) (locals.weaken index))

theorem compileKanObservation_canonical {numbers : Fin v → Nat} (tube : LocalPathTube numbers d)
    (body : Batch (outputSignature boundary :: scope) (nativeRequest boundary argument :: requests))
    (targetNumbers : Fin w → Nat) (ordinary : SymbolicValuation w d (NatContext v))
    (locals : LocalValuation targetNumbers ordinary (lineContext.reindex (pathArgument argument))) :
    (compileKanObservation boundary argument paths tail tube body targetNumbers ordinary locals).canonical =
      (eliminateKanCut tube boundary body).map (fun batch =>
        (consumeFirst boundary argument paths tail batch).eval targetNumbers ordinary locals) := by
  simp only [compileKanObservation, ReadyCuts.Rooted.canonical_map₂, ReadyCuts.Rooted.canonical_lift,
    compileKanCut_canonical, compileTowerFields_correct, consumeFirst, ObservationTower.bind, ObservationTower.eval]
  rfl

theorem compileKanObservation_terminal {numbers : Fin v → Nat} (tube : LocalPathTube numbers d)
    (body : Batch (outputSignature boundary :: scope) (nativeRequest boundary argument :: requests))
    (targetNumbers : Fin w → Nat) (ordinary : SymbolicValuation w d (NatContext v))
    (locals : LocalValuation targetNumbers ordinary (lineContext.reindex (pathArgument argument)))
    {state : ReadyCuts.State (compileKanObservation boundary argument paths tail tube body targetNumbers ordinary locals).program}
    (reached : ReadyCuts.Reaches
      (ReadyCuts.initial (compileKanObservation boundary argument paths tail tube body targetNumbers ordinary locals).program) state)
    (terminal : ReadyCuts.Terminal state) :
    let graph := compileKanObservation boundary argument paths tail tube body targetNumbers ordinary locals
    (state.values graph.root).map (cast graph.resultType) =
      some ((eliminateKanCut tube boundary body).map (fun batch =>
        (consumeFirst boundary argument paths tail batch).eval targetNumbers ordinary locals)) :=
  ((compileKanObservation boundary argument paths tail tube body targetNumbers ordinary locals).terminal_value
    reached terminal).trans (congrArg some
      (compileKanObservation_canonical boundary argument paths tail tube body targetNumbers ordinary locals))

/-- A successful terminal schedule agrees with the original continuation
    applied to the chosen path's actual value, before cut elimination. -/
theorem compileKanObservation_terminal_source {numbers : Fin v → Nat} (tube : LocalPathTube numbers d)
    (body : Batch (outputSignature boundary :: scope) (nativeRequest boundary argument :: requests))
    {result : CheckedKanPath tube.input boundary} (accepted : checkKanPath tube.input boundary = some result)
    (targetNumbers : Fin w → Nat) (ordinary : SymbolicValuation w d (NatContext v))
    (locals : LocalValuation targetNumbers ordinary (lineContext.reindex (pathArgument argument)))
    {state : ReadyCuts.State (compileKanObservation boundary argument paths tail tube body targetNumbers ordinary locals).program}
    (reached : ReadyCuts.Reaches
      (ReadyCuts.initial (compileKanObservation boundary argument paths tail tube body targetNumbers ordinary locals).program) state)
    (terminal : ReadyCuts.Terminal state) :
    let graph := compileKanObservation boundary argument paths tail tube body targetNumbers ordinary locals
    (state.values graph.root).map (cast graph.resultType) =
      some (some ((ObservationTower.bind (firstResult (body.eval (paths.extend result.path))) tail).eval
        targetNumbers ordinary locals)) := by
  let normal := body.eliminate (Assignment.extend PathHead.hyp (.ready result.path))
  have code : eliminateKanCut tube boundary body = some normal := by
    simp only [eliminateKanCut, accepted, Option.map_some, normal]
  have equivalent := equivalentFirst (eliminateKanCut_sound (body := body) accepted code paths)
  have value := equivalent.eval_eq targetNumbers ordinary locals
  have towerValue : (consumeFirst boundary argument paths tail normal).eval targetNumbers ordinary locals =
      (ObservationTower.bind (firstResult (body.eval (paths.extend result.path))) tail).eval
        targetNumbers ordinary locals :=
    (congrArg (fun index : OpenNativeCode w d =>
      tail.eval targetNumbers (ordinary.extend (A := .nat) index) (locals.weaken index)) value).symm
  have scheduled := compileKanObservation_terminal boundary argument paths tail tube body targetNumbers ordinary locals reached terminal
  rw [code, Option.map_some] at scheduled
  exact scheduled.trans (congrArg (fun output : TowerValue => some (some output)) towerValue)

end Observation

namespace Examples

private def numbers : Fin 0 → Nat := Fin.elim0

private def emptyOrdinary (d : Nat) : SymbolicValuation 0 d [] := fun name => nomatch name

private def closedField (term : LocalTerm [] d [] (.base .nat)) : LocalNatField numbers d :=
  ⟨[], [], term, emptyOrdinary d, fun name => nomatch name⟩

private def capField : LocalNatField numbers 2 where
  ordinaryContext := []
  context := [.base .nat]
  term := .var .here
  ordinary := emptyOrdinary 2
  locals := fun name => match name with
    | .here => ⟨.zero, .zero⟩
    | .there absent => nomatch absent

private def movingCode : Expr 0 3 := .box .zero (.cons [(0, false), (2, true)] .zero .empty)

private theorem movingCode_typed : Typed movingCode :=
  Typed.singletonBox [(0, false), (2, true)] .zero .zero .zero .zero (.refl .zero)

private def movingField : LocalNatField numbers 3 :=
  closedField (.inherited (.base ((⟨movingCode, movingCode_typed⟩ : OpenNativeCode 0 3).term)))

private def projectionField : LocalNatField numbers 2 :=
  closedField (.head (.cons (.inherited (.base natZero)) (.inherited Term.nil)))

private def tube : LocalPathTube numbers 1 :=
  ⟨capField, [([(0, true)], movingField)], fun _ => projectionField⟩

private def boundary : PathBoundary ([] : LocalContext [] 2) (.base .nat) :=
  ⟨fun _ => .inherited (.base natZero)⟩

private def wrongBoundary : PathBoundary ([] : LocalContext [] 2) (.base .nat) :=
  ⟨fun side => .inherited (.base (if side then natSucc natZero else natZero))⟩

private def vectorLine : LocalTerm [.nat] 1 [] (.vec (.var .here)) :=
  .replicate (.var .here) (.inherited (.base natZero))

private def vectorBoundary : PathBoundary ([] : LocalContext [.nat] 1) (.vec (.var .here)) :=
  ⟨fun side => vectorLine.reindex (CubeSub.close side)⟩

private def vectorSignature : Signature := ⟨[.nat], 0, [], .vec (.var .here), vectorBoundary⟩

private def vectorPath : vectorSignature.Path := ⟨vectorLine, fun _ => .refl _⟩

private def interiorParameter : BoundSides.Dimension 1 := .literal 0 true

private def queries (ends : PathBoundary ([] : LocalContext [] 2) (.base .nat)) :
    Batch [outputSignature (v := 0) ends] [nativeRequest (v := 0) ends interiorParameter, ⟨vectorSignature, .bottom⟩] :=
  let first : HeterogeneousPathCuts.PathTerm [outputSignature (v := 0) ends] (outputSignature (v := 0) ends) :=
    .hyp .here
  .use first interiorParameter (.use (.abs vectorPath) .bottom .nil)

private def dependentTail : ObservationTower [.nat] 1 [] :=
  .return (.replicate (natSucc (.var .here)) (.inherited (.base (.var .here))))

private def emptyPaths : Assignment [] Signature.Path := fun name => nomatch name

private def singletonResult : ObservationTower [] 1 [] → Bool
  | .return (.cons _ (.inherited (.nilOf _ _))) => true
  | _ => false

private def pipelineResult :
    Option (NormalBatch [] [nativeRequest (v := 0) boundary interiorParameter, ⟨vectorSignature, .bottom⟩]) → Bool
  | none => false
  | some normal =>
    singletonResult (normalizeObservationTower
      (consumeFirst (v := 0) boundary interiorParameter emptyPaths dependentTail normal)).result

-- The first request uses the chosen interior path value as the length
-- parameter of the returned vector. The other request has its own
-- independently typed vector path in a different ordinary context.
#guard (checkNatPathKan tube.input).isSome
#guard (checkKanPath tube.input boundary).isSome
#guard !(checkKanPath tube.input wrongBoundary).isSome
#guard pipelineResult (eliminateKanCut tube boundary (queries boundary))
#guard pipelineResult ((compileKanCut tube boundary (queries boundary)).canonical)

end Examples

end NatCubical.DependentVectors.ScheduledKanPathCuts

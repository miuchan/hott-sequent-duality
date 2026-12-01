import CubicalDependentPaths

namespace NatCubical.DependentVectors

open BoundSides (CubeSub)

/-- An original coordinate face, with its own dimension context.
    Every old coordinate is kept or assigned an endpoint. -/
inductive KanFace : Nat → Nat → Type
  | nil : KanFace 0 0
  | keep : KanFace d e → KanFace (d+1) (e+1)
  | fix (side : Bool) : KanFace d e → KanFace (d+1) e

def KanFace.cube : KanFace d e → CubeSub d e
  | .nil => Fin.elim0
  | .keep rest => rest.cube.lift
  | .fix side rest => Fin.cases (endpointArgument side) rest.cube

def KanFace.identity : (d : Nat) → KanFace d d
  | 0 => .nil
  | d+1 => .keep (identity d)

theorem KanFace.cube_identity (d : Nat) : (identity d).cube = CubeSub.identity := by
  induction d with
  | zero => funext i; exact Fin.elim0 i
  | succ d ih =>
    change (identity d).cube.lift = _
    rw [ih]
    funext i
    cases i using Fin.cases <;> rfl

def KanFace.endpoint (side : Bool) : KanFace (d+1) d := .fix side (identity d)

theorem KanFace.cube_endpoint (side : Bool) : (endpoint (d := d) side).cube = CubeSub.close side := by
  unfold endpoint cube
  rw [cube_identity]
  rfl

/-- Store the side in its restricted dimensional context and at its
    restricted dependent family. -/
structure LocalKanSide (ctx : LocalContext Γ (d+1)) (family : Family Γ (d+1)) where
  dimensions : Nat
  face : KanFace d dimensions
  line : LocalTerm Γ (dimensions+1) (ctx.reindex face.cube.lift) (family.reindex face.cube.lift)

def LocalKanSide.endpoint {ctx : LocalContext Γ (d+1)} {family : Family Γ (d+1)}
    (wall : LocalKanSide ctx family) (side : Bool) :
    LocalTerm Γ wall.dimensions ((ctx.reindex (CubeSub.close side)).reindex wall.face.cube)
      ((family.reindex (CubeSub.close side)).reindex wall.face.cube) :=
  (wall.line.reindex (CubeSub.close side)).castContext (ctx.reindex_endpoint_natural side wall.face.cube)
    |>.castFamily (family.reindex_endpoint_natural side wall.face.cube)

structure LocalKanBox (ctx : LocalContext Γ (d+1)) (family : Family Γ (d+1)) where
  cap : LocalTerm Γ d (ctx.reindex (CubeSub.close false)) (family.reindex (CubeSub.close false))
  walls : List (LocalKanSide ctx family)
  agrees : ∀ wall ∈ walls, LocalDirectedConversion (cap.reindex wall.face.cube) (wall.endpoint false)

structure LocalKanResult {ctx : LocalContext Γ (d+1)} {family : Family Γ (d+1)}
    (box : LocalKanBox ctx family) where
  term : LocalTerm Γ d (ctx.reindex (CubeSub.close true)) (family.reindex (CubeSub.close true))
  upper : ∀ wall ∈ box.walls, LocalDirectedConversion (term.reindex wall.face.cube) (wall.endpoint true)

/-- The one operation used by the path rule. The implementation specifies
    its overlap criterion, and a returned result has all side equations. -/
structure LocalKanHandler (ctx : LocalContext Γ (d+1)) (family : Family Γ (d+1)) where
  compatible : LocalKanBox ctx family → Prop
  compose : (box : LocalKanBox ctx family) → compatible box → LocalKanResult box

def LocalKanSide.pathWall {ctx : LocalContext Γ ((d+1)+1)} {family : Family Γ ((d+1)+1)}
    (side : Bool)
    (term : LocalTerm Γ (d+1) (ctx.reindex (CubeSub.close side).lift)
      (family.reindex (CubeSub.close side).lift)) : LocalKanSide ctx family :=
  ⟨d, KanFace.endpoint side,
    term.castContext (by rw [KanFace.cube_endpoint]) |>.castFamily (by rw [KanFace.cube_endpoint])⟩

-- Reindex along the endpoint by the same geometric map used in the path rule.
def LocalKanSide.pathWallAt {ctx : LocalContext Γ ((d+1)+1)} {family : Family Γ ((d+1)+1)}
    (side endAt : Bool)
    (term : LocalTerm Γ (d+1) (ctx.reindex (CubeSub.close side).lift)
      (family.reindex (CubeSub.close side).lift)) :
    LocalTerm Γ d ((ctx.reindex (CubeSub.close endAt)).reindex (CubeSub.close side))
      ((family.reindex (CubeSub.close endAt)).reindex (CubeSub.close side)) :=
  ((LocalKanSide.pathWall side term).endpoint endAt).castContext
    (congrArg ((ctx.reindex (CubeSub.close endAt)).reindex) (KanFace.cube_endpoint side))
    |>.castFamily (congrArg ((family.reindex (CubeSub.close endAt)).reindex) (KanFace.cube_endpoint side))

structure DependentPathKanInput (ctx : LocalContext Γ ((d+1)+1)) (family : Family Γ ((d+1)+1)) where
  lowerBoundary : PathBoundary (ctx.reindex (CubeSub.close false)) (family.reindex (CubeSub.close false))
  lowerPath : DependentPath lowerBoundary
  exteriorWalls : List (LocalKanSide ctx family)
  exteriorLower : ∀ wall ∈ exteriorWalls,
    LocalDirectedConversion (lowerPath.line.reindex wall.face.cube) (wall.endpoint false)
  endpointLine : (side : Bool) → LocalTerm Γ (d+1) (ctx.reindex (CubeSub.close side).lift)
    (family.reindex (CubeSub.close side).lift)
  endpointLower : ∀ side, LocalDirectedConversion (lowerBoundary.endpoint side)
    (LocalKanSide.pathWallAt side false (endpointLine side))

private theorem directed_cast {ctx next : LocalContext Γ d} {a b : Family Γ d}
    {left right : LocalTerm Γ d ctx a} (same : LocalDirectedConversion left right)
    (contexts : ctx = next) (families : a = b) :
    LocalDirectedConversion ((left.castContext contexts).castFamily families)
      ((right.castContext contexts).castFamily families) := by
  cases contexts
  cases families
  exact same

private theorem cast_roundtrip {ctx next : LocalContext Γ d} {a b : Family Γ d}
    (term : LocalTerm Γ d ctx a) (contexts : ctx = next) (families : a = b) :
    (((term.castContext contexts).castFamily families).castContext contexts.symm).castFamily families.symm =
      term := by
  cases contexts
  cases families
  rfl

private theorem reindex_cast_cube {ctx : LocalContext Γ d} {family : Family Γ d}
    (term : LocalTerm Γ d ctx family) {first next : CubeSub d e} (same : first = next) :
    ((term.reindex first).castContext (congrArg (ctx.reindex) same)).castFamily
      (congrArg (family.reindex) same) = term.reindex next := by
  cases same
  rfl

private theorem extraLower {ctx : LocalContext Γ ((d+1)+1)} {family : Family Γ ((d+1)+1)}
    (input : DependentPathKanInput ctx family) (side : Bool) :
    LocalDirectedConversion (input.lowerPath.line.reindex (LocalKanSide.pathWall side (input.endpointLine side)).face.cube)
      ((LocalKanSide.pathWall side (input.endpointLine side)).endpoint false) := by
  let wall := LocalKanSide.pathWall side (input.endpointLine side)
  let faceEq : wall.face.cube = CubeSub.close side := KanFace.cube_endpoint side
  let ctxEq := congrArg ((ctx.reindex (CubeSub.close false)).reindex) faceEq
  let famEq := congrArg ((family.reindex (CubeSub.close false)).reindex) faceEq
  have promoted := directed_cast
    ((input.lowerPath.endpointEq side).trans (input.endpointLower side)) ctxEq.symm famEq.symm
  have leftEq := reindex_cast_cube input.lowerPath.line faceEq.symm
  have rightEq := cast_roundtrip (wall.endpoint false) ctxEq famEq
  exact leftEq ▸ rightEq ▸ promoted

def DependentPathKanInput.augment {ctx : LocalContext Γ ((d+1)+1)} {family : Family Γ ((d+1)+1)}
    (input : DependentPathKanInput ctx family) : LocalKanBox ctx family where
  cap := input.lowerPath.line
  walls := LocalKanSide.pathWall false (input.endpointLine false) :: LocalKanSide.pathWall true (input.endpointLine true) ::
    input.exteriorWalls
  agrees := by
    intro wall member
    simp only [List.mem_cons] at member
    rcases member with equal | equal | outside
    · subst wall
      exact extraLower input false
    · subst wall
      exact extraLower input true
    · exact input.exteriorLower wall outside

def DependentPathKanInput.upperBoundary {ctx : LocalContext Γ ((d+1)+1)} {family : Family Γ ((d+1)+1)}
    (input : DependentPathKanInput ctx family) :
    PathBoundary (ctx.reindex (CubeSub.close true)) (family.reindex (CubeSub.close true)) :=
  ⟨fun side => LocalKanSide.pathWallAt side true (input.endpointLine side)⟩

/-- Execute component composition with both endpoint walls present. -/
def composeDependentPath {ctx : LocalContext Γ ((d+1)+1)} {family : Family Γ ((d+1)+1)}
    (input : DependentPathKanInput ctx family) (handler : LocalKanHandler ctx family)
    (compatible : handler.compatible input.augment) : DependentPath input.upperBoundary := by
  let output := handler.compose input.augment compatible
  refine ⟨output.term, fun side => ?_⟩
  let wall := LocalKanSide.pathWall side (input.endpointLine side)
  have member : wall ∈ input.augment.walls := by
    cases side <;> simp [DependentPathKanInput.augment, wall]
  let faceEq : wall.face.cube = CubeSub.close side := KanFace.cube_endpoint side
  have moved := directed_cast (output.upper wall member)
    (congrArg ((ctx.reindex (CubeSub.close true)).reindex) faceEq)
    (congrArg ((family.reindex (CubeSub.close true)).reindex) faceEq)
  have leftEq := reindex_cast_cube output.term faceEq
  exact leftEq ▸ moved

theorem composeDependentPath_exterior {ctx : LocalContext Γ ((d+1)+1)} {family : Family Γ ((d+1)+1)}
    (input : DependentPathKanInput ctx family) (handler : LocalKanHandler ctx family)
    (compatible : handler.compatible input.augment) {wall : LocalKanSide ctx family}
    (member : wall ∈ input.exteriorWalls) :
    LocalDirectedConversion ((composeDependentPath input handler compatible).line.reindex wall.face.cube)
      (wall.endpoint true) :=
  (handler.compose input.augment compatible).upper wall (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member))

end NatCubical.DependentVectors

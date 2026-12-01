import CubicalNatKan
import CubicalDependentPathKan

namespace NatCubical.DependentVectors

open BoundSides (CubeSub Eqn Expr Profile Sub System Typed closeAt Covers covers_empty)
open SimpleFunctions (OpenNativeCode SimpleEq Ty natVar reifyOpenNat)

private def basicWeaken : Sub d (d+1) := fun name => .name name.succ

private def weakenNative (value : OpenNativeCode v d) : OpenNativeCode v (d+1) :=
  ⟨BoundSides.substitute basicWeaken value.code, value.typed.substitute basicWeaken⟩

private theorem closeWeaken (value : OpenNativeCode v d) (side : Bool) :
    closeAt side (weakenNative value).code = value.code := by
  change BoundSides.substitute (Sub.close side) (BoundSides.substitute basicWeaken value.code) = value.code
  rw [BoundSides.substitute_compose]
  exact BoundSides.substitute_identity value.code

/-- Reverse the empty-side connection filler for the constant Nat domain.
    Its cap is the weakened upper argument and its added face is i=1.
    The line on that face is the very same argument weakened once more. -/
def nativeNatBackwardFill (argument : OpenNativeCode v d) : OpenNativeCode v (d+1) := by
  let cap := weakenNative argument
  let wall := weakenNative cap
  refine ⟨.box cap.code (.cons [(0, true)] wall.code .empty), ?_⟩
  have lower : Typed (closeAt false wall.code) := closeWeaken cap false ▸ cap.typed
  have upper : Typed (closeAt true wall.code) := closeWeaken cap true ▸ cap.typed
  have same : Eqn [(0, true)] cap.code (closeAt false wall.code) := by
    rw [closeWeaken cap false]
    exact .refl cap.typed
  exact Typed.singletonBox [(0, true)] cap.typed wall.typed lower upper same

theorem nativeNatBackwardFill_upper (argument : OpenNativeCode v d) (chart : Profile d) :
    Eqn chart
      (BoundSides.substituteCube (CubeSub.close true) (nativeNatBackwardFill argument).code) argument.code := by
  let cap := weakenNative argument
  let line := weakenNative cap
  have face : Eqn [(0, true)] (nativeNatBackwardFill argument).code (closeAt true line.code) :=
    .full (nativeNatBackwardFill argument).typed (branch := ([(0, true)], line.code))
      List.mem_cons_self (fun _ member => member)
  rw [closeWeaken cap true] at face
  have moved := face.substituteCube (CubeSub.close true) (target := chart) (by
    refine ⟨[], ?_, covers_empty chart⟩
    rw [← CubeSub.close_fromBasic, BoundSides.pullCube_basic]
    exact List.mem_cons_self)
  have upperCode : BoundSides.substituteCube (CubeSub.close true) cap.code = argument.code := by
    rw [← CubeSub.close_fromBasic, BoundSides.substituteCube_fromBasic]
    exact closeWeaken argument true
  rw [upperCode] at moved
  exact moved

private theorem weakenNative_reindex (value : OpenNativeCode v d) (sub : CubeSub d e) :
    (weakenNative value).reindex sub.lift = weakenNative (value.reindex sub) := by
  apply OpenNativeCode.ext_code
  change BoundSides.substituteCube sub.lift (BoundSides.substitute basicWeaken value.code) =
    BoundSides.substitute basicWeaken (BoundSides.substituteCube sub value.code)
  rw [BoundSides.substitute_cube_afterBasic, BoundSides.substitute_basic_afterCube]
  rfl

/-- Exterior cube substitution preserves the actual reversed filler,
    including its added i=1 side. -/
theorem nativeNatBackwardFill_natural (argument : OpenNativeCode v d) (sub : CubeSub d e) :
    (nativeNatBackwardFill argument).reindex sub.lift = nativeNatBackwardFill (argument.reindex sub) := by
  have cap := weakenNative_reindex argument sub
  have wall := (weakenNative_reindex (weakenNative argument) sub.lift).trans (congrArg weakenNative cap)
  apply OpenNativeCode.ext_code
  change Expr.box ((weakenNative argument).reindex sub.lift).code
      (.cons [(0, true)] ((weakenNative (weakenNative argument)).reindex sub.lift.lift).code .empty) =
    Expr.box (weakenNative (argument.reindex sub)).code
      (.cons [(0, true)] (weakenNative (weakenNative (argument.reindex sub))).code .empty)
  rw [cap, wall]

/-- Backward filling uses the actual source upper argument. -/
def natBackwardFill (argument : NatCodeTerm v d) : NatCodeTerm v (d+1) :=
  (nativeNatBackwardFill (reifyOpenNat argument)).term

theorem natBackwardFill_upper (argument : NatCodeTerm v d) (chart : Profile d) :
    SimpleEq chart ((natBackwardFill argument).reindex (CubeSub.close true)) argument := by
  have upper : SimpleEq chart ((natBackwardFill argument).reindex (CubeSub.close true))
      (reifyOpenNat argument).term :=
    .payload (nativeNatBackwardFill_upper (reifyOpenNat argument) chart) (fun i => .var (natVar i))
  exact upper.trans (SimpleFunctions.reifyOpenNat_simpleEq chart argument).symm

section ProductFields

variable {Γ : List Ty} {d : Nat} {ctx : LocalContext Γ (d+1)} {body : Family (.nat :: Γ) (d+1)}

def NatPiKan.appliedCap (box : LocalKanBox ctx (.piNat body)) (fill : NatIndex Γ (d+1)) :
    LocalTerm Γ d (ctx.reindex (CubeSub.close false)) ((body.instantiate fill).reindex (CubeSub.close false)) :=
  .appOf box.cap (fill.reindex (CubeSub.close false)) (body.instantiate_reindex fill (CubeSub.close false)).symm

def NatPiKan.appliedWall (wall : LocalKanSide ctx (.piNat body)) (fill : NatIndex Γ (d+1)) :
    LocalKanSide ctx (body.instantiate fill) :=
  ⟨wall.dimensions, wall.face,
    .appOf wall.line (fill.reindex wall.face.cube.lift) (body.instantiate_reindex fill wall.face.cube.lift).symm⟩

private theorem endpointCut (fill : NatIndex Γ (d+1)) (face : CubeSub d e) (side : Bool) :
    ((body.reindex (CubeSub.close side)).reindex face).instantiate ((fill.reindex (CubeSub.close side)).reindex face) =
      ((body.instantiate fill).reindex (CubeSub.close side)).reindex face :=
  (((body.reindex (CubeSub.close side)).instantiate_reindex (fill.reindex (CubeSub.close side)) face).symm.trans
    (congrArg (Family.reindex face) (body.instantiate_reindex fill (CubeSub.close side)).symm))

/-- Apply an original function wall to the corresponding endpoint of the
    whole backward filler, at its exact dependent codomain. -/
def NatPiKan.wallApplication (wall : LocalKanSide ctx (.piNat body)) (fill : NatIndex Γ (d+1)) (side : Bool) :
    LocalTerm Γ wall.dimensions ((ctx.reindex (CubeSub.close side)).reindex wall.face.cube)
      (((body.instantiate fill).reindex (CubeSub.close side)).reindex wall.face.cube) :=
  .appOf (wall.endpoint side) ((fill.reindex (CubeSub.close side)).reindex wall.face.cube)
    (endpointCut (body := body) fill wall.face.cube side)

private theorem app_congr {leftCtx rightCtx : LocalContext Δ e}
    {leftBody rightBody : Family (.nat :: Δ) e} {leftResult rightResult : Family Δ e}
    {left : LocalTerm Δ e leftCtx (.piNat leftBody)} {right : LocalTerm Δ e rightCtx (.piNat rightBody)}
    {first next : NatIndex Δ e} {leftCut : leftBody.instantiate first = leftResult}
    {rightCut : rightBody.instantiate next = rightResult}
    (contexts : leftCtx = rightCtx) (families : leftBody = rightBody) (results : leftResult = rightResult)
    (arguments : first = next) (functions : HEq left right) :
    HEq (.appOf left first leftCut : LocalTerm Δ e leftCtx leftResult) (LocalTerm.appOf right next rightCut) := by
  cases contexts
  cases families
  cases results
  cases arguments
  cases functions
  rfl

theorem NatPiKan.appliedWall_endpoint (wall : LocalKanSide ctx (.piNat body)) (fill : NatIndex Γ (d+1)) (side : Bool) :
    (NatPiKan.appliedWall wall fill).endpoint side = NatPiKan.wallApplication wall fill side := by
  apply eq_of_heq
  unfold LocalKanSide.endpoint NatPiKan.appliedWall NatPiKan.wallApplication
  refine (LocalTerm.castFamily_heq _ _).trans ((LocalTerm.castContext_heq _ _).trans ?_)
  simp only [LocalTerm.reindex]
  apply app_congr (ctx.reindex_endpoint_natural side wall.face.cube)
    (body.reindex_endpoint_natural side wall.face.cube)
    ((body.instantiate fill).reindex_endpoint_natural side wall.face.cube)
    (Family.vec.inj ((Family.vec fill).reindex_endpoint_natural side wall.face.cube))
  exact ((LocalTerm.castFamily_heq _ _).trans (LocalTerm.castContext_heq _ _)).symm

theorem NatPiKan.appliedCap_reindex (box : LocalKanBox ctx (.piNat body)) (fill : NatIndex Γ (d+1))
    (face : CubeSub d e) :
    (NatPiKan.appliedCap box fill).reindex face =
      .appOf (box.cap.reindex face) ((fill.reindex (CubeSub.close false)).reindex face)
        (endpointCut (body := body) fill face false) := rfl

/-- Pointwise evaluation of the function box along the whole domain
    filler produces a typed box in the instantiated codomain family. -/
def NatPiKan.pointwiseBox (box : LocalKanBox ctx (.piNat body)) (fill : NatIndex Γ (d+1)) :
    LocalKanBox ctx (body.instantiate fill) where
  cap := NatPiKan.appliedCap box fill
  walls := box.walls.map (fun wall => NatPiKan.appliedWall wall fill)
  agrees := by
    intro wall member
    obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp member
    rw [NatPiKan.appliedCap_reindex, NatPiKan.appliedWall_endpoint]
    exact (box.agrees original originalMember).map
      (fun fn => fn.appOf ((fill.reindex (CubeSub.close false)).reindex original.face.cube)
        (endpointCut (body := body) fill original.face.cube false))
      (fun step => .appOf _ _ step)

end ProductFields

section PointwiseComposition

variable {v d : Nat} {ctx : LocalContext (List.replicate v .nat) (d+1)}
variable {body : Family (.nat :: List.replicate v .nat) (d+1)}

/-- The product rule at a given upper argument. The component operation
    consumes the genuinely dependent codomain box built along the filler. -/
def NatPiKan.composeAt (box : LocalKanBox ctx (.piNat body)) (argument : NatCodeTerm v d) (chart : Profile d)
    (handler : LocalKanHandler ctx (body.instantiate (natBackwardFill argument)))
    (compatible : handler.compatible (NatPiKan.pointwiseBox box (natBackwardFill argument))) :
    ConvertedLocalTerm chart (ctx.reindex (CubeSub.close true))
      ((body.reindex (CubeSub.close true)).instantiate argument) := by
  let fill := natBackwardFill argument
  let result := handler.compose (NatPiKan.pointwiseBox box fill) compatible
  refine ⟨_, result.term, ?_⟩
  rw [body.instantiate_reindex fill (CubeSub.close true)]
  exact (FamilyEq.refl chart _).instantiate (natBackwardFill_upper argument chart)

theorem NatPiKan.composeAt_wall {box : LocalKanBox ctx (.piNat body)} (argument : NatCodeTerm v d)
    (chart : Profile d) (handler : LocalKanHandler ctx (body.instantiate (natBackwardFill argument)))
    (compatible : handler.compatible (NatPiKan.pointwiseBox box (natBackwardFill argument)))
    {wall : LocalKanSide ctx (.piNat body)} (member : wall ∈ box.walls) :
    LocalDirectedConversion ((NatPiKan.composeAt box argument chart handler compatible).term.reindex wall.face.cube)
      (NatPiKan.wallApplication wall (natBackwardFill argument) true) := by
  dsimp only [NatPiKan.composeAt]
  rw [← NatPiKan.appliedWall_endpoint]
  exact (handler.compose _ compatible).upper (NatPiKan.appliedWall wall (natBackwardFill argument))
    (List.mem_map_of_mem member)

end PointwiseComposition

abbrev NatFunctionTerm (v d : Nat) :=
  SimpleFunctions.Term (List.replicate v .nat) d (.arrow .nat .nat)

structure NativeNatPiRow (v d : Nat) where
  face : Profile d
  line : NatFunctionTerm v (d+1)

structure NativeNatPiBox (v d : Nat) where
  cap : NatFunctionTerm v d
  rows : List (NativeNatPiRow v d)

def NativeNatPiRow.applyAlong (row : NativeNatPiRow v d) (fill : NatCodeTerm v (d+1)) : NatKanRow v d :=
  ⟨row.face, .app row.line fill⟩

/-- An executable component for a Nat codomain. The checked lower edges
    and overlaps are those of the actual applications, not supplied codes. -/
def NativeNatPiBox.pointwise (box : NativeNatPiBox v d) (argument : NatCodeTerm v d) : NatKanBox v d :=
  let fill := natBackwardFill argument
  ⟨.app box.cap (fill.reindex (CubeSub.close false)), box.rows.map (fun row => row.applyAlong fill)⟩

def checkNativeNatPiAt (box : NativeNatPiBox v d) (argument : NatCodeTerm v d) :
    Option (CheckedNatKan (box.pointwise argument)) :=
  checkNatKan (box.pointwise argument)

theorem checkNativeNatPiAt_isSome_iff (box : NativeNatPiBox v d) (argument : NatCodeTerm v d) :
    (checkNativeNatPiAt box argument).isSome = true ↔ (box.pointwise argument).Boundaries :=
  checkNatKan_isSome_iff _

/-- At a full wall the computed source term is the actual upper
    function applied to the originally supplied upper argument. -/
theorem NativeNatPiBox.normalize_full_application {box : NativeNatPiBox v d} {argument : NatCodeTerm v d}
    (checked : CheckedNatKan (box.pointwise argument)) {row : NativeNatPiRow v d}
    (member : row ∈ box.rows) {chart : Profile d} (full : Covers chart row.face) :
    SimpleEq chart (checked.normalized chart).term (.app (row.line.reindex (CubeSub.close true)) argument) := by
  have evaluated : row.applyAlong (natBackwardFill argument) ∈ (box.pointwise argument).rows :=
    List.mem_map_of_mem member
  exact (checked.normalize_full_side evaluated full).trans
    (.app (.refl (row.line.reindex (CubeSub.close true))) (natBackwardFill_upper argument chart))

namespace Examples

private def guardedLine : Expr 1 2 := .box (.var 0) (.cons [(0, true)] (.var 0) .empty)

private theorem guardedLineTyped : Typed guardedLine :=
  Typed.singletonBox [(0, true)] (.var 0) (.var 0) (.var 0) (.var 0) (.refl (.var 0))

private def capBox : Expr 1 1 := .box (.var 0) .empty

private theorem capBoxTyped : Typed capBox := by
  refine .box (.var 0) ?_ ?_ ?_ ?_ ?_ <;> intro _ absent <;> cases absent

private def movingFunction : NativeNatPiRow 1 1 :=
  ⟨[(0, true)], .lam (.natOp guardedLine guardedLineTyped (fun _ => .var .here))⟩

private def functionBox : NativeNatPiBox 1 1 :=
  ⟨.lam (.natOp capBox capBoxTyped (fun _ => .var .here)), [movingFunction]⟩

private def upperArgument : NatCodeTerm 1 1 := .var .here

#guard SimpleFunctions.checkOpenNativeEqn [] ((natBackwardFill upperArgument).reindex (CubeSub.close true)) upperArgument
#guard !(SimpleFunctions.checkOpenNativeEqn [] ((natBackwardFill upperArgument).reindex (CubeSub.close false)) upperArgument)
#guard (checkNativeNatPiAt functionBox upperArgument).isSome

private def computesAtFullWall : Bool :=
  match checkNativeNatPiAt functionBox upperArgument with
  | none => false
  | some checked => decide ((checked.normalized [(0, true)]).code = .var 0)

#guard computesAtFullWall

private def dependentBody : Family [.nat, .nat] 2 := .vec (.var .here)

private def dependentFunctionBox :
    LocalKanBox ([] : LocalContext [.nat] 2) (.piNat dependentBody) :=
  ⟨.lam (.replicate (.var .here) (.inherited (.base (.var .here)))), [], by simp⟩

example :
    LocalTerm [.nat] 1 [] (.vec ((natBackwardFill upperArgument).reindex (CubeSub.close false))) :=
  (NatPiKan.pointwiseBox dependentFunctionBox (natBackwardFill upperArgument)).cap

end Examples

end NatCubical.DependentVectors

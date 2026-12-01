import NatBoundConversion

namespace NatCubical.BoundSides

/-- Each exterior wall already has both the path and composition dimensions.
    The two endpoint lines have only the composition dimension. -/
structure NatPathKanInput (v d : Nat) where
  cap : Expr v (d+1)
  walls : List (Profile d × Expr v (d+2))
  endpointLine : Bool → Expr v (d+1)

private def weakenPathDimension : Sub d (d+1) :=
  fun name => .name name.succ

private def addPathDimension (line : Expr v (d+1)) : Expr v (d+2) :=
  substitute weakenPathDimension.lift line

private theorem removePathDimension (line : Expr v (d+1)) (side : Bool) :
    substitute (Sub.close side).lift (addPathDimension line) = line := by
  unfold addPathDimension
  rw [substitute_compose, Sub.lift_compose]
  have cancel : (weakenPathDimension (d := d)).thenDo (Sub.close side) = Image.name := rfl
  rw [cancel]
  have lifted : Sub.lift (Image.name : Sub d d) = Image.name := by
    funext name
    cases name using Fin.cases <;> rfl
  rw [lifted, substitute_identity]

private def pathWallSystem : List (Profile d × Expr v (d+2)) → System v (d+1)
  | [] => .empty
  | (face, line) :: rest => .cons (liftProfile face) line (pathWallSystem rest)

private theorem pathWallSystem_member {walls : List (Profile d × Expr v (d+2))}
    {face : Profile d} {line : Expr v (d+2)} (member : (face, line) ∈ walls) :
    (liftProfile face, line) ∈ (pathWallSystem walls).entries := by
  induction walls with
  | nil => simp at member
  | cons row rest ih =>
    rcases row with ⟨guard, payload⟩
    simp only [pathWallSystem, System.entries, List.mem_cons] at member ⊢
    rcases member with same | earlier
    · cases same
      exact Or.inl rfl
    · exact Or.inr (ih earlier)

def NatPathKanInput.augmented (input : NatPathKanInput v d) : System v (d+1) :=
  .cons [(0, false)] (addPathDimension (input.endpointLine false))
    (.cons [(0, true)] (addPathDimension (input.endpointLine true)) (pathWallSystem input.walls))

def NatPathKanInput.box (input : NatPathKanInput v d) : Expr v (d+1) :=
  .box input.cap input.augmented

private theorem NatPathKanInput.closed_endpoint_member (input : NatPathKanInput v d) (side : Bool) :
    ([], input.endpointLine side) ∈ (substituteSide (Sub.close side) input.augmented).entries := by
  cases side with
  | false =>
    simp [augmented, substituteSide, pull, Sub.close, System.entries,
      removePathDimension (input.endpointLine false) false]
  | true =>
    simp [augmented, substituteSide, pull, Sub.close, System.entries,
      removePathDimension (input.endpointLine true) true]

theorem NatPathKanInput.endpoint (input : NatPathKanInput v d) (valid : Typed input.box) (side : Bool) :
    Eqn [] (closeAt side input.box) (closeAt true (input.endpointLine side)) := by
  exact Eqn.full (branch := ([], input.endpointLine side)) (valid.substitute (Sub.close side))
    (input.closed_endpoint_member side) (by intro literal member; exact member)

theorem NatPathKanInput.wall (input : NatPathKanInput v d) (valid : Typed input.box)
    {face chart : Profile d} {line : Expr v (d+2)} (member : (face, line) ∈ input.walls)
    (forced : Covers chart face) : Eqn (liftProfile chart) input.box (closeAt true line) := by
  apply Eqn.full (branch := (liftProfile face, line)) valid
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (pathWallSystem_member member))) forced.lift

structure NatPathKanResult (input : NatPathKanInput v d) where
  line : Expr v (d+1)
  typed : Typed line
  represents : Eqn [] input.box line
  endpoints : ∀ side, Eqn [] (closeAt side line) (closeAt true (input.endpointLine side))

/-- Check the whole augmented box before preparing its computed line. -/
def checkNatPathKan (input : NatPathKanInput v d) : Option (NatPathKanResult input) :=
  if accepted : checkTyped input.box = true then
    let checked := checkTyped_iff input.box |>.mp accepted
    let equation := prepareUniform_sound input.box checked []
    some ⟨prepareUniform input.box, equation.typed.right, equation,
      fun side => (Eqn.closeAt (profile := ([] : Profile d)) side equation).symm.trans
        (input.endpoint checked side)⟩
  else none

theorem checkNatPathKan_isSome_iff (input : NatPathKanInput v d) :
    (checkNatPathKan input).isSome = true ↔ Typed input.box := by
  unfold checkNatPathKan
  split
  · rename_i accepted
    exact ⟨fun _ => (checkTyped_iff _).mp accepted, fun _ => rfl⟩
  · rename_i rejected
    constructor
    · intro impossible
      cases impossible
    · intro typed
      exact (rejected ((checkTyped_iff _).mpr typed)).elim

theorem NatPathKanResult.wall {input : NatPathKanInput v d} (result : NatPathKanResult input)
    {face chart : Profile d} {line : Expr v (d+2)} (member : (face, line) ∈ input.walls)
    (forced : Covers chart face) : Eqn (liftProfile chart) result.line (closeAt true line) :=
  (result.represents.restrict (by intro literal member; cases member)).symm.trans
    (input.wall result.represents.typed.left member forced)

private theorem addPathDimension_cube (line : Expr v (d+1)) (sub : CubeSub d e) :
    substituteCube sub.lift.lift (addPathDimension line) =
      addPathDimension (substituteCube sub.lift line) := by
  unfold addPathDimension
  rw [substitute_cube_afterBasic, substitute_basic_afterCube, CubeSub.fromBasic_lift,
    CubeSub.fromBasic_lift, CubeSub.lift_compose, CubeSub.lift_compose]
  rfl

def NatPathKanInput.reindex (input : NatPathKanInput v d) (sub : CubeSub d e) : NatPathKanInput v e where
  cap := substituteCube sub.lift input.cap
  walls := input.walls.flatMap (fun (face, line) =>
    (pullCube sub face).map (fun clause => (clause, substituteCube sub.lift.lift line)))
  endpointLine side := substituteCube sub.lift (input.endpointLine side)

private theorem pathWallSystem_entries (walls : List (Profile d × Expr v (d+2))) :
    (pathWallSystem walls).entries = walls.map (fun (face, line) => (liftProfile face, line)) := by
  induction walls with
  | nil => rfl
  | cons entry rest ih =>
    cases entry
    simp only [pathWallSystem, System.entries, List.map_cons, ih]

private theorem pullPathEndpoint (sub : CubeSub d e) (side : Bool) :
    pullCube sub.lift [(0, side)] = [[(0, side)]] := by
  cases side <;> rfl

theorem NatPathKanInput.box_reindex (input : NatPathKanInput v d) (sub : CubeSub d e) :
    (input.reindex sub).box = substituteCube sub.lift input.box := by
  change Expr.box (substituteCube sub.lift input.cap) (input.reindex sub).augmented =
    Expr.box (substituteCube sub.lift input.cap) (substituteCubeSide sub.lift input.augmented)
  apply congrArg (Expr.box _)
  apply System.entries_injective
  simp only [substituteCubeSide_entries, augmented, reindex, System.entries, pathWallSystem_entries,
    List.flatMap_cons, pullPathEndpoint, List.map_cons, List.map_nil, List.singleton_append,
    addPathDimension_cube, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def, pullCube_liftProfile]

theorem NatPathKanInput.typed_reindex (input : NatPathKanInput v d) (valid : Typed input.box)
    (sub : CubeSub d e) : Typed (input.reindex sub).box := by
  rw [input.box_reindex sub]
  exact valid.substituteCube sub.lift

theorem NatPathKanInput.prepare_reindex (input : NatPathKanInput v d) (valid : Typed input.box)
    (sub : CubeSub d e) :
    prepareUniform (input.reindex sub).box =
      pruneInconsistent (substituteCube sub.lift (prepareUniform input.box)) := by
  rw [input.box_reindex sub, prepareUniform_substituteCube input.box valid sub.lift]

namespace Examples

-- The open wall has its own box. Its four endpoint sides cover the
-- composition ends and the path endpoints, leaving the interior open.
private def movingWall : Expr 1 3 :=
  .box (.var 0)
    (.cons [(0, false)] (.var 0)
      (.cons [(0, true)] (.var 0)
        (.cons [(1, false)] (.var 0)
          (.cons [(1, true)] (.var 0) .empty))))

private def checkedTube : NatPathKanInput 1 1 where
  cap := .pred (.succ (.var 0))
  walls := [⟨[(0, true)], movingWall⟩]
  endpointLine := fun _ => .var 0

private def badLower : NatPathKanInput 1 1 :=
  { checkedTube with endpointLine := fun side => if side then .succ (.var 0) else .var 0 }

private def checkedEndpoints : Bool :=
  match checkNatPathKan checkedTube with
  | none => false
  | some result => checkEqn [] (closeAt false result.line) (.var 0) &&
      checkEqn [] (closeAt true result.line) (.var 0)

private def reverseOuter : CubeSub 1 1 := fun name => .literal name false

#guard (checkNatPathKan checkedTube).isSome
#guard (checkNatPathKan (checkedTube.reindex reverseOuter)).isSome
#guard !(checkNatPathKan badLower).isSome
#guard checkedEndpoints

end Examples

end NatCubical.BoundSides

import CubicalFreeChosenCirclePoints

namespace NatCubical.Glue.Sections.FreeChosenCircleAtoms

open BoundSides (CubeSub Dimension)
open NatCubical.DependentVectors (CircleAtom)
open NatCubical.DependentVectors.RecursiveCircle (Expr systemTyped_atom)
open FreeCircleInterpretation (forget)
open FreeChosenCircle (Algebra Cube observe ext embed)

private def coordinate (r : Dimension d) : (representable 1).At d :=
  Quot.mk CubeEquivalent (fun _ => r)

private theorem coordinates_equal {r t : Dimension d} :
    coordinate r = coordinate t ↔ CCHMGeometry.dimEqual r.erase t.erase = true := by
  rw [CCHMGeometry.dimEqual_iff]
  constructor
  · intro same valuation
    exact congrArg (Quot.lift (fun sub : CubeSub 1 d => (sub 0).erase.eval valuation)
      (fun _ _ same => same 0 valuation)) same
  · intro same
    exact Quot.sound fun _ value => same value

private def isEnd (r : Dimension d) : Bool :=
  CCHMGeometry.dimEqual r.erase .bottom || CCHMGeometry.dimEqual r.erase .top

/-- The two semantic endpoints share the base code. Unforced loop
arguments are compared in the actual free De Morgan cube. -/
def atomView : CircleAtom d → Option (Dimension d)
  | .base => none
  | .loop r => if isEnd r then none else some r

def atomCode (atom : CircleAtom d) : Option ((representable 1).At d) :=
  (atomView atom).map coordinate

def atomCheck (first next : CircleAtom d) : Bool :=
  match atomView first, atomView next with
  | none, none => true
  | some r, some s => CCHMGeometry.dimEqual r.erase s.erase
  | _, _ => false

theorem atomCheck_iff (first next : CircleAtom d) :
    atomCheck first next = true ↔ atomCode first = atomCode next := by
  unfold atomCheck atomCode
  cases atomView first <;> cases atomView next <;> simp [coordinates_equal]

private def realize (alg : Algebra) : Option ((representable 1).At d) → alg.space.At d
  | none => alg.space.restrict alg.point Fin.elim0
  | some name => Quot.lift (alg.space.restrict alg.loop)
    (fun _ _ same => alg.space.congruent alg.loop same) name

private theorem endpoint_value (alg : Algebra) (dim : Dimension d) (side : Bool)
    (same : coordinate dim =
      coordinate (if side then Dimension.top else Dimension.bottom)) :
    alg.space.restrict alg.loop (fun _ => dim) = alg.space.restrict alg.point (Fin.elim0 : CubeSub 0 d) := by
  have composite : CubeEquivalent (fun _ : Fin 1 => if side then Dimension.top else Dimension.bottom)
      ((CubeSub.close side : CubeSub 1 0).thenDo (Fin.elim0 : CubeSub 0 d)) := by
    intro name value
    have unique : name = 0 := Fin.ext (by have h := name.isLt; omega)
    subst name
    cases side <;> rfl
  have equal : CubeEquivalent (fun _ : Fin 1 => dim)
      (fun _ => if side then Dimension.top else Dimension.bottom) :=
    fun _ value => (CCHMGeometry.dimEqual_iff _ _).mp (coordinates_equal.mp same) value
  exact (alg.space.congruent alg.loop (fun name value => (equal name value).trans (composite name value))).trans
    ((alg.space.compose alg.loop (CubeSub.close side) Fin.elim0).symm.trans
      (congrArg (fun value => alg.space.restrict value Fin.elim0) (alg.endpoints side)))

def atom (written : CircleAtom d) : Cube d :=
  embed (.atom written) (NatCubical.DependentVectors.RecursiveCircle.systemTyped_atom written)

theorem atom_read (alg : Algebra) (written : CircleAtom d) :
    observe alg (atom written) = realize alg (atomCode written) := by
  cases written with
  | base => rfl
  | loop dim =>
    change alg.space.restrict alg.loop (fun _ => dim) = _
    simp only [atomCode, atomView]
    by_cases marked : isEnd dim = true
    · rw [ite_eq_left marked]
      unfold isEnd at marked
      rw [Bool.or_eq_true] at marked
      rcases marked with low | high
      · exact endpoint_value alg dim false (coordinates_equal.mpr low)
      · exact endpoint_value alg dim true (coordinates_equal.mpr high)
    · rw [ite_eq_right marked]
      rfl

namespace ProbeTest

abbrev Probe (d k : Nat) := (representable d).At k

def space (k : Nat) (labels : Type) : Presheaf.{0} where
  At d := Probe d k → labels
  restrict table sub probe := table ((cubeMap sub).apply probe)
  identity table := by
    funext probe
    change table ((cubeMap CubeSub.identity).apply probe) = table probe
    rw [cubeMap_identity]
    rfl
  compose table first next := by
    funext probe
    change table ((cubeMap first).apply ((cubeMap next).apply probe)) = table ((cubeMap (first.thenDo next)).apply probe)
    rw [cubeMap_compose]
    rfl
  congruent table := by
    intro _ _ same
    exact funext fun probe => congrArg (fun map => table (map.apply probe)) (cubeMap_congruent same)

private theorem readGeneric (table : (space k labels).At d) (probe : CubeSub d k) :
    (space k labels).restrict table probe (genericCube k) = table (Quot.mk _ probe) := by
  change table (Quot.mk CubeEquivalent (probe.thenDo CubeSub.identity)) = _
  rw [cube_right_identity]

/-- An arbitrary fixed probe label is a lawful choice off the wall.
Visible probes instead read the actual upper wall at the generic cube. -/
private noncomputable def comp (default : labels) (box : Box (forget.{0,0} (space k labels)) d) :
    (space k labels).At d := fun probe => by
  classical
  refine Quot.lift (fun q => if present : box.extent.holds q then
    (box.side.endpoint true).value q present (genericCube k) else default) ?_ probe
  intro first next same
  by_cases present : box.extent.holds first
  · have also := (box.extent.congruent same).mp present
    rw [dite_eq_left present, dite_eq_left also]
    exact congrFun ((box.side.endpoint true).congruent same present also) (genericCube k)
  · rw [dite_eq_right present, dite_eq_right (fun also => present ((box.extent.congruent same).mpr also))]

noncomputable def kan (k : Nat) (default : labels) : Kan Cofibrations.original (forget.{0,0} (space k labels)) where
  compose box _ := comp default box
  atUpper _ _ := rfl
  natural box _ sub := by
    funext probe
    induction probe using Quot.ind with
    | mk q => rfl
  full box _ whole := by
    funext probe
    induction probe using Quot.ind with
    | mk q =>
      classical
      have actual : box.extent.holds q := cube_left_identity q ▸ box.extent.stable whole q
      change (if h : box.extent.holds q then (box.side.endpoint true).value q h (genericCube k) else default) = _
      rw [dite_eq_left actual]
      have result := congrFun ((box.side.endpoint true).natural CubeSub.identity q whole
        (box.extent.stable whole q)) (genericCube k)
      rw [readGeneric] at result
      exact (result.trans (congrFun
        ((box.side.endpoint true).congruent (by rw [cube_left_identity]; exact fun _ _ => rfl)
          (box.extent.stable whole q) actual) (genericCube k))).symm

/-- One semantic probe test per cube dimension separates all
recognized atomic normal codes in that dimension. -/
noncomputable def loopValue (name : (representable 1).At k) : Option ((representable 1).At k) := by
  classical
  exact if name = coordinate (.bottom : Dimension k) ∨ name = coordinate (.top : Dimension k) then none else some name

noncomputable def algebra (k : Nat) : Algebra where
  space := space k (Option ((representable 1).At k))
  kan := kan k none
  point := fun _ => none
  loop := loopValue
  endpoints side := by
    funext probe
    induction probe using Quot.ind with
    | mk sub =>
      change loopValue (Quot.mk CubeEquivalent ((CubeSub.close side).thenDo sub)) = none
      unfold loopValue
      apply ite_eq_left
      cases side
      · exact Or.inl (Quot.sound (by
          intro name truth
          have unique : name = 0 := Fin.ext (by have lt := name.isLt; omega)
          subst name
          rfl))
      · exact Or.inr (Quot.sound (by
          intro name truth
          have unique : name = 0 := Fin.ext (by have lt := name.isLt; omega)
          subst name
          rfl))

theorem separates (written : CircleAtom d) :
    observe (algebra d) (atom written) (genericCube d) = atomCode written := by
  classical
  cases written with
  | base => rfl
  | loop dim =>
    change loopValue (Quot.mk CubeEquivalent (CubeSub.thenDo (fun _ => dim : CubeSub 1 d) CubeSub.identity)) = _
    rw [cube_right_identity]
    unfold loopValue
    simp only [atomCode, atomView, isEnd]
    change (if coordinate dim = coordinate .bottom ∨ coordinate dim = coordinate .top then _ else _) = _
    rw [coordinates_equal, coordinates_equal]
    by_cases endpoint : CCHMGeometry.dimEqual dim.erase .bottom = true ∨ CCHMGeometry.dimEqual dim.erase .top = true
    · have test := (iff_of_eq (Bool.or_eq_true _ _)).mpr endpoint
      erw [ite_eq_left endpoint, ite_eq_left test]
      rfl
    · have rejected := fun yes => endpoint ((iff_of_eq (Bool.or_eq_true _ _)).mp yes)
      erw [ite_eq_right endpoint, ite_eq_right rejected]
      rfl

end ProbeTest

theorem equality_iff (first next : CircleAtom d) :
    atom first = atom next ↔ atomCheck first next = true := by
  rw [atomCheck_iff]
  constructor
  · intro same
    have detected := congrArg (fun cube => observe (ProbeTest.algebra d) cube (genericCube d)) same
    rwa [ProbeTest.separates, ProbeTest.separates] at detected
  · intro same
    exact ext fun alg => (atom_read alg first).trans ((congrArg (realize alg) same).trans (atom_read alg next).symm)

theorem circle_nondegenerate :
    FreeChosenCircle.loop ≠ FreeChosenCircle.substitute FreeChosenCircle.point (Fin.elim0 : CubeSub 0 1) := by
  have left : FreeChosenCircle.loop = atom (.loop (.literal 0 true)) := rfl
  have right : FreeChosenCircle.substitute FreeChosenCircle.point (Fin.elim0 : CubeSub 0 1) = atom (.base : CircleAtom 1) :=
    FreeChosenCircle.embed_substitute _ _ _
  intro same
  have invalid := (equality_iff _ _).mp (left.symm.trans (same.trans right))
  exact Bool.noConfusion invalid

/-- Closed vertex observations cannot decide higher cube equality,
even on the two Circle generators. -/
theorem closed_probes_do_not_separate :
    ∃ left right : Cube 1, left ≠ right ∧ ∀ sub : CubeSub 1 0,
      FreeChosenCirclePoints.code (FreeChosenCircle.substitute left sub) =
        FreeChosenCirclePoints.code (FreeChosenCircle.substitute right sub) := by
  refine ⟨FreeChosenCircle.loop, FreeChosenCircle.substitute FreeChosenCircle.point Fin.elim0, circle_nondegenerate, ?_⟩
  intro sub
  have left : FreeChosenCirclePoints.code (FreeChosenCircle.substitute FreeChosenCircle.loop sub) = 0 := by
    let term : Expr 1 := .atom (.loop (.literal 0 true))
    let typed := systemTyped_atom (.loop (.literal 0 true) : CircleAtom 1)
    have fromProbe := FreeChosenCirclePoints.closed_probe_code (.seed term typed) (.seed term typed) sub
    exact fromProbe.trans (by rw [FreeChosenCirclePoints.depthAt, Expr.reindex, Expr.closedDepth])
  have right : FreeChosenCirclePoints.code
      (FreeChosenCircle.substitute (FreeChosenCircle.substitute FreeChosenCircle.point (Fin.elim0 : CubeSub 0 1)) sub) = 0 := by
    change FreeChosenCirclePoints.depthAt (.pull sub (.pull (Fin.elim0 : CubeSub 0 1) (.seed (.atom .base) _)))
      CubeSub.identity = _
    rw [FreeChosenCirclePoints.depthAt, FreeChosenCirclePoints.depthAt, FreeChosenCirclePoints.depthAt,
      Expr.reindex, Expr.closedDepth]
  exact left.trans right.symm

end NatCubical.Glue.Sections.FreeChosenCircleAtoms

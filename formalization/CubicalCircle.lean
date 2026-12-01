import CubicalNatKan

namespace NatCubical.DependentVectors

open BoundSides (Covers CubeSub Dimension Profile coversB coversB_iff liftProfile pullCube signed)
open CCHMGeometry (Consistent consistentB consistentB_iff)
open SimpleFunctions (ChartImage SimpleEq)

deriving instance DecidableEq for Dimension

/-- The two atomic circle constructors at signed De Morgan dimensions. -/
inductive CircleAtom (d : Nat) where
  | base
  | loop (argument : Dimension d)
  deriving DecidableEq

def CircleAtom.reindex (sub : CubeSub d e) : CircleAtom d → CircleAtom e
  | .base => .base
  | .loop argument => .loop (argument.subst sub)

def CircleAtom.endpoint (atom : CircleAtom (d+1)) (side : Bool) : CircleAtom d :=
  atom.reindex (CubeSub.close side)

def ForcesCircleEndpoint (chart : Profile d) (dimension : Dimension d) (side : Bool) : Prop :=
  ∃ clause ∈ (dimension.signed side).clauses, Covers chart clause

def forcesCircleEndpointB (chart : Profile d) (dimension : Dimension d) (side : Bool) : Bool :=
  (dimension.signed side).clauses.any (coversB chart)

theorem forcesCircleEndpointB_iff (chart : Profile d) (dimension : Dimension d) (side : Bool) :
    forcesCircleEndpointB chart dimension side = true ↔ ForcesCircleEndpoint chart dimension side := by
  simp only [forcesCircleEndpointB, ForcesCircleEndpoint, List.any_eq_true, coversB_iff]

theorem ForcesCircleEndpoint.reindex {source : Profile d} {dimension : Dimension d} {side : Bool}
    (endpoint : ForcesCircleEndpoint source dimension side) (sub : CubeSub d e)
    {target : Profile e} (forced : ChartImage sub source target) :
    ForcesCircleEndpoint target (dimension.subst sub) side := by
  obtain ⟨old, original, full⟩ := endpoint
  obtain ⟨clause, pulled, visible⟩ := BoundSides.pullCube_restrict sub full forced
  refine ⟨clause, ?_, visible⟩
  have commute : (dimension.subst sub).signed side = (dimension.signed side).subst sub := by
    cases side <;> simp [Dimension.signed, Dimension.subst_neg]
  rw [commute, Dimension.clauses_subst_member]
  exact ⟨old, original, pulled⟩

/-- The atomic source equations use signed endpoint forcing and the
    empty-chart rule. Unforced loop arguments retain their syntax. -/
inductive CircleAtomEq {d : Nat} (chart : Profile d) : CircleAtom d → CircleAtom d → Prop
  | refl (atom) : CircleAtomEq chart atom atom
  | endpoint {dimension : Dimension d} {side : Bool} :
      ForcesCircleEndpoint chart dimension side → CircleAtomEq chart (.loop dimension) .base
  | empty (invalid : ¬ Consistent (signed chart)) (left right : CircleAtom d) : CircleAtomEq chart left right
  | symm : CircleAtomEq chart left right → CircleAtomEq chart right left
  | trans : CircleAtomEq chart first middle → CircleAtomEq chart middle last → CircleAtomEq chart first last

theorem CircleAtomEq.reindex {source : Profile d} {left right : CircleAtom d} (same : CircleAtomEq source left right)
    (sub : CubeSub d e) {target : Profile e} (forced : ChartImage sub source target) :
    CircleAtomEq target (left.reindex sub) (right.reindex sub) := by
  induction same with
  | refl atom => exact .refl _
  | endpoint full => exact .endpoint (full.reindex sub forced)
  | empty invalid left right => exact .empty (BoundSides.pullCube_inconsistent sub invalid forced) _ _
  | symm _ ih => exact ih.symm
  | trans _ _ ihFirst ihNext => exact ihFirst.trans ihNext

def CircleAtom.observe (chart : Profile d) (atom : CircleAtom d) : CircleAtom d :=
  if consistentB (signed chart) then
    match atom with
    | .base => .base
    | .loop dimension =>
      if forcesCircleEndpointB chart dimension false || forcesCircleEndpointB chart dimension true then .base else .loop dimension
  else .base

theorem CircleAtom.observe_sound (chart : Profile d) (atom : CircleAtom d) :
    CircleAtomEq chart atom (atom.observe chart) := by
  cases valid : consistentB (signed chart) with
  | false =>
    exact .empty (fun possible => by simpa [valid] using (consistentB_iff _).mpr possible) _ _
  | true =>
    cases atom with
    | base => simp only [observe, valid, ite_true]; exact .refl _
    | loop dimension =>
      by_cases endpoint : (forcesCircleEndpointB chart dimension false || forcesCircleEndpointB chart dimension true) = true
      · simp only [observe, valid, ite_true, endpoint]
        simp only [Bool.or_eq_true] at endpoint
        rcases endpoint with low | high
        · exact .endpoint ((forcesCircleEndpointB_iff chart dimension false).mp low)
        · exact .endpoint ((forcesCircleEndpointB_iff chart dimension true).mp high)
      · simp only [observe, valid, ite_true, endpoint]
        exact .refl _

theorem CircleAtomEq.observe_eq {chart : Profile d} {left right : CircleAtom d} (same : CircleAtomEq chart left right) :
    left.observe chart = right.observe chart := by
  induction same with
  | refl _ => rfl
  | @endpoint dimension side full =>
    have accepted := (forcesCircleEndpointB_iff chart dimension side).mpr full
    cases side <;> simp [CircleAtom.observe, accepted]
  | empty invalid _ _ =>
    have rejected : consistentB (signed chart) = false := by
      cases checked : consistentB (signed chart)
      · rfl
      · exact (invalid ((consistentB_iff _).mp checked)).elim
    simp [CircleAtom.observe, rejected]
  | symm _ ih => exact ih.symm
  | trans _ _ ihFirst ihNext => exact ihFirst.trans ihNext

def checkCircleAtomEq (chart : Profile d) (left right : CircleAtom d) : Bool :=
  decide (left.observe chart = right.observe chart)

theorem checkCircleAtomEq_iff (chart : Profile d) (left right : CircleAtom d) :
    checkCircleAtomEq chart left right = true ↔ CircleAtomEq chart left right := by
  simp only [checkCircleAtomEq, decide_eq_true_eq]
  constructor
  · intro same
    exact (left.observe_sound chart).trans (same.symm ▸ (right.observe_sound chart).symm)
  · exact CircleAtomEq.observe_eq

theorem circleLoop_endpoint (side : Bool) (chart : Profile d) :
    CircleAtomEq chart (.loop (endpointArgument side)) .base := by
  apply CircleAtomEq.endpoint (side := side)
  cases side <;> exact ⟨[], List.mem_cons_self, BoundSides.covers_empty chart⟩

structure CircleWall (d : Nat) where
  face : Profile d
  line : CircleAtom (d+1)

structure CircleKanBox (d : Nat) where
  cap : CircleAtom d
  walls : List (CircleWall d)

def CircleKanBox.Boundaries (box : CircleKanBox d) : Prop :=
  (∀ wall ∈ box.walls, CircleAtomEq wall.face box.cap (wall.line.endpoint false)) ∧
  (∀ left ∈ box.walls, ∀ right ∈ box.walls, CircleAtomEq (liftProfile (left.face ++ right.face)) left.line right.line)

inductive CircleTerm (d : Nat) where
  | atom (value : CircleAtom d)
  | hcomp (box : CircleKanBox d) (boundaries : box.Boundaries)

def checkCircleKan (box : CircleKanBox d) : Option (CircleTerm d) :=
  if checked : (box.walls.all (fun wall => checkCircleAtomEq wall.face box.cap (wall.line.endpoint false)) &&
      box.walls.all (fun left => box.walls.all (fun right => checkCircleAtomEq
        (liftProfile (left.face ++ right.face)) left.line right.line))) = true then
    some (.hcomp box (by
      simpa only [CircleKanBox.Boundaries, Bool.and_eq_true, List.all_eq_true, checkCircleAtomEq_iff] using checked))
  else none

theorem checkCircleKan_isSome_iff (box : CircleKanBox d) : (checkCircleKan box).isSome = true ↔ box.Boundaries := by
  unfold checkCircleKan
  split
  · rename_i accepted
    exact ⟨fun _ => by
      simpa only [CircleKanBox.Boundaries, Bool.and_eq_true, List.all_eq_true, checkCircleAtomEq_iff] using accepted,
      fun _ => rfl⟩
  · rename_i rejected
    constructor
    · intro impossible
      cases impossible
    · intro valid
      exact (rejected (by
        simpa only [CircleKanBox.Boundaries, Bool.and_eq_true, List.all_eq_true, checkCircleAtomEq_iff] using valid)).elim

def CircleKanBox.choose (box : CircleKanBox d) (chart : Profile d) : Option (CircleWall d) :=
  box.walls.find? (fun wall => coversB chart wall.face)

inductive CircleEquation {d : Nat} (chart : Profile d) : CircleTerm d → CircleTerm d → Prop
  | refl (term) : CircleEquation chart term term
  | atom : CircleAtomEq chart left right → CircleEquation chart (.atom left) (.atom right)
  | full {box : CircleKanBox d} (valid : box.Boundaries) {wall : CircleWall d}
      (member : wall ∈ box.walls) (full : Covers chart wall.face) :
      CircleEquation chart (.hcomp box valid) (.atom (wall.line.endpoint true))
  | symm : CircleEquation chart left right → CircleEquation chart right left
  | trans : CircleEquation chart first middle → CircleEquation chart middle last → CircleEquation chart first last

/-- Compute atomic endpoints and choose an upper line only at a full
    side. A box without a full side retains its checked data. -/
def CircleTerm.observe (chart : Profile d) : CircleTerm d → CircleTerm d
  | .atom value => .atom (value.observe chart)
  | .hcomp box valid => match box.choose chart with
    | none => .hcomp box valid
    | some wall => .atom ((wall.line.endpoint true).observe chart)

theorem CircleTerm.observe_sound (chart : Profile d) (term : CircleTerm d) :
    CircleEquation chart term (term.observe chart) := by
  cases term with
  | atom atom => exact .atom (atom.observe_sound chart)
  | hcomp box valid =>
    change CircleEquation chart (.hcomp box valid) (match box.choose chart with
      | none => .hcomp box valid
      | some wall => .atom ((wall.line.endpoint true).observe chart))
    cases found : box.choose chart with
    | none => exact .refl _
    | some wall =>
      have member := List.mem_of_find?_eq_some found
      have full := (coversB_iff chart wall.face).mp
        (List.find?_some (p := fun wall : CircleWall d => coversB chart wall.face) found)
      exact (CircleEquation.full valid member full).trans (.atom ((wall.line.endpoint true).observe_sound chart))

theorem CircleKanBox.observe_full_side {box : CircleKanBox d} (valid : box.Boundaries)
    {wall : CircleWall d} (member : wall ∈ box.walls) {chart : Profile d} (full : Covers chart wall.face) :
    CircleEquation chart ((CircleTerm.hcomp box valid).observe chart) (.atom (wall.line.endpoint true)) :=
  ((CircleTerm.hcomp box valid).observe_sound chart).symm.trans (.full valid member full)

theorem CircleAtom.endpoint_reindex (atom : CircleAtom (d+1)) (sub : CubeSub d e) (side : Bool) :
    (atom.reindex sub.lift).endpoint side = (atom.endpoint side).reindex sub := by
  cases atom with
  | base => rfl
  | loop dimension =>
    simp only [CircleAtom.endpoint, CircleAtom.reindex, Dimension.subst_compose, CubeSub.lift_close]

def CircleWall.image (wall : CircleWall d) (sub : CubeSub d e) (face : Profile e) : CircleWall e :=
  ⟨face, wall.line.reindex sub.lift⟩

def CircleKanBox.reindex (box : CircleKanBox d) (sub : CubeSub d e) : CircleKanBox e :=
  ⟨box.cap.reindex sub, box.walls.flatMap fun wall => (pullCube sub wall.face).map (wall.image sub)⟩

private theorem image_wall_iff {box : CircleKanBox d} {sub : CubeSub d e} {wall : CircleWall e} :
    wall ∈ (box.reindex sub).walls ↔ ∃ old ∈ box.walls, ∃ face ∈ pullCube sub old.face, old.image sub face = wall := by
  simp only [CircleKanBox.reindex, List.mem_flatMap, List.mem_map]

theorem CircleKanBox.boundaries_reindex {box : CircleKanBox d} (valid : box.Boundaries) (sub : CubeSub d e) :
    (box.reindex sub).Boundaries := by
  constructor
  · intro wall member
    obtain ⟨old, within, face, pulled, rfl⟩ := image_wall_iff.mp member
    change CircleAtomEq face (box.cap.reindex sub) ((old.line.reindex sub.lift).endpoint false)
    rw [CircleAtom.endpoint_reindex]
    exact (valid.1 old within).reindex sub ⟨face, pulled, fun _ member => member⟩
  · intro left inLeft right inRight
    obtain ⟨oldLeft, inOldLeft, leftFace, leftPulled, rfl⟩ := image_wall_iff.mp inLeft
    obtain ⟨oldRight, inOldRight, rightFace, rightPulled, rfl⟩ := image_wall_iff.mp inRight
    exact (valid.2 oldLeft inOldLeft oldRight inOldRight).reindex sub.lift
      ⟨liftProfile (leftFace ++ rightFace), BoundSides.pullCube_overlap sub leftPulled rightPulled,
        fun _ member => member⟩

def CircleTerm.reindex (sub : CubeSub d e) : CircleTerm d → CircleTerm e
  | .atom value => .atom (value.reindex sub)
  | .hcomp box valid => .hcomp (box.reindex sub) (CircleKanBox.boundaries_reindex valid sub)

theorem CircleEquation.reindex {source : Profile d} {left right : CircleTerm d}
    (same : CircleEquation source left right) (sub : CubeSub d e) {target : Profile e}
    (forced : ChartImage sub source target) : CircleEquation target (left.reindex sub) (right.reindex sub) := by
  induction same with
  | refl term => exact .refl _
  | atom same => exact .atom (same.reindex sub forced)
  | @full box valid wall within full =>
    obtain ⟨face, hit, visible⟩ := BoundSides.pullCube_restrict sub full forced
    have member : wall.image sub face ∈ (box.reindex sub).walls :=
      image_wall_iff.mpr ⟨wall, within, face, hit, rfl⟩
    change CircleEquation target (.hcomp (box.reindex sub) (CircleKanBox.boundaries_reindex valid sub))
      (.atom ((wall.line.endpoint true).reindex sub))
    rw [← CircleAtom.endpoint_reindex]
    exact .full _ member visible
  | symm _ ih => exact ih.symm
  | trans _ _ firstIH nextIH => exact firstIH.trans nextIH

theorem CircleTerm.observe_reindex (term : CircleTerm d) {source : Profile d} (sub : CubeSub d e)
    {target : Profile e} (forced : ChartImage sub source target) :
    CircleEquation target ((term.observe source).reindex sub) ((term.reindex sub).observe target) :=
  ((term.observe_sound source).reindex sub forced).symm.trans ((term.reindex sub).observe_sound target)

/-- A registered nondependent Nat recursor supplies a point and an
    actual open loop method, with both endpoints checked. -/
structure CircleNatMethods (v d : Nat) where
  point : NatCodeTerm v d
  loop : NatCodeTerm v (d+1)
  endpoints : ∀ side : Bool, SimpleEq [] (loop.reindex (CubeSub.close side)) point

def checkCircleNatMethods (point : NatCodeTerm v d) (loop : NatCodeTerm v (d+1)) :
    Option (CircleNatMethods v d) :=
  if low : SimpleFunctions.checkOpenNativeEqn [] (loop.reindex (CubeSub.close false)) point = true then
    if high : SimpleFunctions.checkOpenNativeEqn [] (loop.reindex (CubeSub.close true)) point = true then
      some ⟨point, loop, fun side => by
        cases side
        · exact (SimpleFunctions.checkOpenNativeEqn_iff_simpleEq _ _ _).mp low
        · exact (SimpleFunctions.checkOpenNativeEqn_iff_simpleEq _ _ _).mp high⟩
    else none
  else none

theorem checkCircleNatMethods_isSome_iff (point : NatCodeTerm v d) (loop : NatCodeTerm v (d+1)) :
    (checkCircleNatMethods point loop).isSome = true ↔
      ∀ side : Bool, SimpleEq [] (loop.reindex (CubeSub.close side)) point := by
  unfold checkCircleNatMethods
  split
  · rename_i low
    split
    · rename_i high
      constructor
      · intro _ side
        cases side
        · exact (SimpleFunctions.checkOpenNativeEqn_iff_simpleEq _ _ _).mp low
        · exact (SimpleFunctions.checkOpenNativeEqn_iff_simpleEq _ _ _).mp high
      · intro _
        rfl
    · rename_i rejected
      constructor
      · intro impossible
        cases impossible
      · intro valid
        exact (rejected ((SimpleFunctions.checkOpenNativeEqn_iff_simpleEq _ _ _).mpr (valid true))).elim
  · rename_i rejected
    constructor
    · intro impossible
      cases impossible
    · intro valid
      exact (rejected ((SimpleFunctions.checkOpenNativeEqn_iff_simpleEq _ _ _).mpr (valid false))).elim

def CircleNatMethods.reindex (methods : CircleNatMethods v d) (sub : CubeSub d e) : CircleNatMethods v e where
  point := methods.point.reindex sub
  loop := methods.loop.reindex sub.lift
  endpoints side := by
    rw [Family.vec.inj ((Family.vec methods.loop).reindex_endpoint_natural side sub)]
    exact (methods.endpoints side).reindex sub ⟨[], List.mem_cons_self, BoundSides.covers_empty []⟩

def CircleNatMethods.foldAtom (methods : CircleNatMethods v d) : CircleAtom d → NatCodeTerm v d
  | .base => methods.point
  | .loop argument => methods.loop.reindex (pathArgument argument)

theorem CircleNatMethods.foldAtom_loop_endpoint (methods : CircleNatMethods v d) (side : Bool) (chart : Profile d) :
    SimpleEq chart (methods.foldAtom (.loop (endpointArgument side))) methods.point :=
  .restrict (BoundSides.covers_empty chart) (methods.endpoints side)

private def CircleNatMethods.foldWall (methods : CircleNatMethods v d) (wall : CircleWall d) : NatKanRow v d :=
  ⟨wall.face, (methods.reindex CubeSub.weaken).foldAtom wall.line⟩

/-- The hcomp computation calls Nat composition on the mapped cap and
    the entire mapped lines. The target checker verifies those boundaries. -/
def CircleNatMethods.foldBox (methods : CircleNatMethods v d) (box : CircleKanBox d) : NatKanBox v d :=
  ⟨methods.foldAtom box.cap, box.walls.map methods.foldWall⟩

def CircleNatMethods.eliminate (methods : CircleNatMethods v d) (chart : Profile d) : CircleTerm d → Option (NatCodeTerm v d)
  | .atom value => some (methods.foldAtom value)
  | .hcomp box _ =>
    (checkNatKan (methods.foldBox box)).map (fun checked => (checked.normalized chart).term)

theorem CircleNatMethods.foldBox_full (methods : CircleNatMethods v d) {box : CircleKanBox d}
    (checked : CheckedNatKan (methods.foldBox box)) {wall : CircleWall d} (member : wall ∈ box.walls)
    {chart : Profile d} (full : Covers chart wall.face) :
    SimpleEq chart (checked.normalized chart).term
      (((methods.reindex CubeSub.weaken).foldAtom wall.line).reindex (CubeSub.close true)) := by
  exact checked.normalize_full_side (row := methods.foldWall wall) (List.mem_map_of_mem member) full

private theorem emptyImage (sub : CubeSub d e) (chart : Profile e) : ChartImage sub [] chart :=
  ⟨[], List.mem_cons_self, BoundSides.covers_empty chart⟩

private theorem natReindex_comp (term : NatCodeTerm v d) (first : CubeSub d e) (next : CubeSub e f)
    (chart : Profile f) :
    SimpleEq chart ((term.reindex first).reindex next) (term.reindex (first.thenDo next)) := by
  let native := SimpleFunctions.reifyOpenNat term
  have represented := SimpleFunctions.reifyOpenNat_simpleEq [] term
  have repeated := (represented.reindex first (emptyImage first [])).reindex next (emptyImage next chart)
  have combined := represented.reindex (first.thenDo next) (emptyImage (first.thenDo next) chart)
  exact repeated.trans
    ((SimpleEq.payload
      (BoundSides.substituteCube_compose_eqn native.code native.typed first next chart)
      (fun index => .var (SimpleFunctions.natVar index))).trans combined.symm)

private theorem natReindex_identity (term : NatCodeTerm v d) (chart : Profile d) :
    SimpleEq chart (term.reindex CubeSub.identity) term := by
  let native := SimpleFunctions.reifyOpenNat term
  have represented := SimpleFunctions.reifyOpenNat_simpleEq [] term
  have after := represented.reindex CubeSub.identity (emptyImage CubeSub.identity chart)
  have result := SimpleFunctions.reifyOpenNat_simpleEq chart term
  have unchanged : BoundSides.substituteCube CubeSub.identity native.code = native.code := by
    change BoundSides.substituteCube (CubeSub.fromBasic BoundSides.Image.name) native.code = _
    simp only [BoundSides.substituteCube_fromBasic, BoundSides.substitute_identity]
  have nativeEq : BoundSides.Eqn chart (BoundSides.substituteCube CubeSub.identity native.code) native.code := by
    rw [unchanged]
    exact .refl native.typed
  exact after.trans ((SimpleEq.payload nativeEq (fun index => .var (SimpleFunctions.natVar index))).trans result.symm)

theorem CircleNatMethods.foldAtom_weaken_endpoint (methods : CircleNatMethods v d) (value : CircleAtom (d+1))
    (side : Bool) (chart : Profile d) :
    SimpleEq chart
      (((methods.reindex CubeSub.weaken).foldAtom value).reindex (CubeSub.close side))
      (methods.foldAtom (value.endpoint side)) := by
  cases value with
  | base =>
    have first := natReindex_comp methods.point CubeSub.weaken (CubeSub.close side) chart
    have same : CubeSub.weaken.thenDo (CubeSub.close side) = (CubeSub.identity : CubeSub d d) := rfl
    rw [same] at first
    exact first.trans (natReindex_identity methods.point chart)
  | loop argument =>
    have first := (natReindex_comp methods.loop CubeSub.weaken.lift (pathArgument argument) []).reindex
      (CubeSub.close side) (emptyImage (CubeSub.close side) chart)
    have next := natReindex_comp methods.loop (CubeSub.weaken.lift.thenDo (pathArgument argument)) (CubeSub.close side) chart
    have same : (CubeSub.weaken.lift.thenDo (pathArgument argument)).thenDo (CubeSub.close side) =
        pathArgument (argument.subst (CubeSub.close side)) := by
      funext coordinate
      cases coordinate using Fin.cases <;> rfl
    rw [same] at next
    exact first.trans next

theorem CircleNatMethods.foldBox_full_endpoint (methods : CircleNatMethods v d) {box : CircleKanBox d}
    (checked : CheckedNatKan (methods.foldBox box)) {wall : CircleWall d} (member : wall ∈ box.walls)
    {chart : Profile d} (full : Covers chart wall.face) :
    SimpleEq chart (checked.normalized chart).term (methods.foldAtom (wall.line.endpoint true)) :=
  (methods.foldBox_full checked member full).trans (methods.foldAtom_weaken_endpoint wall.line true chart)

namespace Examples

private def excludedMiddle : Dimension 1 := .join (.literal 0 true) (.literal 0 false)

#guard !(checkCircleAtomEq [] (.loop excludedMiddle) .base)
#guard checkCircleAtomEq [(0, false)] (.loop excludedMiddle) .base

private def movingLine : CircleAtom 2 := .loop (.literal 0 true)
private def movingWall : CircleWall 1 := ⟨[(0, true)], movingLine⟩
private def validBox : CircleKanBox 1 := ⟨.base, [movingWall]⟩

#guard (checkCircleKan validBox).isSome

private def inconsistentLower : CircleKanBox 1 := ⟨.loop (.literal 0 true), [⟨[], movingLine⟩]⟩
private def inconsistentOverlap : CircleKanBox 1 := ⟨.base, [movingWall, ⟨[(0, true)], .base⟩]⟩

#guard !(checkCircleKan inconsistentLower).isSome
#guard !(checkCircleKan inconsistentOverlap).isSome

private def returnedBase (term : CircleTerm d) : Bool :=
  match term with
  | .atom .base => true
  | _ => false

private def choosesActualUpper : Bool := ((checkCircleKan validBox).map fun term => returnedBase (term.observe [(0, true)])) == some true
private def leavesBoxDormant : Bool :=
  ((checkCircleKan validBox).map fun term => match term.observe [] with | .hcomp _ _ => true | _ => false) == some true

#guard choosesActualUpper
#guard leavesBoxDormant

private def reverseExterior : CubeSub 1 1 := fun _ => .literal 0 false

#guard ((checkCircleKan validBox).map fun term => returnedBase ((term.reindex reverseExterior).observe [(0, false)])) == some true

private def actualPoint : NatCodeTerm 1 1 := .var .here
private def methodWalls : BoundSides.System 1 2 :=
  .cons [(0, false)] (.var 0) (.cons [(0, true)] (.var 0) .empty)

private def methodCode : BoundSides.Expr 1 2 := .box (.var 0) methodWalls

private theorem methodCodeTyped : BoundSides.Typed methodCode := by
  have line (row : Profile 2 × BoundSides.Expr 1 3) (member : row ∈ methodWalls.entries) :
      row.2 = .var 0 := by
    simp only [methodWalls, BoundSides.System.entries, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> rfl
  refine .box (.var 0) ?_ ?_ ?_ ?_ ?_
  · intro row member
    rw [line row member]
    exact .var 0
  · intro row member
    rw [line row member]
    exact .var 0
  · intro row member
    rw [line row member]
    exact .var 0
  · intro row member
    rw [line row member]
    exact .refl (.var 0)
  · intro left inLeft right inRight
    rw [line left inLeft, line right inRight]
    exact .refl (.var 0)

private def loopMethod : NatCodeTerm 1 2 := .natOp methodCode methodCodeTyped (fun _ => .var .here)

private def eliminatesMovingBox : Bool :=
  match checkCircleNatMethods actualPoint loopMethod, checkCircleKan validBox with
  | some methods, some term =>
    match methods.eliminate [(0, true)] term with
    | some computed => SimpleFunctions.checkOpenNativeEqn [(0, true)] computed actualPoint
    | none => false
  | _, _ => false

#guard eliminatesMovingBox
#guard !(checkCircleNatMethods actualPoint (natSucc loopMethod)).isSome

end Examples

end NatCubical.DependentVectors

import CubicalSignatureNativeTorusSquareAssociativity

namespace NatCubical.Glue.Sections.SignatureNativeTorusCells.BasedSquare

open BoundSides (CubeSub)
open SquareAxes (dropBoth closeJ swapFresh swap_lift_lift dropBoth_swap)

universe u v w x

variable {E : Presheaf.{u}} {A : Presheaf.{v}} {over : Map E A} {d : Nat}
  {parameter : A.At d} {point : E.At d} {a b c : E.At (d+1)}

/-- A comparison between two whole based squares, using the newest
    exterior coordinate and preserving their fixed boundary. -/
structure Motion (first next : BasedSquare over parameter point a b) where
  cube : BasedSquare over (A.restrict parameter CubeSub.weaken) (E.restrict point CubeSub.weaken)
    (E.restrict a CubeSub.weaken.lift) (E.restrict b CubeSub.weaken.lift)
  face : ∀ side, E.restrict cube.value (CubeSub.close side).lift.lift = (if side then next else first).value

/-- Change the proofs of its fixed base and point, preserving the actual square. -/
def changeBase {newBase : A.At d} {newPoint : E.At d} (base : parameter = newBase) (named : point = newPoint)
    (square : BasedSquare over parameter point a b) : BasedSquare over newBase newPoint a b where
  value := square.value
  atBase := square.atBase.trans (congrArg (fun q => A.restrict q (dropBoth d)) base)
  lower := square.lower
  upper := square.upper
  side side := (square.side side).trans (congrArg (fun q => E.restrict q CubeSub.weaken) named)

namespace Motion

private theorem degenerate_face (value : E.At ((d+1)+1)) (side : Bool) :
    E.restrict (E.restrict value CubeSub.weaken.lift.lift) (CubeSub.close side).lift.lift = value := by
  rw [E.compose, CubeSub.lift_compose, CubeSub.lift_compose, weaken_close, cube_lift_identity, cube_lift_identity, E.identity]

def constant (square : BasedSquare over parameter point a b) : Motion square square where
  cube := square.pull CubeSub.weaken
  face side := by
    cases side <;> exact degenerate_face square.value _

variable {first next : BasedSquare over parameter point a b} (motion : Motion first next)

/-- Identify equal endpoint squares without changing the comparison cube. -/
def relabel {first' next' : BasedSquare over parameter point a b} (left : first = first') (right : next = next') :
    Motion first' next' where
  cube := motion.cube
  face side := by
    cases side
    · exact (motion.face false).trans (congrArg BasedSquare.value left)
    · exact (motion.face true).trans (congrArg BasedSquare.value right)

def changeBase {newBase : A.At d} {newPoint : E.At d} (base : parameter = newBase) (named : point = newPoint) :
    Motion (BasedSquare.changeBase base named first) (BasedSquare.changeBase base named next) where
  cube := BasedSquare.changeBase (congrArg (fun q => A.restrict q CubeSub.weaken) base)
    (congrArg (fun q => E.restrict q CubeSub.weaken) named) motion.cube
  face side := by cases side <;> exact motion.face _

private theorem weaken_reverse (value : A.At d) :
    A.restrict (A.restrict value CubeSub.weaken) (reverseLineSub d) = A.restrict value CubeSub.weaken := by
  rw [A.compose, reverseLine_weaken]

private theorem edge_reverse (value : E.At (d+1)) :
    E.restrict (E.restrict value CubeSub.weaken.lift) (reverseLineSub d).lift = E.restrict value CubeSub.weaken.lift := by
  rw [E.compose, CubeSub.lift_compose, reverseLine_weaken]

/-- Reverse the exterior comparison coordinate, keeping its square
    directions and boundary. -/
def symm : Motion next first where
  cube :=
    let reversed := motion.cube.pull (reverseLineSub d)
    ⟨reversed.value, reversed.atBase.trans (congrArg (fun p => A.restrict p (dropBoth (d+1))) (weaken_reverse parameter)),
      reversed.lower.trans (edge_reverse a), reversed.upper.trans (edge_reverse b),
      fun side => (reversed.side side).trans (congrArg (fun p => E.restrict p CubeSub.weaken) (weaken_reverse point))⟩
  face side := by
    have close : ((reverseLineSub d).lift.lift).thenDo (CubeSub.close side).lift.lift = (CubeSub.close (!side)).lift.lift := by
      cases side <;> funext axis <;> exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))) axis
    change E.restrict (E.restrict motion.cube.value (reverseLineSub d).lift.lift) (CubeSub.close side).lift.lift = _
    rw [E.compose, close]
    cases side
    · exact motion.face true
    · exact motion.face false

/-- Reverse the comparison of the two based paths inside each square. -/
def reverseSquares : Motion first.reverse next.reverse where
  cube := motion.cube.reverse
  face side := by
    change E.restrict (E.restrict motion.cube.value (reverseLineSub ((d+1)+1))) (CubeSub.close side).lift.lift = _
    rw [restrict_reverseLine_lift E motion.cube.value (CubeSub.close side).lift, motion.face]
    cases side <;> rfl

variable (kan : Kan Cofibrations.original over) {later later' : BasedSquare over parameter point b c}

/-- Transport a chosen paste along any exterior substitution whose
    two restricted input squares have the recorded values. -/
theorem thenDo_pull_base {e : Nat} (sub : CubeSub d e) {newBase : A.At e} {newPoint : E.At e}
    (baseEq : A.restrict parameter sub = newBase)
    (left : BasedSquare over parameter point a b) (right : BasedSquare over parameter point b c)
    {a' b' c' : E.At (e+1)} (left' : BasedSquare over newBase newPoint a' b') (right' : BasedSquare over newBase newPoint b' c')
    (leftEq : E.restrict left.value sub.lift.lift = left'.value) (rightEq : E.restrict right.value sub.lift.lift = right'.value) :
    E.restrict (BasedSquare.thenDo kan left right).value sub.lift.lift = (BasedSquare.thenDo kan left' right').value := by
  rw [← pasteBox_composite left right kan, ← pasteBox_composite left' right' kan]
  exact ((pasteBox left right).composite_natural kan sub).trans
    (congrArg (fun box => box.composite kan) (pasteBox_pull left right sub baseEq left' right' leftEq rightEq))

theorem thenDo_same {newBase : A.At d} {newPoint : E.At d} (baseEq : parameter = newBase)
    (left : BasedSquare over parameter point a b) (right : BasedSquare over parameter point b c)
    {a' b' c' : E.At (d+1)} (left' : BasedSquare over newBase newPoint a' b') (right' : BasedSquare over newBase newPoint b' c')
    (leftEq : left.value = left'.value) (rightEq : right.value = right'.value) :
    (BasedSquare.thenDo kan left right).value = (BasedSquare.thenDo kan left' right').value := by
  have seen := thenDo_pull_base kan (CubeSub.identity : CubeSub d d) ((A.identity parameter).trans baseEq)
    left right left' right' (by rw [cube_lift_identity, cube_lift_identity, E.identity]; exact leftEq)
    (by rw [cube_lift_identity, cube_lift_identity, E.identity]; exact rightEq)
  rwa [cube_lift_identity, cube_lift_identity, E.identity] at seen

/-- Paste both moving squares at the same comparison time. -/
def thenDo (after : Motion later later') : Motion (first.thenDo kan later) (next.thenDo kan later') where
  cube := motion.cube.thenDo kan after.cube
  face side := by
    cases side
    · exact thenDo_pull_base kan (CubeSub.close false) (restrict_weaken_close A parameter false)
        _ _ first later (motion.face false) (after.face false)
    · exact thenDo_pull_base kan (CubeSub.close true) (restrict_weaken_close A parameter true)
        _ _ next later' (motion.face true) (after.face true)

def associate {finish : E.At (d+1)} (pointAt : over.apply point = parameter)
    (first : BasedSquare over parameter point a b) (next : BasedSquare over parameter point b c)
    (last : BasedSquare over parameter point c finish) :
    Motion (first.thenDo kan (next.thenDo kan last)) ((first.thenDo kan next).thenDo kan last) :=
  ⟨BasedSquare.associator pointAt first next kan last, fun side => by
    cases side <;> exact BasedSquare.associator_face pointAt first next kan last _⟩

def reversePaste (pointAt : over.apply point = parameter) (first : BasedSquare over parameter point a b)
    (next : BasedSquare over parameter point b c) :
    Motion (next.reverse.thenDo kan first.reverse) (first.thenDo kan next).reverse :=
  ⟨BasedSquare.reversal pointAt first next kan, fun side => by
    cases side <;> exact BasedSquare.reversal_face pointAt first next kan _⟩

private abbrev rotateComparison (d : Nat) : CubeSub (((d+1)+1)+1) (((d+1)+1)+1) :=
  (swapFresh (d+1)).thenDo (swapFresh d).lift

private theorem rotate_time (d : Nat) (side : Bool) :
    (rotateComparison d).thenDo (CubeSub.close side).lift.lift = CubeSub.close side := by
  cases side <;> funext axis <;> exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))) axis

private theorem rotate_k (d : Nat) (side : Bool) :
    (rotateComparison d).thenDo (CubeSub.close side) = (CubeSub.close side).lift.thenDo (swapFresh d) := by
  cases side <;> funext axis <;> exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))) axis

private theorem rotate_j (d : Nat) (side : Bool) :
    (rotateComparison d).thenDo (closeJ (d+1) side) = (closeJ d side).lift.thenDo (swapFresh d) := by
  cases side <;> funext axis <;> exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))) axis

/-- Move the comparison direction from newest to exterior, so its
    whole moving square can itself be pasted. -/
def fromLeading (value : E.At (((d+1)+1)+1))
    (bound : over.apply value = A.restrict (A.restrict parameter (dropBoth d)) CubeSub.weaken)
    (faces : ∀ side, E.restrict value (CubeSub.close side) = (if side then next else first).value)
    (edges : ∀ side, E.restrict value (CubeSub.close side).lift = E.restrict (if side then b else a) CubeSub.weaken)
    (corners : ∀ side, E.restrict value (closeJ d side).lift = E.restrict (E.restrict point CubeSub.weaken) CubeSub.weaken) :
    Motion first next where
  cube := {
    value := E.restrict value (rotateComparison d)
    atBase := by
      rw [← over.natural, bound]
      simp only [A.compose]
      exact congrArg (A.restrict parameter) (by funext axis; rfl)
    lower := by
      change E.restrict (E.restrict value (rotateComparison d)) (CubeSub.close false) = _
      rw [E.compose, rotate_k, ← E.compose, edges false, E.compose]
      exact congrArg (E.restrict a) (by funext axis; exact Fin.cases rfl (fun _ => rfl) axis)
    upper := by
      change E.restrict (E.restrict value (rotateComparison d)) (CubeSub.close true) = _
      rw [E.compose, rotate_k, ← E.compose, edges true, E.compose]
      exact congrArg (E.restrict b) (by funext axis; exact Fin.cases rfl (fun _ => rfl) axis)
    side side := by
      change E.restrict (E.restrict value (rotateComparison d)) (closeJ (d+1) side) = _
      rw [E.compose, rotate_j, ← E.compose, corners side]
      change E.restrict (E.restrict (E.restrict point CubeSub.weaken) CubeSub.weaken) (swapFresh d) =
        E.restrict (E.restrict point CubeSub.weaken) CubeSub.weaken
      simp only [E.compose]
      rw [dropBoth_swap] }
  face side := by rw [E.compose, rotate_time]; exact faces side

section Postcomposition

variable {F : Presheaf.{w}} {B : Presheaf.{x}} {target : Map F B} {base : Map A B}
  (maps : FamilyMap over target base) (targetKan : Kan Cofibrations.original target)
  (left : BasedSquare over parameter point a b) (right : BasedSquare over parameter point b c)

def postcomposePaste : Motion (BasedSquare.thenDo targetKan (postcompose maps left) (postcompose maps right))
    (postcompose maps (BasedSquare.thenDo kan left right)) :=
  fromLeading (postcomposePasting left right maps kan targetKan) (postcomposePasting_at left right maps kan targetKan)
    (fun side => by
      cases side
      · exact postcomposePasting_zero left right maps kan targetKan
      · exact postcomposePasting_one left right maps kan targetKan)
    (fun side => by cases side <;> exact postcomposePasting_fixed_k left right maps kan targetKan _)
    (postcomposePasting_fixed_j left right maps kan targetKan)

end Postcomposition

section Naturality

variable {e : Nat} (sub : CubeSub d e)

private theorem lift_compose₂ {m n k : Nat} (first : CubeSub m n) (next : CubeSub n k) :
    first.lift.lift.thenDo next.lift.lift = (first.thenDo next).lift.lift :=
  (CubeSub.lift_compose first.lift next.lift).trans (congrArg CubeSub.lift (CubeSub.lift_compose first next))

variable {newBase : A.At e} {newPoint : E.At e} {a' b' c' : E.At (e+1)}

theorem constant_natural (square : BasedSquare over parameter point a b) (square' : BasedSquare over newBase newPoint a' b')
    (reads : E.restrict square.value sub.lift.lift = square'.value) :
    E.restrict (constant square).cube.value sub.lift.lift.lift = (constant square').cube.value := by
  change E.restrict (E.restrict square.value CubeSub.weaken.lift.lift) sub.lift.lift.lift =
    E.restrict square'.value CubeSub.weaken.lift.lift
  rw [E.compose, lift_compose₂, weaken_lift sub, ← lift_compose₂, ← E.compose, reads]

variable {first' next' : BasedSquare over newBase newPoint a' b'}

theorem symm_natural (moved : Motion first' next')
    (reads : E.restrict motion.cube.value sub.lift.lift.lift = moved.cube.value) :
    E.restrict motion.symm.cube.value sub.lift.lift.lift = moved.symm.cube.value := by
  change E.restrict (E.restrict motion.cube.value (reverseLineSub d).lift.lift) sub.lift.lift.lift =
    E.restrict moved.cube.value (reverseLineSub e).lift.lift
  rw [E.compose, lift_compose₂, reverseLine_lift sub, ← lift_compose₂, ← E.compose, reads]

theorem reverseSquares_natural (moved : Motion first' next')
    (reads : E.restrict motion.cube.value sub.lift.lift.lift = moved.cube.value) :
    E.restrict motion.reverseSquares.cube.value sub.lift.lift.lift = moved.reverseSquares.cube.value :=
  (restrict_reverseLine_lift E motion.cube.value sub.lift.lift).trans
    (congrArg (fun q => E.restrict q (reverseLineSub ((e+1)+1))) reads)

theorem thenDo_natural (baseEq : A.restrict parameter sub = newBase)
    (after : Motion later later') {afterFirst afterNext : BasedSquare over newBase newPoint b' c'}
    (moved : Motion first' next') (afterMoved : Motion afterFirst afterNext)
    (beforeEq : E.restrict motion.cube.value sub.lift.lift.lift = moved.cube.value)
    (afterEq : E.restrict after.cube.value sub.lift.lift.lift = afterMoved.cube.value) :
    E.restrict (motion.thenDo kan after).cube.value sub.lift.lift.lift = (moved.thenDo kan afterMoved).cube.value :=
  thenDo_pull_base kan sub.lift ((restrict_weaken_lift A parameter sub).trans
    (congrArg (fun q => A.restrict q CubeSub.weaken) baseEq)) _ _ _ _ beforeEq afterEq

theorem reverse_value_natural (square : BasedSquare over parameter point a b) (square' : BasedSquare over newBase newPoint a' b')
    (reads : E.restrict square.value sub.lift.lift = square'.value) :
    E.restrict square.reverse.value sub.lift.lift = square'.reverse.value :=
  (restrict_reverseLine_lift E square.value sub.lift).trans (congrArg (fun cube => E.restrict cube (reverseLineSub (e+1))) reads)

private theorem rotate_natural : (rotateComparison d).thenDo sub.lift.lift.lift = sub.lift.lift.lift.thenDo (rotateComparison e) := by
  have inner : (swapFresh d).lift.thenDo sub.lift.lift.lift = sub.lift.lift.lift.thenDo (swapFresh e).lift :=
    (CubeSub.lift_compose (swapFresh d) sub.lift.lift).trans
      ((congrArg CubeSub.lift (swap_lift_lift sub)).trans (CubeSub.lift_compose sub.lift.lift (swapFresh e)).symm)
  exact (cube_compose _ _ _).trans ((congrArg (swapFresh (d+1)).thenDo inner).trans
    ((cube_compose _ _ _).symm.trans
      ((congrArg (fun maps => maps.thenDo (swapFresh e).lift) (swap_lift_lift sub.lift)).trans (cube_compose _ _ _))))

theorem leading_value_natural (value : E.At (((d+1)+1)+1)) (value' : E.At (((e+1)+1)+1))
    (same : E.restrict value sub.lift.lift.lift = value') :
    E.restrict (E.restrict value (rotateComparison d)) sub.lift.lift.lift = E.restrict value' (rotateComparison e) := by
  rw [E.compose, rotate_natural sub, ← E.compose, same]

variable {F : Presheaf.{w}} {B : Presheaf.{x}} {target : Map F B} {base : Map A B}
  (maps : FamilyMap over target base) (targetKan : Kan Cofibrations.original target)
  (left : BasedSquare over parameter point a b) (right : BasedSquare over parameter point b c)
  (left' : BasedSquare over newBase newPoint a' b') (right' : BasedSquare over newBase newPoint b' c')
  (baseEq : A.restrict parameter sub = newBase)
  (leftEq : E.restrict left.value sub.lift.lift = left'.value)
  (rightEq : E.restrict right.value sub.lift.lift = right'.value)

include leftEq in
theorem postcompose_value_natural :
    F.restrict (postcompose maps left).value sub.lift.lift = (postcompose maps left').value :=
  (maps.value.natural left.value sub.lift.lift).trans (congrArg maps.value.apply leftEq)

include baseEq leftEq rightEq in
theorem postcomposePaste_natural :
    F.restrict (postcomposePaste kan maps targetKan left right).cube.value sub.lift.lift.lift =
      (postcomposePaste kan maps targetKan left' right').cube.value :=
  leading_value_natural sub _ _ (postcomposePasting_natural left right maps kan targetKan sub baseEq left' right' leftEq rightEq)

end Naturality
end Motion
end NatCubical.Glue.Sections.SignatureNativeTorusCells.BasedSquare

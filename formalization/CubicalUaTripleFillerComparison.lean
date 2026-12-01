import CubicalRussellUaTripleSubstitution
import CubicalParallelFillerComparison

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub Dimension)
open SquareAxes

universe u v

namespace FourWallBox

variable {family : Presheaf.{u}} {context : Presheaf.{v}} {over : Map family context}
variable {d : Nat} (line : context.At (d+1)) (cube : family.At (((d+1)+1)+1))
variable (named : over.apply cube = context.restrict line (dropBoth d).lift)

private theorem dropBoth_close_k (side : Bool) :
    (dropBoth d).thenDo (CubeSub.close side) = (CubeSub.weaken : CubeSub d (d+1)) := by
  change (((CubeSub.weaken : CubeSub d (d+1)).thenDo CubeSub.weaken).thenDo (CubeSub.close side)) = CubeSub.weaken
  rw [cube_compose, weaken_close, cube_right_identity]

private theorem dropBoth_close_j (side : Bool) :
    (dropBoth d).thenDo (closeJ d side) = (CubeSub.weaken : CubeSub d (d+1)) := by
  rw [← dropBoth_other, cube_compose, dropJ_close, cube_right_identity]

/-- Extract the actual lower cap and four walls from a completed cube. -/
def fromCube : FourWallBox over d where
  line := line
  cap := family.restrict cube (CubeSub.close false)
  capAt := (over.natural cube (CubeSub.close false)).symm.trans
    ((congrArg (fun site => context.restrict site (CubeSub.close false)) named).trans
      (Box.end_restrict line (dropBoth d) false).symm)
  wallsK side := family.restrict cube (CubeSub.close side).lift
  wallsJ side := family.restrict cube (closeJ d side).lift
  wallKAt side := by
    rw [← over.natural, named, context.compose, CubeSub.lift_compose, dropBoth_close_k]
  wallJAt side := by
    rw [← over.natural, named, context.compose, CubeSub.lift_compose, dropBoth_close_j]
  wallKLower side := (Box.end_restrict cube (CubeSub.close side) false).symm
  wallJLower side := (Box.end_restrict cube (closeJ d side) false).symm
  corners k j := by
    rw [family.compose, family.compose, CubeSub.lift_compose, CubeSub.lift_compose]
    change family.restrict cube (((CubeSub.close k).thenDo (CubeSub.close j)).lift) =
      family.restrict cube ((((CubeSub.close j).lift).thenDo (CubeSub.close k)).lift)
    rw [CubeSub.lift_close]

private theorem fromCube_onK {e : Nat} (side : Bool) (sub : CubeSub ((d+1)+1) e)
    (active : (onK d side).holds sub) (visible : ((kBoundary d).union (jBoundary d)).holds sub) :
    family.restrict cube sub.lift = (fromCube line cube named).side.value sub visible := by
  refine (family.congruent cube (Extent.factor_newest side sub active).symm.lift).trans ?_
  change family.restrict cube (((CubeSub.close side).thenDo ((dropK d).thenDo sub)).lift) = _
  rw [← CubeSub.lift_compose, ← family.compose]
  exact ((fromCube line cube named).side_k side sub active visible).symm

private theorem fromCube_onJ {e : Nat} (side : Bool) (sub : CubeSub ((d+1)+1) e)
    (active : (onJ d side).holds sub) (visible : ((kBoundary d).union (jBoundary d)).holds sub) :
    family.restrict cube sub.lift = (fromCube line cube named).side.value sub visible := by
  refine (family.congruent cube (factorJ side sub active).symm.lift).trans ?_
  rw [← CubeSub.lift_compose, ← family.compose]
  exact ((fromCube line cube named).side_j side sub active visible).symm

/-- The cube fills the entire extracted box at every generalized name. -/
def suppliedFiller : FillingImage (fromCube line cube named).box where
  value := cube
  atParameter := named
  lower := rfl
  onSide sub visible := by
    rcases visible with (kZero | kOne) | (jZero | jOne)
    · exact fromCube_onK line cube named false sub kZero (.inl (.inl kZero))
    · exact fromCube_onK line cube named true sub kOne (.inl (.inr kOne))
    · exact fromCube_onJ line cube named false sub jZero (.inr (.inl jZero))
    · exact fromCube_onJ line cube named true sub jOne (.inr (.inr jOne))

variable (kan : Kan Cofibrations.original over)

def chosenFiller : FillingImage (fromCube line cube named).box where
  value := kan.cchmFilling.fill (fromCube line cube named).box (fromCube line cube named).allowed
  atParameter := kan.cchmFilling.atParameter _ _
  lower := kan.cchmFilling.lower _ _
  onSide := kan.cchmFilling.onSide _ _

/-- Compare the original complete cube and the chosen filler of its
    exact lower and four-wall boundary, retaining all that data. -/
def compareOriginalCube : family.At ((((d+1)+1)+1)+1) :=
  (chosenFiller line cube named kan).homotopy (suppliedFiller line cube named) kan (fromCube line cube named).allowed

theorem compareOriginalCube_one :
    family.restrict (compareOriginalCube line cube named kan) (CubeSub.close true).lift = cube :=
  (chosenFiller line cube named kan).homotopy_endpoint (suppliedFiller line cube named) kan
    (fromCube line cube named).allowed true

theorem compareOriginalCube_zero :
    family.restrict (compareOriginalCube line cube named kan) (CubeSub.close false).lift =
      (chosenFiller line cube named kan).value :=
  (chosenFiller line cube named kan).homotopy_endpoint (suppliedFiller line cube named) kan
    (fromCube line cube named).allowed false

theorem compareOriginalCube_lower :
    family.restrict (compareOriginalCube line cube named kan) (CubeSub.close false) =
      family.restrict (family.restrict cube (CubeSub.close false)) CubeSub.weaken :=
  (chosenFiller line cube named kan).homotopy_lower (suppliedFiller line cube named) kan
    (fromCube line cube named).allowed

theorem compareOriginalCube_given {e : Nat} (sub : CubeSub (((d+1)+1)+1) e)
    (visible : (((fromCube line cube named).box.extent).pull CubeSub.weaken).holds sub) :
    family.restrict (compareOriginalCube line cube named kan) sub.lift =
      family.restrict cube (exteriorMap sub).lift :=
  ((chosenFiller line cube named kan).homotopy_onGiven (suppliedFiller line cube named) kan
    (fromCube line cube named).allowed sub visible).trans
      ((suppliedFiller line cube named).onSide (exteriorMap sub) visible).symm

end FourWallBox

namespace Russell.UaReindex.Three

variable {d e f g : Nat} (first : CubeSub d e) (next : CubeSub e f) (last : CubeSub f g)
variable (A B : RussellCode.{u} d) (equivalence : RelativeEquivalence A B)

abbrev firstEnd := source (first.thenDo (next.thenDo last)) A
abbrev nextEnd := target (first.thenDo (next.thenDo last)) B
abbrev fixedPaths := pathOfCodes (firstEnd first next last A) (nextEnd first next last B)

private abbrev root := genericCube g
private abbrev line := (representable g).restrict (root (g := g)) CubeSub.weaken
private abbrev doubled := (representable g).restrict (line (g := g)) CubeSub.weaken
private abbrev tripled := (representable g).restrict (doubled (g := g)) CubeSub.weaken

private def rotatePath (g : Nat) : CubeSub ((((g+1)+1)+1)+1) ((((g+1)+1)+1)+1) :=
  Fin.cases (.literal 1 true) (Fin.cases (.literal 2 true) (Fin.cases (.literal 3 true)
    (Fin.cases (.literal 0 true) (fun name => .literal name.succ.succ.succ.succ true))))

private theorem rotate_path_end (side : Bool) :
    (rotatePath g).thenDo (CubeSub.close side) = (CubeSub.close side : CubeSub (g+1) g).lift.lift.lift := by
  funext index
  refine Fin.cases rfl (fun next => ?_) index
  refine Fin.cases rfl (fun next => ?_) next
  refine Fin.cases rfl (fun next => ?_) next
  exact Fin.cases (by cases side <;> rfl) (fun _ => rfl) next

private theorem constant_classify (type : RussellCode.{u} g) :
    Fibrant.reindex ((type.reindex (uaExterior g)).reindex (uaExterior (g+1))) (uaExterior ((g+1)+1)) =
      type.classify.apply (tripled (g := g)) := by
  have one := (type.classify.natural (root (g := g)) CubeSub.weaken).symm.trans
    (congrArg (fun value => russellUniverse.restrict value CubeSub.weaken) type.classify_generic)
  have two := (type.classify.natural (line (g := g)) CubeSub.weaken).symm.trans
    (congrArg (fun value => russellUniverse.restrict value CubeSub.weaken) one)
  exact ((type.classify.natural (doubled (g := g)) CubeSub.weaken).symm.trans
    (congrArg (fun value => russellUniverse.restrict value CubeSub.weaken) two)).symm

private def cubePathMember : (fixedPaths first next last A B).Member (tripled (g := g)) where
  value := russellUniverse.restrict (cube first next last A B equivalence) (rotatePath g)
  atLine := rfl
  endpoint side := by
    exact (russellUniverse.compose (cube first next last A B equivalence) (rotatePath g) (CubeSub.close side)).trans
      ((congrArg (fun name => russellUniverse.restrict (cube first next last A B equivalence) name)
        (rotate_path_end (g := g) side)).trans
        ((marked first next last A B equivalence side).trans
          (constant_classify (if side then nextEnd first next last B else firstEnd first next last A))))

/-- Read the supplied triple UA cube inside the fixed-endpoint path
    presheaf. The original code path variable is the innermost one. -/
def suppliedTriple : (fixedPaths first next last A B).displayed.total.At (((g+1)+1)+1) :=
  ⟨tripled (g := g), cubePathMember first next last A B equivalence⟩

private theorem suppliedTriple_at :
    (fixedPaths first next last A B).displayed.projection.apply (suppliedTriple first next last A B equivalence) =
      (representable g).restrict (line (g := g)) (dropBoth g).lift := by
  change tripled (g := g) = (representable g).restrict (line (g := g)) (dropBoth g).lift
  symm
  rw [(representable g).compose (root (g := g)) CubeSub.weaken, weaken_lift, ← (representable g).compose]
  exact ((representable g).compose (line (g := g)) CubeSub.weaken CubeSub.weaken).symm

/-- The actual open three-dimensional box extracted from the six-face
    UA comparison. Its lower and four side values are prescribed. -/
def sharedOpenBox : FourWallBox (fixedPaths first next last A B).displayed.projection g :=
  FourWallBox.fromCube (line (g := g)) (suppliedTriple first next last A B equivalence)
    (suppliedTriple_at first next last A B equivalence)

def suppliedTripleFiller : FillingImage (sharedOpenBox first next last A B equivalence).box :=
  FourWallBox.suppliedFiller (line (g := g)) (suppliedTriple first next last A B equivalence)
    (suppliedTriple_at first next last A B equivalence)

private noncomputable abbrev fixedKan :=
  (fibrantPathOfCodes (firstEnd first next last A) (nextEnd first next last B)).kan

noncomputable def chosenTripleFiller : FillingImage (sharedOpenBox first next last A B equivalence).box :=
  FourWallBox.chosenFiller (line (g := g)) (suppliedTriple first next last A B equivalence)
    (suppliedTriple_at first next last A B equivalence) (fixedKan first next last A B)

/-- A whole comparison in the actual path presheaf between two fillers
    of the full prescribed five-face UA boundary. -/
noncomputable def tripleFillComparison : (fixedPaths first next last A B).displayed.total.At ((((g+1)+1)+1)+1) :=
  FourWallBox.compareOriginalCube (line (g := g)) (suppliedTriple first next last A B equivalence)
    (suppliedTriple_at first next last A B equivalence) (fixedKan first next last A B)

theorem tripleFillComparison_zero :
    (fixedPaths first next last A B).displayed.total.restrict
      (tripleFillComparison first next last A B equivalence) (CubeSub.close false).lift =
        (chosenTripleFiller first next last A B equivalence).value :=
  FourWallBox.compareOriginalCube_zero (line (g := g)) (suppliedTriple first next last A B equivalence)
    (suppliedTriple_at first next last A B equivalence) (fixedKan first next last A B)

theorem tripleFillComparison_one :
    (fixedPaths first next last A B).displayed.total.restrict
      (tripleFillComparison first next last A B equivalence) (CubeSub.close true).lift =
        suppliedTriple first next last A B equivalence :=
  FourWallBox.compareOriginalCube_one (line (g := g)) (suppliedTriple first next last A B equivalence)
    (suppliedTriple_at first next last A B equivalence) (fixedKan first next last A B)

theorem tripleFillComparison_lower :
    (fixedPaths first next last A B).displayed.total.restrict (tripleFillComparison first next last A B equivalence)
      (CubeSub.close false) =
    (fixedPaths first next last A B).displayed.total.restrict (sharedOpenBox first next last A B equivalence).cap CubeSub.weaken :=
  FourWallBox.compareOriginalCube_lower (line (g := g)) (suppliedTriple first next last A B equivalence)
    (suppliedTriple_at first next last A B equivalence) (fixedKan first next last A B)

theorem tripleFillComparison_onGiven {k : Nat} (sub : CubeSub (((g+1)+1)+1) k)
    (visible : (((sharedOpenBox first next last A B equivalence).box.extent).pull CubeSub.weaken).holds sub) :
    (fixedPaths first next last A B).displayed.total.restrict (tripleFillComparison first next last A B equivalence) sub.lift =
      (fixedPaths first next last A B).displayed.total.restrict
        (suppliedTriple first next last A B equivalence) (exteriorMap sub).lift :=
  FourWallBox.compareOriginalCube_given (line (g := g)) (suppliedTriple first next last A B equivalence)
    (suppliedTriple_at first next last A B equivalence) (fixedKan first next last A B) sub visible

/-- The upper comparison is a four-dimensional code witness. Its zero
    end is the chosen face of the shared box and its one end is the
    supplied face of the actual triple UA substitution cube. -/
noncomputable def tripleUpperComparison : (fixedPaths first next last A B).displayed.total.At (((g+1)+1)+1) :=
  (fixedPaths first next last A B).displayed.total.restrict
    (tripleFillComparison first next last A B equivalence) (CubeSub.close true)

theorem tripleUpperComparison_zero :
    (fixedPaths first next last A B).displayed.total.restrict
      (tripleUpperComparison first next last A B equivalence) (CubeSub.close false) =
      (fixedPaths first next last A B).displayed.total.restrict
        (chosenTripleFiller first next last A B equivalence).value (CubeSub.close true) :=
  (Box.end_restrict (tripleFillComparison first next last A B equivalence) (CubeSub.close false) true).trans
    (congrArg (fun member => (fixedPaths first next last A B).displayed.total.restrict member (CubeSub.close true))
      (tripleFillComparison_zero first next last A B equivalence))

theorem tripleUpperComparison_one :
    (fixedPaths first next last A B).displayed.total.restrict
      (tripleUpperComparison first next last A B equivalence) (CubeSub.close true) =
      (fixedPaths first next last A B).displayed.total.restrict
        (suppliedTriple first next last A B equivalence) (CubeSub.close true) :=
  (Box.end_restrict (tripleFillComparison first next last A B equivalence) (CubeSub.close true) true).trans
    (congrArg (fun member => (fixedPaths first next last A B).displayed.total.restrict member (CubeSub.close true))
      (tripleFillComparison_one first next last A B equivalence))

def rotateUpperPath (g : Nat) : CubeSub (((g+1)+1)+1) (((g+1)+1)+1) :=
  Fin.cases (.literal 1 true) (Fin.cases (.literal 2 true) (Fin.cases (.literal 0 true)
    (fun name => .literal name.succ.succ.succ true)))

private theorem rotate_upper :
    (rotatePath g).thenDo (CubeSub.close true : CubeSub (((g+1)+1)+1) ((g+1)+1)).lift =
      (CubeSub.close true : CubeSub ((((g+1)+1)+1)+1) (((g+1)+1)+1)).thenDo (rotateUpperPath g) := by
  funext name
  refine Fin.cases rfl (fun older => ?_) name
  refine Fin.cases rfl (fun older => ?_) older
  exact Fin.cases rfl (fun older => Fin.cases rfl (fun _ => rfl) older) older

theorem tripleUpperComparison_one_code :
    ((fixedPaths first next last A B).displayed.total.restrict
      (tripleUpperComparison first next last A B equivalence) (CubeSub.close true)).2.value =
      russellUniverse.restrict (comparisonCube (first.thenDo next) last A B equivalence) (rotateUpperPath g) := by
  refine (congrArg (fun (member : (fixedPaths first next last A B).displayed.total.At ((g+1)+1)) => member.2.value)
      (tripleUpperComparison_one first next last A B equivalence)).trans ?_
  change russellUniverse.restrict (russellUniverse.restrict (cube first next last A B equivalence) (rotatePath g))
    (CubeSub.close true : CubeSub (((g+1)+1)+1) ((g+1)+1)).lift = _
  refine (russellUniverse.compose _ _ _).trans ?_
  rw [rotate_upper]
  exact (russellUniverse.compose _ _ _).symm.trans
    (congrArg (fun member => russellUniverse.restrict member (rotateUpperPath g)) (newest_one first next last A B equivalence))


end Russell.UaReindex.Three

end NatCubical.Glue.Sections

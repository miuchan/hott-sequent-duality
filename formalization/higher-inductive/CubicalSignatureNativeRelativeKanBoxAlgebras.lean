import CubicalSignatureNativeRelativeKanBoxSignature
import CubicalSignatureNativeCodeLinePullbacks
import CubicalSignatureNativePrefixRecursiveCellUniversality

namespace NatCubical.Glue.Sections.SignatureNativeRelativeKanBoxAlgebras

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeRelativeKanBoxArity (boxes line)
open SignatureNativeRelativeKanBoxSignature (signature BoxCylinder Boundary wallFace capFace base boundaryMap boundary_wall boundary_cap)
open SignatureNativePrefixRecursiveCellTower (Object Move Stage StageMap Algebra Preserves first)
open SignatureNativeCodeLinePullbacks (Cylinder readLine nameLine name_readLine)
open SignatureNativePathInputRule (evaluateCube evaluateCube_natural evaluateCube_map evaluateCube_endpoint evaluateCube_generic newestClock)
open SignatureNativePrefixSignedClockSystems (single_holds)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths applyPaths)
open RelativeMapHomotopy (endPosition)

universe u

noncomputable section

variable {A : Context.{u}}

/-- Whole fillings extending the original box along a fixed seed map. -/
structure Fillings {X Y : Object A} (seed : Move X Y) where
  fill : Map (boxes X) (paths Y.total)
  over : fill.thenMap (applyPaths Y.project) = line X
  lower : ∀ {d} (box : (boxes X).At d),
    Y.total.restrict (fill.apply box) (CubeSub.close false) = seed.val.apply box.val.cap
  side : ∀ {d e} (box : (boxes X).At d) (sub : CubeSub d e) (active : box.val.extent.holds sub),
    Y.total.restrict (fill.apply box) sub.lift = seed.val.apply (box.val.side.value sub active)

abbrev Choices (X : Object A) := Fillings (Move.id X)

section Read

variable {X Y : Object A} (seed : Move X Y)
  (value : Move ((signature A).input.obj X) Y)
  (agreement : ((signature A).includeGuard X).val.thenMap value.val = (boundaryMap X).thenMap seed.val)

private def keepClock (X : Object A) : Map (Cylinder (boxes X)) (BoxCylinder X) :=
  ⟨fun input => (input.1, ⟨input.2⟩), fun _ _ => rfl⟩

private abbrev named := (keepClock X).thenMap value.val
private abbrev read := readLine (named value)

include agreement in
private theorem read_side_identity {d : Nat} (box : (boxes X).At d) (active : box.val.extent.holds CubeSub.identity) :
    (read value).value box = seed.val.apply (box.val.side.value CubeSub.identity active) := by
  let fresh : (BoxCylinder X).At (d+1) := ((boxes X).restrict box CubeSub.weaken, ⟨newestClock d⟩)
  have openSide : (wallFace X).Holds fresh := by
    change box.val.extent.holds (CubeSub.weaken.thenDo CubeSub.identity)
    rw [cube_right_identity, ← cube_left_identity (CubeSub.weaken : CubeSub d (d+1))]
    exact box.val.extent.stable active CubeSub.weaken
  let probe : (Boundary X).At (d+1) := ⟨fresh, Or.inl openSide⟩
  have atBoundary : value.val.apply fresh = seed.val.apply ((boundaryMap X).apply probe) :=
    congrArg (fun map => map.apply probe) agreement
  have move : (box.val.pull CubeSub.weaken).side.value CubeSub.identity openSide =
      X.total.restrict (box.val.side.value CubeSub.identity active) CubeSub.weaken.lift :=
    (box.val.side.value_congr ((cube_right_identity _).trans (cube_left_identity _).symm)
      openSide (box.val.extent.stable active CubeSub.weaken)).trans
      (box.val.side.natural CubeSub.identity CubeSub.weaken active (box.val.extent.stable active CubeSub.weaken)).symm
  exact atBoundary.trans (congrArg seed.val.apply ((boundary_wall X probe openSide).trans
    ((congrArg (fun cube => evaluateCube X.total cube (newestClock d)) move).trans
      (evaluateCube_generic X.total (box.val.side.value CubeSub.identity active)))))

include agreement in
private theorem read_lower {d : Nat} (box : (boxes X).At d) :
    Y.total.restrict ((read value).value box) (CubeSub.close false) = seed.val.apply box.val.cap := by
  let probe : (BoxCylinder X).At d := (box, ⟨endPosition false⟩)
  let active : (capFace X).Holds probe := (single_holds false probe.2).mpr rfl
  let point : (Boundary X).At d := ⟨probe, Or.inr active⟩
  exact ((read value).end_at box false).trans
    ((congrArg (fun map => map.apply point) agreement).trans (congrArg seed.val.apply (boundary_cap X point active)))

/-- An actual cell operation in the enlarged carrier gives complete
    fillers for all old boxes, including all original sides. -/
def readFillings : Fillings seed where
  fill := ⟨(read value).value, (read value).natural⟩
  over := Map.equal_of_apply_eq fun box =>
    (congrArg (fun map => map.apply ((boxes X).restrict box CubeSub.weaken, ⟨newestClock _⟩)) value.property).trans
      (evaluateCube_generic A box.val.parameter)
  lower := read_lower seed value agreement
  side box sub active := by
    have seen : ((box.val.pull sub).extent).holds CubeSub.identity := by
      change box.val.extent.holds (sub.thenDo CubeSub.identity)
      rwa [cube_right_identity]
    exact ((read value).natural box sub).trans
      ((read_side_identity seed value agreement ((boxes X).restrict box sub) seen).trans
        (congrArg seed.val.apply (box.val.side.value_congr (cube_right_identity sub) seen active)))

end Read

/-- The first free extension simultaneously fills every relative box
    already in its original carrier. -/
def readStage (stage : Stage (signature A)) : Fillings stage.inclusion :=
  readFillings stage.inclusion stage.operation stage.boundary_eq

/-- The completed algebra has uniform whole fillers on its own carrier. -/
def readChoices (model : Algebra (signature A)) : Choices model.carrier :=
  readFillings (Move.id model.carrier) model.operation model.agrees

section Write

variable {X : Object A} (chosen : Choices X)

private def operation : Map (BoxCylinder X) X.total where
  apply point := evaluateCube X.total (chosen.fill.apply point.1) point.2.down
  natural point sub := (evaluateCube_natural X.total (chosen.fill.apply point.1) point.2.down sub).trans
    (congrArg (fun cube => evaluateCube X.total cube ((representable 1).restrict point.2.down sub)) (chosen.fill.natural point.1 sub))

private theorem side_value {d : Nat} (box : (boxes X).At d) (active : box.val.extent.holds CubeSub.identity) :
    chosen.fill.apply box = box.val.side.value CubeSub.identity active :=
  (X.total.identity (chosen.fill.apply box)).symm.trans ((congrArg (X.total.restrict (chosen.fill.apply box))
    (cube_lift_identity d).symm).trans (chosen.side box CubeSub.identity active))

/-- Whole relative fillers determine a strict algebra of the same
    recursive cap-and-wall signature. -/
def algebra : Algebra (signature A) where
  carrier := X
  operation := ⟨operation chosen, Map.equal_of_apply_eq fun point =>
    (evaluateCube_map X.project (chosen.fill.apply point.1) point.2.down).trans
      (congrArg (fun cube => evaluateCube A cube point.2.down) (congrArg (fun map => map.apply point.1) chosen.over))⟩
  agrees := by
    apply Map.equal_of_apply_eq
    intro d point
    rcases point.property with side | cap
    · exact (congrArg (fun cube => evaluateCube X.total cube point.val.2.down) (side_value chosen point.val.1 side)).trans
        (boundary_wall X point side).symm
    · have clock : point.val.2.down = endPosition false := (single_holds false point.val.2).mp cap
      exact (congrArg (evaluateCube X.total (chosen.fill.apply point.val.1)) clock).trans
        ((evaluateCube_endpoint X.total _ false).trans ((chosen.lower point.val.1).trans (boundary_cap X point cap).symm))

theorem read_algebra : (readChoices (algebra chosen)).fill = chosen.fill := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (congrArg (fun cube => evaluateCube X.total cube (newestClock d)) (chosen.fill.natural point CubeSub.weaken).symm).trans
    (evaluateCube_generic X.total (chosen.fill.apply point))

end Write

/-- Reading and naming an algebra preserves its operation at every
generalized clock, including clocks that mix the original axes. -/
theorem algebra_read (model : Algebra (signature A)) :
    (algebra (readChoices model)).operation.val = model.operation.val := by
  apply Map.equal_of_apply_eq
  rintro d ⟨point, ⟨clock⟩⟩
  have reads := congrArg (fun (map : Map (Cylinder (boxes model.carrier)) model.carrier.total) => map.apply (point, clock))
    (name_readLine (named model.operation))
  induction clock using Quot.ind with
  | mk tick => exact reads

/-- Interpret the first free attachment in an actual chosen algebra.
The map sends every new whole filler to the target's selected whole filler. -/
theorem firstMap_fills {start : Object A} {target : Algebra (signature A)} (incoming : Move start target.carrier)
    {d : Nat} (box : (boxes start).At d) :
    (StageMap.firstMap target incoming).after.val.apply ((readStage (first (signature A) start)).fill.apply box) =
      (readChoices target).fill.apply ((SignatureNativeRelativeKanBoxArity.map incoming).apply box) := by
  let probe : (BoxCylinder start).At (d+1) := ((boxes start).restrict box CubeSub.weaken, ⟨newestClock d⟩)
  have reads := congrArg (fun map => map.apply probe) (StageMap.firstMap target incoming).onOperations
  exact reads.trans (congrArg target.operation.val.apply (Prod.ext
    ((SignatureNativeRelativeKanBoxArity.map incoming).natural box CubeSub.weaken).symm rfl))

/-- Algebra maps preserve the named full filler, not just its upper face. -/
theorem preserved_fill {source target : Algebra (signature A)} (move : Move source.carrier target.carrier)
    (preserves : Preserves (signature A) source target move) {d : Nat} (box : (boxes source.carrier).At d) :
    move.val.apply ((readChoices source).fill.apply box) =
      (readChoices target).fill.apply ((SignatureNativeRelativeKanBoxArity.map move).apply box) := by
  let probe : (BoxCylinder source.carrier).At (d+1) :=
    ((boxes source.carrier).restrict box CubeSub.weaken, ⟨newestClock d⟩)
  have reads : move.val.apply ((readChoices source).fill.apply box) =
      target.operation.val.apply ((SignatureNativeRelativeKanBoxSignature.inputMap move).apply probe) :=
    congrArg (fun map => map.apply probe) preserves
  have clocked : (SignatureNativeRelativeKanBoxSignature.inputMap move).apply probe =
      ((boxes target.carrier).restrict ((SignatureNativeRelativeKanBoxArity.map move).apply box) CubeSub.weaken,
        ⟨newestClock d⟩) :=
    Prod.ext ((SignatureNativeRelativeKanBoxArity.map move).natural box CubeSub.weaken).symm rfl
  exact reads.trans (congrArg target.operation.val.apply clocked)

section Kan

variable {X : Object A}

/-- Read the upper face of the selected whole filler to obtain actual
    uniform original CCHM composition. -/
def kan (chosen : Choices X) : Kan Cofibrations.original X.project where
  compose box allowed := X.total.restrict (chosen.fill.apply ⟨box, allowed⟩) (CubeSub.close true)
  atUpper box allowed := (X.project.natural (chosen.fill.apply ⟨box, allowed⟩) (CubeSub.close true)).symm.trans
    (congrArg (fun cube => A.restrict cube (CubeSub.close true)) (congrArg (fun map => map.apply ⟨box, allowed⟩) chosen.over))
  natural box allowed sub := (Box.end_restrict (context := X.total) (chosen.fill.apply ⟨box, allowed⟩) sub true).trans
    (congrArg (fun cube => X.total.restrict cube (CubeSub.close true)) (chosen.fill.natural ⟨box, allowed⟩ sub))
  full box allowed active := congrArg (fun cube => X.total.restrict cube (CubeSub.close true)) (side_value chosen ⟨box, allowed⟩ active)

def fromKan (value : Kan Cofibrations.original X.project) : Choices X where
  fill := ⟨fun box => value.cchmFilling.fill box.val box.property, fun box sub => value.cchmFilling.natural box.val box.property sub⟩
  over := Map.equal_of_apply_eq fun box => value.cchmFilling.atParameter box.val box.property
  lower box := value.cchmFilling.lower box.val box.property
  side box sub active := value.cchmFilling.onSide box.val box.property sub active

/-- The algebra built from the original CCHM filling reads exactly the
    original composition at every admissible box. -/
theorem original_compose (value : Kan Cofibrations.original X.project) {d : Nat} (box : Box X.project d)
    (allowed : Cofibrations.original.allows box.extent) :
    (kan (readChoices (algebra (fromKan value)))).compose box allowed = value.compose box allowed :=
  (congrArg (fun (map : Map (boxes X) (paths X.total)) => X.total.restrict (map.apply ⟨box, allowed⟩) (CubeSub.close true)) (read_algebra (fromKan value))).trans
    (value.cchmFilling.upper box allowed)

end Kan

end
end NatCubical.Glue.Sections.SignatureNativeRelativeKanBoxAlgebras

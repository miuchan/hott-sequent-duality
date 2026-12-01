import CubicalPresheafLineExtension
import CubicalKanBaseChange

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub)
open SquareAxes

namespace FamilyMap

variable {source : Presheaf.{u}} {target : Presheaf.{v}} {new : Presheaf.{w}} {old : Presheaf.{z}}
variable {sourceOver : Map source new} {targetOver : Map target old} {change : Map new old}
variable (map : FamilyMap sourceOver targetOver change)

theorem endpointAt {line : new.At (d+1)} {cap : source.At d} {side : Bool}
    (atEnd : sourceOver.apply cap = new.restrict line (CubeSub.close side)) :
    targetOver.apply (map.value.apply cap) = old.restrict (change.apply line) (CubeSub.close side) :=
  (map.over cap).trans ((congrArg change.apply atEnd).trans (change.natural line _).symm)

private theorem mapEmptyLine (line : new.At (d+1)) (cap : source.At d)
    (named : sourceOver.apply cap = new.restrict line (CubeSub.close false)) :
    map.mapBox (Box.emptyLine line cap named) =
      Box.emptyLine (change.apply line) (map.value.apply cap) (map.endpointAt named) := by
  apply Box.ext_components
    (left := map.mapBox (Box.emptyLine line cap named))
    (right := Box.emptyLine (change.apply line) (map.value.apply cap) (map.endpointAt named)) rfl rfl rfl
  intro _ _ active _
  exact (Extent.empty_elim active).elim

private theorem mapTwoWallBox {input : TwoWallBox sourceOver d} {output : TwoWallBox targetOver d}
    (line : change.apply input.line = output.line) (cap : map.value.apply input.cap = output.cap)
    (walls : ∀ side, map.value.apply (input.walls side) = output.walls side) :
    map.mapBox input.box = output.box := by
  apply Box.ext_components
  · exact (change.natural input.line CubeSub.weaken.lift).symm.trans
      (congrArg (fun p => old.restrict p CubeSub.weaken.lift) line)
  · rfl
  · exact cap
  · intro e sub before after
    change map.value.apply (input.side.value sub before) = output.side.value sub after
    rcases before with zero | one
    · rw [input.side_zero sub zero, output.side_zero sub zero, ← map.value.natural, walls false]
    · rw [input.side_one sub one, output.side_one sub one, ← map.value.natural, walls true]

private theorem mapFourWallBox {input : FourWallBox sourceOver d} {output : FourWallBox targetOver d}
    (line : change.apply input.line = output.line) (cap : map.value.apply input.cap = output.cap)
    (wallsK : ∀ side, map.value.apply (input.wallsK side) = output.wallsK side)
    (wallsJ : ∀ side, map.value.apply (input.wallsJ side) = output.wallsJ side) :
    map.mapBox input.box = output.box := by
  apply Box.ext_components
  · exact (change.natural input.line (dropBoth d).lift).symm.trans
      (congrArg (fun p => old.restrict p (dropBoth d).lift) line)
  · rfl
  · exact cap
  · intro e sub before after
    change map.value.apply (input.side.value sub before) = output.side.value sub after
    change ((kBoundary d).union (jBoundary d)).holds sub at after
    rcases before with (zero | one) | (zero | one)
    · rw [input.side_k false sub zero, output.side_k false sub zero after, ← map.value.natural, wallsK false]
    · rw [input.side_k true sub one, output.side_k true sub one after, ← map.value.natural, wallsK true]
    · rw [input.side_j false sub zero, output.side_j false sub zero after, ← map.value.natural, wallsJ false]
    · rw [input.side_j true sub one, output.side_j true sub one after, ← map.value.natural, wallsJ true]

variable {lifted : Kan Cofibrations.original sourceOver} {original : Kan Cofibrations.original targetOver}

private theorem forward_map (preserves : map.Preserves lifted original)
    (line : new.At (d+1)) (cap : source.At d)
    (named : sourceOver.apply cap = new.restrict line (CubeSub.close false)) :
    map.value.apply (lifted.lineForward line cap named) =
      original.lineForward (change.apply line) (map.value.apply cap) (map.endpointAt named) :=
  (preserves _ _).trans (original.compose_equal (map.mapEmptyLine line cap named) _ _)

theorem Preserves.lineForwardFill (preserves : map.Preserves lifted original)
    (line : new.At (d+1)) (cap : source.At d)
    (named : sourceOver.apply cap = new.restrict line (CubeSub.close false)) :
    map.value.apply (lifted.lineForwardFill line cap named) =
      original.lineForwardFill (change.apply line) (map.value.apply cap) (map.endpointAt named) :=
  ((Preserves.filling map preserves (fun n => Extent.newest_allowed n false)) (Box.emptyLine line cap named) _).trans
    (original.cchmFilling.fill_equal (map.mapEmptyLine line cap named) _ _)

private theorem backward_map (preserves : map.Preserves lifted original)
    (line : new.At (d+1)) (cap : source.At d)
    (named : sourceOver.apply cap = new.restrict line (CubeSub.close true)) :
    map.value.apply (lifted.lineBackward line cap named) =
      original.lineBackward (change.apply line) (map.value.apply cap) (map.endpointAt named) := by
  exact (map.forward_map preserves _ cap (named.trans (restrict_reverseLine_close new line false).symm)).trans
    (original.lineForward_congr (change.natural line (reverseLineSub d)).symm _ _ _)

theorem Preserves.lineBackwardFill (preserves : map.Preserves lifted original)
    (line : new.At (d+1)) (cap : source.At d)
    (named : sourceOver.apply cap = new.restrict line (CubeSub.close true)) :
    map.value.apply (lifted.lineBackwardFill line cap named) =
      original.lineBackwardFill (change.apply line) (map.value.apply cap) (map.endpointAt named) := by
  unfold Kan.lineBackwardFill
  rw [← map.value.natural]
  exact congrArg (fun value => target.restrict value (reverseLineSub d))
    ((Preserves.lineForwardFill map preserves _ cap
      (named.trans (restrict_reverseLine_close new line false).symm)).trans
      (original.lineForwardFill_congr (change.natural line (reverseLineSub d)).symm _ _ _))

def mapLineFibrePoint (preserves : map.Preserves lifted original)
    {parameter : new.At (d+1)} {value : source.At d} (point : LineFibrePoint lifted parameter value) :
    LineFibrePoint original (change.apply parameter) (map.value.apply value) where
  source := map.value.apply point.source
  sourceAt := map.endpointAt point.sourceAt
  path := map.value.apply point.path
  pathAt := by
    rw [map.over, point.pathAt, ← change.natural, ← change.natural]
  lower := (map.value.natural _ _).trans (congrArg map.value.apply point.lower)
  upper := (map.value.natural _ _).trans ((congrArg map.value.apply point.upper).trans
    (map.forward_map preserves _ _ _))

private theorem mapCentreBox (preserves : map.Preserves lifted original)
    (line : new.At (d+1)) (cap : source.At d)
    (named : sourceOver.apply cap = new.restrict line (CubeSub.close true)) :
    map.mapBox (lifted.lineCentreBox line cap named).box =
      (original.lineCentreBox (change.apply line) (map.value.apply cap) (map.endpointAt named)).box := by
  apply map.mapTwoWallBox rfl
  · change map.value.apply (source.restrict (lifted.lineBackward line cap named) CubeSub.weaken) = _
    rw [← map.value.natural, map.backward_map preserves line cap named]
    rfl
  · intro side
    cases side
    · exact Preserves.lineBackwardFill map preserves line cap named
    · refine (Preserves.lineForwardFill map preserves line _ _).trans ?_
      exact original.lineForwardFill_cap_congr _ (map.backward_map preserves line cap named) _ _

private theorem mapCentreFill (preserves : map.Preserves lifted original)
    (line : new.At (d+1)) (cap : source.At d)
    (named : sourceOver.apply cap = new.restrict line (CubeSub.close true)) :
    map.value.apply ((lifted.lineCentreBox line cap named).fill lifted) =
      (original.lineCentreBox (change.apply line) (map.value.apply cap) (map.endpointAt named)).fill original :=
  (Preserves.filling map preserves (fun n => Extent.newest_allowed n false) _ _).trans
    (original.cchmFilling.fill_equal (map.mapCentreBox preserves line cap named) _ _)

theorem Preserves.lineCentrePath (preserves : map.Preserves lifted original)
    (line : new.At (d+1)) (cap : source.At d)
    (named : sourceOver.apply cap = new.restrict line (CubeSub.close true)) :
    map.value.apply (lifted.lineCentrePath line cap named) =
      original.lineCentrePath (change.apply line) (map.value.apply cap) (map.endpointAt named) := by
  unfold Kan.lineCentrePath
  rw [← map.value.natural, map.mapCentreFill preserves]

private theorem mapReverseBox (preserves : map.Preserves lifted original)
    {parameter : new.At (d+1)} {value : source.At d}
    (named : sourceOver.apply value = new.restrict parameter (CubeSub.close true))
    (point : LineFibrePoint lifted parameter value) :
    map.mapBox (lifted.lineReverseBox named point).box =
      (original.lineReverseBox (map.endpointAt named) (map.mapLineFibrePoint preserves point)).box := by
  apply map.mapTwoWallBox (change.natural _ _).symm rfl
  intro side
  cases side
  · change map.value.apply (source.restrict (lifted.lineBackwardFill parameter value named) (reverseLineSub d)) = _
    rw [← map.value.natural, Preserves.lineBackwardFill map preserves]
    rfl
  · change map.value.apply (source.restrict (lifted.lineForwardFill parameter point.source point.sourceAt) (reverseLineSub d)) = _
    rw [← map.value.natural, Preserves.lineForwardFill map preserves]
    rfl

theorem Preserves.lineReverseSquare (preserves : map.Preserves lifted original)
    {parameter : new.At (d+1)} {value : source.At d}
    (named : sourceOver.apply value = new.restrict parameter (CubeSub.close true))
    (point : LineFibrePoint lifted parameter value) :
    map.value.apply (lifted.lineReverseSquare named point) =
      original.lineReverseSquare (map.endpointAt named) (map.mapLineFibrePoint preserves point) := by
  unfold Kan.lineReverseSquare TwoWallBox.fill
  rw [← map.value.natural]
  exact congrArg (fun x => target.restrict x (reverseLineSub (d+1)))
    ((Preserves.filling map preserves (fun n => Extent.newest_allowed n false) _ _).trans
      (original.cchmFilling.fill_equal (map.mapReverseBox preserves named point) _ _))

theorem Preserves.lineLowerPath (preserves : map.Preserves lifted original)
    {parameter : new.At (d+1)} {value : source.At d}
    (named : sourceOver.apply value = new.restrict parameter (CubeSub.close true))
    (point : LineFibrePoint lifted parameter value) :
    map.value.apply (lifted.lineLowerPath named point) =
      original.lineLowerPath (map.endpointAt named) (map.mapLineFibrePoint preserves point) := by
  unfold Kan.lineLowerPath
  rw [← map.value.natural, Preserves.lineReverseSquare map preserves]

private theorem forwardFill_congr_both {first next : old.At (d+1)} {firstCap nextCap : target.At d}
    (line : first = next) (cap : firstCap = nextCap)
    (firstAt : targetOver.apply firstCap = old.restrict first (CubeSub.close false))
    (nextAt : targetOver.apply nextCap = old.restrict next (CubeSub.close false)) :
    original.lineForwardFill first firstCap firstAt = original.lineForwardFill next nextCap nextAt := by
  cases line
  cases cap
  rfl

private theorem mapContractionBox (preserves : map.Preserves lifted original)
    {parameter : new.At (d+1)} {value : source.At d}
    (named : sourceOver.apply value = new.restrict parameter (CubeSub.close true))
    (point : LineFibrePoint lifted parameter value) :
    map.mapBox (lifted.lineContractionBox named point).box =
      (original.lineContractionBox (map.endpointAt named) (map.mapLineFibrePoint preserves point)).box := by
  apply map.mapFourWallBox rfl
  · change map.value.apply (source.restrict (lifted.lineLowerPath named point) (Connection.diagonal d)) =
      target.restrict (original.lineLowerPath (map.endpointAt named) (map.mapLineFibrePoint preserves point))
        (Connection.diagonal d)
    rw [← map.value.natural, Preserves.lineLowerPath map preserves]
  · intro side
    cases side
    · exact map.mapCentreFill preserves parameter value named
    · exact Preserves.lineReverseSquare map preserves named point
  · intro side
    cases side
    · change map.value.apply (source.restrict (lifted.lineBackwardFill parameter value named) CubeSub.weaken.lift) =
        target.restrict (original.lineBackwardFill (change.apply parameter) (map.value.apply value)
          (map.endpointAt named)) CubeSub.weaken.lift
      rw [← map.value.natural, Preserves.lineBackwardFill map preserves]
    · have lowerAt : sourceOver.apply (lifted.lineLowerPath named point) =
          new.restrict (new.restrict parameter CubeSub.weaken.lift) (CubeSub.close false) :=
        (lifted.lineLowerPath_at named point).trans (Box.end_restrict parameter CubeSub.weaken false)
      refine (Preserves.lineForwardFill map preserves _ _ lowerAt).trans ?_
      exact forwardFill_congr_both (change.natural parameter CubeSub.weaken.lift).symm
        (Preserves.lineLowerPath map preserves named point) _ _

theorem Preserves.lineContractionSquare (preserves : map.Preserves lifted original)
    {parameter : new.At (d+1)} {value : source.At d}
    (named : sourceOver.apply value = new.restrict parameter (CubeSub.close true))
    (point : LineFibrePoint lifted parameter value) :
    map.value.apply (lifted.lineContractionSquare named point) =
      original.lineContractionSquare (map.endpointAt named) (map.mapLineFibrePoint preserves point) :=
  (preserves _ _).trans (original.compose_equal (map.mapContractionBox preserves named point) _ _)

theorem Preserves.lineContractedFibre_source (preserves : map.Preserves lifted original)
    {parameter : new.At (d+1)} {value : source.At d}
    (named : sourceOver.apply value = new.restrict parameter (CubeSub.close true))
    (point : LineFibrePoint lifted parameter value) :
    map.value.apply (lifted.lineContractedFibre named point).source =
      (original.lineContractedFibre (map.endpointAt named) (map.mapLineFibrePoint preserves point)).source :=
  Preserves.lineLowerPath map preserves named point

theorem Preserves.lineContractedFibre_path (preserves : map.Preserves lifted original)
    {parameter : new.At (d+1)} {value : source.At d}
    (named : sourceOver.apply value = new.restrict parameter (CubeSub.close true))
    (point : LineFibrePoint lifted parameter value) :
    map.value.apply (lifted.lineContractedFibre named point).path =
      (original.lineContractedFibre (map.endpointAt named) (map.mapLineFibrePoint preserves point)).path :=
  (map.value.natural _ _).symm.trans (congrArg (fun x => target.restrict x (swapFresh d))
    (Preserves.lineContractionSquare map preserves named point))

/-- The actual contraction of the mapped fibre equals the map of the
    actual contraction, transporting the two ambient coordinates. -/
theorem Preserves.lineContractedFibre (preserves : map.Preserves lifted original)
    {parameter : new.At (d+1)} {value : source.At d}
    (named : sourceOver.apply value = new.restrict parameter (CubeSub.close true))
    (point : LineFibrePoint lifted parameter value) :
    HEq (map.mapLineFibrePoint preserves (lifted.lineContractedFibre named point))
      (original.lineContractedFibre (map.endpointAt named) (map.mapLineFibrePoint preserves point)) :=
  LineFibrePoint.heq_fields (change.natural _ _).symm (map.value.natural _ _).symm
    (Preserves.lineContractedFibre_source map preserves named point)
    (Preserves.lineContractedFibre_path map preserves named point)

def mapLineFibreBoundary (preserves : map.Preserves lifted original)
    {parameter : new.At (d+1)} {value : source.At d} {extent : Extent d}
    (boundary : LineFibreBoundary lifted parameter value extent) :
    LineFibreBoundary original (change.apply parameter) (map.value.apply value) extent where
  sources :=
    { value := fun sub active => map.value.apply (boundary.sources.value sub active)
      natural := fun sub next active after =>
        (map.value.natural _ _).trans (congrArg map.value.apply (boundary.sources.natural sub next active after))
      congruent := fun same active after =>
        congrArg map.value.apply (boundary.sources.congruent same active after) }
  paths := boundary.paths.map map.value
  sourceAt sub active := by
    rw [map.over, boundary.sourceAt sub active, ← change.natural, ← change.natural]
  pathAt sub active := by
    change targetOver.apply (map.value.apply (boundary.paths.value sub active)) = _
    rw [map.over, boundary.pathAt sub active, ← change.natural, ← change.natural]
  lower sub active := by
    change target.restrict (map.value.apply (boundary.paths.value sub active)) (CubeSub.close false) = _
    rw [map.value.natural, boundary.lower sub active, ← map.value.natural]
  upper sub active := by
    change target.restrict (map.value.apply (boundary.paths.value sub active)) (CubeSub.close true) = _
    rw [map.value.natural, boundary.upper sub active]
    refine (map.forward_map preserves _ _ (boundary.point sub active).sourceAt).trans ?_
    exact original.lineForward_congr (change.natural parameter sub.lift).symm _ _ _

private theorem mapBoundaryContraction (preserves : map.Preserves lifted original)
    {parameter : new.At (d+1)} {value : source.At d}
    (named : sourceOver.apply value = new.restrict parameter (CubeSub.close true))
    {extent : Extent d} (boundary : LineFibreBoundary lifted parameter value extent)
    (sub : CubeSub d e) (active : extent.holds sub) :
    map.value.apply (boundary.contraction named sub active).source =
      ((map.mapLineFibreBoundary preserves boundary).contraction (map.endpointAt named) sub active).source ∧
    map.value.apply (boundary.contraction named sub active).path =
      ((map.mapLineFibreBoundary preserves boundary).contraction (map.endpointAt named) sub active).path := by
  let moved := map.mapLineFibreBoundary preserves boundary
  let localAt := LineFibreBoundary.targetAt_pull named sub
  let localPoint := boundary.point sub active
  have parameterEq := (change.natural parameter sub.lift).symm
  have valueEq := (map.value.natural value sub).symm
  have points : HEq (map.mapLineFibrePoint preserves localPoint) (moved.point sub active) :=
    LineFibrePoint.heq_fields parameterEq valueEq rfl rfl
  have contraction := original.lineContractedFibre_congr parameterEq valueEq points
    (map.endpointAt localAt) (LineFibreBoundary.targetAt_pull (map.endpointAt named) sub)
  have parameterThin := congrArg (fun p => old.restrict p CubeSub.weaken.lift) parameterEq
  have valueThin := congrArg (fun x => target.restrict x CubeSub.weaken) valueEq
  exact ⟨(Preserves.lineContractedFibre_source map preserves localAt localPoint).trans
      (LineFibrePoint.source_heq parameterThin valueThin contraction),
    (Preserves.lineContractedFibre_path map preserves localAt localPoint).trans
      (LineFibrePoint.path_heq parameterThin valueThin contraction)⟩

private theorem mapSourceBox (preserves : map.Preserves lifted original)
    {parameter : new.At (d+1)} {value : source.At d}
    (named : sourceOver.apply value = new.restrict parameter (CubeSub.close true))
    {extent : Extent d} (boundary : LineFibreBoundary lifted parameter value extent) :
    map.mapBox (boundary.sourceBox named) =
      (map.mapLineFibreBoundary preserves boundary).sourceBox (map.endpointAt named) := by
  apply Box.ext_components
  · change change.apply (new.restrict (new.restrict parameter (CubeSub.close false)) CubeSub.weaken) =
      old.restrict (old.restrict (change.apply parameter) (CubeSub.close false)) CubeSub.weaken
    rw [← change.natural, ← change.natural]
  · rfl
  · exact map.backward_map preserves parameter value named
  · intro e sub before after
    exact (map.mapBoundaryContraction preserves named boundary sub before).1

theorem Preserves.extendedLineFibreSource (preserves : map.Preserves lifted original)
    {parameter : new.At (d+1)} {value : source.At d}
    (named : sourceOver.apply value = new.restrict parameter (CubeSub.close true))
    {extent : Extent d} (boundary : LineFibreBoundary lifted parameter value extent)
    (allowed : Cofibrations.original.allows extent) :
    map.value.apply (boundary.extend named allowed).source =
      ((map.mapLineFibreBoundary preserves boundary).extend (map.endpointAt named) allowed).source :=
  (preserves _ _).trans (original.compose_equal (map.mapSourceBox preserves named boundary) _ _)

private theorem mapSourceFill (preserves : map.Preserves lifted original)
    {parameter : new.At (d+1)} {value : source.At d}
    (named : sourceOver.apply value = new.restrict parameter (CubeSub.close true))
    {extent : Extent d} (boundary : LineFibreBoundary lifted parameter value extent)
    (allowed : Cofibrations.original.allows extent) :
    map.value.apply (boundary.sourceFill named allowed) =
      (map.mapLineFibreBoundary preserves boundary).sourceFill (map.endpointAt named) allowed :=
  (Preserves.filling map preserves (fun n => Extent.newest_allowed n false) _ _).trans
    (original.cchmFilling.fill_equal (map.mapSourceBox preserves named boundary) _ _)

private theorem forward_congr_both {first next : old.At (d+1)} {firstCap nextCap : target.At d}
    (line : first = next) (cap : firstCap = nextCap)
    (firstAt : targetOver.apply firstCap = old.restrict first (CubeSub.close false))
    (nextAt : targetOver.apply nextCap = old.restrict next (CubeSub.close false)) :
    original.lineForward first firstCap firstAt = original.lineForward next nextCap nextAt := by
  cases line
  cases cap
  rfl

private theorem mapEndpointWall (preserves : map.Preserves lifted original)
    {parameter : new.At (d+1)} {value : source.At d}
    (named : sourceOver.apply value = new.restrict parameter (CubeSub.close true))
    {extent : Extent d} (boundary : LineFibreBoundary lifted parameter value extent)
    (allowed : Cofibrations.original.allows extent) (side : Bool) :
    map.value.apply ((boundary.endpointWalls named allowed).walls side) =
      ((map.mapLineFibreBoundary preserves boundary).endpointWalls (map.endpointAt named) allowed).walls side := by
  cases side
  · exact (map.value.natural value CubeSub.weaken).symm
  · let lowerAt := (boundary.sourceFill_at named allowed).trans (Box.end_restrict parameter CubeSub.weaken false)
    refine (map.forward_map preserves _ _ lowerAt).trans ?_
    exact forward_congr_both (change.natural parameter CubeSub.weaken.lift).symm
      (map.mapSourceFill preserves named boundary allowed) _ _

private theorem mapEndpointBox (preserves : map.Preserves lifted original)
    {parameter : new.At (d+1)} {value : source.At d}
    (named : sourceOver.apply value = new.restrict parameter (CubeSub.close true))
    {extent : Extent d} (boundary : LineFibreBoundary lifted parameter value extent)
    (allowed : Cofibrations.original.allows extent) :
    map.mapBox (boundary.endpointWalls named allowed).box =
      ((map.mapLineFibreBoundary preserves boundary).endpointWalls (map.endpointAt named) allowed).box := by
  apply map.mapTwoWallBox
  · change change.apply (new.restrict (new.restrict parameter (CubeSub.close true)) CubeSub.weaken) =
      old.restrict (old.restrict (change.apply parameter) (CubeSub.close true)) CubeSub.weaken
    rw [← change.natural, ← change.natural]
  · exact Preserves.lineCentrePath map preserves parameter value named
  · exact map.mapEndpointWall preserves named boundary allowed

private theorem mapPathBox (preserves : map.Preserves lifted original)
    {parameter : new.At (d+1)} {value : source.At d}
    (named : sourceOver.apply value = new.restrict parameter (CubeSub.close true))
    {extent : Extent d} (boundary : LineFibreBoundary lifted parameter value extent)
    (allowed : Cofibrations.original.allows extent) :
    map.mapBox (boundary.pathBox named allowed) =
      (map.mapLineFibreBoundary preserves boundary).pathBox (map.endpointAt named) allowed := by
  let moved := map.mapLineFibreBoundary preserves boundary
  let movedAt := map.endpointAt named
  have endpoints := map.mapEndpointBox preserves named boundary allowed
  have parameterEq := congrArg Box.parameter endpoints
  have capEq := congrArg Box.cap endpoints
  apply Box.ext_components
  · exact parameterEq
  · rfl
  · exact capEq
  · intro e sub before after
    change (LineFibreBoundary.extensionExtent (extent := extent)).holds sub at before after
    change map.value.apply ((boundary.pathSide named allowed).value sub before) =
      (moved.pathSide movedAt allowed).value sub after
    rcases before with face | given
    · rw [boundary.pathSide_onEndpoints named allowed sub face, moved.pathSide_onEndpoints movedAt allowed sub face]
      rcases face with zero | one
      · rw [TwoWallBox.side_zero _ sub zero, TwoWallBox.side_zero _ sub zero,
          ← map.value.natural, map.mapEndpointWall preserves named boundary allowed false]
      · rw [TwoWallBox.side_one _ sub one, TwoWallBox.side_one _ sub one,
          ← map.value.natural, map.mapEndpointWall preserves named boundary allowed true]
    · rw [boundary.pathSide_onGiven named allowed sub given, moved.pathSide_onGiven movedAt allowed sub given]
      change map.value.apply (source.restrict (boundary.contraction named (exteriorMap sub) given).path
        (FibreAxes.specializePath (sub 0))) = target.restrict
          (moved.contraction movedAt (exteriorMap sub) given).path (FibreAxes.specializePath (sub 0))
      rw [← map.value.natural, (map.mapBoundaryContraction preserves named boundary (exteriorMap sub) given).2]

theorem Preserves.extendedLineFibrePath (preserves : map.Preserves lifted original)
    {parameter : new.At (d+1)} {value : source.At d}
    (named : sourceOver.apply value = new.restrict parameter (CubeSub.close true))
    {extent : Extent d} (boundary : LineFibreBoundary lifted parameter value extent)
    (allowed : Cofibrations.original.allows extent) :
    map.value.apply (boundary.extend named allowed).path =
      ((map.mapLineFibreBoundary preserves boundary).extend (map.endpointAt named) allowed).path :=
  (preserves _ _).trans (original.compose_equal (map.mapPathBox preserves named boundary allowed) _ _)

/-- The actual Lemma 7 extension commutes with a map preserving the
    chosen dependent Kan composition. Both coordinates are preserved. -/
theorem Preserves.extendLineFibre (preserves : map.Preserves lifted original)
    {parameter : new.At (d+1)} {value : source.At d}
    (named : sourceOver.apply value = new.restrict parameter (CubeSub.close true))
    {extent : Extent d} (boundary : LineFibreBoundary lifted parameter value extent)
    (allowed : Cofibrations.original.allows extent) :
    map.mapLineFibrePoint preserves (boundary.extend named allowed) =
      (map.mapLineFibreBoundary preserves boundary).extend (map.endpointAt named) allowed :=
  eq_of_heq (LineFibrePoint.heq_fields rfl rfl
    (Preserves.extendedLineFibreSource map preserves named boundary allowed)
    (Preserves.extendedLineFibrePath map preserves named boundary allowed))

end FamilyMap
namespace LineFibreBoundary

variable {family : Presheaf.{u}} {context : Presheaf.{v}} {over : Map family context}
variable {kan : Kan Cofibrations.original over}

private theorem samePartial {extent : Extent d} {first next : Partial family extent}
    (same : ∀ {e} (sub : CubeSub d e) (active : extent.holds sub), first.value sub active = next.value sub active) :
    first = next := by
  cases first
  cases next
  rw [Partial.mk.injEq]
  exact funext fun _ => funext fun sub => funext fun active => same sub active

theorem heq_fields {first next : context.At (d+1)} {firstTarget nextTarget : family.At d}
    {firstExtent nextExtent : Extent d}
    {left : LineFibreBoundary kan first firstTarget firstExtent}
    {right : LineFibreBoundary kan next nextTarget nextExtent}
    (line : first = next) (targets : firstTarget = nextTarget) (extents : firstExtent = nextExtent)
    (sources : ∀ {e} (sub : CubeSub d e) (before : firstExtent.holds sub) (after : nextExtent.holds sub),
      left.sources.value sub before = right.sources.value sub after)
    (paths : ∀ {e} (sub : CubeSub d e) (before : firstExtent.holds sub) (after : nextExtent.holds sub),
      left.paths.value sub before = right.paths.value sub after) :
    HEq left right := by
  subst next nextTarget nextExtent
  have sourceEq := samePartial (fun sub active => sources sub active active)
  have pathEq := eq_of_heq (Wall.values_eq rfl paths)
  apply heq_of_eq
  cases left
  cases right
  simp_all

theorem extend_congr {first next : context.At (d+1)} {firstTarget nextTarget : family.At d}
    {firstExtent nextExtent : Extent d}
    {left : LineFibreBoundary kan first firstTarget firstExtent}
    {right : LineFibreBoundary kan next nextTarget nextExtent}
    (line : first = next) (targets : firstTarget = nextTarget) (extents : firstExtent = nextExtent)
    (boundaries : HEq left right)
    (leftAt : over.apply firstTarget = context.restrict first (CubeSub.close true))
    (rightAt : over.apply nextTarget = context.restrict next (CubeSub.close true))
    (leftAllowed : Cofibrations.original.allows firstExtent)
    (rightAllowed : Cofibrations.original.allows nextExtent) :
    HEq (left.extend leftAt leftAllowed) (right.extend rightAt rightAllowed) := by
  subst next nextTarget nextExtent
  cases boundaries
  rfl

end LineFibreBoundary

end NatCubical.Glue.Sections

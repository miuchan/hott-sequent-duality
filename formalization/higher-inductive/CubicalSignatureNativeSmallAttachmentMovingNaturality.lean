import CubicalSignatureNativeSmallAttachmentMovingNames
import CubicalSignatureMarkedCommaBaseChange

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentMovingNaturality

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow Marked category)
open SignatureNativeSmallAttachmentHomotopy (pathModel includeMaps)
open SignatureNativeSmallAttachmentMovingNames (endModel atEnd end_marked)
open SignatureNativeCheckedLoopHomotopy (stationary evaluateFamily_trajectory)
open SignatureNativeLinePathSpans (trajectory nameMap_trajectory)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths applyPaths endpoint)
open RoofLocalization (Functor Transformation Inverse)
open GuardedCarrierReflection

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths} (attached : Attachment arity)

/-- A motion of the whole named attachment, including its original
    start, in one of the actual native displays. -/
structure Motion where
  start : Model attached
  line : RelativeMapHomotopy (attached.project start.old) start.project
  starts : (line.atEnd false).value = start.name.value

variable {attached}

private def whole (path : Motion attached) : Map (attached.total path.start.old) (paths path.start.total) :=
  ⟨path.line.line, path.line.natural⟩

/-- The original family map preserves the whole temporally varying
    attachment over its actual changing arity. -/
structure Move (X Y : Motion attached) where
  start : Arrow X.start Y.start
  reads : (whole X).thenMap (applyPaths start.value) = ((attached.map start.old).value).thenMap (whole Y)

namespace Move

variable {X Y Z : Motion attached}

theorem ext {f g : Move X Y} (same : f.start = g.start) : f = g := by
  cases f
  cases g
  cases same
  rfl

def id (X : Motion attached) : Move X X where
  start := Arrow.id X.start
  reads := (congrArg (fun map => map.thenMap (whole X)) (attached.map_id X.start.old)).symm

def thenDo (f : Move X Y) (g : Move Y Z) : Move X Z where
  start := f.start.thenDo g.start
  reads := (congrArg (fun map => map.thenMap (applyPaths g.start.value)) f.reads).trans
    ((congrArg (attached.map f.start.old).value.thenMap g.reads).trans
      (congrArg (fun map => map.thenMap (whole Z)) (attached.map_comp f.start.old g.start.old)).symm)

end Move

variable (attached)

def motions : SortCategory where
  Obj := Motion attached
  Hom := Move
  id := Move.id
  thenDo := Move.thenDo
  id_then f := Move.ext ((category attached).id_then f.start)
  then_id f := Move.ext ((category attached).then_id f.start)
  assoc f g h := Move.ext ((category attached).assoc f.start g.start h.start)

private abbrev model (X : Motion attached) := SignatureNativeSmallAttachmentMovingNames.model attached X.start X.line
private abbrev corner (side : Bool) (X : Motion attached) := endModel attached X.start X.line side
private abbrev fibre (X : Motion attached) := (X.start.family : SignatureNativeUniverseRoofs.Model _)
private abbrev trace (X : Motion attached) := trajectory stationary (fibre attached X)

variable {attached} {X Y Z : Motion attached} (f : Move X Y)

private abbrev base := arity.change f.start.old

private abbrev changed := (model attached X).project.thenMap (base f)

private abbrev liftedTrace := (trace attached X).thenMap (applyPaths f.start.value)

private theorem lifted_over {d : Nat} (cube : (model attached X).total.At d) :
    Y.start.project.apply ((liftedTrace f).apply cube) =
      (arity.space Y.start.old).restrict ((changed f).apply cube) CubeSub.weaken :=
  (f.start.display.value.over ((trace attached X).apply cube)).trans
    ((base f).natural ((model attached X).project.apply cube) CubeSub.weaken).symm

private abbrev movePath := SignatureNativeLinePathSpans.nameMap stationary (fibre attached Y)
  (changed f) (liftedTrace f) (lifted_over f)

private theorem move_trace {d : Nat} (cube : (model attached X).total.At d) :
    (trace attached Y).apply ((movePath f).value.apply cube) = f.start.value.apply ((trace attached X).apply cube) :=
  nameMap_trajectory stationary (fibre attached Y) (changed f) (liftedTrace f) (lifted_over f) cube

private theorem path_name {d : Nat} (probe : (attached.total X.start.old).At d) :
    (trace attached X).apply ((model attached X).name.value.apply probe) = (whole X).apply probe :=
  nameMap_trajectory stationary (fibre attached X) (attached.project X.start.old) (whole X) X.line.lineAt probe

/-- A strict map of moving names acts on the native small path displays. -/
def pathArrow : Arrow (model attached X) (model attached Y) where
  display := ⟨f.start.old, ⟨(movePath f).value, (movePath f).over⟩⟩
  reads := by
    apply Map.equal_of_apply_eq
    intro d point
    apply SignatureNativeLinePathSpans.ext stationary (fibre attached Y)
    · exact congrArg (base f).apply ((model attached X).name.over point) |>.trans
        (((attached.map f.start.old).over point).symm.trans
          ((model attached Y).name.over ((attached.map f.start.old).value.apply point)).symm)
    · exact (move_trace f ((model attached X).name.value.apply point)).trans
        ((congrArg f.start.value.apply (path_name point)).trans
          ((congrArg (fun map => map.apply point) f.reads).trans (path_name ((attached.map f.start.old).value.apply point)).symm))

/-- The same strict displayed map reads an arrow at either end. -/
def endArrow (side : Bool) : Arrow (corner attached side X) (corner attached side Y) where
  display := f.start.display
  reads := Map.equal_of_apply_eq fun point =>
    (f.start.value.natural (X.line.line point) (CubeSub.close side)).symm.trans
      (congrArg (endpoint Y.start.total side).apply (congrArg (fun map => map.apply point) f.reads))

private theorem path_id (X : Motion attached) : pathArrow (Move.id X) = Arrow.id (model attached X) := by
  refine Arrow.ext (first := pathArrow (Move.id X)) (next := Arrow.id (model attached X)) rfl ?_
  apply Map.equal_of_apply_eq
  intro d point
  apply SignatureNativeLinePathSpans.ext stationary (fibre attached X)
  · exact congrArg (fun map => map.apply ((model attached X).project.apply point)) (arity.change_id X.start.old)
  · exact move_trace (Move.id X) point

private theorem path_comp (g : Move Y Z) : pathArrow (f.thenDo g) = (pathArrow f).thenDo (pathArrow g) := by
  refine Arrow.ext (first := pathArrow (f.thenDo g)) (next := (pathArrow f).thenDo (pathArrow g)) rfl ?_
  apply Map.equal_of_apply_eq
  intro d point
  apply SignatureNativeLinePathSpans.ext stationary (fibre attached Z)
  · exact congrArg (fun map => map.apply ((model attached X).project.apply point))
      (arity.change_comp f.start.old g.start.old)
  · exact (move_trace (f.thenDo g) point).trans
      ((move_trace g ((pathArrow f).value.apply point)).trans (congrArg g.start.value.apply (move_trace f point))).symm

variable (attached)

def pathFunctor : Functor (motions attached) (category attached) where
  obj := model attached
  map := pathArrow
  map_id := path_id
  map_comp := path_comp

def endFunctor (side : Bool) : Functor (motions attached) (category attached) where
  obj := corner attached side
  map f := endArrow f side
  map_id _ := Arrow.ext rfl rfl
  map_comp _ _ := Arrow.ext rfl rfl

private theorem evaluation_natural {X Y : Motion attached} (f : Move X Y) (side : Bool) :
    (pathArrow f).thenDo (atEnd attached Y.start Y.line side) =
      (atEnd attached X.start X.line side).thenDo (endArrow f side) := by
  apply Arrow.ext ((P.models.then_id f.start.old).trans (P.models.id_then f.start.old).symm)
  apply Map.equal_of_apply_eq
  intro d point
  have reads (W : Motion attached) (probe : (model attached W).total.At d) :
      (atEnd attached W.start W.line side).value.apply probe =
        (endpoint W.start.total side).apply ((trace attached W).apply probe) :=
    congrArg (fun map => map.apply probe) (evaluateFamily_trajectory W.start.family side)
  exact (reads Y ((pathArrow f).value.apply point)).trans
    ((congrArg (endpoint Y.start.total side).apply (move_trace f point)).trans
      ((f.start.value.natural ((trace attached X).apply point) (CubeSub.close side)).trans
        (congrArg f.start.value.apply (reads X point)).symm))

/-- The signed evaluations form strict natural transformations whose
    components are marked in the original model category. -/
def evaluation (side : Bool) : Transformation (pathFunctor attached) (endFunctor attached side) where
  component X := atEnd attached X.start X.line side
  natural f := evaluation_natural attached f side

abbrev marks {X Y : Motion attached} (f : Move X Y) := Marked attached f.start

abbrev localizedMotions := Localization.category (D := motions attached) (marks attached)

def endLocalized (side : Bool) : Functor (localizedMotions attached) (SignatureNativeSmallAttachmentHomotopy.Localized attached) :=
  MarkedRestrictionComparison.restriction (Marked attached) (marks attached) (endFunctor attached side) (fun _ mark => mark)

private abbrev pathGraph := (pathFunctor attached).comp (includeMaps attached)

private def componentInverse (side : Bool) (X : Motion attached) :
    Inverse ((includeMaps attached).map ((evaluation attached side).component X)) :=
  Localization.inverts (D := category attached) (Marked attached) ((evaluation attached side).component X)
    (end_marked attached X.start X.line side)

private def pathInverts {X Y : Motion attached} (f : Move X Y) (marked : marks attached f) :
    Inverse ((pathGraph attached).map f) :=
  let Q := includeMaps attached
  let compare := evaluation attached false
  let square := ((Q.map_comp _ _).symm.trans (congrArg Q.map (compare.natural f))).trans (Q.map_comp _ _)
  InvertibleSquare.top square (componentInverse attached false X) (componentInverse attached false Y)
    (Localization.inverts (Marked attached) ((endFunctor attached false).map f) marked)

def pathLocalized : Functor (localizedMotions attached) (SignatureNativeSmallAttachmentHomotopy.Localized attached) :=
  Localization.descend (D := motions attached) (marks attached) (pathGraph attached) (fun f marked => pathInverts attached f marked)

private def evaluationLocalized (side : Bool) : Transformation (pathLocalized attached) (endLocalized attached side) :=
  let Q := includeMaps attached
  let compare := evaluation attached side
  Localization.transformation (C := motions attached) (marks attached) (F := pathLocalized attached) (G := endLocalized attached side)
    (fun X => Q.map (compare.component X)) fun f =>
    (((Q.map_comp _ _).symm.trans (congrArg Q.map (compare.natural f))).trans (Q.map_comp _ _))

/-- The two evaluations of every compatible moving attachment diagram
    are naturally isomorphic after ordinary marked localization. -/
def endsIso : LocalizedEquivalence.FunctorIso (endLocalized attached false) (endLocalized attached true) where
  natural := LocalizedEquivalence.compose (LocalizedEquivalence.reverse (evaluationLocalized attached false)
    (componentInverse attached false)) (evaluationLocalized attached true)
  inverse X :=
    let first := componentInverse attached false X
    composeInverse ⟨(includeMaps attached).map ((evaluation attached false).component X),
      first.inv_forward, first.forward_inv⟩ (componentInverse attached true X)

end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentMovingNaturality

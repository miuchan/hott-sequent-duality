import CubicalSignatureNativePrefixAttachmentTestMaps
import CubicalSignatureNativePrefixDerivedArityBrown
import CubicalSignatureNativeAttachmentMappingFamilies

namespace NatCubical.Glue.Sections.SignatureNativeHeldCellStrictification

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureAlgebraMapCubes (forget)
open SignatureNativeGuardedCellFilling (faceContext inclusion)
open SignatureNativeGuardedCellCorners (Goal corner precompose)
open SignatureNativePointedChoiceFilling (Cube maps)
open SignatureNativeAttachmentMappingFamilies (Request Extensions Fillings)
open SignatureNativePrefixRelativeMapSpaces (Space restrict)
open SignatureNativePrefixRecursiveCellTower (Object Move)
open SignatureNativePrefixLoopPairLifting (Mono)
open SignatureNativePrefixTestArities (Tests)
open SignatureNativePrefixAttachmentTestMaps (CartesianUnion restriction_fibration)
open SignatureNativePrefixTestEndpointCorner (TestLifting relativeEnds_test)
open SignatureNativePrefixCompatibleTestArity (RightProper)
open SignatureNativePrefixSliceTestHomotopies (Laws)
open SignatureNativePrefixDerivedArityBrown (Brown graph graph_reads graph_weak right)
open SignatureNativePathInputExactness (Vertical verticalEndpoint)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPathFibration
  (relativeEnds relativeEndsMap RelativeEnds)

universe u

noncomputable section

variable {A S D E P : Context.{u}} (face : CofibrantParameterFace Cofibrations.original D)
  (boundary : Map (faceContext face) S)
  (overS : Map S A) (overD : Map D A) (overE : Map E A)
  (fits : boundary.thenMap overS = (inclusion face).thenMap overD)
  (old : Map P (Space overS overE))

private abbrev overK := (inclusion face).thenMap overD

abbrev guardMap : Map (Space overD overE) (Space (overK face overD) overE) :=
  restrict (overK face overD) overE overD (inclusion face) rfl

abbrev oldGuard : Map P (Space (overK face overD) overE) :=
  old.thenMap (restrict (overK face overD) overE overS boundary fits)

private def cornerRequest : Map P (Goal face overE) where
  apply {d} point :=
    let guard := (oldGuard face boundary overS overD overE fits old).apply point
    ⟨((forget D d).thenMap overD, guard.val), guard.property⟩
  natural point sub := Subtype.ext (Prod.ext rfl
    (congrArg Subtype.val ((oldGuard face boundary overS overD overE fits old).natural point sub)))

/-- The held seed, its actual restriction to the original guard, and
    the original slice projection define the literal cell request. -/
def request : Request face boundary overE P where
  old := old.thenMap ⟨Subtype.val, fun _ _ => rfl⟩
  new := cornerRequest face boundary overS overD overE fits old
  fits := rfl

private abbrev written := request face boundary overS overD overE fits old

abbrev attachment := Extensions face boundary overE (written face boundary overS overD overE fits old)
abbrev cells := Fillings face boundary overE (written face boundary overS overD overE fits old)

def attachmentIso : Iso (attachment face boundary overS overD overE fits old) (cells face boundary overS overD overE fits old) :=
  SignatureNativeAttachmentMappingFamilies.iso face boundary overE (written face boundary overS overD overE fits old)

abbrev relativeCells := (guardMap face overD overE).pullback (oldGuard face boundary overS overD overE fits old)

/-- The same cell data, expressed as the strict slice guard pullback. -/
def cellsIso : Iso (cells face boundary overS overD overE fits old) (relativeCells face boundary overS overD overE fits old) where
  forward := ⟨fun point =>
    ⟨(point.val.1, ⟨point.val.2, congrArg (fun goal => goal.val.1) point.property⟩),
      Subtype.ext (congrArg (fun goal => goal.val.2) point.property)⟩,
    fun _ _ => Subtype.ext rfl⟩
  backward := ⟨fun point => ⟨(point.val.1, point.val.2.val), Subtype.ext (Prod.ext point.val.2.property
    (congrArg Subtype.val point.property))⟩, fun _ _ => Subtype.ext rfl⟩
  backward_forward _ := rfl
  forward_backward _ := rfl

abbrev cellProjection : Map (cells face boundary overS overD overE fits old) P :=
  (corner face overE).pullbackProjection (written face boundary overS overD overE fits old).new

private theorem relativeFromIso {X Y B : Context.{u}} {test : Tests.{u}} (lifting : TestLifting test)
    (chart : Iso X Y) (first : Map X B) (second : Map Y B)
    (commutes : chart.forward.thenMap second = first) (fib : test.relative second) : test.relative first := by
  apply (lifting.relative_iff _).mpr
  intro K L border mono weak prescribed goal square
  have liftedSquare : (prescribed.thenMap chart.forward).thenMap second = border.thenMap goal :=
    (congrArg prescribed.thenMap commutes).trans square
  obtain ⟨complete, onBorder, onGoal⟩ := (lifting.relative_iff _).mp fib border mono weak
    (prescribed.thenMap chart.forward) goal liftedSquare
  refine ⟨complete.thenMap chart.backward, ?_, ?_⟩
  · apply Map.equal_of_apply_eq
    intro d point
    have reads : complete.apply (border.apply point) = chart.forward.apply (prescribed.apply point) :=
      congrArg (fun (move : Map K Y) => move.apply point) onBorder
    exact (congrArg chart.backward.apply reads).trans (chart.backward_forward (prescribed.apply point))
  · apply Map.equal_of_apply_eq
    intro d point
    exact (congrArg (fun arrow => arrow.apply (chart.backward.apply (complete.apply point))) commutes).symm.trans
      ((congrArg second.apply (chart.forward_backward (complete.apply point))).trans
        (congrArg (fun map => map.apply point) onGoal))

section Test

variable {test : Tests.{u}} (lifting : TestLifting test) (cartesian : CartesianUnion test)
  (proper : RightProper test) (fibrant : test.relative overE)

include lifting cartesian proper fibrant in
theorem cellProjection_fibration : test.relative (cellProjection face boundary overS overD overE fits old) := by
  let chart := cellsIso face boundary overS overD overE fits old
  let disk := guardMap face overD overE
  let want := oldGuard face boundary overS overD overE fits old
  have mono : Mono (inclusion face) := fun _ _ _ equal => Subtype.ext equal
  have guardFib : test.relative disk :=
    restriction_fibration (overK face overD) overD overE (inclusion face) rfl lifting cartesian mono fibrant
  exact relativeFromIso lifting chart _ (disk.pullbackProjection want) rfl (proper.baseFib disk want guardFib)

include lifting cartesian proper fibrant in
theorem relativeEnds_fibration : test.relative (relativeEndsMap (cellProjection face boundary overS overD overE fits old)) :=
  relativeEnds_test lifting _ (cellProjection_fibration face boundary overS overD overE fits old lifting cartesian proper fibrant)

end Test

abbrev CellObject : Object P :=
  ⟨cells face boundary overS overD overE fits old, cellProjection face boundary overS overD overE fits old⟩

private abbrev self (P : Context.{u}) : Object P := ⟨P, Map.identityMap P⟩

/-- An independently given cell, with the original held guard
    equation, supplies the named target used by the comparison. -/
def nameCell (cell : Map P (Space overD overE))
    (onGuard : cell.thenMap (guardMap face overD overE) = oldGuard face boundary overS overD overE fits old) :
    Move (self P) (CellObject face boundary overS overD overE fits old) :=
  ⟨⟨fun point => ⟨(point, (cell.apply point).val), Subtype.ext (Prod.ext (cell.apply point).property
    (congrArg (fun move => (move.apply point).val) onGuard))⟩,
    fun point sub => Subtype.ext (Prod.ext rfl (congrArg Subtype.val (cell.natural point sub)))⟩, rfl⟩

theorem nameCell_reads {d : Nat} (cell : Map P (Space overD overE))
    (onGuard : cell.thenMap (guardMap face overD overE) = oldGuard face boundary overS overD overE fits old)
    (point : P.At d) :
    ((nameCell face boundary overS overD overE fits old cell onGuard).val.apply point).val.2 = (cell.apply point).val := rfl

variable (chosen : Move (self P) (CellObject face boundary overS overD overE fits old))

private abbrev chart := attachmentIso face boundary overS overD overE fits old

private abbrev pathsUnder := Brown chosen

/-- A strict extension reads the actual selected cell on the original
    parameter, with the entire old seed map held fixed. -/
def Strict : Context.{u} where
  At d :=
    {value : (attachment face boundary overS overD overE fits old).At d //
      (chart face boundary overS overD overE fits old).forward.apply value = chosen.val.apply value.val.1}
  restrict point sub := ⟨(attachment face boundary overS overD overE fits old).restrict point.val sub,
    ((chart face boundary overS overD overE fits old).forward.natural point.val sub).symm.trans
      ((congrArg (fun cell => (cells face boundary overS overD overE fits old).restrict cell sub) point.property).trans
        (chosen.val.natural point.val.val.1 sub))⟩
  identity point := Subtype.ext ((attachment face boundary overS overD overE fits old).identity point.val)
  compose point first next := Subtype.ext ((attachment face boundary overS overD overE fits old).compose point.val first next)
  congruent := fun {_ _} point {_ _} same =>
    Subtype.ext ((attachment face boundary overS overD overE fits old).congruent point.val same)

theorem chosen_parameter {d : Nat} (point : P.At d) : (chosen.val.apply point).val.1 = point :=
  congrArg (fun map => map.apply point) chosen.property

/-- Uniquely name the actual attachment extension for the chosen
    compatible cell, over each original probe of the held seed. -/
def strictIso : Iso (Strict face boundary overS overD overE fits old chosen) P where
  forward := ⟨fun point => point.val.val.1, fun _ _ => rfl⟩
  backward := ⟨fun point => ⟨(chart face boundary overS overD overE fits old).backward.apply (chosen.val.apply point),
    ((chart face boundary overS overD overE fits old).forward_backward (chosen.val.apply point)).trans
      (congrArg chosen.val.apply (chosen_parameter face boundary overS overD overE fits old chosen point)).symm⟩,
    fun point sub => Subtype.ext (((chart face boundary overS overD overE fits old).backward.natural
      (chosen.val.apply point) sub).trans (congrArg (chart face boundary overS overD overE fits old).backward.apply
        (chosen.val.natural point sub)))⟩
  backward_forward point := Subtype.ext
    ((congrArg (chart face boundary overS overD overE fits old).backward.apply point.property).symm.trans
      ((chart face boundary overS overD overE fits old).backward_forward point.val))
  forward_backward := chosen_parameter face boundary overS overD overE fits old chosen

/-- A coherent extension retains the actual full attachment map and
    an entire relative path between its cell and the named target.
    The Brown presentation has the chosen target at the lower end. -/
abbrev Coherent :=
  ((chart face boundary overS overD overE fits old).forward).pullback (right chosen)

def coherentIso : Iso (pathsUnder face boundary overS overD overE fits old chosen)
    (Coherent face boundary overS overD overE fits old chosen) where
  forward := ⟨fun point => ⟨(point, (chart face boundary overS overD overE fits old).backward.apply ((right chosen).apply point)),
    (chart face boundary overS overD overE fits old).forward_backward ((right chosen).apply point)⟩,
    fun point sub => Subtype.ext (Prod.ext rfl (((chart face boundary overS overD overE fits old).backward.natural
      ((right chosen).apply point) sub).trans (congrArg (chart face boundary overS overD overE fits old).backward.apply
        ((right chosen).natural point sub))))⟩
  backward := ⟨fun point => point.val.1, fun _ _ => rfl⟩
  backward_forward _ := rfl
  forward_backward point := Subtype.ext (Prod.ext rfl
    ((congrArg (chart face boundary overS overD overE fits old).backward.apply point.property).symm.trans
      ((chart face boundary overS overD overE fits old).backward_forward point.val.2)))

def coherentProjection : Map (Coherent face boundary overS overD overE fits old chosen)
    (attachment face boundary overS overD overE fits old) :=
  (chart face boundary overS overD overE fits old).forward.pullbackForget (right chosen)

def endpointRequest : Map (attachment face boundary overS overD overE fits old)
    (relativeEnds (cellProjection face boundary overS overD overE fits old)) where
  apply point := ⟨P.restrict point.val.1 CubeSub.weaken,
    (fun side => if side then (chart face boundary overS overD overE fits old).forward.apply point else chosen.val.apply point.val.1),
    fun side => by
      cases side
      · exact (chosen_parameter face boundary overS overD overE fits old chosen point.val.1).trans
          (restrict_weaken_close P point.val.1 false).symm
      · exact (restrict_weaken_close P point.val.1 true).symm⟩
  natural point sub := RelativeEnds.ext _ (restrict_weaken_lift P point.val.1 sub) (funext fun side => by
    cases side
    · exact chosen.val.natural point.val.1 sub
    · exact (chart face boundary overS overD overE fits old).forward.natural point sub)

variable {face boundary overS overD overE fits old chosen} {d : Nat}
  (point : (Coherent face boundary overS overD overE fits old chosen).At d)

private abbrev whole := point.val.1.val.2.val.2

private theorem wholeParameter : point.val.1.val.2.val.1 = point.val.1.val.1 :=
  (SignatureNativePathInputExactness.verticalEndpoint_over_at (cellProjection face boundary overS overD overE fits old)
    point.val.1.val.2 false).symm.trans
      ((congrArg (cellProjection face boundary overS overD overE fits old).apply point.val.1.property).trans
        (chosen_parameter face boundary overS overD overE fits old chosen point.val.1.val.1))

private theorem wholeAt :
    (corner face overE).apply (whole point).val.2 =
      (written face boundary overS overD overE fits old).new.apply (P.restrict point.val.1.val.1 CubeSub.weaken) :=
  (whole point).property.trans
    (congrArg (written face boundary overS overD overE fits old).new.apply
      (point.val.1.val.2.property.trans (congrArg (fun index => P.restrict index CubeSub.weaken) (wholeParameter point))))

theorem coherent_parameter : point.val.2.val.1 = point.val.1.val.1 :=
  (congrArg (fun value => value.val.1) point.property).trans
    ((SignatureNativePathInputExactness.verticalEndpoint_over_at (cellProjection face boundary overS overD overE fits old)
      point.val.1.val.2 true).trans (wholeParameter point))

theorem coherent_seed :
    (precompose (SignatureNativeAttachmentMappingFamilies.seedLeg face boundary) E).apply point.val.2.val.2 =
      (old.apply point.val.1.val.1).val :=
  (congrArg Prod.fst point.val.2.property).trans (congrArg (fun name => (old.apply name).val) (coherent_parameter point))

/-- The complete witness read in the direction from the actual
    attached cell to the chosen value. -/
def pathToNamed : Cube D E (d+1) :=
  (maps D E).restrict (whole point).val.2 (reverseLineSub d)

private theorem reversedEnd (side : Bool) :
    (maps D E).restrict (pathToNamed point) (CubeSub.close side) =
      (maps D E).restrict (whole point).val.2 (CubeSub.close (!side)) :=
  ((maps D E).compose (whole point).val.2 (reverseLineSub d) (CubeSub.close side)).trans
    (congrArg ((maps D E).restrict (whole point).val.2) (reverseLine_close d side))

theorem pathToNamed_lower :
    (maps D E).restrict (pathToNamed point) (CubeSub.close false) =
      (precompose (SignatureNativeAttachmentMappingFamilies.cellLeg face boundary) E).apply point.val.2.val.2 :=
  (reversedEnd point false).trans (congrArg (fun value => value.val.2) point.property).symm

theorem pathToNamed_upper :
    (maps D E).restrict (pathToNamed point) (CubeSub.close true) = (chosen.val.apply point.val.1.val.1).val.2 :=
  (reversedEnd point true).trans (congrArg (fun value => value.val.2) point.val.1.property)

/-- The whole witness projects to the stationary request, including
    both the original result index and the entire fixed guard map. -/
theorem pathToNamed_corner :
    (corner face overE).apply (pathToNamed point) =
      (Goal face overE).restrict ((written face boundary overS overD overE fits old).new.apply point.val.1.val.1)
        CubeSub.weaken := by
  let requestName := (written face boundary overS overD overE fits old).new
  let base := requestName.apply point.val.1.val.1
  exact ((corner face overE).natural (whole point).val.2 (reverseLineSub d)).symm.trans
    ((congrArg (fun goal => (Goal face overE).restrict goal (reverseLineSub d)) (wholeAt point)).trans
      ((congrArg (fun goal => (Goal face overE).restrict goal (reverseLineSub d))
        (requestName.natural point.val.1.val.1 CubeSub.weaken).symm).trans
          (((Goal face overE).compose base CubeSub.weaken (reverseLineSub d)).trans
            (congrArg ((Goal face overE).restrict base) (reverseLine_weaken d)))))

theorem pathToNamed_natural {e : Nat} (sub : CubeSub d e) :
    (maps D E).restrict (pathToNamed point) sub.lift =
      pathToNamed ((Coherent face boundary overS overD overE fits old chosen).restrict point sub) :=
  restrict_reverseLine_lift (maps D E) (whole point).val.2 sub

variable (face boundary overS overD overE fits old chosen)

/-- The comparison has an exact chart as the actual joint-endpoint
    lifting problem over each original attachment cube. -/
def coherentEndpointIso : Iso (Coherent face boundary overS overD overE fits old chosen)
    ((relativeEndsMap (cellProjection face boundary overS overD overE fits old)).pullback
      (endpointRequest face boundary overS overD overE fits old chosen)) where
  forward := ⟨fun point => ⟨(point.val.2, whole point), RelativeEnds.ext _
    (point.val.1.val.2.property.trans (congrArg (fun index => P.restrict index CubeSub.weaken)
      ((wholeParameter point).trans (coherent_parameter point).symm)))
    (funext fun side => by
      cases side
      · exact point.val.1.property.trans (congrArg chosen.val.apply (coherent_parameter point).symm)
      · exact point.property.symm)⟩, fun _ _ => Subtype.ext rfl⟩
  backward := ⟨fun point =>
    let line : (Vertical (cellProjection face boundary overS overD overE fits old)).At _ :=
      ⟨(point.val.1.val.1, point.val.2), congrArg RelativeEnds.named point.property⟩
    let picked : (pathsUnder face boundary overS overD overE fits old chosen).At _ :=
      ⟨(point.val.1.val.1, line), congrArg (fun ends => ends.point false) point.property⟩
    ⟨(picked, point.val.1), (congrArg (fun ends => ends.point true) point.property).symm⟩,
    fun _ _ => Subtype.ext rfl⟩
  backward_forward point := Subtype.ext (Prod.ext (Subtype.ext (Prod.ext (coherent_parameter point)
    (Subtype.ext (Prod.ext ((coherent_parameter point).trans (wholeParameter point).symm) rfl)))) rfl)
  forward_backward _ := rfl

theorem coherentProjection_fibration {test : Tests.{u}} (lifting : TestLifting test) (cartesian : CartesianUnion test)
    (proper : RightProper test) (fibrant : test.relative overE) :
    test.relative (coherentProjection face boundary overS overD overE fits old chosen) :=
  relativeFromIso lifting (coherentEndpointIso face boundary overS overD overE fits old chosen) _ _ rfl
    (proper.baseFib _ _ (relativeEnds_fibration face boundary overS overD overE fits old lifting cartesian proper fibrant))

def constantWitness : Map (Strict face boundary overS overD overE fits old chosen)
    (Coherent face boundary overS overD overE fits old chosen) :=
  ((strictIso face boundary overS overD overE fits old chosen).forward.thenMap (graph chosen)).thenMap
    (coherentIso face boundary overS overD overE fits old chosen).forward

theorem constantWitness_attachment {d : Nat} (point : (Strict face boundary overS overD overE fits old chosen).At d) :
    ((constantWitness face boundary overS overD overE fits old chosen).apply point).val.2 = point.val := by
  have read : (right chosen).apply ((graph chosen).apply point.val.val.1) = chosen.val.apply point.val.val.1 :=
    congrArg (fun (map : Map P (cells face boundary overS overD overE fits old)) => map.apply point.val.val.1)
      (graph_reads chosen)
  have named : (chart face boundary overS overD overE fits old).backward.apply (chosen.val.apply point.val.val.1) = point.val :=
    congrArg Subtype.val ((strictIso face boundary overS overD overE fits old chosen).backward_forward point)
  exact (congrArg (chart face boundary overS overD overE fits old).backward.apply read).trans named

private theorem isoWeak {S T : Context.{u}} {test : Tests.{u}} (laws : Laws test) (i : Iso S T) : test.weak i.forward :=
  laws.inverseWeak i.forward i.backward
    ((show i.forward.thenMap i.backward = Map.identityMap S from Map.equal_of_apply_eq i.backward_forward).symm ▸ laws.identity S)
    ((show i.backward.thenMap i.forward = Map.identityMap T from Map.equal_of_apply_eq i.forward_backward).symm ▸ laws.identity T)

/-- The strict comparison is the actual relative Brown contraction
    with fixed seed and named filled cell, in every exterior degree. -/
theorem constantWitness_weak {test : Tests.{u}} (laws : Laws test) (proper : RightProper test) :
    test.weak (constantWitness face boundary overS overD overE fits old chosen) :=
  proper.compose _ _ (proper.compose _ _ (isoWeak laws (strictIso face boundary overS overD overE fits old chosen))
    (graph_weak chosen laws)) (isoWeak laws (coherentIso face boundary overS overD overE fits old chosen))

end
end NatCubical.Glue.Sections.SignatureNativeHeldCellStrictification

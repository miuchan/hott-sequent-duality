import CubicalSignatureNativeSignedTableFaces
import CubicalSignatureNativeCodeLineSignedMatching
import CubicalSignatureNativePrefixCodeLineTableMaps
import CubicalSignatureNativeSignedCartesianRealignment
import CubicalSignatureNativePrefixCodeLineContractedRoofs
import CubicalSignatureNativeCodeLineFixedFibre
import CubicalSignatureNativeCodeLinePairedMatching
import CubicalSignatureSmallDisplayedRequestPullback
import CubicalSignatureNativeRawSignedTableMaps

namespace NatCubical.Glue.Sections.SignatureNativeMarkedLineTableReindexing

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativePrefixCylinders (cylinder signed)
open SignatureNativePrefixCodeLineSignedTables (table)
open SignatureNativeCodeLineTableMatching (matching matchingIso)
open SignatureNativeCodeLineGeometry (cylinderMap)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap)
open SignatureNativePrefixCodeLineEndpointPaths (interpretedArrow)
open SignatureNativePrefixCodeLineContractedRoofs (reindexUniform)
open SignatureNativeUniverseMappingPaths (paired leftPoint rightPoint)
open SignatureNativePrefixSigmaEndpoints (pack unpack pack_unpack)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open SignatureNativeCodeLinePairedMatching (component component_over pair_ext)
open SignatureNativeCodeLineFixedFibre (install installedInclude)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open SignatureNativeSignedTableFaces (signedName signedNameLift emptyAtOther emptyAtOther_base readOther)
open RelativeMapHomotopy (endPosition)

universe u
noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}
  {X : P.models.Obj} (Y : Model ends) (f : P.models.Hom X Y.old)

private abbrev arity (V : P.models.Obj) := S.space V
private abbrev oldEnd (V : P.models.Obj) (i : Bool) := (ends i).family V
private abbrev clockChange := (cylinder S).change f
private abbrev pulledLine := Y.native.family.reindex (clockChange Y f)
private abbrev readOld := Y.native.family.family.reindexFamilyMap (clockChange Y f)
private abbrev readOldLift := Y.native.family.family.reindexLift (clockChange Y f)

private abbrev earlierEnd (side : Bool) := (ends side).change f
private abbrev earlierTable (V : P.models.Obj) (side : Bool) := table (S.space V) side ((ends side).family V)
private abbrev tableArrow (side : Bool) :=
  SignatureNativeCodeLineSignedMatching.arrow (S.change f) side (earlierEnd (ends := ends) Y f side)

private abbrev retainTargetAt (side : Bool) :=
  SignatureNativePrefixCodeLineTableMaps.map Y (P.models.id Y.old) side

private theorem retainsClock {d : Nat} (side : Bool) (x : Y.native.total.At d) :
    ((retainTargetAt Y side).value.apply x).1 = x.1 :=
  ((retainTargetAt Y side).over x).trans (congrArg (fun m => m.apply x.1) ((cylinder S).change_id Y.old))

private def request (side : Bool) :
    Map (pulledLine Y f).family.total ((clockChange Y f).pullback (earlierTable (ends := ends) Y.old side).projection) where
  apply x := ⟨((retainTargetAt Y side).value.apply ((readOld Y f).value.apply x), x.1),
    ((readOld Y f).over x).symm.trans (retainsClock Y side ((readOld Y f).value.apply x)).symm⟩
  natural x sub := Subtype.ext (Prod.ext
    (((retainTargetAt Y side).value.natural ((readOld Y f).value.apply x) sub).trans
      (congrArg (retainTargetAt Y side).value.apply ((readOld Y f).value.natural x sub))) rfl)

private abbrev partBase (side : Bool) :=
  (clockChange Y f).pullbackForget (earlierTable (ends := ends) Y.old side).projection

private theorem part_square (side : Bool) :
    (matching (tableArrow Y f side)).thenMap (partBase Y f side) =
      (earlierTable (ends := ends) X side).projection := rfl

private abbrev part (side : Bool) := SignatureSmallDisplayedRequestPullback.display
  (earlierTable (ends := ends) X side) (matching (tableArrow Y f side)) (partBase Y f side)
  (request Y f side)

private abbrev readTable (side : Bool) := SignatureSmallDisplayedRequestPullback.toOriginal
  (earlierTable (ends := ends) X side) (matching (tableArrow Y f side)) (partBase Y f side)
  (request Y f side)

private abbrev partChart (side : Bool) := SignatureSmallDisplayedRequestPullback.chart
  (earlierTable (ends := ends) X side) (matching (tableArrow Y f side)) (partBase Y f side)
  (part_square Y f side) (request Y f side)

private theorem part_read (side : Bool) :
    (readTable Y f side).thenMap (matching (tableArrow Y f side)) =
      (part Y f side).projection.thenMap (request Y f side) :=
  (SignatureSmallDisplayedRequestPullback.square
    (earlierTable (ends := ends) X side) (matching (tableArrow Y f side)) (partBase Y f side)
    (request Y f side)).symm

variable (fills : ∀ side, UniformFillers (over := matching (earlierEnd (ends := ends) Y f side)) Cofibrations.original)

private def partUniform (side : Bool) : UniformFillers (over := (part Y f side).projection) Cofibrations.original :=
  SignatureSmallDisplayedRequestPullback.uniform
    (earlierTable (ends := ends) X side) (matching (tableArrow Y f side)) (partBase Y f side)
    (part_square Y f side) (request Y f side)
    (SignatureNativeCodeLineSignedMatching.uniform (S.change f) side (earlierEnd Y f side) (fills side))

private def fibrantPart (side : Bool) : Fibrant.{u+1,u} (pulledLine Y f).family.total :=
  ⟨part Y f side, (partUniform Y f fills side).kan⟩

private abbrev both := paired (fibrantPart Y f fills false) (fibrantPart Y f fills true)

/-- Pull back both relative signed tables along the actual receiving
    line. This raw Kan line retains the complete receiving cube and
    both compatible source table witnesses. -/
def matchedLine : Fibrant.{u+1,u} (Cylinder (S.space X)) :=
  (pulledLine Y f).sigma (both Y f fills)

private abbrev rawRead := (unpack (pulledLine Y f) (both Y f fills)).thenMap (both Y f fills).family.projection
private abbrev rawTable (side : Bool) : Map (matchedLine Y f fills).family.total (earlierTable (ends := ends) X side).total :=
  match side with
  | false => (unpack (pulledLine Y f) (both Y f fills)).thenMap (leftPoint.thenMap (readTable Y f false))
  | true => (unpack (pulledLine Y f) (both Y f fills)).thenMap (rightPoint.thenMap (readTable Y f true))

private theorem rawRead_over : (rawRead Y f fills).thenMap (pulledLine Y f).family.projection =
    (matchedLine Y f fills).family.projection := rfl

private def rawRead_uniform : UniformFillers (over := rawRead Y f fills) Cofibrations.original := by
  let first := fibrantPart Y f fills false
  let second := fibrantPart Y f fills true
  let reindexed := reindexUniform second first.family.projection (partUniform Y f fills true)
  let nested := reindexed.compose (partUniform Y f fills false)
  let into := unpack (pulledLine Y f) (both Y f fills)
  let out := pack (pulledLine Y f) (both Y f fills)
  exact UniformFillers.retract (larger := (both Y f fills).family.projection) {
    intoDomain := into
    backDomain := out
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare _ := rfl
    backSquare _ := rfl
    domainCancel _ := rfl
    baseCancel _ := rfl }
    (UniformFillers.retract (larger :=
      (second.reindex first.family.projection).family.projection.thenMap first.family.projection) {
        intoDomain := unpack first (second.reindex first.family.projection)
        backDomain := pack first (second.reindex first.family.projection)
        intoBase := Map.identityMap _
        backBase := Map.identityMap _
        intoSquare _ := rfl
        backSquare _ := rfl
        domainCancel _ := rfl
        baseCancel _ := rfl } nested)

/-- The projection from the raw matched line to the original
    receiving family has the actual prescribed base change. -/
def matchedProjection :
    FamilyMap (matchedLine Y f fills).family.projection Y.native.projection (clockChange Y f) :=
  ⟨(rawRead Y f fills).thenMap (readOld Y f).value, fun point => (readOld Y f).over ((rawRead Y f fills).apply point)⟩

/-- The actual matching map is uniform even when each given endpoint
    change merely has relative uniform fillers. -/
def matchedProjection_uniform :
    UniformFillers (over := matching (matchedProjection Y f fills)) Cofibrations.original := by
  let e := matchingIso (readOld Y f) (readOldLift Y f)
  let proj := rawRead Y f fills
  have reads : matching (matchedProjection Y f fills) = proj.thenMap e.forward := rfl
  exact UniformFillers.retract (larger := proj) {
    intoDomain := Map.identityMap _
    backDomain := Map.identityMap _
    intoBase := e.backward
    backBase := e.forward
    intoSquare p := (e.backward_forward (proj.apply p)).symm
    backSquare _ := rfl
    domainCancel _ := rfl
    baseCancel p := e.forward_backward p } (rawRead_uniform Y f fills)

section Name

variable {D : Context.{u}} (old : Map D (pulledLine Y f).family.total)
  (labels : ∀ side, Map D (earlierTable (ends := ends) X side).total)
  (agrees : ∀ side, (labels side).thenMap (matching (tableArrow Y f side)) = old.thenMap (request Y f side))

private abbrev partPull (side : Bool) :=
  SignatureSmallDisplayedRequestPullback.pullback (earlierTable (ends := ends) X side)
    (matching (tableArrow Y f side)) (partBase Y f side) (part_square Y f side) (request Y f side)

private def partName (side : Bool) : Map D (part Y f side).total :=
  (partPull Y f side).lift old (labels side) (agrees side).symm

private theorem partName_base (side : Bool) :
    (partName Y f old labels agrees side).thenMap (part Y f side).projection = old :=
  (partPull Y f side).lift_left old (labels side) (agrees side).symm

private theorem partName_value (side : Bool) :
    (partName Y f old labels agrees side).thenMap (readTable Y f side) = labels side :=
  (partPull Y f side).lift_right old (labels side) (agrees side).symm

private abbrev secondPartLift := (fibrantPart Y f fills true).family.reindexLift (part Y f false).projection

private theorem partName_pair {d : Nat} (point : D.At d) :
    ((partName Y f old labels agrees true).apply point).1 =
      ((partName Y f old labels agrees false).apply point).1 :=
  (congrArg (fun m => m.apply point) (partName_base Y f old labels agrees true)).trans
    (congrArg (fun m => m.apply point) (partName_base Y f old labels agrees false)).symm

private def namePair :
    Map D (both Y f fills).family.total :=
  (liftMap (secondPartLift Y f fills) (partName Y f old labels agrees false) (partName Y f old labels agrees true)
    (partName_pair Y f old labels agrees)).thenMap (pack (fibrantPart Y f fills false)
      ((fibrantPart Y f fills true).reindex (part Y f false).projection))

private theorem namePair_part (side : Bool) {d : Nat} (point : D.At d) :
    (component (K := fibrantPart Y f fills) side).apply ((namePair Y f fills old labels agrees).apply point) =
      (partName Y f old labels agrees side).apply point := by
  cases side with
  | false =>
    exact ((secondPartLift Y f fills).lift_parameter
      ((partName Y f old labels agrees false).apply point) ((partName Y f old labels agrees true).apply point)
      (partName_pair Y f old labels agrees point))
  | true =>
    exact ((secondPartLift Y f fills).lift_value
      ((partName Y f old labels agrees false).apply point) ((partName Y f old labels agrees true).apply point)
      (partName_pair Y f old labels agrees point))

/-- Name an entire cube of the matched line using its receiving cube
    and the two prescribed compatible tables. -/
def nameMatched : Map D (matchedLine Y f fills).family.total :=
  (namePair Y f fills old labels agrees).thenMap (pack (pulledLine Y f) (both Y f fills))

theorem nameMatched_raw :
    (nameMatched Y f fills old labels agrees).thenMap (rawRead Y f fills) = old := by
  apply Map.equal_of_apply_eq
  intro d p
  exact (congrArg Sigma.fst (namePair_part Y f fills old labels agrees false p)).trans
    (congrArg (fun m => m.apply p) (partName_base Y f old labels agrees false))

theorem nameMatched_table (side : Bool) :
    (nameMatched Y f fills old labels agrees).thenMap (rawTable Y f fills side) = labels side := by
  apply Map.equal_of_apply_eq
  intro d p
  have read := (congrArg (readTable Y f side).apply (namePair_part Y f fills old labels agrees side p)).trans
    (congrArg (fun m => m.apply p) (partName_value Y f old labels agrees side))
  cases side <;> exact read

end Name

private theorem rawTable_reads (side : Bool) :
    (rawTable Y f fills side).thenMap (matching (tableArrow Y f side)) =
      (rawRead Y f fills).thenMap (request Y f side) := by
  apply Map.equal_of_apply_eq
  intro d p
  let z := (unpack (pulledLine Y f) (both Y f fills)).apply p
  have toRaw := component_over side z
  have reads := congrArg (fun m => m.apply ((component (K := fibrantPart Y f fills) side).apply z)) (part_read Y f side)
  cases side <;> exact reads.trans (congrArg (request Y f _).apply toRaw)

private theorem extMatched {d : Nat} {first next : (matchedLine Y f fills).family.total.At d}
    (old : (rawRead Y f fills).apply first = (rawRead Y f fills).apply next)
    (reads : ∀ side, (rawTable Y f fills side).apply first = (rawTable Y f fills side).apply next) : first = next := by
  let stored := unpack (pulledLine Y f) (both Y f fills)
  have agrees (side : Bool) :
      (component (K := fibrantPart Y f fills) side).apply (stored.apply first) =
        (component (K := fibrantPart Y f fills) side).apply (stored.apply next) := by
    let chart := partChart Y f side
    let x := (component (K := fibrantPart Y f fills) side).apply (stored.apply first)
    let y := (component (K := fibrantPart Y f fills) side).apply (stored.apply next)
    have head : x.1 = y.1 := (component_over side _).trans (old.trans (component_over side _).symm)
    have tail : (readTable Y f side).apply x = (readTable Y f side).apply y := by
      cases side <;> exact reads _
    have same : chart.forward.apply x = chart.forward.apply y := Subtype.ext (Prod.ext head tail)
    exact (chart.backward_forward x).symm.trans ((congrArg chart.backward.apply same).trans (chart.backward_forward y))
  have common := pair_ext (agrees false) (agrees true)
  exact (pack_unpack (pulledLine Y f) (both Y f fills) first).symm.trans
    ((congrArg (pack (pulledLine Y f) (both Y f fills)).apply common).trans
      (pack_unpack (pulledLine Y f) (both Y f fills) next))

section Signs

private abbrev input (side : Bool) := (oldEnd (ends := ends) X side).family.total

private theorem change_signed (side : Bool) {d : Nat} (p : (S.space X).At d) :
    (clockChange Y f).apply ((endpointMap (S.space X) side).apply p) =
      (endpointMap (S.space Y.old) side).apply ((S.change f).apply p) := rfl

private abbrev endpointImage (side : Bool) := (earlierEnd (ends := ends) Y f side).value.thenMap (Y.includeEnd side).value

private theorem endpointImage_over (side : Bool) {d : Nat} (p : (input (ends := ends) (X := X) side).At d) :
    Y.native.projection.apply ((endpointImage Y f side).apply p) =
      (clockChange Y f).apply ((endpointMap (S.space X) side).apply p.1) :=
  ((Y.includeEnd side).over ((earlierEnd Y f side).value.apply p)).trans
    ((congrArg (endpointMap (S.space Y.old) side).apply ((earlierEnd Y f side).over p)).trans
      (change_signed Y f side p.1).symm)

private def rawName (side : Bool) : Map (input (ends := ends) (X := X) side) (pulledLine Y f).family.total :=
  liftMap (readOldLift Y f) ((oldEnd (ends := ends) X side).family.projection.thenMap (endpointMap (S.space X) side))
    (endpointImage Y f side) (endpointImage_over Y f side)

private theorem rawName_base (side : Bool) {d : Nat} (p : (input (ends := ends) (X := X) side).At d) :
    ((rawName Y f side).apply p).1 = (endpointMap (S.space X) side).apply p.1 :=
  (readOldLift Y f).lift_parameter _ _ (endpointImage_over Y f side p)

private theorem rawName_reads (side : Bool) {d : Nat} (p : (input (ends := ends) (X := X) side).At d) :
    (readOld Y f).value.apply ((rawName Y f side).apply p) = (endpointImage Y f side).apply p :=
  (readOldLift Y f).lift_value _ _ (endpointImage_over Y f side p)

private def labelAt : (side i : Bool) →
    Map (input (ends := ends) (X := X) side) (earlierTable (ends := ends) X i).total
  | false, false => (signedName false (oldEnd (ends := ends) X false)).value
  | true, true => (signedName true (oldEnd (ends := ends) X true)).value
  | false, true => (oldEnd (ends := ends) X false).family.projection.thenMap (emptyAtOther true (oldEnd (ends := ends) X true))
  | true, false => (oldEnd (ends := ends) X true).family.projection.thenMap (emptyAtOther false (oldEnd (ends := ends) X false))

private theorem labelAt_same (side : Bool) :
    labelAt (ends := ends) (X := X) side side = (signedName side (oldEnd (ends := ends) X side)).value := by
  cases side <;> rfl

private theorem labelAt_base (side i : Bool) {d : Nat} (p : (input (ends := ends) (X := X) side).At d) :
    ((labelAt (ends := ends) (X := X) side i).apply p).1 = (endpointMap (S.space X) side).apply p.1 := by
  cases side <;> cases i
  · exact (signedName false _).over p
  · exact emptyAtOther_base true _ p.1
  · exact emptyAtOther_base false _ p.1
  · exact (signedName true _).over p

private theorem targetTable_signed (side : Bool) {d : Nat} (p : (oldEnd (ends := ends) Y.old side).family.total.At d) :
    (retainTargetAt Y side).value.apply ((Y.includeEnd side).value.apply p) =
      (signedName side (oldEnd (ends := ends) Y.old side)).value.apply p := by
  have read := congrArg (fun m => m.apply p) (SignatureNativePrefixCodeLineTableMaps.map_signed Y (P.models.id Y.old) side)
  exact read.trans (congrArg (signedName side (oldEnd (ends := ends) Y.old side)).value.apply
    (congrArg (fun m => m.apply p) ((ends side).map_id Y.old)))

private theorem labelAt_fits (side i : Bool) :
    (labelAt (ends := ends) (X := X) side i).thenMap (matching (tableArrow Y f i)) =
      (rawName Y f side).thenMap (request Y f i) := by
  apply Map.equal_of_apply_eq
  intro d p
  have baseReads := (labelAt_base (ends := ends) (X := X) side i p).trans (rawName_base Y f side p).symm
  apply Subtype.ext
  refine Prod.ext ?_ baseReads
  change (tableArrow Y f i).value.apply ((labelAt (ends := ends) (X := X) side i).apply p) =
    (retainTargetAt Y i).value.apply ((readOld Y f).value.apply ((rawName Y f side).apply p))
  let a := (tableArrow Y f i).value.apply ((labelAt (ends := ends) (X := X) side i).apply p)
  let b := (retainTargetAt Y i).value.apply ((readOld Y f).value.apply ((rawName Y f side).apply p))
  by_cases same : side = i
  · subst i
    exact (congrArg (tableArrow Y f side).value.apply
      (congrArg (fun m => m.apply p) (labelAt_same (ends := ends) (X := X) side))).trans
      ((congrArg (fun m => m.apply p)
        (SignatureNativeCodeLineSignedMatching.name_natural (S.change f) side (earlierEnd Y f side))).trans
        ((targetTable_signed Y side _).symm.trans (congrArg (retainTargetAt Y side).value.apply (rawName_reads Y f side p).symm)))
  · have opposite : side = !i := by cases side <;> cases i <;> first | rfl | contradiction
    have clockA : a.1 = (endpointMap (S.space Y.old) side).apply ((S.change f).apply p.1) :=
      ((tableArrow Y f i).over _).trans
        ((congrArg (clockChange Y f).apply (labelAt_base (ends := ends) (X := X) side i p)).trans (change_signed Y f side p.1))
    have clockB : b.1 = (endpointMap (S.space Y.old) side).apply ((S.change f).apply p.1) :=
      (retainsClock Y i _).trans (((readOld Y f).over _).trans
        ((congrArg (clockChange Y f).apply (rawName_base Y f side p)).trans (change_signed Y f side p.1)))
    have agrees := congrArg (fun s => (endpointMap (S.space Y.old) s).apply ((S.change f).apply p.1)) opposite
    exact (readOther i (oldEnd (ends := ends) Y.old i) _ a (clockA.trans agrees)).trans
      (readOther i (oldEnd (ends := ends) Y.old i) _ b (clockB.trans agrees)).symm

private def insert (side : Bool) :
    FamilyMap (oldEnd (ends := ends) X side).family.projection (matchedLine Y f fills).family.projection
      (endpointMap (S.space X) side) :=
  ⟨nameMatched Y f fills (rawName Y f side) (labelAt side) (labelAt_fits Y f side),
    fun p => (congrArg (fun m => (m.apply p).1) (nameMatched_raw Y f fills
      (rawName Y f side) (labelAt side) (labelAt_fits Y f side))).trans (rawName_base Y f side p)⟩

private theorem insert_raw (side : Bool) {d : Nat} (p : (input (ends := ends) (X := X) side).At d) :
    (rawRead Y f fills).apply ((insert Y f fills side).value.apply p) = (rawName Y f side).apply p :=
  congrArg (fun m => m.apply p) (nameMatched_raw Y f fills (rawName Y f side) (labelAt side) (labelAt_fits Y f side))

private theorem insert_table (side i : Bool) {d : Nat} (p : (input (ends := ends) (X := X) side).At d) :
    (rawTable Y f fills i).apply ((insert Y f fills side).value.apply p) = (labelAt (ends := ends) (X := X) side i).apply p :=
  congrArg (fun m => m.apply p) (nameMatched_table Y f fills (rawName Y f side) (labelAt side) (labelAt_fits Y f side) i)

private theorem rawTable_base (side : Bool) {d : Nat} (p : (matchedLine Y f fills).family.total.At d) :
    ((rawTable Y f fills side).apply p).1 = p.1 := by
  let data := unpack (pulledLine Y f) (both Y f fills)
  have partIndex := SignatureSmallDisplayedRequestPullback.original_index
    (earlierTable (ends := ends) X side) (matching (tableArrow Y f side)) (partBase Y f side) (request Y f side)
  have read := (congrArg (fun m => m.apply ((component (K := fibrantPart Y f fills) side).apply (data.apply p))) partIndex).trans
    (congrArg Sigma.fst (component_over side (data.apply p)))
  cases side <;> exact read

private def signedRead (side : Bool) {d : Nat} (p : (S.space X).At d) (point : (matchedLine Y f fills).family.total.At d)
    (over : point.1 = (endpointMap (S.space X) side).apply p) :=
  (signedNameLift side (oldEnd (ends := ends) X side)).lift p ((rawTable Y f fills side).apply point)
    ((rawTable_base Y f fills side point).trans over)

private theorem signedRead_base (side : Bool) {d : Nat} (p : (S.space X).At d)
    (point : (matchedLine Y f fills).family.total.At d) (over : point.1 = (endpointMap (S.space X) side).apply p) :
    (signedRead Y f fills side p point over).1 = p :=
  (signedNameLift side (oldEnd (ends := ends) X side)).lift_parameter _ _ ((rawTable_base Y f fills side point).trans over)

private theorem signedRead_table (side : Bool) {d : Nat} (p : (S.space X).At d)
    (point : (matchedLine Y f fills).family.total.At d) (over : point.1 = (endpointMap (S.space X) side).apply p) :
    (signedName side (oldEnd (ends := ends) X side)).value.apply (signedRead Y f fills side p point over) =
      (rawTable Y f fills side).apply point :=
  (signedNameLift side (oldEnd (ends := ends) X side)).lift_value _ _ ((rawTable_base Y f fills side point).trans over)

private theorem signedRead_raw (side : Bool) {d : Nat} (p : (S.space X).At d)
    (point : (matchedLine Y f fills).family.total.At d) (over : point.1 = (endpointMap (S.space X) side).apply p) :
    (rawName Y f side).apply (signedRead Y f fills side p point over) = (rawRead Y f fills).apply point := by
  let ancestor := (rawRead Y f fills).apply point
  let whole := (readOld Y f).value.apply ancestor
  let earlier := (S.change f).apply p
  let picked := signedRead Y f fills side p point over
  have ancestorBase : ancestor.1 = (endpointMap (S.space X) side).apply p :=
    (congrArg (fun m => m.apply point) (rawRead_over Y f fills)).trans over
  have atEnd : Y.native.projection.apply whole = (endpointMap (S.space Y.old) side).apply earlier :=
    ((readOld Y f).over ancestor).trans
      ((congrArg (clockChange Y f).apply ancestorBase).trans (change_signed Y f side p))
  let retained := (Y.includeEnd_lift side).lift earlier whole atEnd
  have retainedBase : retained.1 = earlier := (Y.includeEnd_lift side).lift_parameter earlier whole atEnd
  have retainedReads : (Y.includeEnd side).value.apply retained = whole :=
    (Y.includeEnd_lift side).lift_value earlier whole atEnd
  have tableReads : (tableArrow Y f side).value.apply ((rawTable Y f fills side).apply point) =
      (retainTargetAt Y side).value.apply whole :=
    congrArg (fun m => (m.apply point).val.1) (rawTable_reads Y f fills side)
  have namedReads :
      (signedName side (oldEnd (ends := ends) Y.old side)).value.apply ((earlierEnd Y f side).value.apply picked) =
        (signedName side (oldEnd (ends := ends) Y.old side)).value.apply retained :=
    (congrArg (fun m => m.apply picked)
      (SignatureNativeCodeLineSignedMatching.name_natural (S.change f) side (earlierEnd Y f side))).symm.trans
      ((congrArg (tableArrow Y f side).value.apply (signedRead_table Y f fills side p point over)).trans
        (tableReads.trans ((congrArg (retainTargetAt Y side).value.apply retainedReads.symm).trans
          (targetTable_signed Y side retained))))
  have endpointsEqual : (earlierEnd Y f side).value.apply picked = retained :=
    (signedNameLift side (oldEnd (ends := ends) Y.old side)).ext
      (((earlierEnd Y f side).over picked).trans
        ((congrArg (S.change f).apply (signedRead_base Y f fills side p point over)).trans retainedBase.symm))
      namedReads
  apply (readOldLift Y f).ext
  · exact (rawName_base Y f side picked).trans
      ((congrArg (endpointMap (S.space X) side).apply (signedRead_base Y f fills side p point over)).trans ancestorBase.symm)
  · exact (rawName_reads Y f side picked).trans
      ((congrArg (Y.includeEnd side).value.apply endpointsEqual).trans retainedReads)

private theorem signedRead_allTables (side i : Bool) {d : Nat} (p : (S.space X).At d)
    (point : (matchedLine Y f fills).family.total.At d) (over : point.1 = (endpointMap (S.space X) side).apply p) :
    (labelAt (ends := ends) (X := X) side i).apply (signedRead Y f fills side p point over) =
      (rawTable Y f fills i).apply point := by
  let picked := signedRead Y f fills side p point over
  by_cases same : side = i
  · subst i
    exact (congrArg (fun m => m.apply picked) (labelAt_same (ends := ends) (X := X) side)).trans
      (signedRead_table Y f fills side p point over)
  · have opposite : side = !i := by cases side <;> cases i <;> first | rfl | contradiction
    have clock := congrArg (fun side => (endpointMap (S.space X) side).apply p) opposite
    have first : ((labelAt (ends := ends) (X := X) side i).apply picked).1 = (endpointMap (S.space X) side).apply p :=
      (labelAt_base (ends := ends) (X := X) side i picked).trans
        (congrArg (endpointMap (S.space X) side).apply (signedRead_base Y f fills side p point over))
    have last : ((rawTable Y f fills i).apply point).1 = (endpointMap (S.space X) side).apply p :=
      (rawTable_base Y f fills i point).trans over
    exact (readOther i (oldEnd (ends := ends) X i) p _ (first.trans clock)).trans
      (readOther i (oldEnd (ends := ends) X i) p _ (last.trans clock)).symm

/-- The matched family has the actual original source display as the
    strict restriction at each sign. The table names record the
    source endpoint values together with their matching equations. -/
def insertLift (side : Bool) : (insert Y f fills side).Lift where
  lift p point over := signedRead Y f fills side p point over
  lift_parameter p point over := signedRead_base Y f fills side p point over
  lift_value p point over := by
    let picked := signedRead Y f fills side p point over
    apply extMatched Y f fills
    · exact (insert_raw Y f fills side picked).trans (signedRead_raw Y f fills side p point over)
    · intro i
      exact (insert_table Y f fills side i picked).trans (signedRead_allTables Y f fills side i p point over)
  ext {d} {a b} same reads := by
    apply (signedNameLift side (oldEnd (ends := ends) X side)).ext same
    calc
      _ = (labelAt (ends := ends) (X := X) side side).apply a :=
        (congrArg (fun m => m.apply a) (labelAt_same (ends := ends) (X := X) side)).symm
      _ = (rawTable Y f fills side).apply ((insert Y f fills side).value.apply a) := (insert_table Y f fills side side a).symm
      _ = (rawTable Y f fills side).apply ((insert Y f fills side).value.apply b) := congrArg (rawTable Y f fills side).apply reads
      _ = (labelAt (ends := ends) (X := X) side side).apply b := insert_table Y f fills side side b
      _ = _ := congrArg (fun m => m.apply b) (labelAt_same (ends := ends) (X := X) side)

end Signs

private abbrev realigned := SignatureNativeSignedCartesianRealignment.line (matchedLine Y f fills)
  (insert Y f fills) (insertLift Y f fills)

/-- An actual line at the new earlier model. Its original two signs
    and their chosen operations are retained exactly. -/
def object : Model ends := install ends X (realigned Y f fills)

private abbrev realignChart := SignatureNativeSignedCartesianRealignment.chart (matchedLine Y f fills)
  (insert Y f fills) (insertLift Y f fills)

private theorem realignReads (side : Bool) {d : Nat} (p : (input (ends := ends) (X := X) side).At d) :
    (realignChart Y f fills).forward.apply (((object Y f fills).includeEnd side).value.apply p) =
      (insert Y f fills side).value.apply p :=
  (congrArg (fun m => (realignChart Y f fills).forward.apply (m.apply p))
    (installedInclude ends X (realigned Y f fills) side)).trans
      (SignatureNativeSignedCartesianRealignment.include_reads (matchedLine Y f fills)
        (insert Y f fills) (insertLift Y f fills) side p)

/-- The actual line arrow over the specified earlier change carries
    the original strict signed triangles. -/
def projection : Arrow (object Y f fills) Y where
  native := ⟨f, ⟨(realignChart Y f fills).forward.thenMap (matchedProjection Y f fills).value,
    fun p => (matchedProjection Y f fills).over ((realignChart Y f fills).forward.apply p)⟩⟩
  atEnd side := Map.equal_of_apply_eq fun p =>
    (congrArg (matchedProjection Y f fills).value.apply (realignReads Y f fills side p)).trans
      ((congrArg (readOld Y f).value.apply (insert_raw Y f fills side p)).trans (rawName_reads Y f side p))

/-- Any earlier mark and the two relative endpoint fills suffice for
    an original marked line arrow. Neither endpoint change needs to
    be a Cartesian arrow of the original display. -/
theorem projection_marked (mark : P.Marked f) :
    SignatureNativeMixedCodeLineExtension.Marked P ends (projection Y f fills) := by
  let e := realignChart Y f fills
  refine ⟨mark, ⟨UniformFillers.retract (larger := matching (matchedProjection Y f fills)) {
    intoDomain := e.forward
    backDomain := e.backward
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare _ := rfl
    backSquare p := congrArg (matching (matchedProjection Y f fills)).apply (e.forward_backward p)
    domainCancel p := e.backward_forward p
    baseCancel _ := rfl } (matchedProjection_uniform Y f fills)⟩⟩

section Factor

variable {Z : Model ends} (g : Arrow Z Y) (k : P.models.Hom Z.old X)
  (agrees : g.native.old = P.models.thenDo k f)

private abbrev fromLine (i : Bool) := SignatureNativePrefixCodeLineTableMaps.map Z k i
private abbrev projected := Z.native.projection.thenMap ((cylinder S).change k)

include agrees in
private theorem clockFactors :
    (cylinder S).change g.native.old = ((cylinder S).change k).thenMap (clockChange Y f) :=
  (congrArg (fun arrow => (cylinder S).change arrow) agrees).trans ((cylinder S).change_comp k f)

include agrees in
private theorem receivingFits {d : Nat} (p : Z.native.total.At d) :
    Y.native.projection.apply (g.native.value.value.apply p) =
      (clockChange Y f).apply (((cylinder S).change k).apply p.1) :=
  (g.native.value.over p).trans (congrArg (fun m => m.apply p.1) (clockFactors Y f g k agrees))

private def receiving : Map Z.native.total (pulledLine Y f).family.total :=
  liftMap (readOldLift Y f) (projected k) g.native.value.value (receivingFits Y f g k agrees)

private theorem receiving_base {d : Nat} (p : Z.native.total.At d) :
    ((receiving Y f g k agrees).apply p).1 = ((cylinder S).change k).apply p.1 :=
  (readOldLift Y f).lift_parameter _ _ (receivingFits Y f g k agrees p)

private theorem receiving_reads {d : Nat} (p : Z.native.total.At d) :
    (readOld Y f).value.apply ((receiving Y f g k agrees).apply p) = g.native.value.value.apply p :=
  (readOldLift Y f).lift_value _ _ (receivingFits Y f g k agrees p)

private def alongSource (i : Bool) :
    FamilyMap Z.native.projection (earlierTable (ends := ends) Y.old i).projection ((cylinder S).change g.native.old) where
  value := (fromLine k i).value.thenMap (tableArrow Y f i).value
  over x := ((tableArrow Y f i).over _).trans ((congrArg (clockChange Y f).apply ((fromLine k i).over x)).trans
    (congrArg (fun m => m.apply x.1) (clockFactors Y f g k agrees).symm))

private def alongTarget (i : Bool) :
    FamilyMap Z.native.projection (earlierTable (ends := ends) Y.old i).projection ((cylinder S).change g.native.old) where
  value := g.native.value.value.thenMap (retainTargetAt Y i).value
  over x := (retainsClock Y i _).trans (g.native.value.over x)

include agrees in
private theorem alongSource_reads (i : Bool) :
    (Z.includeEnd i).value.thenMap (alongSource Y f g k agrees i).value =
      ((ends i).change g.native.old).value.thenMap (signedName i (oldEnd (ends := ends) Y.old i)).value := by
  let name := (signedName i (oldEnd (ends := ends) Y.old i)).value
  exact (congrArg (fun m => m.thenMap (tableArrow Y f i).value)
    (SignatureNativePrefixCodeLineTableMaps.map_signed Z k i)).trans
    ((congrArg ((ends i).change k).value.thenMap
      (SignatureNativeCodeLineSignedMatching.name_natural (S.change f) i (earlierEnd Y f i))).trans
      ((congrArg (fun m => m.thenMap name) ((ends i).map_comp k f).symm).trans
        (congrArg (fun old => ((ends i).change old).value.thenMap name) agrees.symm)))

private theorem alongTarget_reads (i : Bool) :
    (Z.includeEnd i).value.thenMap (alongTarget Y g i).value =
      ((ends i).change g.native.old).value.thenMap (signedName i (oldEnd (ends := ends) Y.old i)).value := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (congrArg (retainTargetAt Y i).value.apply (congrArg (fun m => m.apply point) (g.atEnd i))).trans
    (targetTable_signed Y i (((ends i).change g.native.old).value.apply point))

private theorem tablesFit (i : Bool) :
    (fromLine k i).value.thenMap (matching (tableArrow Y f i)) = (receiving Y f g k agrees).thenMap (request Y f i) := by
  have eq : alongSource Y f g k agrees i = alongTarget Y g i :=
    (SignatureNativePrefixCodeLineTableMaps.map_unique Z g.native.old i _ (alongSource_reads Y f g k agrees i)).trans
      (SignatureNativePrefixCodeLineTableMaps.map_unique Z g.native.old i _ (alongTarget_reads Y g i)).symm
  apply Map.equal_of_apply_eq
  intro d p
  exact Subtype.ext (Prod.ext
    ((congrArg (fun m => m.value.apply p) eq).trans
      (congrArg (retainTargetAt Y i).value.apply (receiving_reads Y f g k agrees p).symm))
    (((fromLine k i).over p).trans (receiving_base Y f g k agrees p).symm))

private abbrev packed := nameMatched Y f fills (receiving Y f g k agrees) (fun i => (fromLine k i).value)
  (tablesFit Y f g k agrees)

private theorem packed_raw : (packed Y f fills g k agrees).thenMap (rawRead Y f fills) = receiving Y f g k agrees :=
  nameMatched_raw Y f fills _ _ _

private theorem packed_table (i : Bool) : (packed Y f fills g k agrees).thenMap (rawTable Y f fills i) = (fromLine k i).value :=
  nameMatched_table Y f fills _ _ _ i

private theorem receiving_signed (s : Bool) {d : Nat} (p : (oldEnd (ends := ends) Z.old s).family.total.At d) :
    (receiving Y f g k agrees).apply ((Z.includeEnd s).value.apply p) =
      (rawName Y f s).apply (((ends s).change k).value.apply p) := by
  let x := (Z.includeEnd s).value.apply p
  let y := ((ends s).change k).value.apply p
  have square := congrArg (fun m => m.apply p.1) ((signed S s).natural k)
  have composite : ((ends s).change g.native.old).value.apply p = ((ends s).change f).value.apply y :=
    (congrArg (fun earlier => ((ends s).change earlier).value.apply p) agrees).trans
      (congrArg (fun m : Map (input (ends := ends) (X := Z.old) s) (input (ends := ends) (X := Y.old) s) =>
        m.apply p) ((ends s).map_comp k f))
  apply (readOldLift Y f).ext
  · exact (receiving_base Y f g k agrees x).trans
      ((congrArg ((cylinder S).change k).apply ((Z.includeEnd s).over p)).trans
        (square.trans ((congrArg (endpointMap (S.space X) s).apply (((ends s).change k).over p)).symm.trans
          (rawName_base Y f s y).symm)))
  · exact (receiving_reads Y f g k agrees x).trans
      ((congrArg (fun m => m.apply p) (g.atEnd s)).trans
        ((congrArg (Y.includeEnd s).value.apply composite).trans (rawName_reads Y f s y).symm))

private theorem packed_signed (s : Bool) {d : Nat} (p : (oldEnd (ends := ends) Z.old s).family.total.At d) :
    (packed Y f fills g k agrees).apply ((Z.includeEnd s).value.apply p) =
      (insert Y f fills s).value.apply (((ends s).change k).value.apply p) := by
  let x := (Z.includeEnd s).value.apply p
  let y := ((ends s).change k).value.apply p
  apply extMatched Y f fills
  · exact (congrArg (fun m => m.apply x) (packed_raw Y f fills g k agrees)).trans
      ((receiving_signed Y f g k agrees s p).trans (insert_raw Y f fills s y).symm)
  · intro i
    refine (congrArg (fun m => m.apply x) (packed_table Y f fills g k agrees i)).trans ?_
    refine (?_ : (fromLine k i).value.apply x = (labelAt (ends := ends) (X := X) s i).apply y).trans
      (insert_table Y f fills s i y).symm
    by_cases atOwn : s = i
    · subst i
      exact (congrArg (fun m => m.apply p) (SignatureNativePrefixCodeLineTableMaps.map_signed Z k s)).trans
        (congrArg (fun m => m.apply y) (labelAt_same (ends := ends) (X := X) s)).symm
    · have atOther : s = !i := by cases s <;> cases i <;> first | rfl | contradiction
      have first : ((fromLine k i).value.apply x).1 = (endpointMap (S.space X) s).apply y.1 :=
        ((fromLine k i).over x).trans
          ((congrArg ((cylinder S).change k).apply ((Z.includeEnd s).over p)).trans
            ((congrArg (fun m => m.apply p.1) ((signed S s).natural k)).trans
              (congrArg (endpointMap (S.space X) s).apply (((ends s).change k).over p)).symm))
      have clock := congrArg (fun s => (endpointMap (S.space X) s).apply y.1) atOther
      exact (readOther i (oldEnd (ends := ends) X i) y.1 _ (first.trans clock)).trans
        (readOther i (oldEnd (ends := ends) X i) y.1 _ ((labelAt_base (ends := ends) (X := X) s i y).trans clock)).symm

/-- The matched line receives every genuine line arrow with the given
    earlier factorization, keeping the two original signed triangles. -/
def factor : Arrow Z (object Y f fills) where
  native := ⟨k, ⟨(packed Y f fills g k agrees).thenMap (realignChart Y f fills).backward, fun p => by
    have raw := congrArg (fun m => (m.apply p).1) (packed_raw Y f fills g k agrees)
    exact raw.trans (receiving_base Y f g k agrees p)⟩⟩
  atEnd s := Map.equal_of_apply_eq fun p => by
    let e := realignChart Y f fills
    let y := ((ends s).change k).value.apply p
    exact (congrArg e.backward.apply (packed_signed Y f fills g k agrees s p)).trans
      ((congrArg e.backward.apply (realignReads Y f fills s y).symm).trans (e.backward_forward _))

private theorem factor_chart {d : Nat} (p : Z.native.total.At d) :
    (realignChart Y f fills).forward.apply ((factor Y f fills g k agrees).native.value.value.apply p) =
      (packed Y f fills g k agrees).apply p :=
  (realignChart Y f fills).forward_backward _

theorem factor_commutes : (factor Y f fills g k agrees).thenMap (projection Y f fills) = g := by
  refine Arrow.ext (SignatureNativePrefixUniverseModels.Arrow.ext agrees.symm (Map.equal_of_apply_eq ?_))
  intro d p
  have read : (rawRead Y f fills).apply ((packed Y f fills g k agrees).apply p) =
      (receiving Y f g k agrees).apply p := congrArg (fun m => m.apply p) (packed_raw Y f fills g k agrees)
  exact (congrArg (matchedProjection Y f fills).value.apply (factor_chart Y f fills g k agrees p)).trans
    ((congrArg (readOld Y f).value.apply read).trans
      (receiving_reads Y f g k agrees p))

variable (candidate : Arrow Z (object Y f fills)) (over : candidate.native.old = k)

private abbrev readCandidate := candidate.native.value.value.thenMap (realignChart Y f fills).forward

include over in
private theorem readCandidate_over {d : Nat} (p : Z.native.total.At d) :
    ((readCandidate Y f fills candidate).apply p).1 = ((cylinder S).change k).apply p.1 :=
  (candidate.native.value.over p).trans (congrArg (fun old => ((cylinder S).change old).apply p.1) over)

private def candidateTable (i : Bool) :
    FamilyMap Z.native.projection (earlierTable (ends := ends) X i).projection ((cylinder S).change k) where
  value := (readCandidate Y f fills candidate).thenMap (rawTable Y f fills i)
  over p := (rawTable_base Y f fills i _).trans (readCandidate_over Y f fills k candidate over p)

private theorem candidateTable_reads (i : Bool) :
    (candidateTable Y f fills k candidate over i) = fromLine k i := by
  apply SignatureNativePrefixCodeLineTableMaps.map_unique
  apply Map.equal_of_apply_eq
  intro d p
  let x := (Z.includeEnd i).value.apply p
  let y := ((ends i).change k).value.apply p
  have first : candidate.native.value.value.apply x =
      ((object Y f fills).includeEnd i).value.apply (((ends i).change candidate.native.old).value.apply p) :=
    congrArg (fun m => m.apply p) (candidate.atEnd i)
  have next : ((object Y f fills).includeEnd i).value.apply (((ends i).change candidate.native.old).value.apply p) =
      ((object Y f fills).includeEnd i).value.apply y :=
    congrArg (fun earlier => ((object Y f fills).includeEnd i).value.apply (((ends i).change earlier).value.apply p)) over
  have read : (readCandidate Y f fills candidate).apply x = (insert Y f fills i).value.apply y :=
    (congrArg (realignChart Y f fills).forward.apply (first.trans next)).trans (realignReads Y f fills i y)
  exact (congrArg (rawTable Y f fills i).apply read).trans
    ((insert_table Y f fills i i y).trans (congrArg (fun m => m.apply y) (labelAt_same (ends := ends) (X := X) i)))

include over in
/-- The relative-table construction gives a Cartesian arrow of the
    actual signed line category over the stated old arrow. Here the
    signed endpoint maps need only have relative uniform fillers. -/
theorem factor_unique (factors : candidate.thenMap (projection Y f fills) = g) :
    candidate = factor Y f fills g k agrees := by
  let e := realignChart Y f fills
  apply Arrow.ext (SignatureNativePrefixUniverseModels.Arrow.ext over (Map.equal_of_apply_eq (fun p => ?_)))
  have same : (readCandidate Y f fills candidate).apply p = (packed Y f fills g k agrees).apply p := by
    apply extMatched Y f fills
    · refine Eq.trans ?_ (congrArg (fun m => m.apply p) (packed_raw Y f fills g k agrees)).symm
      apply (readOldLift Y f).ext
      · exact (readCandidate_over Y f fills k candidate over p).trans
          (receiving_base Y f g k agrees p).symm
      · exact (congrArg (fun m => m.native.value.value.apply p) factors).trans (receiving_reads Y f g k agrees p).symm
    · intro i
      exact (congrArg (fun m => m.value.apply p) (candidateTable_reads Y f fills k candidate over i)).trans
        (congrArg (fun m => m.apply p) (packed_table Y f fills g k agrees i)).symm
  exact (e.backward_forward _).symm.trans (congrArg e.backward.apply same)

end Factor

section RawFactor

variable {K : P.models.Obj} {D : Context.{u}} (over : Map D (Cylinder (S.space K)))
  (embed : ∀ side, FamilyMap (oldEnd (ends := ends) K side).family.projection over (endpointMap (S.space K) side))
  (charts : ∀ side, TotalPullback over (endpointMap (S.space K) side) (embed side).value
    (oldEnd (ends := ends) K side).family.projection)
  (k : P.models.Hom K X)
  (g : FamilyMap over Y.native.projection ((cylinder S).change (P.models.thenDo k f)))
  (reads : ∀ side, (embed side).value.thenMap g.value =
    ((ends side).change (P.models.thenDo k f)).value.thenMap (Y.includeEnd side).value)

private abbrev rawInputs (side : Bool) :=
  SignatureNativeRawSignedTableMaps.map side over (embed side).value (oldEnd (ends := ends) K side).family.projection
    (charts side) (S.change k) (oldEnd (ends := ends) X side) ((ends side).change k)

private theorem rawInputs_signed (side : Bool) :
    (embed side).value.thenMap (rawInputs over embed charts k side).value =
      ((ends side).change k).value.thenMap (signedName side (oldEnd (ends := ends) X side)).value :=
  SignatureNativeRawSignedTableMaps.map_signed side over (embed side).value _ (charts side) _ _ _

private theorem rawReceiving_fits {d : Nat} (x : D.At d) :
    Y.native.projection.apply (g.value.apply x) =
      (clockChange Y f).apply (((cylinder S).change k).apply (over.apply x)) :=
  (g.over x).trans (congrArg (fun m => m.apply (over.apply x)) ((cylinder S).change_comp k f))

private def rawReceiving : Map D (pulledLine Y f).family.total :=
  liftMap (readOldLift Y f) (over.thenMap ((cylinder S).change k)) g.value (rawReceiving_fits Y f over k g)

private theorem rawReceiving_base {d : Nat} (x : D.At d) :
    ((rawReceiving Y f over k g).apply x).1 = ((cylinder S).change k).apply (over.apply x) :=
  (readOldLift Y f).lift_parameter _ _ (rawReceiving_fits Y f over k g x)

private theorem rawReceiving_reads {d : Nat} (x : D.At d) :
    (readOld Y f).value.apply ((rawReceiving Y f over k g).apply x) = g.value.apply x :=
  (readOldLift Y f).lift_value _ _ (rawReceiving_fits Y f over k g x)

private def rawFromSource (side : Bool) :
    FamilyMap over (earlierTable (ends := ends) Y.old side).projection
      ((cylinder S).change (P.models.thenDo k f)) where
  value := (rawInputs over embed charts k side).value.thenMap (tableArrow Y f side).value
  over p := ((tableArrow Y f side).over _).trans
    ((congrArg (clockChange Y f).apply ((rawInputs over embed charts k side).over p)).trans
      (congrArg (fun m => m.apply (over.apply p)) ((cylinder S).change_comp k f).symm))

private def rawFromTarget (side : Bool) :
    FamilyMap over (earlierTable (ends := ends) Y.old side).projection ((cylinder S).change (P.models.thenDo k f)) :=
  ⟨g.value.thenMap (retainTargetAt Y side).value, fun p => (retainsClock Y side _).trans (g.over p)⟩

private theorem rawFromSource_signed (side : Bool) :
    (embed side).value.thenMap (rawFromSource Y f over embed charts k side).value =
      ((ends side).change (P.models.thenDo k f)).value.thenMap (signedName side (oldEnd (ends := ends) Y.old side)).value := by
  let name := (signedName side (oldEnd (ends := ends) Y.old side)).value
  exact (congrArg (fun m => m.thenMap (tableArrow Y f side).value) (rawInputs_signed over embed charts k side)).trans
    ((congrArg ((ends side).change k).value.thenMap
      (SignatureNativeCodeLineSignedMatching.name_natural (S.change f) side (earlierEnd Y f side))).trans
        (congrArg (fun m => m.thenMap name) ((ends side).map_comp k f).symm))

include reads in
private theorem rawFromTarget_signed (side : Bool) :
    (embed side).value.thenMap (rawFromTarget Y f over k g side).value =
      ((ends side).change (P.models.thenDo k f)).value.thenMap (signedName side (oldEnd (ends := ends) Y.old side)).value := by
  apply Map.equal_of_apply_eq
  intro d p
  exact (congrArg (retainTargetAt Y side).value.apply (congrArg (fun m => m.apply p) (reads side))).trans
    (targetTable_signed Y side _)

include reads in
private theorem rawInputs_fit (side : Bool) :
    (rawInputs over embed charts k side).value.thenMap (matching (tableArrow Y f side)) =
      (rawReceiving Y f over k g).thenMap (request Y f side) := by
  let source := rawFromSource Y f over embed charts k side
  let target := rawFromTarget Y f over k g side
  let changed := S.change (P.models.thenDo k f)
  let targetEnd := oldEnd (ends := ends) Y.old side
  let specified := (ends side).change (P.models.thenDo k f)
  have equal : source = target :=
    (SignatureNativeRawSignedTableMaps.map_unique side over (embed side).value _ (charts side) changed targetEnd specified
      source (rawFromSource_signed Y f over embed charts k side)).trans
        (SignatureNativeRawSignedTableMaps.map_unique side over (embed side).value _ (charts side) changed targetEnd specified
          target (rawFromTarget_signed Y f over embed k g reads side)).symm
  apply Map.equal_of_apply_eq
  intro d p
  exact Subtype.ext (Prod.ext
    ((congrArg (fun m => m.value.apply p) equal).trans
      (congrArg (retainTargetAt Y side).value.apply (rawReceiving_reads Y f over k g p).symm))
    (((rawInputs over embed charts k side).over p).trans (rawReceiving_base Y f over k g p).symm))

private abbrev packedRaw := nameMatched Y f fills (rawReceiving Y f over k g)
  (fun side => (rawInputs over embed charts k side).value) (rawInputs_fit Y f over embed charts k g reads)

private theorem packedRaw_read : (packedRaw Y f fills over embed charts k g reads).thenMap (rawRead Y f fills) =
    rawReceiving Y f over k g := nameMatched_raw Y f fills _ _ _

private theorem packedRaw_table (side : Bool) :
    (packedRaw Y f fills over embed charts k g reads).thenMap (rawTable Y f fills side) =
      (rawInputs over embed charts k side).value := nameMatched_table Y f fills _ _ _ side

/-- Factor a map of a raw cylinder display through the actual
    relative table line. The source needs strict original signed
    pullbacks, and does not require a Kan structure. -/
def rawFactor : FamilyMap over (object Y f fills).native.projection ((cylinder S).change k) where
  value := (packedRaw Y f fills over embed charts k g reads).thenMap (realignChart Y f fills).backward
  over p := (congrArg (fun m => (m.apply p).1) (packedRaw_read Y f fills over embed charts k g reads)).trans
    (rawReceiving_base Y f over k g p)

theorem rawFactor_projection :
    (rawFactor Y f fills over embed charts k g reads).value.thenMap (projection Y f fills).native.value.value = g.value := by
  apply Map.equal_of_apply_eq
  intro d x
  have liftRead : (rawRead Y f fills).apply ((packedRaw Y f fills over embed charts k g reads).apply x) =
      (rawReceiving Y f over k g).apply x :=
    congrArg (fun m => m.apply x) (packedRaw_read Y f fills over embed charts k g reads)
  exact (congrArg (matchedProjection Y f fills).value.apply ((realignChart Y f fills).forward_backward
    ((packedRaw Y f fills over embed charts k g reads).apply x))).trans
    ((congrArg (readOld Y f).value.apply liftRead).trans
      (rawReceiving_reads Y f over k g x))

include reads in
private theorem rawReceiving_signed (side : Bool) {d : Nat} (x : (input (ends := ends) (X := K) side).At d) :
    (rawReceiving Y f over k g).apply ((embed side).value.apply x) =
      (rawName Y f side).apply (((ends side).change k).value.apply x) := by
  let changed := ((ends side).change k).value.apply x
  let first := (embed side).value.apply x
  have composite : ((ends side).change (P.models.thenDo k f)).value.apply x =
      ((ends side).change f).value.apply changed :=
    congrArg (fun m => m.apply x) ((ends side).map_comp k f)
  apply (readOldLift Y f).ext
  · exact (rawReceiving_base Y f over k g first).trans
      ((congrArg ((cylinder S).change k).apply ((embed side).over x)).trans
    ((show ((cylinder S).change k).apply ((endpointMap (S.space K) side).apply x.1) =
      (endpointMap (S.space X) side).apply ((S.change k).apply x.1) from rfl).trans
          ((congrArg (endpointMap (S.space X) side).apply (((ends side).change k).over x)).symm.trans
            (rawName_base Y f side changed).symm)))
  · exact (rawReceiving_reads Y f over k g first).trans
      ((congrArg (fun m => m.apply x) (reads side)).trans
        ((congrArg (Y.includeEnd side).value.apply composite).trans (rawName_reads Y f side changed).symm))

theorem rawFactor_signed (side : Bool) :
    (embed side).value.thenMap (rawFactor Y f fills over embed charts k g reads).value =
      ((ends side).change k).value.thenMap ((object Y f fills).includeEnd side).value := by
  apply Map.equal_of_apply_eq
  intro d p
  let a := (embed side).value.apply p
  let b := ((ends side).change k).value.apply p
  let e := realignChart Y f fills
  have same : (packedRaw Y f fills over embed charts k g reads).apply a = (insert Y f fills side).value.apply b := by
    apply extMatched Y f fills
    · exact (congrArg (fun m => m.apply a) (packedRaw_read Y f fills over embed charts k g reads)).trans
        ((rawReceiving_signed Y f over embed k g reads side p).trans (insert_raw Y f fills side b).symm)
    · intro i
      refine (congrArg (fun m => m.apply a) (packedRaw_table Y f fills over embed charts k g reads i)).trans ?_
      refine (?_ : (rawInputs over embed charts k i).value.apply a =
        (labelAt (ends := ends) (X := X) side i).apply b).trans (insert_table Y f fills side i b).symm
      by_cases own : side = i
      · subst i
        exact (congrArg (fun m => m.apply p) (rawInputs_signed over embed charts k side)).trans
          (congrArg (fun m => m.apply b) (labelAt_same (ends := ends) (X := X) side)).symm
      · have other : side = !i := by cases side <;> cases i <;> first | rfl | contradiction
        have clock := congrArg (fun s => (endpointMap (S.space X) s).apply b.1) other
        have first : ((rawInputs over embed charts k i).value.apply a).1 = (endpointMap (S.space X) side).apply b.1 :=
          ((rawInputs over embed charts k i).over a).trans
            ((congrArg ((cylinder S).change k).apply ((embed side).over p)).trans
              ((congrArg (fun m => m.apply p.1) ((signed S side).natural k)).trans
                (congrArg (endpointMap (S.space X) side).apply (((ends side).change k).over p)).symm))
        exact (readOther i (oldEnd (ends := ends) X i) b.1 _ (first.trans clock)).trans
          (readOther i (oldEnd (ends := ends) X i) b.1 _ ((labelAt_base (ends := ends) (X := X) side i b).trans clock)).symm
  exact (congrArg e.backward.apply same).trans
    ((congrArg e.backward.apply (realignReads Y f fills side b).symm).trans (e.backward_forward _))

variable (candidate : FamilyMap over (object Y f fills).native.projection ((cylinder S).change k))
  (boundary : ∀ side, (embed side).value.thenMap candidate.value =
    ((ends side).change k).value.thenMap ((object Y f fills).includeEnd side).value)

private abbrev rawCandidate := candidate.value.thenMap (realignChart Y f fills).forward

private def rawCandidateTable (side : Bool) :
    FamilyMap over (earlierTable (ends := ends) X side).projection ((cylinder S).change k) where
  value := (rawCandidate Y f fills over k candidate).thenMap (rawTable Y f fills side)
  over p := (rawTable_base Y f fills side _).trans (candidate.over p)

include boundary in
private theorem rawCandidateTable_reads (side : Bool) :
    rawCandidateTable Y f fills over k candidate side = rawInputs over embed charts k side := by
  apply SignatureNativeRawSignedTableMaps.map_unique
  apply Map.equal_of_apply_eq
  intro d x
  let a := (embed side).value.apply x
  let b := ((ends side).change k).value.apply x
  have onBoundary : candidate.value.apply a = ((object Y f fills).includeEnd side).value.apply b :=
    congrArg (fun m => m.apply x) (boundary side)
  have signed : (rawCandidate Y f fills over k candidate).apply a = (insert Y f fills side).value.apply b :=
    (congrArg (realignChart Y f fills).forward.apply onBoundary).trans
      (realignReads Y f fills side b)
  exact (congrArg (rawTable Y f fills side).apply signed).trans
    ((insert_table Y f fills side side b).trans
      (congrArg (fun m => m.apply b) (labelAt_same (ends := ends) (X := X) side)))

include boundary in
/-- The factorization of a raw display with its prescribed signs
    is unique on the original total presheaf. -/
theorem rawFactor_unique
    (factors : candidate.value.thenMap (projection Y f fills).native.value.value = g.value) :
    candidate = rawFactor Y f fills over embed charts k g reads := by
  apply FamilyMap.equal_of_value_eq
  intro d p
  let e := realignChart Y f fills
  have same : (rawCandidate Y f fills over k candidate).apply p = (packedRaw Y f fills over embed charts k g reads).apply p := by
    apply extMatched Y f fills
    · refine Eq.trans ?_ (congrArg (fun m => m.apply p) (packedRaw_read Y f fills over embed charts k g reads)).symm
      apply (readOldLift Y f).ext
      · exact (candidate.over p).trans (rawReceiving_base Y f over k g p).symm
      · exact (congrArg (fun m => m.apply p) factors).trans (rawReceiving_reads Y f over k g p).symm
    · intro side
      exact (congrArg (fun m => m.value.apply p) (rawCandidateTable_reads Y f fills over embed charts k candidate boundary side)).trans
        (congrArg (fun m => m.apply p) (packedRaw_table Y f fills over embed charts k g reads side)).symm
  exact (e.backward_forward (candidate.value.apply p)).symm.trans (congrArg e.backward.apply same)

end RawFactor
end
end NatCubical.Glue.Sections.SignatureNativeMarkedLineTableReindexing

import CubicalSignatureNativeExteriorRoofCompletion
import CubicalSignatureNativeRelativeReedyReplacement
import CubicalSignatureNativeCoherentReedyKan

namespace NatCubical.Glue.Sections.SignatureNativeReedyRoofCompletion

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Model Marked)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentRoofConnector (Marks)
open SignatureNativeFullGuardedJSmallness (displayedSmall)
open SignatureNativeRelativeKanSmallness (Small SmallAt)
open SignatureNativeRoofExteriorProfiles (category Profile profiles carriers requests request)
open SignatureNativeRelativeReedyReplacement
  (build freeRelative buildMatchingKan build_small build_lifts actualMatching relativeMatching)
open SignatureNativeExteriorRoofCompletion (Completion Move completed)
open SignatureNativeSmallKanDisplay (decode encode encode_decode decode_encode)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)}
  (diagram : BrownDiagramMatching.Shape (category arity cell X Y))
  (rank : Nat) (bounded : ∀ i, diagram.rank i < rank)
  (smallArity : ∀ old : P.models.Obj, Small.{u} (arity.space old))
  (smallSlots : ∀ i, SmallAt.{u} (Σ j, diagram.Edge i j))

abbrev built := build (shape := diagram) (base := requests arity cell X Y) freeRelative rank

abbrev apexData (i : diagram.Node) := (built arity cell diagram rank).entry i (bounded i)

private abbrev roofAt (i : diagram.Node) := diagram.sort i

include smallArity in
private theorem parametersSmall (i : diagram.Node) : Small.{u} (Profile arity cell (roofAt arity cell diagram i)) :=
  SignatureNativeRoofExteriorProfiles.small arity cell (roofAt arity cell diagram i) smallArity

include smallArity in
private theorem carriersSmall (i : diagram.Node) : Small.{u} (roofAt arity cell diagram i).apex.total :=
  displayedSmall (roofAt arity cell diagram i).apex.family.family (smallArity (roofAt arity cell diagram i).apex.old)

/-- Complete every original apex simultaneously over both exterior
    legs, using the actual predecessor matching objects. -/
def replacement (i : diagram.Node) : Completion arity cell (roofAt arity cell diagram i) where
  total := (apexData arity cell diagram rank bounded i).total
  over := (apexData arity cell diagram rank bounded i).over
  kan := SignatureNativeCoherentReedyKan.kan (built arity cell diagram rank)
    (buildMatchingKan (base := requests arity cell X Y) freeRelative rank) i (bounded i)
  small := build_small (base := requests arity cell X Y) (carriersSmall arity cell diagram smallArity)
    (parametersSmall arity cell diagram smallArity) smallSlots rank i (bounded i)
  insert := (apexData arity cell diagram rank bounded i).unit
  reads := (apexData arity cell diagram rank bounded i).index
  lifts := @build_lifts (category arity cell X Y) diagram (carriers arity cell X Y) (profiles arity cell X Y)
    (requests arity cell X Y) freeRelative rank i (bounded i)

abbrev roof (i : diagram.Node) :=
  completed arity cell (replacement arity cell diagram rank bounded smallArity smallSlots i)

abbrev lower (i : diagram.Node) :=
  SignatureNativeExteriorRoofCompletion.refinement arity cell
    (replacement arity cell diagram rank bounded smallArity smallSlots i)

variable {i j : diagram.Node} (edge : diagram.Edge i j)

def rawMove : Move arity cell (replacement arity cell diagram rank bounded smallArity smallSlots i)
    (replacement arity cell diagram rank bounded smallArity smallSlots j) (diagram.arrow edge) where
  value := (built arity cell diagram rank).move edge (bounded i) (bounded j)
  pair := (built arity cell diagram rank).over edge (bounded i) (bounded j)
  seed := (built arity cell diagram rank).natural edge (bounded i) (bounded j)

/-- The diagram of completed named roofs retains both strict exterior
    triangles for every original refinement. -/
def map : (category arity cell X Y).Hom
    (roof arity cell diagram rank bounded smallArity smallSlots i)
    (roof arity cell diagram rank bounded smallArity smallSlots j) :=
  SignatureNativeExteriorRoofCompletion.map arity cell
    (replacement arity cell diagram rank bounded smallArity smallSlots i)
    (replacement arity cell diagram rank bounded smallArity smallSlots j)
    (diagram.arrow edge) (rawMove arity cell diagram rank bounded smallArity smallSlots edge)

/-- The completed refinement preserves the actual chosen operation
    on the reified root and target displays. -/
theorem map_preserves :
    (map arity cell diagram rank bounded smallArity smallSlots edge).value.display.value.Preserves
      (roof arity cell diagram rank bounded smallArity smallSlots i).apex.family.kan
      (roof arity cell diagram rank bounded smallArity smallSlots j).apex.family.kan :=
  SignatureNativeExteriorRoofCompletion.arrow_preserves arity cell
    (replacement arity cell diagram rank bounded smallArity smallSlots i)
    (replacement arity cell diagram rank bounded smallArity smallSlots j)
    (diagram.arrow edge) (rawMove arity cell diagram rank bounded smallArity smallSlots edge)
    (SignatureNativeCoherentReedyKan.preserves (built arity cell diagram rank)
      (buildMatchingKan (base := requests arity cell X Y) freeRelative rank) edge (bounded i) (bounded j))

theorem natural :
    (category arity cell X Y).thenDo (lower arity cell diagram rank bounded smallArity smallSlots i)
      (map arity cell diagram rank bounded smallArity smallSlots edge) =
    (category arity cell X Y).thenDo (diagram.arrow edge)
      (lower arity cell diagram rank bounded smallArity smallSlots j) :=
  Cocycle.Refinement.ext (@Marks K P arity cell)
    (SignatureNativeExteriorRoofCompletion.unit_natural arity cell
      (replacement arity cell diagram rank bounded smallArity smallSlots i)
      (replacement arity cell diagram rank bounded smallArity smallSlots j)
      (diagram.arrow edge) (rawMove arity cell diagram rank bounded smallArity smallSlots edge))

theorem left_preserves (i : diagram.Node) :
    (roof arity cell diagram rank bounded smallArity smallSlots i).left.display.value.Preserves
      (roof arity cell diagram rank bounded smallArity smallSlots i).apex.family.kan X.family.kan :=
  SignatureNativeExteriorRoofCompletion.left_preserves arity cell
    (replacement arity cell diagram rank bounded smallArity smallSlots i)

theorem right_preserves (i : diagram.Node) :
    (roof arity cell diagram rank bounded smallArity smallSlots i).right.display.value.Preserves
      (roof arity cell diagram rank bounded smallArity smallSlots i).apex.family.kan Y.family.kan :=
  SignatureNativeExteriorRoofCompletion.right_preserves arity cell
    (replacement arity cell diagram rank bounded smallArity smallSlots i)

section Composition

variable {k : diagram.Node} (next : diagram.Edge j k)

private theorem sameComposite
    {lastEdge : (category arity cell X Y).Hom (roofAt arity cell diagram i) (roofAt arity cell diagram k)}
    (f : Move arity cell (replacement arity cell diagram rank bounded smallArity smallSlots i)
      (replacement arity cell diagram rank bounded smallArity smallSlots k) lastEdge)
    (original :
      lastEdge = (category arity cell X Y).thenDo (diagram.arrow edge) (diagram.arrow next))
    (same : f.value =
      ((rawMove arity cell diagram rank bounded smallArity smallSlots edge).value).thenMap
        ((rawMove arity cell diagram rank bounded smallArity smallSlots next).value)) :
    SignatureNativeExteriorRoofCompletion.map arity cell
      (replacement arity cell diagram rank bounded smallArity smallSlots i)
      (replacement arity cell diagram rank bounded smallArity smallSlots k) lastEdge f =
      (category arity cell X Y).thenDo
        (map arity cell diagram rank bounded smallArity smallSlots edge)
        (map arity cell diagram rank bounded smallArity smallSlots next) := by
  cases original
  exact SignatureNativeExteriorRoofCompletion.map_comp arity cell
    (replacement arity cell diagram rank bounded smallArity smallSlots i)
    (replacement arity cell diagram rank bounded smallArity smallSlots j)
    (replacement arity cell diagram rank bounded smallArity smallSlots k)
    (diagram.arrow edge) (diagram.arrow next)
    (rawMove arity cell diagram rank bounded smallArity smallSlots edge)
    (rawMove arity cell diagram rank bounded smallArity smallSlots next) f same

theorem map_comp :
    map arity cell diagram rank bounded smallArity smallSlots (diagram.compose edge next) =
      (category arity cell X Y).thenDo
        (map arity cell diagram rank bounded smallArity smallSlots edge)
        (map arity cell diagram rank bounded smallArity smallSlots next) :=
  sameComposite arity cell diagram rank bounded smallArity smallSlots edge next
    (rawMove arity cell diagram rank bounded smallArity smallSlots (diagram.compose edge next))
    (diagram.arrow_compose edge next) ((built arity cell diagram rank).comp edge next (bounded i) (bounded j) (bounded k)).symm

end Composition

/-- The actual replacement is a strict inverse diagram of named
    geometric roofs over the same two exterior objects. -/
def completedShape : BrownDiagramMatching.Shape (category arity cell X Y) where
  Node := diagram.Node
  sort := roof arity cell diagram rank bounded smallArity smallSlots
  rank := diagram.rank
  Edge := diagram.Edge
  arrow := map arity cell diagram rank bounded smallArity smallSlots
  compose := diagram.compose
  arrow_compose first next := map_comp arity cell diagram rank bounded smallArity smallSlots first next
  descends := diagram.descends

section Matching

private abbrev matchTarget (i : diagram.Node) := relativeMatching
  (built arity cell diagram rank) (Nat.le_of_lt (bounded i))

variable (i : diagram.Node)

private abbrev data := replacement arity cell diagram rank bounded smallArity smallSlots i
private abbrev decoded := (decode
  (SignatureNativeExteriorRoofCompletion.projection arity cell (data arity cell diagram rank bounded smallArity smallSlots i))
  (data arity cell diagram rank bounded smallArity smallSlots i).small).value

/-- The literal relative matching map on the reified apex, read into
    the original shared profile and all predecessor displays. -/
def matchingMap :
    Map (roof arity cell diagram rank bounded smallArity smallSlots i).apex.total
      (matchTarget arity cell diagram rank bounded i) :=
  (decoded arity cell diagram rank bounded smallArity smallSlots i).thenMap
    (actualMatching (built arity cell diagram rank) i (bounded i))

def matchingKan : Kan Cofibrations.original (matchingMap arity cell diagram rank bounded smallArity smallSlots i) := by
  let source := data arity cell diagram rank bounded smallArity smallSlots i
  let over := SignatureNativeExteriorRoofCompletion.projection arity cell source
  let chart := SignatureNativeSmallKanDisplay.iso over source.small
  have exactMap : chart.over (matchingMap arity cell diagram rank bounded smallArity smallSlots i) =
      actualMatching (built arity cell diagram rank) i (bounded i) :=
    congrArg (fun map => map.thenMap (actualMatching (built arity cell diagram rank) i (bounded i)))
      (encode_decode over source.small)
  exact chart.readKan _ (exactMap.symm ▸ buildMatchingKan
    (base := requests arity cell X Y) freeRelative rank i (bounded i))

theorem matching_exterior {d : Nat} (point : (roof arity cell diagram rank bounded smallArity smallSlots i).apex.total.At d) :
    ((matchingMap arity cell diagram rank bounded smallArity smallSlots i).apply point).val.1 =
      (request arity cell (roof arity cell diagram rank bounded smallArity smallSlots i)).apply point :=
  let entry := data arity cell diagram rank bounded smallArity smallSlots i
  SignatureNativeRoofExteriorProfiles.profile_ext arity cell
    ((decode (SignatureNativeExteriorRoofCompletion.projection arity cell entry) entry.small).over point) rfl rfl

theorem matching_branch {j : diagram.Node} (edge : diagram.Edge i j)
    {d : Nat} (point : (roof arity cell diagram rank bounded smallArity smallSlots i).apex.total.At d) :
    ((matchingMap arity cell diagram rank bounded smallArity smallSlots i).apply point).val.2.val edge =
      (decoded arity cell diagram rank bounded smallArity smallSlots j).apply
        ((map arity cell diagram rank bounded smallArity smallSlots edge).value.value.apply point) :=
  (congrArg (fun map => map.apply
    ((rawMove arity cell diagram rank bounded smallArity smallSlots edge).value.apply
      ((decoded arity cell diagram rank bounded smallArity smallSlots i).apply point)))
    (encode_decode (SignatureNativeExteriorRoofCompletion.projection arity cell
      (data arity cell diagram rank bounded smallArity smallSlots j))
      (data arity cell diagram rank bounded smallArity smallSlots j).small)).symm

section IntrinsicMatching

private abbrev completedDiagram := completedShape arity cell diagram rank bounded smallArity smallSlots
private abbrev requestsOn := requests arity cell X Y
private abbrev geometricTarget :=
  (BrownDiagramMatching.matchingMap (completedDiagram arity cell diagram rank bounded smallArity smallSlots)
    (requestsOn arity cell) i).pullback
    (BrownDiagramMatching.matchingCone (completedDiagram arity cell diagram rank bounded smallArity smallSlots)
      (profiles arity cell X Y) i)

private abbrev extTarget := matchTarget arity cell diagram rank bounded i

private abbrev encoded (j : diagram.Node) := (encode
  (SignatureNativeExteriorRoofCompletion.projection arity cell (data arity cell diagram rank bounded smallArity smallSlots j))
  (data arity cell diagram rank bounded smallArity smallSlots j).small).value

private theorem encode_cancel {j : diagram.Node} {d : Nat}
    (point : (apexData arity cell diagram rank bounded j).total.At d) :
    (decoded arity cell diagram rank bounded smallArity smallSlots j).apply
      ((encoded arity cell diagram rank bounded smallArity smallSlots j).apply point) = point :=
  congrArg (fun move => move.apply point) (encode_decode (SignatureNativeExteriorRoofCompletion.projection arity cell
    (data arity cell diagram rank bounded smallArity smallSlots j))
    (data arity cell diagram rank bounded smallArity smallSlots j).small)

private theorem decode_cancel {j : diagram.Node} {d : Nat}
    (point : (roof arity cell diagram rank bounded smallArity smallSlots j).apex.total.At d) :
    (encoded arity cell diagram rank bounded smallArity smallSlots j).apply
      ((decoded arity cell diagram rank bounded smallArity smallSlots j).apply point) = point :=
  congrArg (fun move => move.apply point) (decode_encode (SignatureNativeExteriorRoofCompletion.projection arity cell
    (data arity cell diagram rank bounded smallArity smallSlots j))
    (data arity cell diagram rank bounded smallArity smallSlots j).small)

private def decodeMatching : Map (geometricTarget arity cell diagram rank bounded smallArity smallSlots i)
    (extTarget arity cell diagram rank bounded i) where
  apply {d} q := ⟨(q.val.1, ⟨fun {j} edge =>
    (decoded arity cell diagram rank bounded smallArity smallSlots j).apply (q.val.2.val edge), fun {j k} first next =>
      (encode_cancel arity cell diagram rank bounded smallArity smallSlots
        ((rawMove arity cell diagram rank bounded smallArity smallSlots next).value.apply
          ((decoded arity cell diagram rank bounded smallArity smallSlots j).apply (q.val.2.val first)))).symm.trans
       (congrArg (decoded arity cell diagram rank bounded smallArity smallSlots k).apply (q.val.2.property first next))⟩),
    funext fun slot =>
      (matching_exterior arity cell diagram rank bounded smallArity smallSlots slot.1 (q.val.2.val slot.2)).trans
        (congrArg (fun value : (BrownDiagramMatching.matching
          (completedDiagram arity cell diagram rank bounded smallArity smallSlots) (profiles arity cell X Y) i).At d =>
            value.val slot.2) q.property)⟩
  natural q sub := Subtype.ext (Prod.ext rfl (Subtype.ext (funext fun j => funext fun edge =>
    (decoded arity cell diagram rank bounded smallArity smallSlots j).natural (q.val.2.val edge) sub)))

private def encodeMatching : Map (extTarget arity cell diagram rank bounded i)
    (geometricTarget arity cell diagram rank bounded smallArity smallSlots i) where
  apply q := ⟨(q.val.1, ⟨fun {j} edge =>
    (encoded arity cell diagram rank bounded smallArity smallSlots j).apply (q.val.2.val edge), fun {_j k} first next =>
      congrArg (fun value => (encoded arity cell diagram rank bounded smallArity smallSlots k).apply
        ((rawMove arity cell diagram rank bounded smallArity smallSlots next).value.apply value))
        (encode_cancel arity cell diagram rank bounded smallArity smallSlots (q.val.2.val first)) |>.trans
      (congrArg (encoded arity cell diagram rank bounded smallArity smallSlots k).apply (q.val.2.property first next))⟩),
    Subtype.ext (funext fun j => funext fun edge =>
      ((matching_exterior arity cell diagram rank bounded smallArity smallSlots j
        ((encoded arity cell diagram rank bounded smallArity smallSlots j).apply (q.val.2.val edge))).symm.trans
        ((congrArg ((apexData arity cell diagram rank bounded j).over.apply)
          (encode_cancel arity cell diagram rank bounded smallArity smallSlots (q.val.2.val edge))).trans
          (congrFun q.property ⟨j, edge⟩))))⟩
  natural q sub := Subtype.ext (Prod.ext rfl (Subtype.ext (funext fun j => funext fun edge =>
    (encoded arity cell diagram rank bounded smallArity smallSlots j).natural (q.val.2.val edge) sub)))

private theorem read_encode {d : Nat} (point : (extTarget arity cell diagram rank bounded i).At d) :
    (decodeMatching arity cell diagram rank bounded smallArity smallSlots i).apply
      ((encodeMatching arity cell diagram rank bounded smallArity smallSlots i).apply point) = point :=
  Subtype.ext (Prod.ext rfl (Subtype.ext (funext fun _ => funext fun edge =>
    encode_cancel arity cell diagram rank bounded smallArity smallSlots (point.val.2.val edge))))

private theorem encode_read {d : Nat}
    (point : (geometricTarget arity cell diagram rank bounded smallArity smallSlots i).At d) :
    (encodeMatching arity cell diagram rank bounded smallArity smallSlots i).apply
      ((decodeMatching arity cell diagram rank bounded smallArity smallSlots i).apply point) = point :=
  Subtype.ext (Prod.ext rfl (Subtype.ext (funext fun _ => funext fun edge =>
    decode_cancel arity cell diagram rank bounded smallArity smallSlots (point.val.2.val edge))))

private abbrev intrinsic := BrownDiagramMatching.relativeMatching
  (completedDiagram arity cell diagram rank bounded smallArity smallSlots) (requestsOn arity cell) i

private def intrinsicFamily : FamilyMap (intrinsic arity cell diagram rank bounded smallArity smallSlots i)
    (matchingMap arity cell diagram rank bounded smallArity smallSlots i)
    (decodeMatching arity cell diagram rank bounded smallArity smallSlots i) where
  value := Map.identityMap _
  over point := Subtype.ext (Prod.ext
    (matching_exterior arity cell diagram rank bounded smallArity smallSlots i point)
    (Subtype.ext (funext fun _ => funext fun edge =>
      matching_branch arity cell diagram rank bounded smallArity smallSlots i edge point)))

private def intrinsicLift : (intrinsicFamily arity cell diagram rank bounded smallArity smallSlots i).Lift where
  lift _ value _ := value
  lift_parameter parameter value reads :=
    (encode_read arity cell diagram rank bounded smallArity smallSlots i _).symm.trans
      ((congrArg (encodeMatching arity cell diagram rank bounded smallArity smallSlots i).apply
        (((intrinsicFamily arity cell diagram rank bounded smallArity smallSlots i).over value).symm.trans reads)).trans
        (encode_read arity cell diagram rank bounded smallArity smallSlots i parameter))
  lift_value _ _ _ := rfl
  ext _ same := same

/-- The actual relative matching projection of the reified completed
    roof diagram, with both shared exterior targets, has chosen Kan
    composition. -/
def intrinsicKan : Kan Cofibrations.original (intrinsic arity cell diagram rank bounded smallArity smallSlots i) :=
  (intrinsicLift arity cell diagram rank bounded smallArity smallSlots i).liftKan
    (matchingKan arity cell diagram rank bounded smallArity smallSlots i)

end IntrinsicMatching

end Matching

end
end NatCubical.Glue.Sections.SignatureNativeReedyRoofCompletion

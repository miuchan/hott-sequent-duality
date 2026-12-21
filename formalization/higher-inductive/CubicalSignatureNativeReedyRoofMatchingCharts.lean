import CubicalSignatureNativeRelativeRoofRenderingMaps

namespace NatCubical.Glue.Sections.SignatureNativeReedyRoofMatchingCharts

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeRoofExteriorProfiles (category index request requests profiles profile_ext)
open SignatureNativeReedyRoofBoundaryKan (start complete)
open SignatureNativeRelativeRoofRendering (Rendering roofOf)
open SignatureNativeRelativeRoofRenderingMaps (prefixMove)
open SignatureNativeRelativeReedyReplacement (relativeMatching actualMatching freeRelative)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)}
  (shape : BrownDiagramMatching.Shape (category arity cell X Y)) (cut extra : Nat)
  (bound : ∀ i, shape.rank i < cut+extra)

local notation "Raw" => complete arity cell shape cut extra

private abbrev entry (i : shape.Node) := (Raw).entry i (bound i)

private abbrev selectRoof {i : shape.Node}
    {operation : Kan Cofibrations.original
      ((entry arity cell shape cut extra bound i).over.thenMap (index arity cell (shape.sort i)))}
    (render : Rendering arity cell (shape.sort i) (entry arity cell shape cut extra bound i).over operation
      (entry arity cell shape cut extra bound i).unit (entry arity cell shape cut extra bound i).index) :=
  roofOf arity cell (entry arity cell shape cut extra bound i).unit
    (entry arity cell shape cut extra bound i).index render

local notation "Entry" => entry arity cell shape cut extra bound
local notation "RoofOf" => selectRoof arity cell shape cut extra bound

private abbrev renderMove
    {operation : ∀ i, Kan Cofibrations.original ((Entry i).over.thenMap (index arity cell (shape.sort i)))}
    (render : ∀ i, Rendering arity cell (shape.sort i) (Entry i).over (operation i) (Entry i).unit (Entry i).index)
    {i j : shape.Node} (edge : shape.Edge i j) :=
  SignatureNativeRelativeRoofRenderingMaps.map arity cell (render i) (render j) (shape.arrow edge)
    (prefixMove arity cell Raw edge (bound i) (bound j))

local notation "ReadMove" => renderMove arity cell shape cut extra bound

/-- Exact charts for the raw completion and its actual roof arrows.
    The matching chart is independent of the chosen arity operations. -/
structure Geometry where
  operation : ∀ i, Kan Cofibrations.original ((Entry i).over.thenMap (index arity cell (shape.sort i)))
  render : ∀ i, Rendering arity cell (shape.sort i) (Entry i).over (operation i) (Entry i).unit (Entry i).index
  comp : ∀ {i j k} (first : shape.Edge i j) (next : shape.Edge j k),
    ReadMove render (shape.compose first next) =
      (category arity cell X Y).thenDo (ReadMove render first) (ReadMove render next)

variable (geometry : Geometry arity cell shape cut extra bound)

def completedShape : BrownDiagramMatching.Shape (category arity cell X Y) where
  Node := shape.Node
  sort i := RoofOf (geometry.render i)
  rank := shape.rank
  Edge := shape.Edge
  arrow := ReadMove geometry.render
  compose := shape.compose
  arrow_compose := geometry.comp
  descends := shape.descends

local notation "New" => completedShape arity cell shape cut extra bound geometry
local notation "Render" => geometry.render

private abbrev encoded (j : shape.Node) := (Render j).chart.encode.value
private abbrev decoded (j : shape.Node) := (Render j).chart.decode.value

private theorem encode_cancel {j : shape.Node} {d : Nat} (point : ((Raw).entry j (bound j)).total.At d) :
    (decoded arity cell shape cut extra bound geometry j).apply
      ((encoded arity cell shape cut extra bound geometry j).apply point) = point :=
  congrArg (fun move => move.apply point) (Render j).chart.encode_decode

private theorem decode_cancel {j : shape.Node} {d : Nat} (point : ((New).sort j).apex.total.At d) :
    (encoded arity cell shape cut extra bound geometry j).apply
      ((decoded arity cell shape cut extra bound geometry j).apply point) = point :=
  congrArg (fun move => move.apply point) (Render j).chart.decode_encode

local notation "Enc" => encoded arity cell shape cut extra bound geometry
local notation "Dec" => decoded arity cell shape cut extra bound geometry
local notation "EncCancel" => encode_cancel arity cell shape cut extra bound geometry
local notation "DecCancel" => decode_cancel arity cell shape cut extra bound geometry

private theorem preserves_request (j : shape.Node) {d : Nat} (point : ((New).sort j).apex.total.At d) :
    ((Raw).entry j (bound j)).over.apply ((Dec j).apply point) = (request arity cell ((New).sort j)).apply point :=
  profile_ext arity cell ((Render j).chart.decode.over point) rfl rfl

private theorem decode_move {j k : shape.Node} (edge : shape.Edge j k)
    {d : Nat} (point : ((New).sort j).apex.total.At d) :
    (Dec k).apply (((New).arrow edge).value.value.apply point) =
      ((Raw).move edge (bound j) (bound k)).apply ((Dec j).apply point) :=
  congrArg (fun move => move.apply point) (SignatureNativeRelativeRoofRenderingMaps.map_decode arity cell
    (Render j) (Render k) (shape.arrow edge) (prefixMove arity cell Raw edge (bound j) (bound k)))

private theorem encode_move {j k : shape.Node} (edge : shape.Edge j k)
    {d : Nat} (point : ((Raw).entry j (bound j)).total.At d) :
    ((New).arrow edge).value.value.apply ((Enc j).apply point) =
      (Enc k).apply (((Raw).move edge (bound j) (bound k)).apply point) :=
  (DecCancel (((New).arrow edge).value.value.apply ((Enc j).apply point))).symm.trans
    (congrArg (Enc k).apply ((decode_move arity cell shape cut extra bound geometry edge ((Enc j).apply point)).trans
        (congrArg ((Raw).move edge (bound j) (bound k)).apply (EncCancel point))))

variable (i : shape.Node)

private abbrev GeometricTarget :=
  (BrownDiagramMatching.matchingMap New (requests arity cell X Y) i).pullback
    (BrownDiagramMatching.matchingCone New (profiles arity cell X Y) i)

private abbrev RawTarget := relativeMatching Raw (Nat.le_of_lt (bound i))

private def decodeTarget : Map
    (GeometricTarget arity cell shape cut extra bound geometry i)
    (RawTarget arity cell shape cut extra bound i) where
  apply {d} point := ⟨(point.val.1,
    ⟨fun edge => (Dec _).apply (point.val.2.val edge), fun {_ k} first next =>
      (decode_move arity cell shape cut extra bound geometry
        next (point.val.2.val first)).symm.trans (congrArg (Dec k).apply (point.val.2.property first next))⟩),
    funext fun slot => (preserves_request arity cell shape cut extra bound geometry slot.1 (point.val.2.val slot.2)).trans
      (congrArg (fun values : (BrownDiagramMatching.matching New (profiles arity cell X Y) i).At d => values.val slot.2) point.property)⟩
  natural point sub := Subtype.ext (Prod.ext rfl (Subtype.ext (funext fun j => funext fun edge =>
    (Dec j).natural (point.val.2.val edge) sub)))

private def encodeTarget : Map (RawTarget arity cell shape cut extra bound i)
    (GeometricTarget arity cell shape cut extra bound geometry i) where
  apply point := ⟨(point.val.1,
    ⟨fun edge => (Enc _).apply (point.val.2.val edge), fun {_ k} first next =>
      (encode_move arity cell shape cut extra bound geometry
        next (point.val.2.val first)).trans (congrArg (Enc k).apply (point.val.2.property first next))⟩),
    Subtype.ext (funext fun j => funext fun edge => ((preserves_request arity cell shape cut extra bound geometry j ((Enc j).apply (point.val.2.val edge))).symm.trans
      ((congrArg ((Raw).entry j (bound j)).over.apply (EncCancel (point.val.2.val edge))).trans
        (congrFun point.property ⟨j, edge⟩))))⟩
  natural point sub := Subtype.ext (Prod.ext rfl (Subtype.ext (funext fun j => funext fun edge =>
    (Enc j).natural (point.val.2.val edge) sub)))

private def targetChart : Iso
    (GeometricTarget arity cell shape cut extra bound geometry i)
    (RawTarget arity cell shape cut extra bound i) where
  forward := decodeTarget arity cell shape cut extra bound geometry i
  backward := encodeTarget arity cell shape cut extra bound geometry i
  backward_forward point := Subtype.ext (Prod.ext rfl (Subtype.ext (funext fun _ => funext fun edge =>
    DecCancel (point.val.2.val edge))))
  forward_backward point := Subtype.ext (Prod.ext rfl (Subtype.ext (funext fun _ => funext fun edge =>
    EncCancel (point.val.2.val edge))))

private abbrev intrinsic := BrownDiagramMatching.relativeMatching New (requests arity cell X Y) i

private def sourceChart : Iso ((New).sort i).apex.total ((Raw).entry i (bound i)).total where
  forward := Dec i
  backward := Enc i
  backward_forward := DecCancel
  forward_backward := EncCancel

private theorem compare {d : Nat} (point : ((New).sort i).apex.total.At d) :
    (actualMatching Raw i (bound i)).apply ((Dec i).apply point) =
      (targetChart arity cell shape cut extra bound geometry i).forward.apply
        ((intrinsic arity cell shape cut extra bound geometry i).apply point) :=
  Subtype.ext (Prod.ext (preserves_request arity cell shape cut extra bound geometry i point) (Subtype.ext (funext fun _ => funext fun edge =>
    (decode_move arity cell shape cut extra bound geometry edge point).symm)))

/-- The reified geometry has the actual relative matching Kan operation
    at every interior vertex, including all edges to unchanged boundary
    displays. Both matching charts leave the full exterior pair fixed. -/
def intrinsicKan (interior : cut ≤ shape.rank i) : Kan Cofibrations.original
    (intrinsic arity cell shape cut extra bound geometry i) := by
  let source := sourceChart arity cell shape cut extra bound geometry i
  let target := targetChart arity cell shape cut extra bound geometry i
  let map := intrinsic arity cell shape cut extra bound geometry i
  let raw := actualMatching Raw i (bound i)
  let compareMap : FamilyMap map raw target.forward := ⟨source.forward,
    compare arity cell shape cut extra bound geometry i⟩
  let lifts : compareMap.Lift := {
    lift _ value _ := source.backward.apply value
    lift_parameter parameter value reads := by
      have computed := compareMap.over (source.backward.apply value)
      have agrees := computed.symm.trans ((congrArg raw.apply (source.forward_backward value)).trans reads)
      exact (target.backward_forward _).symm.trans
        ((congrArg target.backward.apply agrees).trans (target.backward_forward parameter))
    lift_value _ value _ := source.forward_backward value
    ext _ equal := (source.backward_forward _).symm.trans
      ((congrArg source.backward.apply equal).trans (source.backward_forward _)) }
  exact lifts.liftKan (SignatureNativeReedyBoundaryCompletion.interiorKan freeRelative
    (start arity cell shape cut) extra i (bound i) interior)

end
end NatCubical.Glue.Sections.SignatureNativeReedyRoofMatchingCharts

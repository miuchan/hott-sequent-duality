import CubicalSignatureNativeFixedSpanMappingPaths
import CubicalSignatureNativeMappingPathUniformReflection
import CubicalSignatureNativeMarkedSpanReindexing
import SyntacticCwFHammockFunctionalReplacementComma

namespace NatCubical.Glue.Sections.SignatureNativeFixedFunctionalRoofReplacement

open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model Arrow Marked)
open SignatureNativeEndpointSpanReedyFunctor (ReedySpan category joint_commutes)
open SignatureNativeEndpointSpanReedyReplacement (endpointPair endpointProjection joint joint_coordinate)
open SignatureNativeFixedCodeLineTransport (EndpointSpan SpanMove)
open SignatureNativeDependentSortDisplays (ofDisplay sigmaIso unpack pack unpack_projection pack_unpack unpack_pack)
open SignatureNativeFixedSpanRelativeEquivalence (relativeModel family read read_id read_comp)
open SignatureNativeFixedSpanMappingPaths (joined joined_left joined_right pair_ext allWeak Functional)
open SignatureNativeUniverseMappingPaths (paired leftPoint rightPoint triples first last graph graph_first graph_last firstUniform lastKan)
open SignatureNativeMappingPathUniformReflection (fixedProfileMarked)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor Transformation)
open RoofNerves
open BrownDenominators (UniformFillers)
open CubicalMaps (Iso)
open SyntacticCwF.Hammock.FunctionalReplacementComma (full functional)

universe u

noncomputable section

variable {A : Context.{u}} {ends : Bool → Model A} {X Y : ReedySpan ends}

abbrev WeakRoof (X Y : ReedySpan ends) :=
  Cocycle (D := category ends) (allWeak ends).weak X Y

variable (roof : WeakRoof X Y)

private abbrev product := paired (family Y) (family X)

private def combined : Arrow (family roof.apex) (product (X := X) (Y := Y)) where
  value := joined (read roof.right) (read roof.left)
  over point := (congrArg (fun map => (map.apply point).1) (joined_left (read roof.right) (read roof.left))).trans
    ((read roof.right).over point)

private abbrev relative := triples (combined roof)
private abbrev shape := ofDisplay (endpointPair ends) (relative roof)
private abbrev chart := sigmaIso (endpointPair ends) (relative roof)

private def oldLeg (W : ReedySpan ends) (leg : Arrow (relative roof) (family W)) : Arrow (shape roof).total W.span.apex :=
  ⟨(chart roof).backward.thenMap (leg.value.thenMap (unpack (relativeModel W))),
    fun point => congrArg Sigma.fst (leg.over ((chart roof).backward.apply point))⟩

private theorem oldLeg_signed (W : ReedySpan ends) (leg : Arrow (relative roof) (family W)) :
    (oldLeg roof W leg).thenFamily (joint W.span) = (shape roof).projection :=
  FamilyMap.equal_of_value_eq fun point =>
    (congrArg (fun map => map.apply (leg.value.apply ((chart roof).backward.apply point)))
      (unpack_projection (relativeModel W))).trans (leg.over ((chart roof).backward.apply point))

private def rightProj (X Y : ReedySpan ends) : Arrow (product (X := X) (Y := Y)) (family X) :=
  ⟨rightPoint, fun _ => rfl⟩

private def leftProj (X Y : ReedySpan ends) : Arrow (product (X := X) (Y := Y)) (family Y) :=
  ⟨leftPoint, fun _ => rfl⟩

private def fixedCover : Arrow (relative roof) (family X) :=
  (last (combined roof)).thenFamily (rightProj X Y)

private def fixedExit : Arrow (relative roof) (family Y) :=
  (last (combined roof)).thenFamily (leftProj X Y)

private def previousUniform :
    UniformFillers (over := (oldLeg roof roof.apex (first (combined roof))).value) Cofibrations.original :=
  UniformFillers.retract {
    intoDomain := (chart roof).backward
    backDomain := (chart roof).forward
    intoBase := pack (relativeModel roof.apex)
    backBase := unpack (relativeModel roof.apex)
    intoSquare point := (pack_unpack (relativeModel roof.apex)
      ((first (combined roof)).value.apply ((chart roof).backward.apply point))).symm
    backSquare point := congrArg (fun value => (unpack (relativeModel roof.apex)).apply ((first (combined roof)).value.apply value))
      ((chart roof).backward_forward point)
    domainCancel := (chart roof).forward_backward
    baseCancel := unpack_pack (relativeModel roof.apex) } (firstUniform (combined roof))

private def span : EndpointSpan ends where
  apex := (shape roof).total
  leg side := (oldLeg roof roof.apex (first (combined roof))).thenFamily (roof.apex.span.leg side)
  cover side := Marked.thenMap ⟨previousUniform roof⟩ (roof.apex.span.cover side)

private def previous : SpanMove ends (span roof) roof.apex.span :=
  ⟨oldLeg roof roof.apex (first (combined roof)), fun _ => rfl⟩

private theorem jointRead : joint (span roof) = (shape roof).projection :=
  (joint_commutes (previous roof)).symm.trans (oldLeg_signed roof roof.apex (first (combined roof)))

/-- The functional roof keeps both original endpoint profiles through
    its first, uniform projection to the original apex. -/
def apex : ReedySpan ends where
  span := span roof
  kan := (congrArg FamilyMap.value (jointRead roof)).symm ▸ (shape roof).kan

private def toEndpoint (W : ReedySpan ends) (leg : Arrow (relative roof) (family W)) : (category ends).Hom (apex roof) W where
  value := oldLeg roof W leg
  commutes side := (congrArg (oldLeg roof W leg).thenFamily (joint_coordinate W.span side)).symm.trans
    ((congrArg (fun map => map.thenFamily (endpointProjection side)) (oldLeg_signed roof W leg)).trans
      ((congrArg (fun map => map.thenFamily (endpointProjection side)) (jointRead roof)).symm.trans
        (joint_coordinate (span roof) side)))

def cover : (category ends).Hom (apex roof) X := toEndpoint roof X (fixedCover roof)
def exit : (category ends).Hom (apex roof) Y := toEndpoint roof Y (fixedExit roof)

private def toRelative : Arrow (family (apex roof)) (relative roof) where
  value := (unpack (relativeModel (apex roof))).thenMap (chart roof).backward
  over point := (congrArg (fun map => map.value.apply ((unpack (relativeModel (apex roof))).apply point)) (jointRead roof)).symm.trans
    point.2.property

private def profileIso : Iso (family (apex roof)).family.total (relative roof).family.total where
  forward := (toRelative roof).value
  backward := (chart roof).forward.thenMap (pack (relativeModel (apex roof)))
  backward_forward point := (congrArg (pack (relativeModel (apex roof))).apply
    ((chart roof).forward_backward ((unpack (relativeModel (apex roof))).apply point))).trans (pack_unpack _ point)
  forward_backward point := (congrArg (chart roof).backward.apply
    (unpack_pack (relativeModel (apex roof)) ((chart roof).forward.apply point))).trans ((chart roof).backward_forward point)

private theorem relative_read (W : ReedySpan ends) (leg : Arrow (relative roof) (family W)) :
    read (toEndpoint roof W leg) = (toRelative roof).thenFamily leg :=
  FamilyMap.equal_of_value_eq fun point =>
    pack_unpack (relativeModel W) (leg.value.apply ((toRelative roof).value.apply point))

private theorem joint_read :
    joined (read (exit roof)) (read (cover roof)) = (toRelative roof).value.thenMap (last (combined roof)).value := by
  apply Map.equal_of_apply_eq
  intro d point
  apply pair_ext
  · exact (congrArg (fun map => map.apply point) (joined_left (read (exit roof)) (read (cover roof)))).trans
      (congrArg (fun map => map.value.apply point) (relative_read roof Y (fixedExit roof)))
  · exact (congrArg (fun map => map.apply point) (joined_right (read (exit roof)) (read (cover roof)))).trans
      (congrArg (fun map => map.value.apply point) (relative_read roof X (fixedCover roof)))

/-- The original relative path last map gives joint fibrancy at the
    actual pair of roof endpoints. -/
theorem good : Functional (cover roof) (exit roof) := by
  let iso := profileIso roof
  have read : iso.over (joined (read (exit roof)) (read (cover roof))) = (last (combined roof)).value :=
    Map.equal_of_apply_eq fun point =>
      (congrArg (fun map => map.apply (iso.backward.apply point)) (joint_read roof)).trans
        (congrArg (last (combined roof)).value.apply (iso.forward_backward point))
  exact ⟨iso.readKan _ (read.symm ▸ lastKan (combined roof))⟩

theorem cover_marked : Marked (cover roof).value := by
  let iso := profileIso roof
  have reads : iso.over (read (cover roof)).value = (fixedCover roof).value :=
    Map.equal_of_apply_eq fun point =>
      (congrArg (fun map => map.value.apply (iso.backward.apply point)) (relative_read roof X (fixedCover roof))).trans
        (congrArg (fixedCover roof).value.apply (iso.forward_backward point))
  let rightKan := SignatureNativeMarkedSpanReindexing.endpointProjectionKan
    (fun side => if side then family X else family Y) true
  exact fixedProfileMarked (cover roof) (iso.readKan _ (reads.symm ▸
    DependentSum.composedKan rightKan (lastKan (combined roof))))

private def graphMap : Arrow roof.apex.span.apex (apex roof).span.apex where
  value := (pack (relativeModel roof.apex)).thenMap ((graph (combined roof)).value.thenMap (chart roof).forward)
  over point := (congrArg Sigma.fst ((graph (combined roof)).over ((pack (relativeModel roof.apex)).apply point))).trans
    ((joint roof.apex.span).over point)

private theorem graph_previous :
    (graphMap roof).thenFamily (previous roof).value = FamilyMap.identityFamily roof.apex.span.apex.family.projection := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  let x := (pack (relativeModel roof.apex)).apply point
  exact (congrArg (fun item => (unpack (relativeModel roof.apex)).apply ((first (combined roof)).value.apply item))
    ((chart roof).backward_forward ((graph (combined roof)).value.apply x))).trans
    ((congrArg (fun map => (unpack (relativeModel roof.apex)).apply (map.value.apply x)) (graph_first (combined roof))).trans
      (unpack_pack (relativeModel roof.apex) point))

/-- The graph is the exact original constant path over the paired name. -/
def insert : (category ends).Hom roof.apex (apex roof) where
  value := graphMap roof
  commutes side := congrArg (fun move => move.thenFamily (roof.apex.span.leg side)) (graph_previous roof)

private theorem graphRead (W : ReedySpan ends) (leg : Arrow (product (X := X) (Y := Y)) (family W))
    (f : (category ends).Hom roof.apex W) (reads : (combined roof).thenFamily leg = read f) :
    (category ends).thenDo (insert roof) (toEndpoint roof W ((last (combined roof)).thenFamily leg)) = f := by
  apply SpanMove.ext ends
  apply FamilyMap.equal_of_value_eq
  intro d point
  let x := (pack (relativeModel roof.apex)).apply point
  exact (congrArg (fun item => (unpack (relativeModel W)).apply (leg.value.apply ((last (combined roof)).value.apply item)))
    ((chart roof).backward_forward ((graph (combined roof)).value.apply x))).trans
    ((congrArg (fun map => (unpack (relativeModel W)).apply (leg.value.apply (map.value.apply x)))
      (graph_last (combined roof))).trans
      ((congrArg (fun map => (unpack (relativeModel W)).apply (map.value.apply x)) reads).trans
        ((congrArg (fun map => map.apply x) (SignatureNativeFixedSpanRelativeEquivalence.read_unpacked f)).trans
          (congrArg f.value.value.apply (unpack_pack (relativeModel roof.apex) point)))))

theorem insert_cover : (category ends).thenDo (insert roof) (cover roof) = roof.left :=
  graphRead roof X (rightProj X Y) roof.left (FamilyMap.equal_of_value_eq fun point =>
    congrArg (fun map => map.apply point) (joined_right (read roof.right) (read roof.left)))

theorem insert_exit : (category ends).thenDo (insert roof) (exit roof) = roof.right :=
  graphRead roof Y (leftProj X Y) roof.right (FamilyMap.equal_of_value_eq fun point =>
    congrArg (fun map => map.apply point) (joined_left (read roof.right) (read roof.left)))

section Action

private abbrev roofs (X Y : ReedySpan ends) := Cocycle.category (D := category ends) (allWeak ends).weak X Y

variable {r s t : WeakRoof X Y} (move : (roofs X Y).Hom r s)

private theorem combined_natural : (read move.value).thenFamily (combined s) = combined r := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  apply pair_ext
  · calc
      _ = (read s.right).value.apply ((read move.value).value.apply point) :=
        congrArg (fun map => map.apply ((read move.value).value.apply point))
          (joined_left (read s.right) (read s.left))
      _ = (read r.right).value.apply point :=
        congrArg (fun map => map.value.apply point)
          ((read_comp move.value s.right).symm.trans (congrArg read move.right))
      _ = _ := (congrArg (fun map => map.apply point) (joined_left (read r.right) (read r.left))).symm
  · calc
      _ = (read s.left).value.apply ((read move.value).value.apply point) :=
        congrArg (fun map => map.apply ((read move.value).value.apply point))
          (joined_right (read s.right) (read s.left))
      _ = (read r.left).value.apply point :=
        congrArg (fun map => map.value.apply point)
          ((read_comp move.value s.left).symm.trans (congrArg read move.left))
      _ = _ := (congrArg (fun map => map.apply point) (joined_right (read r.right) (read r.left))).symm

private abbrev pathMove := SignatureNativeSourceMappingPaths.map (read move.value) (combined_natural move)

private def rawMove : Arrow (apex r).span.apex (apex s).span.apex :=
  ⟨(chart r).backward.thenMap ((pathMove move).value.thenMap (chart s).forward), fun point =>
    congrArg Sigma.fst ((pathMove move).over ((chart r).backward.apply point))⟩

private theorem rawMove_joint : (rawMove move).thenFamily (joint (span s)) = joint (span r) := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  have atNext := congrArg (fun map => map.value.apply ((rawMove move).value.apply point)) (jointRead s)
  have atFirst := congrArg (fun map => map.value.apply point) (jointRead r)
  exact atNext.trans (((pathMove move).over ((chart r).backward.apply point)).trans atFirst.symm)

/-- A strict original refinement changes only the original source
    of the relative joint path. -/
def moveApex : (category ends).Hom (apex r) (apex s) where
  value := rawMove move
  commutes side := (congrArg (rawMove move).thenFamily (joint_coordinate (span s) side)).symm.trans
    ((congrArg (fun map => map.thenFamily (endpointProjection side)) (rawMove_joint move)).trans
      (joint_coordinate (span r) side))

private theorem moveEndpoint (W : ReedySpan ends) (readout : Arrow (product (X := X) (Y := Y)) (family W)) :
    (category ends).thenDo (moveApex move) (toEndpoint s W ((last (combined s)).thenFamily readout)) =
      toEndpoint r W ((last (combined r)).thenFamily readout) := by
  apply SpanMove.ext ends
  apply FamilyMap.equal_of_value_eq
  intro d point
  let cool := fun x : (product (X := X) (Y := Y)).family.total.At d => (unpack (relativeModel W)).apply (readout.value.apply x)
  exact (congrArg (fun member => cool ((last (combined s)).value.apply member))
    ((chart s).backward_forward ((pathMove move).value.apply ((chart r).backward.apply point)))).trans
    (congrArg cool (congrArg (fun map => map.value.apply ((chart r).backward.apply point))
      (SignatureNativeSourceMappingPaths.map_last (read move.value) (combined_natural move))))

theorem move_cover : (category ends).thenDo (moveApex move) (cover s) = cover r :=
  moveEndpoint move X (rightProj X Y)

theorem move_exit : (category ends).thenDo (moveApex move) (exit s) = exit r :=
  moveEndpoint move Y (leftProj X Y)

private theorem samePathMaps {P : Context.{u}} {R S Q : Fibrant.{u+1,u} P}
    {left : Arrow R Q} {right : Arrow S Q} {a b : Arrow R S}
    (same : a = b) (before : a.thenFamily right = left) (after : b.thenFamily right = left) :
    SignatureNativeSourceMappingPaths.map a before = SignatureNativeSourceMappingPaths.map b after := by
  cases same
  rfl

private theorem pathMove_id (r : WeakRoof X Y) :
    pathMove ((roofs X Y).id r) = FamilyMap.identityFamily (relative r).family.projection :=
  (samePathMaps (read_id r.apex) _ (FamilyMap.equal_of_value_eq fun _ => rfl)).trans
    (SignatureNativeSourceMappingPaths.map_id _)

private theorem pathMove_comp (next : (roofs X Y).Hom s t) :
    (pathMove move).thenFamily (pathMove next) = pathMove ((roofs X Y).thenDo move next) := by
  let agrees := read_comp move.value next.value
  let outer : ((read move.value).thenFamily (read next.value)).thenFamily (combined t) = combined r :=
    agrees ▸ combined_natural ((roofs X Y).thenDo move next)
  exact (SignatureNativeSourceMappingPaths.map_comp (read move.value) (combined_natural move)
    (read next.value) (combined_natural next) outer).trans (samePathMaps agrees.symm outer _)

theorem move_id (r : WeakRoof X Y) : moveApex ((roofs X Y).id r) = (category ends).id (apex r) := by
  apply SpanMove.ext ends
  apply FamilyMap.equal_of_value_eq
  intro d point
  exact (congrArg (fun map => (chart r).forward.apply (map.value.apply ((chart r).backward.apply point)))
    (pathMove_id r)).trans ((chart r).forward_backward point)

theorem move_comp (next : (roofs X Y).Hom s t) :
    (category ends).thenDo (moveApex move) (moveApex next) = moveApex ((roofs X Y).thenDo move next) := by
  apply SpanMove.ext ends
  apply FamilyMap.equal_of_value_eq
  intro d point
  exact (congrArg (fun raw => (chart t).forward.apply ((pathMove next).value.apply raw))
    ((chart s).backward_forward ((pathMove move).value.apply ((chart r).backward.apply point)))).trans
    (congrArg (fun map => (chart t).forward.apply (map.value.apply ((chart r).backward.apply point))) (pathMove_comp move next))

theorem insert_natural :
    (category ends).thenDo (insert r) (moveApex move) = (category ends).thenDo move.value (insert s) := by
  apply SpanMove.ext ends
  apply FamilyMap.equal_of_value_eq
  intro d point
  let x := (pack (relativeModel r.apex)).apply point
  exact (congrArg (fun raw => (chart s).forward.apply ((pathMove move).value.apply raw))
    ((chart r).backward_forward ((graph (combined r)).value.apply x))).trans
    ((congrArg (fun map => (chart s).forward.apply (map.value.apply x))
      (SignatureNativeSourceMappingPaths.map_graph (read move.value) (combined_natural move))).trans
      (congrArg (fun raw => (chart s).forward.apply ((graph (combined s)).value.apply
        ((pack (relativeModel s.apex)).apply (move.value.value.value.apply raw)))) (unpack_pack (relativeModel r.apex) point)))

end Action

variable (X Y)

private def originalMarks (ends : Bool → Model A) : SyntacticCwF.Hammock.Marking (category ends) where
  weak := SignatureNativeReedyEndpointSpans.marks ends
  identity := (SignatureNativeReedyEndpointSpans.hypercovers ends).identities
  compose := (SignatureNativeReedyEndpointSpans.hypercovers ends).composition

private abbrev admits := functional (allWeak ends) (originalMarks ends) Functional (X := X) (Y := Y)

/-- Every original weak roof has a chosen functional replacement.
    Its whole graph and all refinement actions are strict. -/
def replace : Functor (roofs X Y) (full (admits X Y)) where
  obj roof := ⟨⟨apex roof, cover roof, exit roof, trivial⟩, cover_marked roof, good roof⟩
  map move := ⟨moveApex move, move_cover move, move_exit move⟩
  map_id roof := Cocycle.Refinement.ext (allWeak ends).weak (move_id roof)
  map_comp first next := Cocycle.Refinement.ext (allWeak ends).weak (move_comp first next).symm

def unit : Transformation (Nerve.identity (roofs X Y))
    ((replace X Y).comp (SyntacticCwF.Hammock.FunctionalReplacementComma.inclusion (admits X Y))) where
  component roof := ⟨insert roof, insert_cover roof, insert_exit roof⟩
  natural move := Cocycle.Refinement.ext (allWeak ends).weak (insert_natural move).symm

/-- Every actual fixed-profile weak arrow has a contractible functional
    reversal fibre in the original strict span category. -/
def reversalContraction (arrow : SyntacticCwF.Hammock.Reversals.WeakArrow (allWeak ends)) :
    NatCubical.Glue.Sections.SignatureCocycleNerveInitiality.Contraction
      (SyntacticCwF.Hammock.Reversals.fibre (originalMarks ends).weak Functional arrow) :=
  SyntacticCwF.Hammock.FunctionalReplacementComma.reversalContraction
    (allWeak ends) (originalMarks ends) Functional (fun _ _ => trivial) arrow (fun _ _ => trivial)
    (replace arrow.target arrow.source) (unit arrow.target arrow.source)

end
end NatCubical.Glue.Sections.SignatureNativeFixedFunctionalRoofReplacement

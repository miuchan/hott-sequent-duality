import CubicalSignatureNativeThinIndexClockSections
import CubicalSignatureNativeCompactPiPathAssembly
import CubicalSignatureNativeSetTransportProfiles

namespace NatCubical.Glue.Sections.SignatureNativeStationaryIndexClock

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape indices)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativePiClockComparison (evaluate evaluate_pre clocked lowerDrop lowerDropLift argumentClock
  SignedChoiceAgreement GraphArguments signedRequest)
open SignatureNativePiClockReindex (originalClock)
open SignatureNativeThinIndexClockSections (signedMap signed_base_read)
open SignatureNativeCompactPiPathAssembly (drop evaluate_constant)
open SignatureNativeCodeLineGeometry (cylinderMap)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownMappingPaths (constant)
open BrownDenominators (UniformFillers)
open DependentProduct (ArgumentSection matchingArgument)

universe u x y
noncomputable section
set_option maxHeartbeats 1700000

section Stationary

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier} {S : Shape P}
  (E : Endpoint S) (motion : Motions E) {X Y : C.Obj} (f : C.Hom X Y)
  (oldChoice : ArgumentSection (E.change f))
  (indexRetract : (S.change (P f).left).thenMap (S.change (P f).graph) = Map.identityMap (S.space (P f).apex))

private abbrev A := E.family (P f).apex

include indexRetract in
private theorem base_is_stationary :
    evaluate (S.motion f) = ((drop (S.space (P f).apex)).thenMap (S.change (P f).left)).thenMap (S.change f) :=
  (congrArg (fun map => evaluate (map.thenMap (S.motion f))) indexRetract).symm.trans
    ((congrArg (fun map => evaluate ((S.change (P f).left).thenMap map)) (S.motion_graph f)).trans
      (evaluate_constant ((S.change (P f).left).thenMap (S.change f))))

private abbrev Request := (E.family Y).family.projection.pullback (evaluate (S.motion f))

/-- The original argument request reads the actual left index. The full
    index path is allowed to lie at any original index. -/
def originalRequest : Map (Request E f) ((E.family Y).family.projection.pullback (S.change f)) where
  apply point := ⟨((S.change (P f).left).apply point.val.1.1, point.val.2),
    point.property.trans (congrArg (fun map => map.apply point.val.1) (base_is_stationary f indexRetract))⟩
  natural point sub := Subtype.ext (Prod.ext ((S.change (P f).left).natural point.val.1.1 sub) rfl)

private abbrev oldMember := (originalRequest E f indexRetract).thenMap oldChoice.choose
private abbrev graphMember := (oldMember E f oldChoice indexRetract).thenMap (E.change (P f).graph).value

private theorem member_base {d : Nat} (point : (Request E f).At d) :
    (A E f).family.projection.apply ((graphMember E f oldChoice indexRetract).apply point) = point.val.1.1 :=
  ((E.change (P f).graph).over ((oldMember E f oldChoice indexRetract).apply point)).trans
    ((congrArg (S.change (P f).graph).apply (oldChoice.parameter ((originalRequest E f indexRetract).apply point))).trans
      (congrArg (fun map => map.apply point.val.1.1) indexRetract))

private def liftClock : Map (Request E f) (clocked (A E f)).family.total :=
  liftMap (lowerDropLift (A E f)) ((E.family Y).family.projection.pullbackProjection (evaluate (S.motion f)))
    (graphMember E f oldChoice indexRetract) (member_base E f oldChoice indexRetract)

private theorem liftClock_base {d : Nat} (point : (Request E f).At d) :
    (clocked (A E f)).family.projection.apply ((liftClock E f oldChoice indexRetract).apply point) = point.val.1 :=
  (lowerDropLift (A E f)).lift_parameter _ _ (member_base E f oldChoice indexRetract point)

private theorem liftClock_body {d : Nat} (point : (Request E f).At d) :
    (lowerDrop (A E f)).value.apply ((liftClock E f oldChoice indexRetract).apply point) =
      (graphMember E f oldChoice indexRetract).apply point :=
  (lowerDropLift (A E f)).lift_value _ _ (member_base E f oldChoice indexRetract point)

private theorem graphMotion :
    (cylinderMap (E.change (P f).graph).value).thenMap (evaluate (motion.value f)) =
      (drop (E.family X).family.total).thenMap (E.change f).value :=
  (evaluate_pre (E.change (P f).graph).value (motion.value f)).symm.trans
    ((congrArg evaluate (motion.graph f)).trans (evaluate_constant (E.change f).value))

/-- The arity graph is split on the actual index path, so original
    argument choices extend to all clocks. No uniqueness on members. -/
def choose : ArgumentSection (originalClock E motion f) where
  choose := liftClock E f oldChoice indexRetract
  reads := Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext (liftClock_base E f oldChoice indexRetract point) (by
    let old := (oldMember E f oldChoice indexRetract).apply point
    have picture : (argumentClock (A E f)).apply ((liftClock E f oldChoice indexRetract).apply point) =
        (cylinderMap (E.change (P f).graph).value).apply (old, point.val.1.2) :=
      Prod.ext (liftClock_body E f oldChoice indexRetract point)
        (congrArg (fun value : (SignatureNativeCodeLinePullbacks.Cylinder (S.space (P f).apex)).At _ => value.2)
          (liftClock_base E f oldChoice indexRetract point))
    exact (congrArg (evaluate (motion.value f)).apply picture).trans
      ((congrArg (fun map => map.apply (old, point.val.1.2)) (graphMotion E motion f)).trans
        (oldChoice.argument ((originalRequest E f indexRetract).apply point)))))

private theorem graph_read_signed (side : Bool) :
    (E.change (P f).graph).value.thenMap (signedMap E f side).value = (E.change f).value := by
  cases side
  · let read := (E.change (P f).left).value
    have split : (E.change (P f).graph).value.thenMap read = Map.identityMap (E.family X).family.total :=
      (E.map_comp (P f).graph (P f).left).symm.trans
        ((congrArg (fun move => (E.change move).value) (P f).graph_left).trans (E.map_id X))
    exact congrArg (fun map => map.thenMap (E.change f).value) split
  · exact (E.map_comp (P f).graph (P f).right).symm.trans
      (congrArg (fun move => (E.change move).value) (P f).graph_right)

private def insertSigned (side : Bool) :
    Map (SignatureNativeThinIndexClockSections.SignedRequest E f side) (Request E f) where
  apply point := signedRequest (S.motion f) side (signed_base_read f side) point.val.1 point.val.2 point.property
  natural point sub := Subtype.ext (Prod.ext ((SignatureNativeCodeLinePullbacks.endpointMap (S.space (P f).apex) side).natural point.val.1 sub) rfl)

def chooseSigned (side : Bool) : ArgumentSection (signedMap E f side) where
  choose := (insertSigned E f side).thenMap (graphMember E f oldChoice indexRetract)
  reads := Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (member_base E f oldChoice indexRetract ((insertSigned E f side).apply point)) (by
      let original := (originalRequest E f indexRetract).apply ((insertSigned E f side).apply point)
      exact (congrArg (fun map => map.apply (oldChoice.choose.apply original)) (graph_read_signed E f side)).trans
        (oldChoice.argument original)))

theorem signed_agreement (side : Bool) :
    SignedChoiceAgreement (S.motion f) (motion.value f) (motion.projects f) side
      (signedMap E f side) (signed_base_read f side) (choose E motion f oldChoice indexRetract)
      (chooseSigned E f oldChoice indexRetract side) := by
  intro d parameter arg fits
  exact liftClock_body E f oldChoice indexRetract ((insertSigned E f side).apply ⟨(parameter, arg), fits⟩)

theorem graph_arguments :
    GraphArguments (S.motion f) (motion.value f) (motion.projects f) (E.change (P f).graph) (E.change f)
      (choose E motion f oldChoice indexRetract) oldChoice := by
  intro d parameter arg clockFits endFits
  let point : (Request E f).At d := ⟨((cylinderMap (S.change (P f).graph)).apply parameter, arg), clockFits⟩
  have split : (S.change (P f).graph).thenMap (S.change (P f).left) = Map.identityMap (S.space X) :=
    (S.change_comp (P f).graph (P f).left).symm.trans
      ((congrArg S.change (P f).graph_left).trans (S.change_id X))
  have request : (originalRequest E f indexRetract).apply point = ⟨(parameter.1, arg), endFits⟩ :=
    Subtype.ext (Prod.ext (congrArg (fun map => map.apply parameter.1) split) rfl)
  exact (liftClock_body E f oldChoice indexRetract point).trans
    (congrArg (fun p => (E.change (P f).graph).value.apply (oldChoice.choose.apply p)) request)

end Stationary

section Discrete

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeSetTransportProfiles (discrete)
open SignatureNativeUniverseMappingPaths (first pack unpack unpack_pack readTriples model_family nativeFirst)

variable {B : Context.{u}} {source : Fibrant.{u+1,u} B} {J : Type u}
  (map : FamilyMap source.family.projection (discrete B J).family.projection (Map.identityMap B))

private theorem tripleFirst_injective {d : Nat} : Function.Injective (@(first map).value.apply d) := by
  intro initial final same
  let firstName := (pack map).apply initial
  let finalName := (pack map).apply final
  have readBase (point : (SignatureNativeUniverseMappingPaths.literal map).At d) :
      point.val.2.1 = B.restrict point.val.1.1 CubeSub.weaken :=
    congrArg (fun item => item.val.2) point.property
  have readLabel (point : (SignatureNativeUniverseMappingPaths.literal map).At d) :
      point.val.2.2 = (map.value.apply point.val.1).2 :=
    congrArg (fun value : (discrete B J).family.total.At d => value.2)
      (congrArg (fun item => item.val.1) point.property)
  have whole : firstName.val.2 = finalName.val.2 :=
    Sigma.ext ((readBase firstName).trans ((congrArg (fun point => B.restrict point.1 CubeSub.weaken) same).trans
      (readBase finalName).symm))
      (heq_of_eq ((readLabel firstName).trans ((congrArg (fun point => (map.value.apply point).2) same).trans
        (readLabel finalName).symm)))
  exact (unpack_pack map initial).symm.trans
    ((congrArg (unpack map).apply (Subtype.ext (Prod.ext same whole))).trans (unpack_pack map final))

private theorem readTriples_injective {d : Nat} : Function.Injective (@(readTriples map).value.apply d) := by
  unfold readTriples
  generalize proof : model_family map = equal
  clear proof
  revert equal
  generalize SignatureNativeUniverseMappingPaths.triples map = coded
  intro equal
  cases equal
  exact fun _ _ same => same

/-- The native index path over a fixed base is determined by its actual
    lower index whenever its target display is discrete. -/
theorem discrete_index_first_injective {d : Nat} : Function.Injective (@(nativeFirst map).value.apply d) :=
  fun _ _ same => readTriples_injective map (tripleFirst_injective map same)

variable {X Y : (Prefix.native B).models.Obj} (f : (Prefix.native B).models.Hom X Y)

private theorem native_index_retract (isDiscrete : Y.index = discrete B J) :
    ((indices (Prefix.native B).paths).change ((Prefix.native B).paths f).left).thenMap
      ((indices (Prefix.native B).paths).change ((Prefix.native B).paths f).graph) =
        Map.identityMap ((indices (Prefix.native B).paths).space ((Prefix.native B).paths f).apex) := by
  let P := Prefix.native B
  let S := indices P.paths
  let path := P.paths f
  have injective {d : Nat} : Function.Injective (@(S.change path.left).apply d) := by
    let target := Y.index
    suffices aux : ∀ {target' : Fibrant.{u+1,u} B} (same : target' = discrete B J)
        (arrow : FamilyMap X.index.family.projection target'.family.projection (Map.identityMap B)),
        Function.Injective (@(nativeFirst arrow).value.apply d) from aux isDiscrete f.index
    intro target' same move
    cases same
    exact discrete_index_first_injective move
  have split : (S.change path.graph).thenMap (S.change path.left) = Map.identityMap (S.space X) :=
    (S.change_comp path.graph path.left).symm.trans
      ((congrArg S.change path.graph_left).trans (S.change_id X))
  apply Map.equal_of_apply_eq
  intro d point
  exact injective (congrArg (fun map => map.apply ((S.change path.left).apply point)) split)

/-- Any actual ordinary matching section over a native arrow with a
    discrete target index determines a natural clock section, retaining
    arbitrary earlier indices and all selected member data. -/
def chooseDiscrete (isDiscrete : Y.index = discrete B J)
    (ordinary : ArgumentSection ((native (Prefix.native B).paths).endpoint.change f)) :
    ArgumentSection (originalClock (native (Prefix.native B).paths).endpoint (native (Prefix.native B).paths).motions f) :=
  choose (native (Prefix.native B).paths).endpoint (native (Prefix.native B).paths).motions f ordinary
    (native_index_retract f isDiscrete)

theorem discrete_graph_arguments (isDiscrete : Y.index = discrete B J)
    (ordinary : ArgumentSection ((native (Prefix.native B).paths).endpoint.change f)) :
    GraphArguments ((indices (Prefix.native B).paths).motion f)
      ((native (Prefix.native B).paths).motions.value f) ((native (Prefix.native B).paths).motions.projects f)
      ((native (Prefix.native B).paths).endpoint.change ((Prefix.native B).paths f).graph)
      ((native (Prefix.native B).paths).endpoint.change f) (chooseDiscrete f isDiscrete ordinary) ordinary :=
  graph_arguments (native (Prefix.native B).paths).endpoint (native (Prefix.native B).paths).motions f ordinary
    (native_index_retract f isDiscrete)

def chooseDiscreteSigned (isDiscrete : Y.index = discrete B J)
    (ordinary : ArgumentSection ((native (Prefix.native B).paths).endpoint.change f)) (side : Bool) :
    ArgumentSection (signedMap (native (Prefix.native B).paths).endpoint f side) :=
  chooseSigned (native (Prefix.native B).paths).endpoint f ordinary (native_index_retract f isDiscrete) side

theorem discrete_signed_agreement (isDiscrete : Y.index = discrete B J)
    (ordinary : ArgumentSection ((native (Prefix.native B).paths).endpoint.change f)) (side : Bool) :
    SignedChoiceAgreement ((indices (Prefix.native B).paths).motion f)
      ((native (Prefix.native B).paths).motions.value f) ((native (Prefix.native B).paths).motions.projects f) side
      (signedMap (native (Prefix.native B).paths).endpoint f side) (signed_base_read f side)
      (chooseDiscrete f isDiscrete ordinary) (chooseDiscreteSigned f isDiscrete ordinary side) :=
  signed_agreement (native (Prefix.native B).paths).endpoint (native (Prefix.native B).paths).motions f ordinary
    (native_index_retract f isDiscrete) side

/-- Actual uniform filling on the original argument matching supplies the
    ordinary selected arguments, before any path-apex coordinates move. -/
def chooseDiscreteUniform (isDiscrete : Y.index = discrete B J)
    (fillers : UniformFillers (over := matchingArgument ((native (Prefix.native B).paths).endpoint.change f))
      Cofibrations.original) :
    ArgumentSection (originalClock (native (Prefix.native B).paths).endpoint (native (Prefix.native B).paths).motions f) :=
  chooseDiscrete f isDiscrete (ArgumentSection.ofUniform fillers)

end Discrete

namespace SeveralIndices

open ConstructorIdentityIntegration (NamedLine)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativeSetTransportProfiles (discrete)
open SignatureNativeNonSingletonEndpointUniformExample (labels)
open SignatureNativeDependentSortDisplays (ofDisplay)
open SignatureNativePiClockObstruction (noClock_of_names)
open SignatureNativePrefixPaths (Name)
open BrownMappingPaths (paths endpoint applyPaths)

private abbrev base : Context.{0} := onePoint.{1}
private abbrev prefixModel := Prefix.native base
private abbrev nativeIndex := discrete base Bool

/-- Two genuine indices and a complete Boolean vertex-table family at
    each index. The argument family has mixed cubical paths in both. -/
def model := ofDisplay nativeIndex (labels nativeIndex.family.total)

private abbrev arrow := prefixModel.models.id model
private abbrev path := prefixModel.paths arrow
private abbrev display := native prefixModel.paths

theorem nonthin_index : ¬ Subsingleton (model.index.family.total.At 0) := by
  intro thin
  exact Bool.noConfusion (congrArg (fun point : model.index.family.total.At 0 => point.2)
    (thin.elim ⟨PUnit.unit, false⟩ ⟨PUnit.unit, true⟩))

private def ordinaryLift : (display.endpoint.change arrow).Lift where
  lift _ value _ := value
  lift_parameter _ _ fits := fits
  lift_value _ value _ := congrArg (fun map => map.apply value) (display.endpoint.map_id model)
  ext := by
    intro d first next _ names
    let read (point : (display.family model).family.total.At d) :=
      congrArg (fun map : Map (display.family model).family.total (display.family model).family.total => map.apply point)
        (display.endpoint.map_id model)
    exact (read first).symm.trans (names.trans (read next))

private abbrev ordinary := ArgumentSection.ofLift ordinaryLift

def chosen : ArgumentSection (originalClock display.endpoint display.motions arrow) :=
  chooseDiscrete arrow rfl ordinary

theorem chosen_graph :
    GraphArguments ((indices prefixModel.paths).motion arrow) (display.motions.value arrow)
      (display.motions.projects arrow) (display.endpoint.change path.graph) (display.endpoint.change arrow) chosen ordinary :=
  discrete_graph_arguments arrow rfl ordinary

theorem chosen_signed (side : Bool) :
    SignedChoiceAgreement ((indices prefixModel.paths).motion arrow) (display.motions.value arrow)
      (display.motions.projects arrow) side (signedMap display.endpoint arrow side) (signed_base_read arrow side)
      chosen (chooseDiscreteSigned arrow rfl ordinary side) :=
  discrete_signed_agreement arrow rfl ordinary side

private def point (tag output : Bool) : Map base model.total.family.total :=
  ⟨fun parameter => ⟨parameter, ⟨tag, fun _ => output⟩⟩, fun _ _ => rfl⟩

private def moving (tag : Bool) : Map base (paths model.total.family.total) :=
  ⟨fun _ => ⟨PUnit.unit, ⟨tag, fun vertex => vertex 0⟩⟩, fun _ _ => rfl⟩

private abbrev nameIndex (tag : Bool) := ((point tag false).thenMap path.graph.total.value).thenMap path.apex.projection.value

private theorem nameIndex_read (tag : Bool) :
    nameIndex tag = ((point tag false).thenMap model.projection.value).thenMap path.graph.index.value :=
  Map.equal_of_apply_eq fun q => (path.graph.commutes_at ((point tag false).apply q)).symm

private theorem cap_at_index (tag : Bool) :
    (point tag false).thenMap model.projection.value = (nameIndex tag).thenMap path.left.index.value :=
  let split := congrArg (fun move : SignatureNativeDependentSorts.Arrow model model => move.index.value) path.graph_left
  ((congrArg (((point tag false).thenMap model.projection.value).thenMap) split).symm).trans
    (congrArg (fun map => map.thenMap path.left.index.value) (nameIndex_read tag).symm)

private theorem index_stationary (tag : Bool) :
    (nameIndex tag).thenMap path.indexLine =
      ((point tag false).thenMap model.projection.value).thenMap (constant model.index.family.total) :=
  (congrArg (fun map => map.thenMap path.indexLine) (nameIndex_read tag)).trans
    (congrArg ((point tag false).thenMap model.projection.value).thenMap path.index_graph)

private def constantName (tag : Bool) :
    Name (prefixModel.carrier.map arrow) (prefixModel.carrier.map path.left) path.indexLine base where
  index := nameIndex tag
  value := point tag false
  line := (point tag false).thenMap (constant model.total.family.total)
  over := cap_at_index tag
  starts := rfl
  projects := (index_stationary tag).symm

private def movingName (tag : Bool) :
    Name (prefixModel.carrier.map arrow) (prefixModel.carrier.map path.left) path.indexLine base where
  index := nameIndex tag
  value := point tag false
  line := moving tag
  over := cap_at_index tag
  starts := rfl
  projects := (index_stationary tag).symm

/-- At each original index, distinct native whole member paths above the
    same lower request prevent a Cartesian clock lift. -/
theorem chosen_not_cartesian (tag : Bool) : ¬ Nonempty ((originalClock display.endpoint display.motions arrow).Lift) :=
  noClock_of_names arrow (constantName tag) (movingName tag) rfl rfl fun same =>
    Bool.noConfusion (congrArg (fun map : Map base (paths model.total.family.total) =>
      ((endpoint model.total.family.total true).apply (map.apply (d := 0) PUnit.unit)).2.2 Fin.elim0) same)

end SeveralIndices

end
end NatCubical.Glue.Sections.SignatureNativeStationaryIndexClock

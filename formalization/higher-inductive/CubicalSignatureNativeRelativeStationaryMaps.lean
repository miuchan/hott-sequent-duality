import CubicalSignatureNativeRelativeStationaryRoof
import CubicalSignatureNativeStationaryJointPathCoherence

namespace NatCubical.Glue.Sections.SignatureNativeRelativeStationaryMaps

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Model Arrow Marked)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeRoofExteriorProfiles (category Profile index request)
open SignatureNativeRelativeRoofRendering (Rendering Chart)
open SignatureNativeRelativeRoofRenaming (rawOriginal)
open SignatureNativeRelativeRoofRenderingMaps (Move rawFamily)
open SignatureNativeRelativeStationaryRoof (sourceProject exteriorIndex pathProject pathKan)
open SignatureNativeStationaryJointPath (Total exterior action)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open SignatureNativeSmallAttachmentRoofConnector (Marks)
open OperationalHypercovers (Cocycle)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)}

structure Vertex where
  original : (category arity cell X Y).Obj
  E : Context.{u}
  Q : Context.{u}
  over : Map E Q
  profile : Map Q (Profile arity cell original)
  oldKan : Kan Cofibrations.original ((sourceProject arity cell over profile).thenMap (index arity cell original))
  profileKan : Kan Cofibrations.original (exteriorIndex arity cell profile)
  keeps : (⟨over, fun _ => rfl⟩ : FamilyMap ((sourceProject arity cell over profile).thenMap (index arity cell original))
    (exteriorIndex arity cell profile) (Map.identityMap _)).Preserves oldKan profileKan
  seed : Map original.apex.total E
  reads : seed.thenMap (sourceProject arity cell over profile) = request arity cell original
  render : Rendering arity cell original (sourceProject arity cell over profile) oldKan seed reads
  pathChart : Chart arity cell original (pathProject arity cell over profile) (pathKan arity cell over profile profileKan keeps)
  line : RelativeMapHomotopy ((rawOriginal arity cell seed).thenMap over) over
  starts : (line.atEnd false).value = rawOriginal arity cell seed
  relativeKan : Kan Cofibrations.original over

variable {arity cell}

namespace Vertex

variable (node : Vertex arity cell (X := X) (Y := Y))

abbrev input := exteriorIndex arity cell node.profile
abbrev pathName := SignatureNativeRelativeStationaryRoof.pathName arity cell node.over node.line node.starts
abbrev endName (side : Bool) := SignatureNativeRelativeStationaryRoof.endName arity cell node.over node.profile node.line side
abbrev ends (side : Bool) := SignatureNativeRelativeStationaryRoof.ends arity cell node.over node.profile node.render node.line side
abbrev common := SignatureNativeRelativeStationaryRoof.common arity cell node.over node.profile node.profileKan node.keeps
  node.render node.pathChart node.line node.starts node.relativeKan
abbrev evaluation (side : Bool) := SignatureNativeRelativeStationaryRoof.evaluation arity cell node.over node.profile
  node.profileKan node.keeps node.render node.pathChart node.line node.starts node.relativeKan side

theorem evaluation_marked (side : Bool) : Marked (attachment arity cell) (node.evaluation side).value :=
  SignatureNativeRelativeStationaryRoof.endpoint_marked arity cell node.over node.profile node.profileKan node.keeps
    node.render node.pathChart node.line node.starts node.relativeKan side

theorem evaluation_preserves (side : Bool) : (node.evaluation side).value.display.value.Preserves
    node.common.apex.family.kan (node.ends side).apex.family.kan :=
  SignatureNativeRelativeStationaryRoof.endpoint_preserves arity cell node.over node.profile node.profileKan node.keeps
    node.render node.pathChart node.line node.starts side

end Vertex

/-- A strict relative roof motion with no global Kan preservation premise. -/
structure Motion (a b : Vertex arity cell (X := X) (Y := Y)) where
  original : (category arity cell X Y).Hom a.original b.original
  raw : Move arity cell original (sourceProject arity cell a.over a.profile) (sourceProject arity cell b.over b.profile) a.seed b.seed
  indices : FamilyMap a.input b.input (arity.change original.value.old)
  along : FamilyMap a.over b.over indices.value
  reads : along.value = raw.value
  natural : ∀ {d} (point : ((attachment arity cell).total a.original.apex.old).At d),
    along.value.apply (a.line.line point) = b.line.line (((attachment arity cell).map original.value.old).value.apply point)


namespace Motion

variable {a b : Vertex arity cell (X := X) (Y := Y)} (edge : Motion a b)

private theorem ends_read (side : Bool) : (a.endName side).value.thenMap edge.raw.value =
    ((attachment arity cell).map edge.original.value.old).value.thenMap (b.endName side).value :=
  (congrArg (a.endName side).value.thenMap edge.reads.symm).trans
    (SignatureNativeStationaryJointPath.named_endpoint_natural edge.along
      ((attachment arity cell).map edge.original.value.old).value
      (rawOriginal arity cell a.seed) (rawOriginal arity cell b.seed) a.line b.line edge.natural side)

def endpoints (side : Bool) : (category arity cell X Y).Hom (a.ends side) (b.ends side) :=
  SignatureNativeRelativeRoofRenaming.map arity cell a.render (a.endName side) b.render (b.endName side) edge.original edge.raw
    (edge.ends_read side)

private abbrev physical := SignatureNativePointwiseAnchoredPath.mapFamily a.over a.input b.over b.input edge.indices edge.along

def arrow : Arrow a.common.apex b.common.apex where
  display := ⟨edge.original.value.old, a.pathChart.decode.thenFamily (edge.physical.thenFamily b.pathChart.encode)⟩
  reads := (congrArg (fun map => (a.pathName.thenMap map).thenMap ((action edge.along).thenMap b.pathChart.encode.value))
    a.pathChart.encode_decode).trans
    (congrArg (fun map => map.thenMap b.pathChart.encode.value)
      (SignatureNativeStationaryJointPath.name_natural edge.along ((attachment arity cell).map edge.original.value.old).value
        (rawOriginal arity cell a.seed) (rawOriginal arity cell b.seed) a.line b.line a.starts b.starts edge.natural))

theorem evaluation_natural (side : Bool) : edge.arrow.thenDo (b.evaluation side).value =
    (a.evaluation side).value.thenDo (edge.endpoints side).value := by
  apply Arrow.ext ((P.models.then_id _).trans (P.models.id_then _).symm)
  apply Map.equal_of_apply_eq
  intro d point
  let probe := a.pathChart.decode.value.apply point
  let after := (action edge.along).apply probe
  let evalA := exterior a.over a.input side
  let evalB := exterior b.over b.input side
  have cancelB : (edge.arrow.thenDo (b.evaluation side).value).value.apply point =
      b.render.chart.encode.value.apply (evalB.value.apply after) :=
    congrArg (fun map : Map (Total b.over) (Total b.over) => b.render.chart.encode.value.apply (evalB.value.apply (map.apply after)))
      b.pathChart.encode_decode
  have cancelA : ((a.evaluation side).value.thenDo (edge.endpoints side).value).value.apply point =
      b.render.chart.encode.value.apply (edge.raw.value.apply (evalA.value.apply probe)) :=
    congrArg (fun map : Map a.E a.E => b.render.chart.encode.value.apply (edge.raw.value.apply (map.apply (evalA.value.apply probe))))
      a.render.chart.encode_decode
  have natural := congrArg (fun map => b.render.chart.encode.value.apply (map.apply probe))
    (SignatureNativeStationaryJointPath.action_evaluate edge.along side)
  exact cancelB.trans (natural.trans ((congrArg (fun map => b.render.chart.encode.value.apply (map.apply (evalA.value.apply probe)))
    edge.reads).trans cancelA.symm))

def commonMap : (category arity cell X Y).Hom a.common b.common where
  value := edge.arrow
  left := ((SignatureNativeSmallAttachmentModels.category (attachment arity cell)).assoc edge.arrow (b.evaluation false).value (b.ends false).left).symm.trans
    ((congrArg (fun f => f.thenDo (b.ends false).left) (edge.evaluation_natural false)).trans
      (((SignatureNativeSmallAttachmentModels.category (attachment arity cell)).assoc (a.evaluation false).value
        (edge.endpoints false).value (b.ends false).left).trans (congrArg (a.evaluation false).value.thenDo (edge.endpoints false).left)))
  right := ((SignatureNativeSmallAttachmentModels.category (attachment arity cell)).assoc edge.arrow (b.evaluation false).value (b.ends false).right).symm.trans
    ((congrArg (fun f => f.thenDo (b.ends false).right) (edge.evaluation_natural false)).trans
      (((SignatureNativeSmallAttachmentModels.category (attachment arity cell)).assoc (a.evaluation false).value
        (edge.endpoints false).value (b.ends false).right).trans (congrArg (a.evaluation false).value.thenDo (edge.endpoints false).right)))

section Composites

variable {c : Vertex arity cell (X := X) (Y := Y)} (next : Motion b c) (overall : Motion a c)
  (prior : overall.original.value.old = P.models.thenDo edge.original.value.old next.original.value.old)
  (raw : overall.raw.value = edge.raw.value.thenMap next.raw.value)

include prior raw in
theorem endpoints_comp (side : Bool) : overall.endpoints side =
    (category arity cell X Y).thenDo (edge.endpoints side) (next.endpoints side) := by
  apply Cocycle.Refinement.ext (@Marks K P arity cell)
  apply Arrow.ext prior
  exact (congrArg (fun move => (a.render.chart.decode.value.thenMap move).thenMap c.render.chart.encode.value) raw).trans
    (congrArg (fun move : Map b.E b.E =>
      ((a.render.chart.decode.value.thenMap edge.raw.value).thenMap move).thenMap
        (next.raw.value.thenMap c.render.chart.encode.value)) b.render.chart.encode_decode).symm

include raw in
private theorem action_comp : action overall.along = (action edge.along).thenMap (action next.along) := by
  have moves : overall.along.value = (edge.along.thenFamily next.along).value :=
    overall.reads.trans (raw.trans ((congrArg (fun move => move.thenMap next.raw.value) edge.reads.symm).trans
      (congrArg edge.along.value.thenMap next.reads.symm)))
  exact (SignatureNativeStationaryJointPath.action_value_congr overall.along
    (other := edge.along.thenFamily next.along) moves).trans (SignatureNativeStationaryJointPath.action_compose edge.along next.along)

include prior raw in
/-- The common path action retains every strict composition of the
    original refinement diagram. -/
theorem common_comp : overall.commonMap = (category arity cell X Y).thenDo edge.commonMap next.commonMap := by
  apply Cocycle.Refinement.ext (@Marks K P arity cell)
  apply Arrow.ext prior
  exact (congrArg (fun move => (a.pathChart.decode.value.thenMap move).thenMap c.pathChart.encode.value)
    (edge.action_comp next overall raw)).trans (congrArg (fun map : Map (Total b.over) (Total b.over) =>
      ((a.pathChart.decode.value.thenMap (action edge.along)).thenMap map).thenMap
        ((action next.along).thenMap c.pathChart.encode.value)) b.pathChart.encode_decode).symm

end Composites

end Motion

structure Edge (a b : Vertex arity cell (X := X) (Y := Y)) where
  original : (category arity cell X Y).Hom a.original b.original
  raw : Move arity cell original (sourceProject arity cell a.over a.profile) (sourceProject arity cell b.over b.profile) a.seed b.seed
  indices : FamilyMap a.input b.input (arity.change original.value.old)
  along : FamilyMap a.over b.over indices.value
  reads : along.value = raw.value
  preserves : (rawFamily arity cell original raw).Preserves a.oldKan b.oldKan
  natural : ∀ {d} (point : ((attachment arity cell).total a.original.apex.old).At d),
    along.value.apply (a.line.line point) = b.line.line (((attachment arity cell).map original.value.old).value.apply point)

namespace Edge

variable {a b : Vertex arity cell (X := X) (Y := Y)} (edge : Edge a b)

/-- The full motion of the name and the roof is defined already for
    an arbitrary strict refinement. -/
def motion : Motion a b where
  original := edge.original
  raw := edge.raw
  indices := edge.indices
  along := edge.along
  reads := edge.reads
  natural := edge.natural

def endpoints (side : Bool) : (category arity cell X Y).Hom (a.ends side) (b.ends side) :=
  edge.motion.endpoints side

def arrow : Arrow a.common.apex b.common.apex := edge.motion.arrow

def commonMap : (category arity cell X Y).Hom a.common b.common :=
  edge.motion.commonMap

theorem evaluation_natural (side : Bool) : edge.arrow.thenDo (b.evaluation side).value =
    (a.evaluation side).value.thenDo (edge.endpoints side).value :=
  edge.motion.evaluation_natural side

theorem endpoints_preserves (side : Bool) : (edge.endpoints side).value.display.value.Preserves
    (a.ends side).apex.family.kan (b.ends side).apex.family.kan :=
  SignatureNativeRelativeRoofRenaming.map_preserves arity cell a.render (a.endName side) b.render (b.endName side)
    edge.original edge.raw (edge.motion.ends_read side) edge.preserves

theorem arrow_preserves : edge.arrow.display.value.Preserves a.common.apex.family.kan b.common.apex.family.kan := by
  have exactInput : SignatureNativePointwiseAnchoredPath.inputMove a.over a.input b.over b.input edge.indices edge.along =
      rawFamily arity cell edge.original edge.raw :=
    FamilyMap.equal_of_value_eq fun point => congrArg (fun map => map.apply point) edge.reads
  have compatible : (SignatureNativePointwiseAnchoredPath.inputMove a.over a.input b.over b.input edge.indices edge.along).Preserves
      a.oldKan b.oldKan := exactInput.symm ▸ edge.preserves
  intro d box ok
  exact (FamilyMap.Preserves.thenFamily a.pathChart.decode_preserves (FamilyMap.Preserves.thenFamily
    (SignatureNativePointwiseAnchoredPath.map_preserves a.over a.input a.oldKan a.profileKan a.keeps b.over b.input
      edge.indices edge.along b.oldKan b.profileKan b.keeps compatible) b.pathChart.encode_preserves)) box ok

section Composites

variable {c : Vertex arity cell (X := X) (Y := Y)} (next : Edge b c) (overall : Edge a c)
  (prior : overall.original.value.old = P.models.thenDo edge.original.value.old next.original.value.old)
  (raw : overall.raw.value = edge.raw.value.thenMap next.raw.value)

include prior raw in
theorem endpoints_comp (side : Bool) : overall.endpoints side =
    (category arity cell X Y).thenDo (edge.endpoints side) (next.endpoints side) :=
  edge.motion.endpoints_comp next.motion overall.motion prior raw side

include prior raw in
theorem common_comp : overall.commonMap = (category arity cell X Y).thenDo edge.commonMap next.commonMap :=
  edge.motion.common_comp next.motion overall.motion prior raw

end Composites

end Edge

end
end NatCubical.Glue.Sections.SignatureNativeRelativeStationaryMaps

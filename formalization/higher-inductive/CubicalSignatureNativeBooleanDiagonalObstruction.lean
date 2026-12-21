import CubicalSignatureNativeBooleanPathBodyGraph
import CubicalSignatureNativePiCofibrantGraph

namespace NatCubical.Glue.Sections.SignatureNativeBooleanDiagonalObstruction

open BoundSides (CubeSub Dimension)
open VertexLabelKernel (Vertex pre)
open SignatureIdentityCompiler (Context)
open SignatureNativeBooleanPathBodyGraph (tablePaths nameStationary)
open SignatureNativeBooleanProductGraph (base nativePrefix model arrow path arity display earlier apex draw)
open SignatureNativePiCofibrantGraph (Graph graphArgument ArgumentSpace)
open SignatureNativeGuardedCellFilling (faceContext inclusion)
open SignatureNativePrefixPaths (Name)
open SignatureNativePrefixSignedClockSystems (ClockCube)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)
open BrownMappingPaths (paths constant endpoint applyPaths)

noncomputable section
set_option maxHeartbeats 1600000

/-- Both exterior axes read the same generalized interval coordinate. -/
def diagonal : CubeSub 2 1 := fun _ => .literal 0 true

theorem formula_diagonal (guard : Dimension 2) :
    (Extent.formula guard).holds diagonal ↔ (Extent.formula guard).holds CubeSub.identity := by
  rw [Extent.formula_holds, Extent.formula_holds]
  suffices same : (guard.subst diagonal).erase.holds [] = (guard.subst CubeSub.identity).erase.holds [] by
    rw [same]
  induction guard with
  | bottom => rfl
  | top => rfl
  | literal i side => cases side <;> rfl
  | meet first next firstEq nextEq =>
    change ((first.subst diagonal).erase.holds [] && (next.subst diagonal).erase.holds []) =
      ((first.subst CubeSub.identity).erase.holds [] && (next.subst CubeSub.identity).erase.holds [])
    rw [firstEq, nextEq]
  | join first next firstEq nextEq =>
    change ((first.subst diagonal).erase.holds [] || (next.subst diagonal).erase.holds []) =
      ((first.subst CubeSub.identity).erase.holds [] || (next.subst CubeSub.identity).erase.holds [])
    rw [firstEq, nextEq]

/-- Original parameter faces cannot distinguish the identity probe on a
    square from its variable-only diagonal. -/
theorem face_diagonal {A : Context.{0}} (face : CofibrantParameterFace Cofibrations.original A)
    (point : A.At 2) : face.Holds (A.restrict point diagonal) ↔ face.Holds point := by
  obtain ⟨guard, presented⟩ := face.allows point
  exact (face.restriction_holds point diagonal).trans (by
    change (face.extent point).holds diagonal ↔ (face.extent point).holds CubeSub.identity
    rw [← presented]
    exact formula_diagonal guard)

private def mismatched (vertex : Vertex 2) : Bool := xor (vertex 0) (vertex 1)

private def differentVertex : Vertex 2 := fun i => decide (i.val = 1)

private def divergentBody {A : Context.{0}} (argument : A.At 2) : (tablePaths A).family.total.At 2 :=
  ⟨argument, fun vertex => (false, mismatched vertex)⟩

/-- The image of the actual stationary Boolean body paths is no original
    face as soon as an exterior square is available. -/
theorem stationaryBody_not_face {A : Context.{0}} (argument : A.At 2)
    (face : CofibrantParameterFace Cofibrations.original (tablePaths A).family.total)
    (chart : Iso (SignatureNativeNonSingletonEndpointUniformExample.labels A).family.total (faceContext face))
    (reads : chart.forward.thenMap (inclusion face) = (nameStationary (Map.identityMap A)).value) : False := by
  let off := divergentBody argument
  let on : (SignatureNativeNonSingletonEndpointUniformExample.labels A).family.total.At 1 :=
    ⟨A.restrict argument diagonal, fun _ => false⟩
  have hits : (nameStationary (Map.identityMap A)).value.apply on =
      (tablePaths A).family.total.restrict off diagonal := by
    refine Sigma.ext rfl (heq_of_eq ?_)
    funext v
    change (false, false) = (false, xor (v 0) (v 0))
    cases v 0 <;> rfl
  have after : face.Holds ((tablePaths A).family.total.restrict off diagonal) :=
    ((congrArg (fun map => map.apply on) reads).trans hits) ▸ (chart.forward.apply on).property
  let viewed : (faceContext face).At 2 := ⟨off, (face_diagonal face off).mp after⟩
  have bad : (nameStationary (Map.identityMap A)).value.apply (chart.backward.apply viewed) = off :=
    (congrArg (fun map => map.apply (chart.backward.apply viewed)) reads).symm.trans
      (congrArg Subtype.val (chart.forward_backward viewed))
  have atVertex := congrArg (fun body : (tablePaths A).family.total.At 2 => body.2 differentVertex) bad
  exact Bool.noConfusion ((congrArg Prod.fst atVertex).symm.trans (congrArg Prod.snd atVertex))

section NativeArgument

open SignatureNativeUniverseMappingPaths (model_family pack unpack unpack_pack)

private def represented {X : Context.{0}} {d : Nat} (cube : X.At d) : Map (ClockCube d) X where
  apply point := Quot.lift (fun sub => X.restrict cube sub) (fun _ _ same => X.congruent cube same) point.down
  natural probe sub := by
    rcases probe with ⟨probe⟩
    induction probe using Quot.ind with
    | mk before => exact X.compose cube before sub

private theorem represented_post {A B : Context.{0}} {d : Nat} (cube : A.At d) (map : Map A B) :
    (represented cube).thenMap map = represented (map.apply cube) := by
  apply Map.equal_of_apply_eq
  intro e point
  rcases point with ⟨point⟩
  induction point using Quot.ind with
  | mk sub => exact (map.natural cube sub).symm

private abbrev Raw := model.total.family.total
private abbrev RawApex := path.apex.total.family.total
private abbrev rawGraph := path.graph.total.value

private theorem thinIndex {d : Nat} : Subsingleton (model.index.family.total.At d) :=
  ⟨fun first next => Sigma.ext (Subsingleton.elim (α := PUnit.{2}) first.1 next.1)
    (heq_of_eq (Subsingleton.elim (α := PUnit.{1}) _ _))⟩

private theorem thinApex {d : Nat} : Subsingleton (path.apex.index.family.total.At d) := by
  change Subsingleton ((SignatureNativeUniverseMappingPaths.model arrow.index).family.family.total.At d)
  rw [model_family]
  constructor
  intro first next
  let named := pack arrow.index
  have same : named.apply first = named.apply next :=
    Subtype.ext (Prod.ext (@Subsingleton.elim _ thinIndex _ _) (@Subsingleton.elim _ thinIndex _ _))
  exact (unpack_pack arrow.index first).symm.trans
    ((congrArg (unpack arrow.index).apply same).trans (unpack_pack arrow.index next))

private def lowerCap : Raw.At 2 := ⟨PUnit.unit, fun _ => false⟩

private def badLine : (paths Raw).At 2 :=
  ⟨PUnit.unit, fun v => v 0 && mismatched (fun i => v i.succ)⟩

private def curve : Name (nativePrefix.carrier.map arrow) (nativePrefix.carrier.map path.left)
    path.indexLine (ClockCube 2) where
  index := represented (path.apex.projection.value.apply (rawGraph.apply lowerCap))
  value := represented lowerCap
  line := represented badLine
  over := Map.equal_of_apply_eq fun _ => @Subsingleton.elim _ thinIndex _ _
  starts := (represented_post badLine (endpoint Raw false)).trans
    (represented_post lowerCap arrow.total.value).symm
  projects := Map.equal_of_apply_eq fun _ => @Subsingleton.elim _ thinIndex _ _

private def generic : (ClockCube 2).At 2 := ⟨Quot.mk _ CubeSub.identity⟩
private def badArgument : RawApex.At 2 := (path.read curve).apply generic

private theorem badArgument_lower : path.left.total.value.apply badArgument = lowerCap :=
  (congrArg (fun map => map.apply generic) (path.read_left curve)).trans (Raw.identity lowerCap)

private theorem badArgument_line : path.totalLine.apply badArgument = badLine :=
  (congrArg (fun map => map.apply generic) (path.read_line curve)).trans ((paths Raw).identity badLine)

private theorem diagonal_line : (paths Raw).restrict badLine diagonal =
    (constant Raw).apply (Raw.restrict lowerCap diagonal) := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext vertex
  change (vertex 0 && xor (vertex 1) (vertex 1)) = false
  cases vertex 0 <;> cases vertex 1 <;> rfl

private theorem graph_left_at {d : Nat} (arg : Raw.At d) :
    path.left.total.value.apply (rawGraph.apply arg) = arg :=
  congrArg (fun (move : SignatureNativeDependentSorts.Arrow model model) => move.total.value.apply arg) path.graph_left

private theorem graph_line_at {d : Nat} (arg : Raw.At d) :
    path.totalLine.apply (rawGraph.apply arg) = (constant Raw).apply arg :=
  congrArg (fun map => map.apply arg) path.total_graph

private theorem badArgument_diagonal :
    RawApex.restrict badArgument diagonal = rawGraph.apply (Raw.restrict lowerCap diagonal) := by
  apply SignatureNativeDependentPathNames.ext_at arrow
  · exact @Subsingleton.elim _ thinApex _ _
  · exact (path.left.total.value.natural badArgument diagonal).trans
      ((congrArg (fun point => Raw.restrict point diagonal) badArgument_lower).trans
        (graph_left_at (Raw.restrict lowerCap diagonal)).symm)
  · exact (path.totalLine.natural badArgument diagonal).trans
      ((congrArg (fun point => (paths Raw).restrict point diagonal) badArgument_line).trans
        (diagonal_line.trans (graph_line_at (Raw.restrict lowerCap diagonal)).symm))

private theorem badArgument_off (arg : Raw.At 2) : rawGraph.apply arg ≠ badArgument := by
  intro same
  have whole : (constant Raw).apply arg = badLine :=
    (graph_line_at arg).symm.trans ((congrArg path.totalLine.apply same).trans badArgument_line)
  have reads (side : Bool) : (endpoint Raw side).apply badLine = arg :=
    (congrArg (endpoint Raw side).apply whole).symm.trans
      (congrArg (fun map => map.apply arg) (BrownMappingPaths.constant_endpoint Raw side))
  have difference := congrArg (fun point : Raw.At 2 => point.2 differentVertex)
    ((reads false).trans (reads true).symm)
  exact Bool.noConfusion difference

private abbrev DrawnBase := arity.change path.graph
private abbrev ArgSpace := ArgumentSpace (U := apex) DrawnBase

private def badRequest : ArgSpace.At 2 :=
  ⟨(model.projection.value.apply lowerCap, (display.read path.apex).backward.apply badArgument),
    @Subsingleton.elim _ thinApex _ _⟩

private theorem draw_raw {d : Nat} (arg : Raw.At d) :
    draw.value.apply ((display.read model).backward.apply arg) =
      (display.read path.apex).backward.apply (rawGraph.apply arg) :=
  congrArg (fun value => (display.read path.apex).backward.apply (rawGraph.apply value))
    ((display.read model).forward_backward arg)

private theorem badRequest_diagonal :
    (graphArgument draw).apply ((display.read model).backward.apply (Raw.restrict lowerCap diagonal)) =
      ArgSpace.restrict badRequest diagonal := by
  refine Subtype.ext (Prod.ext (@Subsingleton.elim _ thinIndex _ _) ?_)
  exact (draw_raw (Raw.restrict lowerCap diagonal)).trans
    ((congrArg (display.read path.apex).backward.apply badArgument_diagonal.symm).trans
      ((display.read path.apex).backward.natural badArgument diagonal))

private theorem badRequest_off (arg : earlier.family.total.At 2) :
    (graphArgument draw).apply arg ≠ badRequest := by
  intro same
  have known : draw.value.apply arg = (display.read path.apex).backward.apply badArgument :=
    congrArg (fun request => request.val.2) same
  have rawKnown : rawGraph.apply ((display.read model).forward.apply arg) = badArgument := by
    change (display.read path.apex).backward.apply
      (rawGraph.apply ((display.read model).forward.apply arg)) = (display.read path.apex).backward.apply badArgument at known
    exact ((display.read path.apex).forward_backward _).symm.trans
      ((congrArg (display.read path.apex).forward.apply known).trans ((display.read path.apex).forward_backward _))
  exact badArgument_off ((display.read model).forward.apply arg) rawKnown

/-- The stationary lower argument graph of the original native Boolean
    path apex has no chart by an original cofibrant face. In particular,
    the original graph-cofibrancy premise is independent of uniform body
    matching. -/
theorem nativeArgumentGraph_not_cofibrant : ¬ Nonempty (Graph draw) := by
  rintro ⟨graph⟩
  let diagonalArg := (display.read model).backward.apply (Raw.restrict lowerCap diagonal)
  have after : graph.face.Holds (ArgSpace.restrict badRequest diagonal) :=
    ((congrArg (fun map => map.apply diagonalArg) graph.reads).trans badRequest_diagonal) ▸
      (graph.chart.forward.apply diagonalArg).property
  let claimed : (faceContext graph.face).At 2 := ⟨badRequest, (face_diagonal graph.face badRequest).mp after⟩
  have impossible : (graphArgument draw).apply (graph.chart.backward.apply claimed) = badRequest :=
    (congrArg (fun map => map.apply (graph.chart.backward.apply claimed)) graph.reads).symm.trans
      (congrArg Subtype.val (graph.chart.forward_backward claimed))
  exact badRequest_off (graph.chart.backward.apply claimed) impossible

end NativeArgument

end
end NatCubical.Glue.Sections.SignatureNativeBooleanDiagonalObstruction

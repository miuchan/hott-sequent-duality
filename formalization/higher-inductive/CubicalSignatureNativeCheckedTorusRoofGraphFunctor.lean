import CubicalSignatureNativeCheckedTorusPathGraph
import CubicalSignatureNativeSmallAttachmentRoofConnector
import CubicalSignatureNativeFullGuardedJSmallness
import CubicalSignatureSelectedCocycleComparison

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusRoofGraphFunctor

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeFullGuardedJSmallness (displayedSmall)
open SignatureNativeSmallAttachmentModels (Model Arrow category)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeSmallAttachmentRoofConnector (Roof Marks refine graph_name_commutes)
open SignatureNativeCheckedTorusPathReification (apex leftLeg rightLeg rawProjection smallApex rawLeft rawRight left_marked)
open SignatureNativeCheckedTorusPathGraph (graphArrow graph_leftLeg graph_rightLeg)
open SignatureNativeSmallKanDisplay (decode encode iso)
open SignatureNativeJointMappingPathFactorization (graph)
open SignatureNativeJointPathRefinements (pathChange_graph)
open BoundSides (CubeSub)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor Transformation)
open RoofNerves

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (small : ∀ model : P.models.Obj, Small.{u} (site.input.space model))

private abbrev attached := attachment site.input Globular.{u}

variable {X Y : Model (attached site)}

private abbrev smallModel (M : Model (attached site)) :=
  displayedSmall M.family.family (small M.old)

variable (R : Roof site.input Globular.{u} (X := X) (Y := Y))

private abbrev smallPath := smallApex site R.right (smallModel site small R.apex) (smallModel site small Y)
private abbrev project := rawProjection site R.right

/-- Push a roof to the strict lower graph of its two-leg mapping path. -/
def pushed : Roof site.input Globular.{u} (X := X) (Y := Y) :=
  ⟨apex site R.left R.right R.cover (smallModel site small R.apex) (smallModel site small Y),
    leftLeg site R.left R.right R.cover (smallModel site small R.apex) (smallModel site small Y),
    rightLeg site R.left R.right R.cover (smallModel site small R.apex) (smallModel site small Y),
    left_marked site R.left R.right R.cover (smallModel site small R.apex) (smallModel site small Y)⟩

private abbrev read := (decode (project site R) (smallPath site small R)).value
private abbrev write := (encode (project site R) (smallPath site small R)).value

private abbrev read_write := @(iso (project site R) (smallPath site small R)).forward_backward

private abbrev write_read := @(iso (project site R) (smallPath site small R)).backward_forward

/-- The strict original graph retains both endpoint triangles. -/
def graphRefinement : Cocycle.Refinement (@Marks K P site.input Globular.{u}) R (pushed site small R) :=
  ⟨graphArrow site R.left R.right R.cover (smallModel site small R.apex) (smallModel site small Y),
    graph_leftLeg site R.left R.right R.cover (smallModel site small R.apex) (smallModel site small Y),
    graph_rightLeg site R.left R.right R.cover (smallModel site small R.apex) (smallModel site small Y)⟩

private abbrev physical (V : Roof site.input Globular.{u} (X := X) (Y := Y)) :=
  SignatureNativeSmallAttachmentRoofConnector.physical site.input Globular.{u} V

private def reifyMap {Z : Model (attached site)} (T : Roof site.input Globular.{u} (X := X) (Y := Z))
    (base : P.models.Hom R.apex.old T.apex.old) (value : Map (physical site R) (physical site T))
    (over : ∀ {d} (point : (physical site R).At d),
      (project site T).apply (value.apply point) = (site.input.change base).apply ((project site R).apply point))
    (names : ∀ {d} (point : ((attached site).total R.apex.old).At d),
      value.apply ((graph R.right.display.value).apply (R.apex.name.value.apply point)) =
        (graph T.right.display.value).apply (T.apex.name.value.apply (((attached site).map base).value.apply point))) :
    Arrow (pushed site small R).apex (pushed site small T).apex where
  display := ⟨base, ⟨((read site small R).thenMap value).thenMap (write site small T),
    fun point => (over ((read site small R).apply point)).trans
      (congrArg (site.input.change base).apply ((decode (project site R) (smallPath site small R)).over point))⟩⟩
  reads := by
    apply Map.equal_of_apply_eq
    intro d point
    change (write site small T).apply (value.apply ((read site small R).apply
      ((write site small R).apply ((graph R.right.display.value).apply (R.apex.name.value.apply point))))) = _
    exact congrArg (write site small T).apply
      ((congrArg value.apply (read_write site small R _)).trans (names point))

variable {R T : Roof site.input Globular.{u} (X := X) (Y := Y)}
  (edge : Cocycle.Refinement (@Marks K P site.input Globular.{u}) R T)

private abbrev raw := (refine site.input Globular.{u} R T edge).value

private theorem raw_over {d : Nat} (point : (SignatureNativeSmallAttachmentRoofConnector.physical site.input Globular.{u} R).At d) :
    (project site T).apply ((raw site edge).apply point) =
      (site.input.change edge.value.old).apply ((project site R).apply point) :=
  congrArg (fun item => item.val.2.val.2) ((refine site.input Globular.{u} R T edge).over point)

private theorem raw_names {d : Nat} (point : ((attached site).total R.apex.old).At d) :
    (raw site edge).apply ((graph R.right.display.value).apply (R.apex.name.value.apply point)) =
      (graph T.right.display.value).apply (T.apex.name.value.apply (((attached site).map edge.value.old).value.apply point)) :=
  congrArg (fun map => map.apply point.swap) (graph_name_commutes site.input Globular.{u} R T edge)

private abbrev move : Arrow (pushed site small R).apex (pushed site small T).apex :=
  reifyMap site small R T edge.value.old (raw site edge) (raw_over site edge) (raw_names site edge)

private theorem move_left :
    (move site small edge).thenDo (pushed site small T).left = (pushed site small R).left := by
  refine Arrow.ext ?_ ?_
  · exact congrArg (fun (leg : Arrow R.apex X) => leg.old) edge.left
  apply Map.equal_of_apply_eq
  intro d point
  change (rawLeft site T.left T.right).value.apply ((read site small T).apply
    ((write site small T).apply ((raw site edge).apply ((read site small R).apply point)))) = _
  exact (congrArg (rawLeft site T.left T.right).value.apply (read_write site small T _)).trans
    (congrArg (fun (map : Map R.apex.total X.total) => map.apply ((read site small R).apply point).val.1)
      (congrArg Arrow.value edge.left))

private theorem move_right :
    (move site small edge).thenDo (pushed site small T).right = (pushed site small R).right := by
  refine Arrow.ext ?_ ?_
  · exact congrArg (fun (leg : Arrow R.apex Y) => leg.old) edge.right
  apply Map.equal_of_apply_eq
  intro d point
  change (rawRight site T.right).value.apply ((read site small T).apply
    ((write site small T).apply ((raw site edge).apply ((read site small R).apply point)))) = _
  exact congrArg (rawRight site T.right).value.apply (read_write site small T _)

/-- A strict refinement of the original roofs acts on the complete
    graph apices and keeps both strict endpoint triangles. -/
def pushRefinement : Cocycle.Refinement (@Marks K P site.input Globular.{u})
    (pushed site small R) (pushed site small T) :=
  ⟨move site small edge, move_left site small edge, move_right site small edge⟩

theorem pushRefinement_old : (pushRefinement site small edge).value.old = edge.value.old := rfl

/-- The exact raw action of a graph refinement, in the two displayed charts. -/
theorem pushRefinement_value : (pushRefinement site small edge).value.value =
    ((read site small R).thenMap (refine site.input Globular.{u} R T edge).value).thenMap (write site small T) := rfl

private theorem move_id :
    move site small (Cocycle.Refinement.identity (@Marks K P site.input Globular.{u}) R) =
      Arrow.id (pushed site small R).apex := by
  refine Arrow.ext rfl ?_
  exact Map.equal_of_apply_eq (write_read site small R)

private theorem move_comp {U : Roof site.input Globular.{u} (X := X) (Y := Y)}
    (next : Cocycle.Refinement (@Marks K P site.input Globular.{u}) T U) :
    (move site small edge).thenDo (move site small next) =
      move site small (Cocycle.Refinement.compose (@Marks K P site.input Globular.{u}) edge next) := by
  refine Arrow.ext rfl ?_
  apply Map.equal_of_apply_eq
  intro d point
  change (write site small U).apply ((raw site next).apply ((read site small T).apply
    ((write site small T).apply ((raw site edge).apply ((read site small R).apply point))))) = _
  exact congrArg (fun x => (write site small U).apply ((raw site next).apply x)) (read_write site small T _)

private theorem graph_natural :
    (graphRefinement site small R).value.thenDo (pushRefinement site small edge).value =
      edge.value.thenDo (graphRefinement site small T).value := by
  refine Arrow.ext ?_ ?_
  · exact (P.models.id_then _).trans (P.models.then_id _).symm
  apply Map.equal_of_apply_eq
  intro d point
  have base : (site.input.change edge.value.old).thenMap (site.input.change T.right.old) = site.input.change R.right.old :=
    (site.input.change_comp edge.value.old T.right.old).symm.trans
      (congrArg (fun (leg : Arrow R.apex Y) => site.input.change leg.old) edge.right)
  change (write site small T).apply ((raw site edge).apply ((read site small R).apply
    ((write site small R).apply ((graph R.right.display.value).apply point)))) = _
  exact congrArg (write site small T).apply
    ((congrArg (raw site edge).apply (read_write site small R _)).trans
      (congrArg (fun map => map.apply point) (pathChange_graph base R.right.display.value T.right.display.value
        edge.value.display.value (congrArg Arrow.value edge.right))))

abbrev roofCategory (X Y : Model (attached site)) := Cocycle.category (@Marks K P site.input Globular.{u}) X Y

/-- The original graph push is functorial on all finite refinement
    diagrams, with literal identities and composition. -/
def pushFunctor (X Y : Model (attached site)) : Functor (roofCategory site X Y) (roofCategory site X Y) where
  obj := pushed site small
  map edge := pushRefinement site small edge
  map_id roof := Cocycle.Refinement.ext _ (move_id site small (R := roof))
  map_comp first next := Cocycle.Refinement.ext _ (move_comp site small first next).symm

/-- The graph comparison is natural before any fraction quotient. -/
def graphComparison (X Y : Model (attached site)) :
    Transformation (Nerve.identity (roofCategory site X Y)) (pushFunctor site small X Y) where
  component R := graphRefinement site small R
  natural edge := Cocycle.Refinement.ext _ (graph_natural site small edge).symm

section Postcomposition

variable {Z : Model (attached site)} (along : Arrow Y Z)

private abbrev post := @SignatureSelectedCocycleComparison.post (category (attached site))
  (@Marks K P site.input Globular.{u}) X Y Z along

/-- Postcompose the actual right leg and retain the marked left leg. -/
abbrev posts (roof : Roof site.input Globular.{u} (X := X) (Y := Y)) :=
  (post site along).obj roof

/-- Apply the right-hand arrow to the entire raw graph path over the same
    source, with the literal composed arity of the target leg. -/
def postRaw (roof : Roof site.input Globular.{u} (X := X) (Y := Y)) :
    Map (physical site roof) (physical site (posts site along roof)) where
  apply point := ⟨(point.val.1, along.value.apply point.val.2), Subtype.ext (Prod.ext
    ((along.value.natural point.val.2 (CubeSub.close false)).trans
      (congrArg along.value.apply (congrArg (fun endData => endData.val.1) point.property)))
    ((along.display.value.over point.val.2).trans
      ((congrArg (site.input.change along.old).apply (congrArg (fun endData => endData.val.2) point.property)).trans
        (((site.input.change along.old).natural
          ((site.input.change roof.right.old).apply (roof.apex.project.apply point.val.1)) CubeSub.weaken).symm.trans
            (congrArg (fun map => (site.input.space Z.old).restrict (map.apply (roof.apex.project.apply point.val.1))
              CubeSub.weaken) (site.input.change_comp roof.right.old along.old).symm)))))⟩
  natural point sub := Subtype.ext (Prod.ext rfl (along.value.natural point.val.2 sub.lift))

/-- The raw change takes the original graph point to the postcomposed graph point. -/
theorem postRaw_graph (roof : Roof site.input Globular.{u} (X := X) (Y := Y))
    {d : Nat} (point : roof.apex.total.At d) :
    (postRaw site along roof).apply ((graph roof.right.display.value).apply point) =
      (graph (posts site along roof).right.display.value).apply point :=
  Subtype.ext (Prod.ext rfl (along.value.natural (roof.right.value.apply point) CubeSub.weaken).symm)

private theorem postRaw_reads (roof : Roof site.input Globular.{u} (X := X) (Y := Y))
    {d : Nat} (point : ((attached site).total roof.apex.old).At d) :
    (postRaw site along roof).apply ((graph roof.right.display.value).apply (roof.apex.name.value.apply point)) =
      (graph (posts site along roof).right.display.value).apply
        (roof.apex.name.value.apply (((attached site).map (P.models.id roof.apex.old)).value.apply point)) :=
  (postRaw_graph site along roof _).trans
    (congrArg (fun value => (graph (posts site along roof).right.display.value).apply (roof.apex.name.value.apply value))
      (congrArg (fun value => value.apply point) ((attached site).map_id roof.apex.old)).symm)

private def postMove (roof : Roof site.input Globular.{u} (X := X) (Y := Y)) :
    Arrow (pushed site small roof).apex (pushed site small (posts site along roof)).apex :=
  reifyMap site small roof (posts site along roof) (P.models.id roof.apex.old) (postRaw site along roof)
    (fun point => (congrArg (fun map => map.apply ((project site roof).apply point)) (site.input.change_id roof.apex.old)).symm)
    (postRaw_reads site along roof)

private theorem postMove_left (roof : Roof site.input Globular.{u} (X := X) (Y := Y)) :
    (postMove site small along roof).thenDo (pushed site small (posts site along roof)).left =
      ((post site along).obj (pushed site small roof)).left := by
  refine Arrow.ext (P.models.id_then _) ?_
  apply Map.equal_of_apply_eq
  intro d point
  let T := posts site along roof
  change (rawLeft site T.left T.right).value.apply ((read site small T).apply
    ((write site small T).apply ((postRaw site along roof).apply ((read site small roof).apply point)))) = _
  exact congrArg (rawLeft site T.left T.right).value.apply (read_write site small T _)

private theorem postMove_right (roof : Roof site.input Globular.{u} (X := X) (Y := Y)) :
    (postMove site small along roof).thenDo (pushed site small (posts site along roof)).right =
      ((post site along).obj (pushed site small roof)).right := by
  refine Arrow.ext (P.models.id_then _) ?_
  apply Map.equal_of_apply_eq
  intro d point
  let T := posts site along roof
  let value := (read site small roof).apply point
  change (rawRight site T.right).value.apply ((read site small T).apply
    ((write site small T).apply ((postRaw site along roof).apply value))) = _
  exact (congrArg (rawRight site T.right).value.apply (read_write site small T _)).trans
    (along.value.natural value.val.2 (CubeSub.close true))

/-- Applying a forward arrow to the entire path gives a strict
    comparison of the two graph roofs, retaining both legs. -/
def postRefinement (roof : Roof site.input Globular.{u} (X := X) (Y := Y)) :
    Cocycle.Refinement (@Marks K P site.input Globular.{u})
      ((post site along).obj (pushed site small roof)) (pushed site small (posts site along roof)) :=
  ⟨postMove site small along roof, postMove_left site small along roof, postMove_right site small along roof⟩

private theorem post_natural :
    (pushRefinement site small edge).value.thenDo (postRefinement site small along T).value =
      (postRefinement site small along R).value.thenDo (pushRefinement site small ((post site along).map edge)).value := by
  refine Arrow.ext ((P.models.then_id _).trans (P.models.id_then _).symm) ?_
  apply Map.equal_of_apply_eq
  intro d point
  let R' := posts site along R
  let T' := posts site along T
  let value := (read site small R).apply point
  let next := raw site ((post site along).map edge)
  change (write site small T').apply ((postRaw site along T).apply ((read site small T).apply
    ((write site small T).apply ((raw site edge).apply value)))) =
      (write site small T').apply (next.apply ((read site small R').apply
        ((write site small R').apply ((postRaw site along R).apply value))))
  have commute : (postRaw site along T).apply ((raw site edge).apply value) =
      next.apply ((postRaw site along R).apply value) := Subtype.ext rfl
  exact (congrArg (fun x => (write site small T').apply ((postRaw site along T).apply x)) (read_write site small T _)).trans
    ((congrArg (write site small T').apply commute).trans
      (congrArg (fun x => (write site small T').apply (next.apply x)) (read_write site small R' _)).symm)

/-- Graph push compares naturally with right postcomposition on the
    entire refinement category. -/
def postComparison : Transformation ((pushFunctor site small X Y).comp (post site along))
    ((post site along).comp (pushFunctor site small X Z)) where
  component := postRefinement site small along
  natural edge := Cocycle.Refinement.ext _ (post_natural site small edge along)

/-- Postcomposition of the lower graph comparison agrees strictly
    with the graph of the postcomposed roof. -/
theorem graph_post (roof : Roof site.input Globular.{u} (X := X) (Y := Y)) :
    (roofCategory site X Z).thenDo ((post site along).map (graphRefinement site small roof))
      (postRefinement site small along roof) = graphRefinement site small (posts site along roof) := by
  apply Cocycle.Refinement.ext
  refine Arrow.ext (P.models.id_then _) ?_
  apply Map.equal_of_apply_eq
  intro d point
  let T := posts site along roof
  change (write site small T).apply ((postRaw site along roof).apply ((read site small roof).apply
    ((write site small roof).apply ((graph roof.right.display.value).apply point)))) = _
  exact congrArg (write site small T).apply ((congrArg (postRaw site along roof).apply (read_write site small roof _)).trans
    (postRaw_graph site along roof point))

end Postcomposition

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusRoofGraphFunctor

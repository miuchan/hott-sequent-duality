import CubicalSignatureNativeKanGraphRefinementDisplay
import CubicalSignatureNativeAttachmentAnchoredFactor

namespace NatCubical.Glue.Sections.SignatureNativeAttachmentAnchoredRefinements

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow category)
open SignatureNativeAttachmentAnchoredFactor (anchorFamily anchorMap intoMap initialName initial_reads anchor model anchorLeft left right into)
open SignatureNativeKanGraphRefinement (displayedFactor displayedAnchor displayedFactor_left displayedFactor_right
  displayedAnchor_left displayedAnchor_into displayedAnchor_seed displayedAnchor_id displayedFactor_id
  displayedAnchor_comp displayedFactor_comp displayedAnchor_congr displayedFactor_congr compositeBase compositeTriangle)
open SignatureNativeRelativeKanSmallness (Small)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths} {attached : Attachment arity}
  {X Y : Model attached} (f : Arrow X Y) (smallX : Small.{u} X.total) (smallY : Small.{u} Y.total)

/-- A whole anchor name with its exact original source read. This may
    be the canonical initial name or a checker-selected reselection. -/
structure Name where
  value : FamilyMap (attached.project X.old) (anchorFamily f smallX smallY).family.projection (Map.identityMap _)
  reads : value.value.thenMap (anchorMap f smallX smallY).value = X.name.value

namespace Name

/-- The original complete attachment names the constant seed. -/
def initial : Name f smallX smallY := ⟨initialName f smallX smallY, initial_reads f smallX smallY⟩

def anchorModel (chosen : Name f smallX smallY) : Model attached := anchor f smallX smallY chosen.value

def factorModel (chosen : Name f smallX smallY) : Model attached := model f smallX smallY chosen.value

end Name

variable {X' : Model attached} (g : Arrow X' Y) (smallX' : Small.{u} X'.total)
  (refines : Arrow X X') (triangle : refines.thenDo g = f)

include triangle in
private theorem base_triangle :
    (arity.change refines.old).thenMap (arity.change g.old) = arity.change f.old :=
  (arity.change_comp refines.old g.old).symm.trans (congrArg (fun arrow : Arrow X Y => arity.change arrow.old) triangle)

private abbrev factorMap :=
  displayedFactor f.display.value g.display.value refines.display.value (base_triangle f g refines triangle)
    (congrArg Arrow.value triangle) X.family.kan Y.family.kan X'.family.kan smallX smallY smallX'

private abbrev anchorAction :=
  displayedAnchor f.display.value g.display.value refines.display.value (base_triangle f g refines triangle)
    (congrArg Arrow.value triangle) X.family.kan X'.family.kan smallX smallY smallX'

variable (before : Name f smallX smallY) (after : Name g smallX' smallY)

/-- Exact compatibility for the actual whole anchor names. The original
    refinement may change every exterior parameter and need only be strict. -/
def compatible : Prop :=
  before.value.value.thenMap (anchorAction f smallX smallY g smallX' refines triangle).value =
    (attached.map refines.old).value.thenMap after.value.value

/-- The canonical initial complete names satisfy the compatibility
    for every original strict refinement. -/
theorem initial_compatible : compatible f smallX smallY g smallX' refines triangle
    (Name.initial f smallX smallY) (Name.initial g smallX' smallY) := by
  apply Map.equal_of_apply_eq
  intro d point
  have tracks := displayedAnchor_seed f.display.value g.display.value refines.display.value
    (base_triangle f g refines triangle) (congrArg Arrow.value triangle)
    X.family.kan X'.family.kan smallX smallY smallX'
  let chosen := SignatureNativeKanGraphFactorization.nativeAnchorSeed g.display.value X'.family.kan smallX' smallY
  have agrees : refines.value.apply (X.name.value.apply point) =
      X'.name.value.apply ((attached.map refines.old).value.apply point) :=
    congrArg (fun map => map.apply point) refines.reads
  exact (congrArg (fun map => map.apply (X.name.value.apply point)) tracks).trans (congrArg chosen.apply agrees)

variable (names : compatible f smallX smallY g smallX' refines triangle before after)

/-- Read the original strict refinement on the actual named anchors. -/
def anchorArrow : Arrow before.anchorModel after.anchorModel :=
  ⟨⟨refines.old, anchorAction f smallX smallY g smallX' refines triangle⟩, names⟩

/-- The same compatibility suffices for the entire preserving graph
    names, by the exact comparison of the free endpoints. -/
def factorArrow : Arrow before.factorModel after.factorModel where
  display := ⟨refines.old, factorMap f smallX smallY g smallX' refines triangle⟩
  reads :=
    (congrArg before.value.value.thenMap (displayedAnchor_into f.display.value g.display.value refines.display.value
      (base_triangle f g refines triangle) (congrArg Arrow.value triangle)
      X.family.kan Y.family.kan X'.family.kan smallX smallY smallX').symm).trans
      (congrArg (fun name => name.thenMap (intoMap g smallX' smallY).value) names)

/-- The anchor comparison lies over the exact old source refinement. -/
theorem anchor_arrow_left :
    (anchorArrow f smallX smallY g smallX' refines triangle before after names).thenDo (anchorLeft g smallX' smallY after.value after.reads) =
      (anchorLeft f smallX smallY before.value before.reads).thenDo refines :=
  Arrow.ext ((P.models.then_id _).trans (P.models.id_then _).symm)
    (displayedAnchor_left f.display.value g.display.value refines.display.value
      (base_triangle f g refines triangle) (congrArg Arrow.value triangle)
      X.family.kan X'.family.kan smallX smallY smallX')

/-- The graph comparison commutes with both strict projections. -/
theorem factor_arrow_left :
    (factorArrow f smallX smallY g smallX' refines triangle before after names).thenDo (left g smallX' smallY after.value after.reads) =
      (left f smallX smallY before.value before.reads).thenDo refines :=
  Arrow.ext ((P.models.then_id _).trans (P.models.id_then _).symm)
    (displayedFactor_left f.display.value g.display.value refines.display.value
      (base_triangle f g refines triangle) (congrArg Arrow.value triangle)
      X.family.kan Y.family.kan X'.family.kan smallX smallY smallX')

theorem factor_arrow_right :
    (factorArrow f smallX smallY g smallX' refines triangle before after names).thenDo (right g smallX' smallY after.value after.reads) =
      right f smallX smallY before.value before.reads :=
  Arrow.ext (congrArg (fun arrow : Arrow X Y => arrow.old) triangle)
    (displayedFactor_right f.display.value g.display.value refines.display.value
      (base_triangle f g refines triangle) (congrArg Arrow.value triangle)
      X.family.kan Y.family.kan X'.family.kan smallX smallY smallX')

theorem anchor_arrow_into :
    (anchorArrow f smallX smallY g smallX' refines triangle before after names).thenDo (into g smallX' smallY after.value) =
      (into f smallX smallY before.value).thenDo (factorArrow f smallX smallY g smallX' refines triangle before after names) :=
  Arrow.ext ((P.models.then_id _).trans (P.models.id_then _).symm)
    (displayedAnchor_into f.display.value g.display.value refines.display.value
      (base_triangle f g refines triangle) (congrArg Arrow.value triangle)
      X.family.kan Y.family.kan X'.family.kan smallX smallY smallX')

section Laws

private theorem anchorAction_id :
    (anchorAction f smallX smallY f smallX (Arrow.id X) ((category attached).id_then f)).value = Map.identityMap _ :=
  (displayedAnchor_congr f.display.value f.display.value (Arrow.id X).display.value
    (base_triangle f f (Arrow.id X) ((category attached).id_then f)) rfl
    X.family.kan X.family.kan smallX smallY smallX (FamilyMap.identityFamily X.project) rfl rfl
    (arity.change_id X.old) rfl).trans (displayedAnchor_id f.display.value X.family.kan smallX smallY)

private theorem factorMap_id :
    (factorMap f smallX smallY f smallX (Arrow.id X) ((category attached).id_then f)).value = Map.identityMap _ :=
  (displayedFactor_congr f.display.value f.display.value (Arrow.id X).display.value
    (base_triangle f f (Arrow.id X) ((category attached).id_then f)) rfl
    X.family.kan Y.family.kan X.family.kan smallX smallY smallX (FamilyMap.identityFamily X.project) rfl rfl
    (arity.change_id X.old) rfl).trans (displayedFactor_id f.display.value X.family.kan Y.family.kan smallX smallY)

/-- The exact-name compatibility contains every identity refinement. -/
theorem compatible_id : compatible f smallX smallY f smallX (Arrow.id X) ((category attached).id_then f) before before :=
  (congrArg before.value.value.thenMap (anchorAction_id f smallX smallY)).trans
    ((congrArg (fun map => map.thenMap before.value.value) (attached.map_id X.old)).symm)

theorem anchor_arrow_id : anchorArrow f smallX smallY f smallX (Arrow.id X) ((category attached).id_then f) before before
    (compatible_id f smallX smallY before) = Arrow.id before.anchorModel :=
  Arrow.ext rfl (anchorAction_id f smallX smallY)

theorem factor_arrow_id : factorArrow f smallX smallY f smallX (Arrow.id X) ((category attached).id_then f) before before
    (compatible_id f smallX smallY before) = Arrow.id before.factorModel :=
  Arrow.ext rfl (factorMap_id f smallX smallY)

variable {Z : Model attached} (last : Arrow Z Y) (smallZ : Small.{u} Z.total)
  (later : Arrow X' Z) (laterTriangle : later.thenDo last = g)

include triangle laterTriangle in
theorem composed_triangle : (refines.thenDo later).thenDo last = f :=
  ((category attached).assoc refines later last).trans ((congrArg refines.thenDo laterTriangle).trans triangle)

private abbrev merged := composed_triangle f g refines triangle last later laterTriangle

private theorem anchorAction_comp :
    (anchorAction f smallX smallY g smallX' refines triangle).value.thenMap
      (anchorAction g smallX' smallY last smallZ later laterTriangle).value =
    (anchorAction f smallX smallY last smallZ (refines.thenDo later) (merged f g refines triangle last later laterTriangle)).value :=
  let first := base_triangle f g refines triangle
  let next := base_triangle g last later laterTriangle
  let composed := compositeBase first next
  let exactNames := compositeTriangle (move := refines.display.value) (triangle := congrArg Arrow.value triangle)
    (later := later.display.value) (lastTriangle := congrArg Arrow.value laterTriangle)
  (displayedAnchor_comp f.display.value g.display.value refines.display.value first (congrArg Arrow.value triangle)
    X.family.kan X'.family.kan smallX smallY smallX' last.display.value later.display.value next
    (congrArg Arrow.value laterTriangle) Z.family.kan smallZ).trans
      (displayedAnchor_congr f.display.value last.display.value (refines.display.value.thenFamily later.display.value) composed exactNames
        X.family.kan Z.family.kan smallX smallY smallZ (refines.thenDo later).display.value
        (base_triangle f last (refines.thenDo later) (merged f g refines triangle last later laterTriangle))
        (congrArg Arrow.value (merged f g refines triangle last later laterTriangle))
        (arity.change_comp refines.old later.old).symm rfl)

private theorem factorMap_comp :
    (factorMap f smallX smallY g smallX' refines triangle).value.thenMap
      (factorMap g smallX' smallY last smallZ later laterTriangle).value =
    (factorMap f smallX smallY last smallZ (refines.thenDo later) (merged f g refines triangle last later laterTriangle)).value :=
  let first := base_triangle f g refines triangle
  let next := base_triangle g last later laterTriangle
  let composed := compositeBase first next
  let exactNames := compositeTriangle (move := refines.display.value) (triangle := congrArg Arrow.value triangle)
    (later := later.display.value) (lastTriangle := congrArg Arrow.value laterTriangle)
  (displayedFactor_comp f.display.value g.display.value refines.display.value first (congrArg Arrow.value triangle)
    X.family.kan Y.family.kan X'.family.kan smallX smallY smallX' last.display.value later.display.value next
    (congrArg Arrow.value laterTriangle) Z.family.kan smallZ).trans
      (displayedFactor_congr f.display.value last.display.value (refines.display.value.thenFamily later.display.value) composed exactNames
        X.family.kan Y.family.kan Z.family.kan smallX smallY smallZ (refines.thenDo later).display.value
        (base_triangle f last (refines.thenDo later) (merged f g refines triangle last later laterTriangle))
        (congrArg Arrow.value (merged f g refines triangle last later laterTriangle))
        (arity.change_comp refines.old later.old).symm rfl)

variable (lastName : Name last smallZ smallY)
  (laterNames : compatible g smallX' smallY last smallZ later laterTriangle after lastName)

include names laterNames in
/-- No additional choice is needed on a composite once the exact
    whole anchor names are respected by its two component refinements. -/
theorem compatible_comp : compatible f smallX smallY last smallZ (refines.thenDo later)
    (merged f g refines triangle last later laterTriangle) before lastName :=
  (congrArg before.value.value.thenMap (anchorAction_comp f smallX smallY g smallX' refines triangle last smallZ later laterTriangle).symm).trans
    ((congrArg (fun map => map.thenMap (anchorAction g smallX' smallY last smallZ later laterTriangle).value) names).trans
      ((congrArg (attached.map refines.old).value.thenMap laterNames).trans
        (congrArg (fun map => map.thenMap lastName.value.value) (attached.map_comp refines.old later.old)).symm))

theorem anchor_arrow_comp :
    (anchorArrow f smallX smallY g smallX' refines triangle before after names).thenDo
      (anchorArrow g smallX' smallY last smallZ later laterTriangle after lastName laterNames) =
    anchorArrow f smallX smallY last smallZ (refines.thenDo later) (merged f g refines triangle last later laterTriangle)
      before lastName (compatible_comp f smallX smallY g smallX' refines triangle before after names
        last smallZ later laterTriangle lastName laterNames) :=
  Arrow.ext rfl (anchorAction_comp f smallX smallY g smallX' refines triangle last smallZ later laterTriangle)

theorem factor_arrow_comp :
    (factorArrow f smallX smallY g smallX' refines triangle before after names).thenDo
      (factorArrow g smallX' smallY last smallZ later laterTriangle after lastName laterNames) =
    factorArrow f smallX smallY last smallZ (refines.thenDo later) (merged f g refines triangle last later laterTriangle)
      before lastName (compatible_comp f smallX smallY g smallX' refines triangle before after names
        last smallZ later laterTriangle lastName laterNames) :=
  Arrow.ext rfl (factorMap_comp f smallX smallY g smallX' refines triangle last smallZ later laterTriangle)

end Laws

end
end NatCubical.Glue.Sections.SignatureNativeAttachmentAnchoredRefinements

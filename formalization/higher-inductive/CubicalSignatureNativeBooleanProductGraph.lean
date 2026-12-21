import CubicalSignatureNativeThinIndexClockSections
import CubicalSignatureNativePiGraphExtension

namespace NatCubical.Glue.Sections.SignatureNativeBooleanProductGraph

open BoundSides (CubeSub)
open VertexLabelKernel (Vertex pre evaluate_subst)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativePrefixExpressions (indices)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativeNonSingletonEndpointUniformExample (labels)
open SignatureNativeThinIndexClockSections (signedMap signed_base_read)
open SignatureNativePiClockComparison (productMotionWithSection productMotionWithSection_signed
  productMotionWithSection_graphOn GraphArguments GraphFunctions)
open SignatureNativePiGraphExtension (extend extend_projection extend_graph)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths constant endpoint applyPaths)
open SmallDisplayedProducts (fibrant encodeMap decodeMap)
open DependentProduct (ArgumentSection compactMapWithSection compactMapWithSection_probe)

noncomputable section
set_option maxHeartbeats 1600000

section Body

variable {A D E : Context.{0}}

/-- Move the base argument of a Boolean body while retaining its own
    complete table of labels. -/
def moveBody (move : Map A D) : FamilyMap (labels A).family.projection (labels D).family.projection move where
  value := ⟨fun point => ⟨move.apply point.1, point.2⟩,
    fun point sub => Sigma.ext (move.natural point.1 sub) HEq.rfl⟩
  over _ := rfl

def moveBodyLift (move : Map A D) : (moveBody move).Lift where
  lift atArg point _ := ⟨atArg, point.2⟩
  lift_parameter _ _ _ := rfl
  lift_value _ _ fits := Sigma.ext fits.symm HEq.rfl
  ext base value := Sigma.ext base (heq_of_eq (congrArg (fun point => point.2) value))

/-- The argument makes its actual whole motion. The independent body
    table is carried constantly in the new direction. -/
def wholeBody (line : Map A (paths D)) : Map (labels A).family.total (paths (labels D).family.total) where
  apply point := ⟨line.apply point.1, fun vertex => point.2 (fun i => vertex i.succ)⟩
  natural point sub := by
    refine Sigma.ext (line.natural point.1 sub) (heq_of_eq ?_)
    funext vertex
    change point.2 (fun i => pre sub.lift vertex i.succ) = point.2 (pre sub (fun i => vertex i.succ))
    apply congrArg point.2
    funext i
    exact evaluate_subst (sub i) CubeSub.weaken vertex

theorem wholeBody_projects (line : Map A (paths D)) :
    (wholeBody line).thenMap (applyPaths (labels D).family.projection) =
      (labels A).family.projection.thenMap line := rfl

theorem wholeBody_signed (line : Map A (paths D)) (side : Bool) :
    (wholeBody line).thenMap (endpoint (labels D).family.total side) =
      (moveBody (line.thenMap (endpoint D side))).value := by
  apply Map.equal_of_apply_eq
  intro d point
  cases side <;> rfl

theorem wholeBody_graph (draw : Map E A) (line : Map A (paths D)) (finish : Map E D)
    (stationary : draw.thenMap line = finish.thenMap (constant D)) :
    (moveBody draw).value.thenMap (wholeBody line) =
      (moveBody finish).value.thenMap (constant (labels D).family.total) :=
  Map.equal_of_apply_eq fun point => Sigma.ext
    (congrArg (fun map => map.apply point.1) stationary) HEq.rfl

end Body

abbrev base : Context.{0} := onePoint.{1}
abbrev nativePrefix := Prefix.native base
abbrev model := SignatureNativePiClockObstruction.BooleanTables.model
abbrev arrow := nativePrefix.models.id model
abbrev path := nativePrefix.paths arrow
abbrev arity := indices nativePrefix.paths
abbrev display := native nativePrefix.paths
abbrev earlier := display.family model
abbrev apex := display.family path.apex
abbrev sourceBody := labels earlier.family.total
abbrev apexBody := labels apex.family.total
abbrev draw := display.endpoint.change path.graph
abbrev back := display.endpoint.change path.left
abbrev finish := display.endpoint.change arrow
abbrev finishBody := moveBody finish.value
abbrev drawBody := moveBody draw.value
abbrev backBody := moveBody back.value
abbrev lowerLine := display.motions.value arrow
abbrev bodyLine := wholeBody lowerLine
abbrev product := fibrant earlier sourceBody
abbrev apexProduct := fibrant apex apexBody

theorem back_base :
    (arity.change path.graph).thenMap (arity.change path.left) = Map.identityMap (arity.space model) :=
  (arity.change_comp path.graph path.left).symm.trans
    ((congrArg arity.change path.graph_left).trans (arity.change_id model))

theorem back_argument :
    draw.value.thenMap back.value = Map.identityMap earlier.family.total :=
  (display.endpoint.map_comp path.graph path.left).symm.trans
    ((congrArg (fun move => (display.endpoint.change move).value) path.graph_left).trans (display.endpoint.map_id model))

theorem back_body :
    drawBody.value.thenMap backBody.value = Map.identityMap sourceBody.family.total :=
  Map.equal_of_apply_eq fun point =>
    Sigma.ext (congrArg (fun map => map.apply point.1) back_argument) HEq.rfl

theorem bodyGraph :
    drawBody.value.thenMap bodyLine = finishBody.value.thenMap (constant sourceBody.family.total) :=
  wholeBody_graph draw.value lowerLine finish.value (display.motions.graph arrow)

def positiveMotion : Map apexProduct.family.total (paths product.family.total) :=
  productMotionWithSection (arity.motion arrow) lowerLine bodyLine (display.motions.projects arrow)
    (wholeBody_projects lowerLine) SignatureNativeThinIndexClockSections.BooleanTables.chosen

theorem clock_not_cartesian :
    ¬ Nonempty ((SignatureNativePiClockComparison.clockLower (arity.motion arrow) lowerLine
      (display.motions.projects arrow)).Lift) :=
  SignatureNativeThinIndexClockSections.BooleanTables.chosen_not_cartesian

abbrev comparisonAt (side : Bool) := signedMap display.endpoint arrow side
abbrev bodyAt (side : Bool) := moveBody (comparisonAt side).value

theorem lowerAt (side : Bool) :
    lowerLine.thenMap (endpoint earlier.family.total side) = (comparisonAt side).value := by
  cases side
  · exact display.motions.lower arrow
  · exact display.motions.upper arrow

theorem bodyReadsAt (side : Bool) :
    bodyLine.thenMap (endpoint sourceBody.family.total side) = (bodyAt side).value :=
  (wholeBody_signed lowerLine side).trans (congrArg (fun value => (moveBody value).value) (lowerAt side))

/-- Both actual signs are the original compact comparisons over their
    own source and target argument maps. -/
theorem positiveMotion_signed (side : Bool) :
    positiveMotion.thenMap (endpoint product.family.total side) =
      (compactMapWithSection (comparisonAt side) (bodyAt side)
        (SignatureNativeThinIndexClockSections.BooleanTables.signed side)).value :=
  productMotionWithSection_signed (arity.motion arrow) lowerLine bodyLine (display.motions.projects arrow)
    (wholeBody_projects lowerLine) side (comparisonAt side) (bodyAt side) (signed_base_read arrow side)
    (lowerAt side) (bodyReadsAt side) SignatureNativeThinIndexClockSections.BooleanTables.chosen
    (SignatureNativeThinIndexClockSections.BooleanTables.signed side)
    (SignatureNativeThinIndexClockSections.BooleanTables.chosen_signed_agreement side)

private def finishLift : finish.Lift where
  lift _ value _ := value
  lift_parameter _ _ fits := fits
  lift_value _ value _ := congrArg (fun map => map.apply value) (display.endpoint.map_id model)
  ext := by
    intro d first last _ names
    let reads (point : earlier.family.total.At d) :=
      congrArg (fun (map : Map earlier.family.total earlier.family.total) => map.apply point)
        (display.endpoint.map_id model)
    exact (reads first).symm.trans (names.trans (reads last))

abbrev finishChoice := ArgumentSection.ofLift finishLift

theorem graphArguments :
    GraphArguments (arity.motion arrow) lowerLine (display.motions.projects arrow) draw finish
      SignatureNativeThinIndexClockSections.BooleanTables.chosen finishChoice :=
  SignatureNativeThinIndexClockSections.BooleanTables.chosen_graph_arguments

/-- Pull arbitrary compact input functions back through the actual lower
    argument leg, retaining their body table at the present argument. -/
def extendProduct :
    FamilyMap product.family.projection apexProduct.family.projection (arity.change path.graph) :=
  extend back back_base backBody (moveBodyLift back.value)

theorem graphFunctions {Q : Context.{0}} (original : Map Q product.family.total) :
    GraphFunctions draw drawBody original (original.thenMap extendProduct.value) :=
  extend_graph draw back back_base backBody (moveBodyLift back.value) drawBody back_argument back_body original

/-- On the genuinely non-Cartesian clock, the extended compact function
    compares along the entire stationary graph by the original operation. -/
theorem positiveMotion_graph {Q : Context.{0}} (original : Map Q product.family.total) :
    (original.thenMap extendProduct.value).thenMap positiveMotion =
      (original.thenMap (compactMapWithSection finish finishBody finishChoice).value).thenMap
        (constant product.family.total) :=
  productMotionWithSection_graphOn (arity.motion arrow) lowerLine bodyLine (display.motions.projects arrow)
    (wholeBody_projects lowerLine) draw drawBody finish finishBody (arity.motion_graph arrow) bodyGraph
    original (original.thenMap extendProduct.value) (extend_projection back back_base backBody (moveBodyLift back.value) original)
    SignatureNativeThinIndexClockSections.BooleanTables.chosen finishChoice graphArguments (graphFunctions original)

theorem finish_product :
    (compactMapWithSection finish finishBody finishChoice).value = Map.identityMap product.family.total := by
  apply Map.equal_of_apply_eq
  intro d point
  let strict := compactMapWithSection finish finishBody finishChoice
  let moved := strict.value.apply point
  have same : moved.1 = point.1 := (strict.over point).trans
    (congrArg (fun map => map.apply point.1) (arity.change_id model))
  let encode := encodeMap earlier.family sourceBody.family
  have encoded : encode.apply moved = encode.apply point := by
    refine Sigma.ext same ?_
    apply DependentProduct.Section.dependent_ext same
    intro e sub arg movedFits earlierFits
    have fits : earlier.family.projection.apply arg =
        (arity.space model).restrict ((arity.change arrow).apply point.1) sub :=
      movedFits.trans (congrArg (fun value => (arity.space model).restrict value sub) (strict.over point))
    refine (compactMapWithSection_probe finish finishBody finishChoice point sub arg fits).trans ?_
    let original := (encode.apply point).2.apply sub arg earlierFits
    change (⟨finish.value.apply original.1, original.2⟩ : sourceBody.family.total.At e) = original
    exact Sigma.ext
      (congrArg (fun (map : Map earlier.family.total earlier.family.total) => map.apply original.1)
        (display.endpoint.map_id model)) HEq.rfl
  exact (SmallDisplayedProducts.decodeMap_encodeMap earlier.family sourceBody.family moved).symm.trans
    ((congrArg (decodeMap earlier.family sourceBody.family).apply encoded).trans
      (SmallDisplayedProducts.decodeMap_encodeMap earlier.family sourceBody.family point))

/-- The entire graph extension of every compact function has stationary
    comparison at the actual native identity. -/
theorem extendProduct_moves :
    extendProduct.value.thenMap positiveMotion = constant product.family.total :=
  (positiveMotion_graph (Map.identityMap product.family.total)).trans
    (congrArg (fun map => map.thenMap (constant product.family.total)) finish_product)

private abbrev sourceView := DependentProduct.displayed earlier.family.projection sourceBody.family.projection

private def copyTable {d : Nat} (parameter : (arity.space model).At d) :
    DependentProduct.Section earlier.family.projection sourceBody.family.projection parameter where
  apply _ argument _ := ⟨argument, ((display.read model).forward.apply argument).2⟩
  atArgument _ _ _ := rfl
  natural _ argument _ sub _ := Sigma.ext rfl (heq_of_eq
    (congrArg (fun point : model.total.family.total.At _ => point.2)
      ((display.read model).forward.natural argument sub)).symm)
  congruent _ _ _ _ := rfl

private def rawCopy : Map (arity.space model) sourceView.total where
  apply parameter := ⟨parameter, copyTable parameter⟩
  natural _ _ := Sigma.ext rfl (heq_of_eq (DependentProduct.Section.ext fun _ _ _ => rfl))

/-- A genuine compact function which copies the original argument's Boolean
    vertex table into the independent displayed body. -/
def copy : Map (arity.space model) product.family.total :=
  rawCopy.thenMap (decodeMap earlier.family sourceBody.family)

private theorem equalProbe {d e : Nat} {first next : sourceView.total.At d} (same : first = next)
    (sub : CubeSub d e) (argument : earlier.family.total.At e)
    (before : earlier.family.projection.apply argument = (arity.space model).restrict first.1 sub)
    (after : earlier.family.projection.apply argument = (arity.space model).restrict next.1 sub) :
    first.2.apply sub argument before = next.2.apply sub argument after := by
  cases same
  rfl

theorem copy_probe {d e : Nat} (parameter : (arity.space model).At d) (sub : CubeSub d e)
    (argument : earlier.family.total.At e)
    (fits : earlier.family.projection.apply argument = (arity.space model).restrict parameter sub) :
    ((encodeMap earlier.family sourceBody.family).apply (copy.apply parameter)).2.apply sub argument fits =
      ⟨argument, ((display.read model).forward.apply argument).2⟩ :=
  equalProbe (SmallDisplayedProducts.encodeMap_decodeMap earlier.family sourceBody.family (rawCopy.apply parameter))
    sub argument fits fits

/-- Read the named Boolean argument at the literal zero-dimensional slot. -/
def atLabel (side : Bool) : earlier.family.total.At 0 :=
  (display.read model).backward.apply ⟨PUnit.unit, fun _ => side⟩

def site : (arity.space model).At 0 := ⟨PUnit.unit, PUnit.unit⟩

theorem atLabel_fits (side : Bool) :
    earlier.family.projection.apply (atLabel side) = (arity.space model).restrict site CubeSub.identity := by
  rw [(arity.space model).identity site]
  exact congrArg (fun map => map.apply ⟨PUnit.unit, fun _ => side⟩) (display.backward_over model)

theorem copy_reads (side : Bool) :
    (((encodeMap earlier.family sourceBody.family).apply (copy.apply site)).2.apply CubeSub.identity
      (atLabel side) (atLabel_fits side)).2 Fin.elim0 = side :=
  (congrArg (fun point : sourceBody.family.total.At 0 => point.2 Fin.elim0)
    (copy_probe site CubeSub.identity (atLabel side) (atLabel_fits side))).trans
    (congrArg (fun point : model.total.family.total.At 0 => point.2 Fin.elim0)
      ((display.read model).forward_backward ⟨PUnit.unit, fun _ => side⟩))

/-- The actual compact input used here has different body readings on
    the two original arguments of a common degree-zero fibre. -/
theorem copy_nonconstant :
    (((encodeMap earlier.family sourceBody.family).apply (copy.apply site)).2.apply CubeSub.identity
      (atLabel false) (atLabel_fits false)).2 Fin.elim0 ≠
      (((encodeMap earlier.family sourceBody.family).apply (copy.apply site)).2.apply CubeSub.identity
      (atLabel true) (atLabel_fits true)).2 Fin.elim0 := by
  rw [copy_reads false, copy_reads true]
  decide

def copyAtApex : Map (arity.space model) apexProduct.family.total :=
  copy.thenMap extendProduct.value

/-- The actual nonconstant copy function has its original constant
    whole trajectory after comparison at the native stationary graph. -/
theorem copy_moves :
    copyAtApex.thenMap positiveMotion = copy.thenMap (constant product.family.total) :=
  congrArg copy.thenMap extendProduct_moves

theorem copy_signed (side : Bool) :
    copyAtApex.thenMap (compactMapWithSection (comparisonAt side) (bodyAt side)
      (SignatureNativeThinIndexClockSections.BooleanTables.signed side)).value = copy :=
  (congrArg (fun map => copyAtApex.thenMap map) (positiveMotion_signed side)).symm.trans
    ((congrArg (fun map => map.thenMap (endpoint product.family.total side)) copy_moves).trans
      (congrArg copy.thenMap (BrownMappingPaths.constant_endpoint product.family.total side)))

end
end NatCubical.Glue.Sections.SignatureNativeBooleanProductGraph

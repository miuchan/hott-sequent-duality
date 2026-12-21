import CubicalSignatureNativeBooleanProductGraph

namespace NatCubical.Glue.Sections.SignatureNativeBooleanPathBodyGraph

open BoundSides (CubeSub)
open VertexLabelKernel (Vertex pre evaluate_subst)
open SignatureIdentityCompiler (Context)
open SignatureNativeNonSingletonEndpointUniformExample (labels labelContraction)
open SignatureNativeBooleanProductGraph (arity arrow model path earlier apex sourceBody apexBody
  draw back finish finishBody finishChoice lowerLine product apexProduct comparisonAt extendProduct copy atLabel)
open SignatureNativePiClockComparison (productMotionWithSection productMotionWithSection_signed
  productMotionWithSection_graphOn GraphFunctions)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths constant endpoint applyPaths)
open CubicalMaps (Iso)
open BrownDenominators (UniformFillers)
open SmallDisplayedProducts (fibrant encodeMap)
open DependentProduct (ArgumentSection matchingArgument compactMapWithSection compactMapWithSection_probe)

noncomputable section
set_option maxHeartbeats 1600000

section TablePaths

/-- A Boolean table path stores both vertex slices of the actual new cube
    direction over an otherwise arbitrary argument context. -/
def tablePaths (A : Context.{0}) : Fibrant.{1,0} A :=
  (VertexLabelKernel.family (Bool × Bool)).reindex ⟨fun _ => (), fun _ _ => rfl⟩

private def slice (side : Bool) (pair : Bool × Bool) : Bool := if side then pair.2 else pair.1

private def wholeTable {d : Nat} (table : Vertex d → Bool × Bool) (vertex : Vertex (d+1)) : Bool :=
  slice (vertex 0) (table (fun i => vertex i.succ))

variable {A D E : Context.{0}}

private def slices {d : Nat} (line : Vertex (d+1) → Bool) (vertex : Vertex d) : Bool × Bool :=
  (line (Fin.cases false vertex), line (Fin.cases true vertex))

private theorem slices_whole {d : Nat} (table : Vertex d → Bool × Bool) :
    slices (wholeTable table) = table :=
  funext fun _ => Prod.ext rfl rfl

private theorem whole_slices {d : Nat} (line : Vertex (d+1) → Bool) : wholeTable (slices line) = line := by
  funext v
  have name : Fin.cases (v 0) (fun i => v i.succ) = v := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  change slice (v 0)
    (line (Fin.cases false (fun i => v i.succ)), line (Fin.cases true (fun i => v i.succ))) = line v
  rw [← name]
  generalize v 0 = head
  cases head <;> rfl

def readBody (move : Map A D) (side : Bool) :
    FamilyMap (tablePaths A).family.projection (labels D).family.projection move where
  value := ⟨fun point => ⟨move.apply point.1, fun vertex => slice side (point.2 vertex)⟩,
    fun point sub => Sigma.ext (move.natural point.1 sub) HEq.rfl⟩
  over _ := rfl

def nameStationary (move : Map A D) :
    FamilyMap (labels A).family.projection (tablePaths D).family.projection move where
  value := ⟨fun point => ⟨move.apply point.1, fun vertex => (point.2 vertex, point.2 vertex)⟩,
    fun point sub => Sigma.ext (move.natural point.1 sub) HEq.rfl⟩
  over _ := rfl

/-- Keep the genuine argument trajectory and read the whole body path
    table on the same newest cube direction. -/
def realizeBody (line : Map A (paths D)) : Map (tablePaths A).family.total (paths (labels D).family.total) where
  apply point := ⟨line.apply point.1, wholeTable point.2⟩
  natural point sub := by
    refine Sigma.ext (line.natural point.1 sub) (heq_of_eq ?_)
    funext vertex
    change wholeTable point.2 (pre sub.lift vertex) = wholeTable (fun v => point.2 (pre sub v)) vertex
    have tail : (fun i => pre sub.lift vertex i.succ) = pre sub (fun i => vertex i.succ) := by
      funext i
      exact evaluate_subst (sub i) CubeSub.weaken vertex
    unfold wholeTable
    rw [tail]
    rfl

theorem realizeBody_projects (line : Map A (paths D)) :
    (realizeBody line).thenMap (applyPaths (labels D).family.projection) =
      (tablePaths A).family.projection.thenMap line := rfl

private abbrev Requests (line : Map A (paths D)) := (applyPaths (labels D).family.projection).pullback line

private def namePath (line : Map A (paths D)) : Map (tablePaths A).family.total (Requests line) where
  apply point := ⟨(point.1, (realizeBody line).apply point), rfl⟩
  natural point sub := Subtype.ext (Prod.ext rfl ((realizeBody line).natural point sub))

private def readPathPoint (line : Map A (paths D)) {d : Nat} (request : (Requests line).At d) :
    (tablePaths A).family.total.At d :=
  ⟨request.val.1, slices request.val.2.2⟩

private theorem read_name (line : Map A (paths D)) {d : Nat} (point : (tablePaths A).family.total.At d) :
    readPathPoint line ((namePath line).apply point) = point :=
  Sigma.ext rfl (heq_of_eq (slices_whole point.2))

private theorem name_read (line : Map A (paths D)) {d : Nat} (point : (Requests line).At d) :
    (namePath line).apply (readPathPoint line point) = point :=
  Subtype.ext (Prod.ext rfl (Sigma.ext point.property.symm (heq_of_eq (whole_slices point.val.2.2))))

/-- The body genuinely is the pullback of the complete path display along
    the original argument trajectory. No cubical direction is discarded. -/
def pathBodyIso (line : Map A (paths D)) : Iso (tablePaths A).family.total (Requests line) where
  forward := namePath line
  backward := ⟨readPathPoint line, fun point sub => by
    have reads := ((namePath line).natural (readPathPoint line point) sub).symm.trans
      (congrArg (fun q => (Requests line).restrict q sub) (name_read line point))
    exact (read_name line _).symm.trans (congrArg (readPathPoint line) reads)⟩
  backward_forward := read_name line
  forward_backward := name_read line

theorem pathBodyIso_trajectory (line : Map A (paths D)) :
    (pathBodyIso line).forward.thenMap ((applyPaths (labels D).family.projection).pullbackForget line) =
      realizeBody line := rfl

theorem realizeBody_signed (line : Map A (paths D)) (side : Bool) :
    (realizeBody line).thenMap (endpoint (labels D).family.total side) =
      (readBody (line.thenMap (endpoint D side)) side).value := by
  apply Map.equal_of_apply_eq
  intro d point
  cases side <;> rfl

theorem realizeBody_stationary (drawMap : Map E A) (line : Map A (paths D)) (finishMap : Map E D)
    (stationary : drawMap.thenMap line = finishMap.thenMap (constant D)) :
    (nameStationary drawMap).value.thenMap (realizeBody line) =
      (SignatureNativeBooleanProductGraph.moveBody finishMap).value.thenMap (constant (labels D).family.total) := by
  apply Map.equal_of_apply_eq
  intro d point
  refine Sigma.ext (congrArg (fun map => map.apply point.1) stationary) (heq_of_eq ?_)
  funext v
  change slice (v 0) (point.2 (fun i => v i.succ), point.2 (fun i => v i.succ)) = point.2 (fun i => v i.succ)
  cases v 0 <;> rfl

private abbrev Match (move : Map A D) := (labels D).family.projection.pullback move

private def matchSplit (move : Map A D) (side : Bool) :
    Map (tablePaths A).family.total (labels (Match move)).family.total where
  apply point := ⟨(matchingArgument (readBody move side)).apply point, fun vertex => slice (!side) (point.2 vertex)⟩
  natural point sub := Sigma.ext ((matchingArgument (readBody move side)).natural point sub) HEq.rfl

private def matchJoin (move : Map A D) (side : Bool) :
    Map (labels (Match move)).family.total (tablePaths A).family.total where
  apply point := ⟨point.1.val.1, fun vertex =>
    if side then (point.2 vertex, point.1.val.2.2 vertex) else (point.1.val.2.2 vertex, point.2 vertex)⟩
  natural _ _ := rfl

private theorem matchJoin_split (move : Map A D) (side : Bool) {d : Nat} (point : (tablePaths A).family.total.At d) :
    (matchJoin move side).apply ((matchSplit move side).apply point) = point := by
  cases side <;> rfl

private theorem matchSplit_join (move : Map A D) (side : Bool) {d : Nat}
    (point : (labels (Match move)).family.total.At d) :
    (matchSplit move side).apply ((matchJoin move side).apply point) = point := by
  refine Sigma.ext (Subtype.ext (Prod.ext rfl (Sigma.ext point.1.property.symm (heq_of_eq ?_)))) (heq_of_eq ?_)
  · cases side <;> rfl
  · cases side <;> rfl

/-- The endpoint matching map forgets exactly the remaining, independent
    Boolean table. Both named coordinates are preserved by the chart. -/
def endpointMatchingIso (move : Map A D) (side : Bool) :
    Iso (tablePaths A).family.total (labels (Match move)).family.total :=
  ⟨matchSplit move side, matchJoin move side, matchJoin_split move side, matchSplit_join move side⟩

/-- The actual non-Cartesian endpoint comparison admits uniform original
    matching fills, by the independent remaining Boolean table. -/
def readBody_uniform (move : Map A D) (side : Bool) :
    UniformFillers (over := matchingArgument (readBody move side)) Cofibrations.original :=
  UniformFillers.retract (larger := (labels (Match move)).family.projection) {
    intoDomain := (endpointMatchingIso move side).forward
    backDomain := (endpointMatchingIso move side).backward
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare _ := rfl
    backSquare := fun point => congrArg Sigma.fst (matchSplit_join move side point)
    domainCancel := matchJoin_split move side
    baseCancel _ := rfl } ((labelContraction (Match move)).toUniformFillers (labels (Match move)).kan)

/-- Both endpoint restrictions retain one slice and have different lifts
    whenever the original argument presheaf has a vertex. -/
theorem readBody_noLift (move : Map A D) (arg : A.At 0) (side : Bool) :
    ¬ Nonempty (readBody move side).Lift := by
  rintro ⟨pull⟩
  let first : (tablePaths A).family.total.At 0 := ⟨arg, fun _ => (false, false)⟩
  let next : (tablePaths A).family.total.At 0 :=
    ⟨arg, fun _ => if side then (true, false) else (false, true)⟩
  have reads : (readBody move side).value.apply first = (readBody move side).value.apply next := by
    cases side <;> rfl
  have same : first = next := pull.ext rfl reads
  have different := congrArg
    (fun point : (tablePaths A).family.total.At 0 => slice (!side) (point.2 Fin.elim0)) same
  cases side <;> exact Bool.noConfusion different

end TablePaths

abbrev pathBody := tablePaths apex.family.total
abbrev pathProduct := fibrant apex pathBody
abbrev graphBody := nameStationary draw.value
abbrev bodyMotion := realizeBody lowerLine
abbrev lowerBody := readBody back.value false
abbrev signedBody (s : Bool) := readBody (comparisonAt s).value s

/-- Distinct genuine body paths at the same original argument have the
    same lower body. That specified lower comparison has no Cartesian lift. -/
theorem lowerBody_noLift : ¬ Nonempty lowerBody.Lift :=
  readBody_noLift back.value (draw.value.apply (atLabel false)) false

theorem signedBody_noLift (side : Bool) : ¬ Nonempty (signedBody side).Lift :=
  readBody_noLift (comparisonAt side).value (draw.value.apply (atLabel false)) side

def signedBody_uniform (side : Bool) : UniformFillers (over := matchingArgument (signedBody side)) Cofibrations.original :=
  readBody_uniform (comparisonAt side).value side

theorem bodyMotion_signed (side : Bool) :
    bodyMotion.thenMap (endpoint sourceBody.family.total side) = (signedBody side).value :=
  (realizeBody_signed lowerLine side).trans
    (congrArg (fun map => (readBody map side).value) (SignatureNativeBooleanProductGraph.lowerAt side))

/-- One body of the actual path family has two distinct signed label reads. -/
theorem bodyMotion_two_labels (argument : apex.family.total.At 0) (side : Bool) :
    (((bodyMotion.thenMap (endpoint sourceBody.family.total side)).apply
      ⟨argument, fun _ => (false, true)⟩).2 Fin.elim0) = side := by
  cases side <;> rfl

private abbrev identityArgs := FamilyMap.identityFamily apex.family.projection
private abbrev identityChoice := ArgumentSection.ofLift (FamilyMap.identityLift apex.family.projection)
private abbrev decorate := nameStationary (Map.identityMap apex.family.total)

private abbrev decorateProduct :=
  compactMapWithSection (U := apex) (V := apex) (X := apexBody) (Y := pathBody)
    identityArgs decorate identityChoice

/-- An explicit choice of stationary body paths extends arbitrary old
    compact sections. The lower body itself still permits many paths. -/
def extendPathProduct :
    FamilyMap product.family.projection pathProduct.family.projection (arity.change path.graph) where
  value := extendProduct.value.thenMap decorateProduct.value
  over point := (decorateProduct.over (extendProduct.value.apply point)).trans (extendProduct.over point)

theorem pathGraphFunctions {Q : Context.{0}} (original : Map Q product.family.total) :
    GraphFunctions draw graphBody original (original.thenMap extendPathProduct.value) := by
  intro d e point sub arg oldFits graphFits
  let prior := extendProduct.value.apply (original.apply point)
  let argument := draw.value.apply arg
  have fits : apex.family.projection.apply argument = (arity.space path.apex).restrict prior.1 sub :=
    graphFits.trans (congrArg (fun p => (arity.space path.apex).restrict p sub) (decorateProduct.over prior))
  refine (compactMapWithSection_probe (U := apex) (V := apex) (X := apexBody) (Y := pathBody)
    identityArgs decorate identityChoice prior sub argument fits).trans ?_
  exact congrArg decorate.value.apply
    (SignatureNativeBooleanProductGraph.graphFunctions original point sub arg oldFits fits)

def pathProductMotion : Map pathProduct.family.total (paths product.family.total) :=
  productMotionWithSection (arity.motion arrow) lowerLine bodyMotion
    (SignatureNativeBooleanProductGraph.display.motions.projects arrow) (realizeBody_projects lowerLine)
    SignatureNativeThinIndexClockSections.BooleanTables.chosen

theorem pathProductMotion_signed (side : Bool) :
    pathProductMotion.thenMap (endpoint product.family.total side) =
      (compactMapWithSection (comparisonAt side) (signedBody side)
        (SignatureNativeThinIndexClockSections.BooleanTables.signed side)).value :=
  productMotionWithSection_signed (arity.motion arrow) lowerLine bodyMotion
    (SignatureNativeBooleanProductGraph.display.motions.projects arrow) (realizeBody_projects lowerLine)
    side (comparisonAt side) (signedBody side) (SignatureNativeThinIndexClockSections.signed_base_read arrow side)
    (SignatureNativeBooleanProductGraph.lowerAt side) (bodyMotion_signed side)
    SignatureNativeThinIndexClockSections.BooleanTables.chosen
    (SignatureNativeThinIndexClockSections.BooleanTables.signed side)
    (SignatureNativeThinIndexClockSections.BooleanTables.chosen_signed_agreement side)

theorem pathProductMotion_graph {Q : Context.{0}} (original : Map Q product.family.total) :
    (original.thenMap extendPathProduct.value).thenMap pathProductMotion = original.thenMap (constant product.family.total) := by
  have graph := productMotionWithSection_graphOn (arity.motion arrow) lowerLine bodyMotion
    (SignatureNativeBooleanProductGraph.display.motions.projects arrow) (realizeBody_projects lowerLine)
    draw graphBody finish finishBody (arity.motion_graph arrow)
    (realizeBody_stationary draw.value lowerLine finish.value
      (SignatureNativeBooleanProductGraph.display.motions.graph arrow))
    original (original.thenMap extendPathProduct.value)
    (Map.equal_of_apply_eq fun point => extendPathProduct.over (original.apply point))
    SignatureNativeThinIndexClockSections.BooleanTables.chosen finishChoice
    SignatureNativeBooleanProductGraph.graphArguments (pathGraphFunctions original)
  exact graph.trans (congrArg (fun map => (original.thenMap map).thenMap (constant product.family.total))
    SignatureNativeBooleanProductGraph.finish_product)

def copyAtPathApex : Map (arity.space model) pathProduct.family.total :=
  copy.thenMap extendPathProduct.value

theorem copy_graph : copyAtPathApex.thenMap pathProductMotion = copy.thenMap (constant product.family.total) :=
  pathProductMotion_graph copy

theorem copy_signed (side : Bool) :
    copyAtPathApex.thenMap (compactMapWithSection (comparisonAt side) (signedBody side)
      (SignatureNativeThinIndexClockSections.BooleanTables.signed side)).value = copy :=
  (congrArg (fun map => copyAtPathApex.thenMap map) (pathProductMotion_signed side)).symm.trans
    ((congrArg (fun map => map.thenMap (endpoint product.family.total side)) copy_graph).trans
      (congrArg copy.thenMap (BrownMappingPaths.constant_endpoint product.family.total side)))

end
end NatCubical.Glue.Sections.SignatureNativeBooleanPathBodyGraph

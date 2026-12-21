import CubicalSignatureNativePiClockComparison
import CubicalSignatureNativeGuardedCellFilling
import CubicalSignatureNativePrefixProductBinderSections

namespace NatCubical.Glue.Sections.SignatureNativePiCofibrantGraph

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePiClockComparison (GraphArguments GraphFunctions clockLower
  productMotionWithSection productMotionWithSection_graphOn)
open SignatureNativeGuardedCellFilling (faceContext inclusion pullFace pullInclusion
  extend_on_face extend_over)
open SignatureNativePrefixProductBinderSections (curryMap)
open SmallDisplayedProducts (fibrant encodeMap decodeMap)
open DependentProduct (ArgumentSection compactMapWithSection)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)
open BrownDenominators (UniformFillers)
open BrownMappingPaths (paths constant applyPaths)

universe u

noncomputable section

variable {R A : Context.{u}} {W : Fibrant.{u+1,u} R} {U : Fibrant.{u+1,u} A}
  {Z : Fibrant.{u+1,u} W.family.total} {X : Fibrant.{u+1,u} U.family.total}
  {drawBase : Map R A} (drawLower : FamilyMap W.family.projection U.family.projection drawBase)

abbrev ArgumentSpace {U : Fibrant.{u+1,u} A} (base : Map R A) := U.family.projection.pullback base

/-- The lower graph as a map to the actual dependent arguments above
    the graph base, retaining their original parameters. -/
def graphArgument : Map W.family.total (ArgumentSpace (U := U) drawBase) where
  apply point := ⟨(W.family.projection.apply point, drawLower.value.apply point), drawLower.over point⟩
  natural point sub := Subtype.ext (Prod.ext (W.family.projection.natural point sub) (drawLower.value.natural point sub))

/-- The lower graph is precisely a cofibrant face of the argument space
    over the drawn parameters, for the specified class of extents. -/
structure Graph (cof : Cofibrations := Cofibrations.original) where
  face : CofibrantParameterFace cof (ArgumentSpace (U := U) drawBase)
  chart : Iso W.family.total (faceContext face)
  reads : chart.forward.thenMap (inclusion face) = graphArgument drawLower

variable {cof : Cofibrations} (graph : Graph drawLower cof)
  (drawBody : FamilyMap Z.family.projection X.family.projection drawLower.value)

private theorem chart_reads {d : Nat} (point : (faceContext graph.face).At d) :
    (graphArgument drawLower).apply (graph.chart.backward.apply point) = point.val := by
  exact (congrArg (fun map => map.apply (graph.chart.backward.apply point)) graph.reads).symm.trans
    (congrArg Subtype.val (graph.chart.forward_backward point))

section Original

variable {Q : Context.{u}} (original : Map Q (fibrant W Z).family.total)

private abbrev oldBase := original.thenMap (fibrant W Z).family.projection
private abbrev newBase := (oldBase original).thenMap drawBase
private abbrev OldArguments := W.family.projection.pullback (oldBase original)
private abbrev NewArguments := U.family.projection.pullback (newBase (drawBase := drawBase) original)

private def toArgumentSpace : Map (NewArguments (U := U) (drawBase := drawBase) original)
    (ArgumentSpace (U := U) drawBase) where
  apply point := ⟨((oldBase original).apply point.val.1, point.val.2), point.property⟩
  natural point sub := Subtype.ext (Prod.ext ((oldBase original).natural point.val.1 sub) rfl)

private abbrev graphFace := pullFace graph.face (toArgumentSpace (U := U) (drawBase := drawBase) original)

private abbrev forgetArgument := U.family.projection.pullbackForget (newBase (drawBase := drawBase) original)

private abbrev readGraph :=
  (pullInclusion graph.face (toArgumentSpace (U := U) (drawBase := drawBase) original)).thenMap graph.chart.backward

private theorem reads_parameter {d : Nat} (point : (faceContext (graphFace drawLower graph original)).At d) :
    W.family.projection.apply ((readGraph drawLower graph original).apply point) = (oldBase original).apply point.val.val.1 :=
  congrArg (fun arg => arg.val.1) (chart_reads drawLower graph ((pullInclusion graph.face
    (toArgumentSpace (U := U) (drawBase := drawBase) original)).apply point))

private theorem reads_argument {d : Nat} (point : (faceContext (graphFace drawLower graph original)).At d) :
    drawLower.value.apply ((readGraph drawLower graph original).apply point) = point.val.val.2 :=
  congrArg (fun arg => arg.val.2) (chart_reads drawLower graph ((pullInclusion graph.face
    (toArgumentSpace (U := U) (drawBase := drawBase) original)).apply point))

private def originalArguments : Map (faceContext (graphFace drawLower graph original)) (OldArguments original) where
  apply point := ⟨(point.val.val.1, (readGraph drawLower graph original).apply point), reads_parameter drawLower graph original point⟩
  natural point sub := Subtype.ext (Prod.ext rfl ((readGraph drawLower graph original).natural point sub))

private abbrev originalNamed := original.thenMap (encodeMap W.family Z.family)

private def evaluateOriginal : Map (OldArguments original) Z.family.total where
  apply point := DependentProduct.evaluate ((originalNamed original).apply point.val.1) point.val.2 point.property
  natural point sub := by
    let value := (originalNamed original).apply point.val.1
    let arg := point.val.2
    have h : W.family.projection.apply (W.family.total.restrict arg sub) =
        ((DependentProduct.displayed W.family.projection Z.family.projection).total.restrict value sub).1 :=
      (W.family.projection.natural arg sub).symm.trans
        (congrArg (fun param => R.restrict param sub) point.property)
    exact (DependentProduct.evaluate_natural value arg point.property sub h).trans
      (DependentProduct.evaluate_eq ((originalNamed original).natural point.val.1 sub) rfl h _)

private def boundary : Map (faceContext (graphFace drawLower graph original)) X.family.total :=
  ((originalArguments drawLower graph original).thenMap (evaluateOriginal original)).thenMap drawBody.value

private theorem boundary_over : (boundary drawLower graph drawBody original).thenMap X.family.projection =
    (inclusion (graphFace drawLower graph original)).thenMap (forgetArgument (U := U) (drawBase := drawBase) original) := by
  apply Map.equal_of_apply_eq
  intro d point
  let old := (originalArguments drawLower graph original).apply point
  exact (drawBody.over ((evaluateOriginal original).apply old)).trans
    ((congrArg drawLower.value.apply (DependentProduct.evaluate_at ((originalNamed original).apply old.val.1)
      old.val.2 old.property)).trans (reads_argument drawLower graph original point))

/-- An extension of just the prescribed body values of one compact
    function, in the actual dependent argument family. -/
structure BodyExtension where
  value : Map (NewArguments (U := U) (drawBase := drawBase) original) X.family.total
  over : value.thenMap X.family.projection = forgetArgument (U := U) (drawBase := drawBase) original
  onGraph : (inclusion (graphFace drawLower graph original)).thenMap value = boundary drawLower graph drawBody original

def BodyExtension.ofUniform (uniform : UniformFillers (over := X.family.projection) cof) :
    BodyExtension drawLower graph drawBody original where
  value := SignatureNativeGuardedCellFilling.extend (graphFace drawLower graph original) uniform
    (forgetArgument (U := U) (drawBase := drawBase) original) (boundary drawLower graph drawBody original)
    (boundary_over drawLower graph drawBody original)
  over := extend_over (graphFace drawLower graph original) uniform _ _ (boundary_over drawLower graph drawBody original)
  onGraph := extend_on_face (graphFace drawLower graph original) uniform _ _ (boundary_over drawLower graph drawBody original)

variable (extension : BodyExtension drawLower graph drawBody original)

/-- Abstract the extended body and encode it in the original compact product. -/
def extend : Map Q (fibrant U X).family.total :=
  (curryMap U.family.projection X.family.projection (newBase original) extension.value extension.over).thenMap
    (decodeMap U.family X.family)

theorem extend_projects : (extend drawLower graph drawBody original extension).thenMap (fibrant U X).family.projection =
    newBase (drawBase := drawBase) original :=
  Map.equal_of_apply_eq fun _ => rfl

private theorem eval_restrict {d e : Nat} (point : Q.At d) (sub : CubeSub d e) (arg : W.family.total.At e)
    (oldFits : W.family.projection.apply arg = R.restrict (original.apply point).1 sub) :
    DependentProduct.evaluate ((originalNamed original).apply (Q.restrict point sub)) arg
      (oldFits.trans ((oldBase original).natural point sub)) =
    ((originalNamed original).apply point).2.apply sub arg oldFits := by
  let value := (originalNamed original).apply point
  refine (DependentProduct.evaluate_eq ((originalNamed original).natural point sub).symm rfl
    (oldFits.trans ((oldBase original).natural point sub)) oldFits).trans ?_
  have same : sub.thenDo CubeSub.identity = sub := cube_right_identity sub
  have fits : W.family.projection.apply arg = R.restrict value.1 (sub.thenDo CubeSub.identity) :=
    oldFits.trans (congrArg (R.restrict value.1) same.symm)
  have action : CubeEquivalent (sub.thenDo CubeSub.identity) sub := by
    rw [same]
    intro name valuation
    rfl
  change value.2.apply (sub.thenDo CubeSub.identity) arg fits = value.2.apply sub arg oldFits
  exact value.2.congruent action arg fits oldFits

private theorem atGraph {d e : Nat} (point : Q.At d) (sub : CubeSub d e) (arg : W.family.total.At e)
    (oldFits : W.family.projection.apply arg = R.restrict (original.apply point).1 sub)
    (newFits : U.family.projection.apply (drawLower.value.apply arg) =
      A.restrict ((newBase original).apply point) sub) :
    extension.value.apply
      ⟨(Q.restrict point sub, drawLower.value.apply arg), newFits.trans ((newBase original).natural point sub)⟩ =
    drawBody.value.apply (((originalNamed original).apply point).2.apply sub arg oldFits) := by
  let argPoint : (NewArguments (U := U) (drawBase := drawBase) original).At e :=
    ⟨(Q.restrict point sub, drawLower.value.apply arg), newFits.trans ((newBase original).natural point sub)⟩
  have pictured : (toArgumentSpace (U := U) (drawBase := drawBase) original).apply argPoint =
      (graph.chart.forward.apply arg).val := by
    calc
      (toArgumentSpace (U := U) (drawBase := drawBase) original).apply argPoint = (graphArgument drawLower).apply arg :=
        Subtype.ext (Prod.ext ((oldFits.trans ((oldBase original).natural point sub)).symm) rfl)
      _ = (graph.chart.forward.apply arg).val := (congrArg (fun map => map.apply arg) graph.reads).symm
  have seen : (graphFace drawLower graph original).Holds argPoint := by
    change graph.face.Holds ((toArgumentSpace (U := U) (drawBase := drawBase) original).apply argPoint)
    exact pictured.symm ▸ (graph.chart.forward.apply arg).property
  let facePoint : (faceContext (graphFace drawLower graph original)).At e := ⟨argPoint, seen⟩
  have reads : (readGraph drawLower graph original).apply facePoint = arg :=
    (congrArg graph.chart.backward.apply (Subtype.ext pictured)).trans (graph.chart.backward_forward arg)
  have onFace := congrArg (fun map => map.apply facePoint) extension.onGraph
  refine onFace.trans (congrArg drawBody.value.apply ?_)
  let source := (originalNamed original).apply (Q.restrict point sub)
  have fits : W.family.projection.apply arg = source.1 := oldFits.trans ((oldBase original).natural point sub)
  have agrees : DependentProduct.evaluate source ((readGraph drawLower graph original).apply facePoint)
      (reads_parameter drawLower graph original facePoint) = DependentProduct.evaluate source arg fits :=
    DependentProduct.evaluate_eq rfl reads _ fits
  exact agrees.trans (eval_restrict original point sub arg oldFits)

theorem extend_graph : GraphFunctions drawLower drawBody original (extend drawLower graph drawBody original extension) := by
  intro d e point sub arg oldFits newFits
  let named := (curryMap U.family.projection X.family.projection (newBase original)
    extension.value extension.over).apply point
  change (SmallDisplayedProducts.Member.encode (SmallDisplayedProducts.Member.decode named.2)).apply
    sub (drawLower.value.apply arg) newFits = _
  refine (congrArg (fun f => f.apply sub (drawLower.value.apply arg) newFits)
    (SmallDisplayedProducts.Member.encode_decode named.2)).trans ?_
  exact atGraph drawLower graph drawBody original extension point sub arg oldFits newFits

section Evaluate

variable (drawn : Map Q (fibrant U X).family.total)
  (over : drawn.thenMap (fibrant U X).family.projection = newBase (drawBase := drawBase) original)

private abbrev drawnNamed := drawn.thenMap (encodeMap U.family X.family)

include over in
private theorem drawnFits {d : Nat} (point : (NewArguments (U := U) (drawBase := drawBase) original).At d) :
    U.family.projection.apply point.val.2 = ((drawnNamed drawn).apply point.val.1).1 :=
  point.property.trans (congrArg (fun name => name.apply point.val.1) over).symm

private def evaluateDrawn : Map (NewArguments (U := U) (drawBase := drawBase) original) X.family.total where
  apply point := DependentProduct.evaluate ((drawnNamed drawn).apply point.val.1) point.val.2 (drawnFits original drawn over point)
  natural point sub := by
    let value := (drawnNamed drawn).apply point.val.1
    let arg := point.val.2
    have fits := drawnFits original drawn over point
    have restricted : U.family.projection.apply (U.family.total.restrict arg sub) =
        ((DependentProduct.displayed U.family.projection X.family.projection).total.restrict value sub).1 :=
      (U.family.projection.natural arg sub).symm.trans (congrArg (fun parameter => A.restrict parameter sub) fits)
    exact (DependentProduct.evaluate_natural value arg fits sub restricted).trans
      (DependentProduct.evaluate_eq ((drawnNamed drawn).natural point.val.1 sub) rfl restricted _)

/-- Evaluation of any compact extension supplies the required body
    extension on the same face and with the same pointwise values. -/
def BodyExtension.ofGraphFunctions (functions : GraphFunctions drawLower drawBody original drawn) :
    BodyExtension drawLower graph drawBody original where
  value := evaluateDrawn original drawn over
  over := Map.equal_of_apply_eq fun point => DependentProduct.evaluate_at _ _ (drawnFits original drawn over point)
  onGraph := by
    apply Map.equal_of_apply_eq
    intro d point
    let parameter := point.val.val.1
    let oldArg := (readGraph drawLower graph original).apply point
    let newArg := point.val.val.2
    let value := (drawnNamed drawn).apply parameter
    have newFits := drawnFits original drawn over point.val
    have same : drawLower.value.apply oldArg = newArg := reads_argument drawLower graph original point
    have graphFits : U.family.projection.apply (drawLower.value.apply oldArg) = value.1 :=
      (congrArg U.family.projection.apply same).trans newFits
    have oldFits := reads_parameter drawLower graph original point
    exact (DependentProduct.evaluate_eq rfl same.symm newFits graphFits).trans
      (functions parameter CubeSub.identity oldArg (oldFits.trans (R.identity _).symm)
        (graphFits.trans (A.identity _).symm))

end Evaluate

/-- Finding a compatible compact function is equivalent to extending
    the original evaluated body on the actual dependent graph face. -/
theorem exists_graphFunctions_iff :
    (∃ drawn : Map Q (fibrant U X).family.total,
      drawn.thenMap (fibrant U X).family.projection = newBase (drawBase := drawBase) original ∧
        GraphFunctions drawLower drawBody original drawn) ↔
    Nonempty (BodyExtension drawLower graph drawBody original) := by
  constructor
  · rintro ⟨drawn, over, functions⟩
    exact ⟨BodyExtension.ofGraphFunctions drawLower graph drawBody original drawn over functions⟩
  · rintro ⟨given⟩
    exact ⟨extend drawLower graph drawBody original given, extend_projects drawLower graph drawBody original given,
      extend_graph drawLower graph drawBody original given⟩

end Original

section Stationary

variable {D : Context.{u}} {V : Fibrant.{u+1,u} D} {Y : Fibrant.{u+1,u} V.family.total}
  (base : Map A (paths D)) (lower : Map U.family.total (paths V.family.total)) (body : Map X.family.total (paths Y.family.total))
  (lowerBase : lower.thenMap (applyPaths V.family.projection) = U.family.projection.thenMap base)
  (bodyBase : body.thenMap (applyPaths Y.family.projection) = X.family.projection.thenMap lower)
  {endBase : Map R D} (endLower : FamilyMap W.family.projection V.family.projection endBase)
  (endBody : FamilyMap Z.family.projection Y.family.projection endLower.value)
  (baseGraph : drawBase.thenMap base = endBase.thenMap (constant D))
  (bodyGraph : drawBody.value.thenMap body = endBody.value.thenMap (constant Y.family.total))
  (choice : ArgumentSection (clockLower base lower lowerBase)) (endChoice : ArgumentSection endLower)

include baseGraph bodyGraph in
theorem stationary {Q : Context.{u}} (original : Map Q (fibrant W Z).family.total)
    (extension : BodyExtension drawLower graph drawBody original)
    (arguments : GraphArguments base lower lowerBase drawLower endLower choice endChoice) :
    (extend drawLower graph drawBody original extension).thenMap
      (productMotionWithSection base lower body lowerBase bodyBase choice) =
      (original.thenMap (compactMapWithSection endLower endBody endChoice).value).thenMap
        (constant (fibrant V Y).family.total) :=
  productMotionWithSection_graphOn base lower body lowerBase bodyBase drawLower drawBody endLower endBody
    baseGraph bodyGraph original (extend drawLower graph drawBody original extension)
    (extend_projects drawLower graph drawBody original extension) choice endChoice arguments
    (extend_graph drawLower graph drawBody original extension)

end Stationary
end
end NatCubical.Glue.Sections.SignatureNativePiCofibrantGraph

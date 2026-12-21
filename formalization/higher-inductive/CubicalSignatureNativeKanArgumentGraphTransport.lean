import CubicalSignatureNativeArgumentGraphContraction

namespace NatCubical.Glue.Sections.SignatureNativeKanArgumentGraphTransport

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (indices)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativeArgumentGraphContraction (OldArguments NewArguments addAt retractAt deformAt drawer
  deformAt_false deformAt_true deformAt_stationary addAt_retractAt)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap readLine)
open SignatureNativeCodeLineGeometry (cylinderMap readLine_reindex)
open SignatureNativePrefixProductBinderSections (curryMap)
open SmallDisplayedProducts (fibrant encodeMap decodeMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open BrownMappingPaths (paths constant endpoint applyPaths relativeLower relativeLowerUniform)

universe u
noncomputable section
set_option maxHeartbeats 1800000

private def directed {A D : Context.{u}} (named : Map (Cylinder A) D) : Map A (paths D) :=
  ⟨(readLine named).value, (readLine named).natural⟩

private theorem directed_pre {A D T : Context.{u}} (base : Map T A) (named : Map (Cylinder A) D) :
    directed ((cylinderMap base).thenMap named) = base.thenMap (directed named) :=
  Map.equal_of_apply_eq fun point => congrArg (fun line => line.value point) (readLine_reindex named base)

private def dropClock (A : Context.{u}) : Map (Cylinder A) A := ⟨Prod.fst, fun _ _ => rfl⟩

private theorem directed_constant {A D : Context.{u}} (map : Map A D) :
    directed ((dropClock A).thenMap map) = map.thenMap (constant D) :=
  Map.equal_of_apply_eq fun point => (map.natural point CubeSub.weaken).symm

private theorem directed_end {A D : Context.{u}} (named : Map (Cylinder A) D) (side : Bool) :
    (directed named).thenMap (endpoint D side) = (endpointMap A side).thenMap named :=
  Map.equal_of_apply_eq fun point => (readLine named).end_at point side

variable {B : Context.{u}} (P : Prefix B) {X Y : P.models.Obj} (f : P.models.Hom X Y)
  {Q : Context.{u}} (request : Map Q ((indices P.paths).space X))

private abbrev earlier := (native P.paths).family X
private abbrev apex := (native P.paths).family (P.paths f).apex
private abbrev graphBase := (indices P.paths).change (P.paths f).graph
private abbrev drawnBase := request.thenMap (graphBase P f)
private abbrev arguments := NewArguments P f request
private abbrev old := OldArguments P request
private abbrev originalArgument := (earlier P (X := X)).family.projection.pullbackForget request
private abbrev targetArgument := (apex P f).family.projection.pullbackForget (drawnBase P f request)

/-- The complete argument deformation, read in the actual apex family. -/
def argumentPath : Map (arguments P f request) (paths (apex P f).family.total) :=
  directed ((deformAt P f request).thenMap (targetArgument P f request))

theorem argumentPath_lower :
    (argumentPath P f request).thenMap (endpoint (apex P f).family.total false) =
      ((retractAt P f request).thenMap (addAt P f request)).thenMap (targetArgument P f request) :=
  (directed_end ((deformAt P f request).thenMap (targetArgument P f request)) false).trans
    (congrArg (fun map => map.thenMap (targetArgument P f request)) (deformAt_false P f request))

theorem argumentPath_upper :
    (argumentPath P f request).thenMap (endpoint (apex P f).family.total true) = targetArgument P f request :=
  (directed_end ((deformAt P f request).thenMap (targetArgument P f request)) true).trans
    (congrArg (fun map => map.thenMap (targetArgument P f request)) (deformAt_true P f request))

theorem argumentPath_stationary :
    (addAt P f request).thenMap (argumentPath P f request) =
      ((addAt P f request).thenMap (targetArgument P f request)).thenMap (constant (apex P f).family.total) :=
  (directed_pre (addAt P f request) ((deformAt P f request).thenMap (targetArgument P f request))).symm.trans
    ((congrArg (fun map => directed (map.thenMap (targetArgument P f request))) (deformAt_stationary P f request)).trans
      (directed_constant ((addAt P f request).thenMap (targetArgument P f request))))

variable {E : Context.{u}} (bodyProjection : Map E (apex P f).family.total)
  (boundary : Map (old P request) E)
  (over : boundary.thenMap bodyProjection = (addAt P f request).thenMap (targetArgument P f request))
  (kan : Kan Cofibrations.original bodyProjection)

private abbrev cap := (retractAt P f request).thenMap boundary

private def transportRequest :
    Map (arguments P f request) ((endpoint (apex P f).family.total false).pullback bodyProjection) where
  apply point := ⟨((cap P f request boundary).apply point, (argumentPath P f request).apply point),
    (congrArg (fun map => map.apply point) (argumentPath_lower P f request)).trans
      (congrArg (fun map => map.apply ((retractAt P f request).apply point)) over).symm⟩
  natural point sub := Subtype.ext (Prod.ext ((cap P f request boundary).natural point sub)
    ((argumentPath P f request).natural point sub))

/-- Ordinary Kan composition transports the prescribed graph body values
    along the full argument contraction, using their literal lower cap. -/
def bodyPath : Map (arguments P f request) (paths E) :=
  (transportRequest P f request bodyProjection boundary over).thenMap
    (relativeLowerUniform bodyProjection kan).contractedFibres.centre

private theorem bodyPath_reads :
    (bodyPath P f request bodyProjection boundary over kan).thenMap (relativeLower bodyProjection) =
      transportRequest P f request bodyProjection boundary over :=
  Map.equal_of_apply_eq fun point => (relativeLowerUniform bodyProjection kan).contractedFibres.sectionAt
    ((transportRequest P f request bodyProjection boundary over).apply point)

theorem bodyPath_lower :
    (bodyPath P f request bodyProjection boundary over kan).thenMap (endpoint E false) = cap P f request boundary :=
  Map.equal_of_apply_eq fun point => congrArg (fun map => (map.apply point).val.1)
    (bodyPath_reads P f request bodyProjection boundary over kan)

theorem bodyPath_projects :
    (bodyPath P f request bodyProjection boundary over kan).thenMap (applyPaths bodyProjection) =
      argumentPath P f request :=
  Map.equal_of_apply_eq fun point => congrArg (fun map => (map.apply point).val.2)
    (bodyPath_reads P f request bodyProjection boundary over kan)

/-- The new body value is the actual upper read of the chosen whole path. -/
def transportBody : Map (arguments P f request) E :=
  (bodyPath P f request bodyProjection boundary over kan).thenMap (endpoint E true)

theorem transportBody_over :
    (transportBody P f request bodyProjection boundary over kan).thenMap bodyProjection = targetArgument P f request :=
  (Map.equal_of_apply_eq fun point => bodyProjection.natural
    ((bodyPath P f request bodyProjection boundary over kan).apply point) (CubeSub.close true)).symm.trans
      ((congrArg (fun map => map.thenMap (endpoint (apex P f).family.total true))
        (bodyPath_projects P f request bodyProjection boundary over kan)).trans (argumentPath_upper P f request))

/-- Along the original graph the entire comparison of old and new values
    lies in one body fibre, without requiring a strict selected transport. -/
def comparison : Map (old P request) (paths E) :=
  (addAt P f request).thenMap (bodyPath P f request bodyProjection boundary over kan)

theorem comparison_lower :
    (comparison P f request bodyProjection boundary over kan).thenMap (endpoint E false) = boundary :=
  (congrArg (addAt P f request).thenMap (bodyPath_lower P f request bodyProjection boundary over kan)).trans
    (congrArg (fun map => map.thenMap boundary) (addAt_retractAt P f request))

theorem comparison_upper :
    (comparison P f request bodyProjection boundary over kan).thenMap (endpoint E true) =
      (addAt P f request).thenMap (transportBody P f request bodyProjection boundary over kan) := rfl

theorem comparison_over :
    (comparison P f request bodyProjection boundary over kan).thenMap (applyPaths bodyProjection) =
      ((addAt P f request).thenMap (targetArgument P f request)).thenMap (constant (apex P f).family.total) :=
  (congrArg (addAt P f request).thenMap (bodyPath_projects P f request bodyProjection boundary over kan)).trans
    (argumentPath_stationary P f request)

section Compact

variable {Z : Fibrant.{u+1,u} (earlier P (X := X)).family.total}
  {T : Fibrant.{u+1,u} (apex P f).family.total}
  (bodyGraph : FamilyMap Z.family.projection T.family.projection (drawer P f).value)
  (original : Map Q (fibrant (earlier P (X := X)) Z).family.total)

private abbrev oldBase := original.thenMap (fibrant (earlier P (X := X)) Z).family.projection
private abbrev originalNamed := original.thenMap (encodeMap (earlier P (X := X)).family Z.family)

private def evaluateOld : Map (old P (oldBase P original)) Z.family.total where
  apply point := DependentProduct.evaluate ((originalNamed P original).apply point.val.1) point.val.2 point.property
  natural point sub := by
    let value := (originalNamed P original).apply point.val.1
    let arg := point.val.2
    have fits :
        (earlier P (X := X)).family.projection.apply ((earlier P (X := X)).family.total.restrict arg sub) =
          ((DependentProduct.displayed (earlier P (X := X)).family.projection Z.family.projection).total.restrict value sub).1 :=
      ((earlier P (X := X)).family.projection.natural arg sub).symm.trans
        (congrArg (fun param => ((indices P.paths).space X).restrict param sub) point.property)
    exact (DependentProduct.evaluate_natural value arg point.property sub fits).trans
      (DependentProduct.evaluate_eq ((originalNamed P original).natural point.val.1 sub) rfl fits _)

def originalBody : Map (old P (oldBase P original)) T.family.total :=
  (evaluateOld P original).thenMap bodyGraph.value

theorem originalBody_over :
    (originalBody P f bodyGraph original).thenMap T.family.projection =
      (addAt P f (oldBase P original)).thenMap (targetArgument P f (oldBase P original)) :=
  Map.equal_of_apply_eq fun point => (bodyGraph.over ((evaluateOld P original).apply point)).trans
    (congrArg (drawer P f).value.apply
      (DependentProduct.evaluate_at ((originalNamed P original).apply point.val.1) point.val.2 point.property))

private abbrev chosenBody :=
  transportBody P f (oldBase P original) T.family.projection (originalBody P f bodyGraph original)
    (originalBody_over P f bodyGraph original) T.kan

private abbrev bodyFits :=
  transportBody_over P f (oldBase P original) T.family.projection (originalBody P f bodyGraph original)
    (originalBody_over P f bodyGraph original) T.kan

/-- A compact function at the actual graph parameters obtained using
    only ordinary body Kan composition and the original input function. -/
def extendCompact : Map Q (fibrant (apex P f) T).family.total :=
  (curryMap (apex P f).family.projection T.family.projection (drawnBase P f (oldBase P original))
    (chosenBody P f bodyGraph original) (bodyFits P f bodyGraph original)).thenMap (decodeMap (apex P f).family T.family)

theorem extendCompact_over :
    (extendCompact P f bodyGraph original).thenMap (fibrant (apex P f) T).family.projection =
      drawnBase P f (oldBase P original) := rfl

private abbrev namedCompact :=
  (extendCompact P f bodyGraph original).thenMap (encodeMap (apex P f).family T.family)

theorem extended_probe {d e : Nat} (point : Q.At d) (sub : CubeSub d e) (arg : (apex P f).family.total.At e)
    (fits : (apex P f).family.projection.apply arg = ((indices P.paths).space (P.paths f).apex).restrict
      ((namedCompact P f bodyGraph original).apply point).1 sub) :
    ((namedCompact P f bodyGraph original).apply point).2.apply sub arg fits =
      (chosenBody P f bodyGraph original).apply ⟨(Q.restrict point sub, arg),
        fits.trans ((drawnBase P f (oldBase P original)).natural point sub)⟩ := by
  let raw := (curryMap (apex P f).family.projection T.family.projection (drawnBase P f (oldBase P original))
    (chosenBody P f bodyGraph original) (bodyFits P f bodyGraph original)).apply point
  change (SmallDisplayedProducts.Member.encode (SmallDisplayedProducts.Member.decode raw.2)).apply sub arg fits = _
  exact congrArg (fun value => value.apply sub arg fits) (SmallDisplayedProducts.Member.encode_decode raw.2)

def evalExtendedGraph : Map (old P (oldBase P original)) T.family.total where
  apply point := DependentProduct.evaluate ((namedCompact P f bodyGraph original).apply point.val.1)
    ((drawer P f).value.apply point.val.2)
    (((drawer P f).over point.val.2).trans (congrArg (graphBase P f).apply point.property))
  natural point sub := by
    let named := (namedCompact P f bodyGraph original).apply point.val.1
    let arg := (drawer P f).value.apply point.val.2
    have argOver : (apex P f).family.projection.apply arg = named.1 :=
      (((drawer P f).over point.val.2).trans (congrArg (graphBase P f).apply point.property))
    have fits : (apex P f).family.projection.apply ((apex P f).family.total.restrict arg sub) =
        ((DependentProduct.displayed (apex P f).family.projection T.family.projection).total.restrict named sub).1 :=
      ((apex P f).family.projection.natural arg sub).symm.trans
        (congrArg (fun param => ((indices P.paths).space (P.paths f).apex).restrict param sub) argOver)
    exact (DependentProduct.evaluate_natural named arg argOver sub fits).trans
      (DependentProduct.evaluate_eq ((namedCompact P f bodyGraph original).natural point.val.1 sub)
        ((drawer P f).value.natural point.val.2 sub) fits _)

theorem evalExtendedGraph_reads :
    evalExtendedGraph P f bodyGraph original =
      (addAt P f (oldBase P original)).thenMap (chosenBody P f bodyGraph original) := by
  apply Map.equal_of_apply_eq
  intro d point
  let space := (indices P.paths).space (P.paths f).apex
  let center := ((namedCompact P f bodyGraph original).apply point.val.1).1
  let arg := (drawer P f).value.apply point.val.2
  have over : (apex P f).family.projection.apply arg = center :=
    ((drawer P f).over point.val.2).trans (congrArg (graphBase P f).apply point.property)
  have fits := over.trans (space.identity center).symm
  refine (extended_probe P f bodyGraph original point.val.1 CubeSub.identity arg fits).trans ?_
  exact congrArg (chosenBody P f bodyGraph original).apply
    (Subtype.ext (Prod.ext (Q.identity point.val.1) rfl))

/-- The original and the extended compact functions have a whole relative
    comparison on their actual graph arguments. -/
def compactComparison : Map (old P (oldBase P original)) (paths T.family.total) :=
  comparison P f (oldBase P original) T.family.projection (originalBody P f bodyGraph original)
    (originalBody_over P f bodyGraph original) T.kan

theorem compactComparison_lower :
    (compactComparison P f bodyGraph original).thenMap (endpoint T.family.total false) = originalBody P f bodyGraph original :=
  comparison_lower P f (oldBase P original) T.family.projection (originalBody P f bodyGraph original)
    (originalBody_over P f bodyGraph original) T.kan

theorem compactComparison_upper :
    (compactComparison P f bodyGraph original).thenMap (endpoint T.family.total true) =
      evalExtendedGraph P f bodyGraph original :=
  (evalExtendedGraph_reads P f bodyGraph original).symm

theorem compactComparison_over :
    (compactComparison P f bodyGraph original).thenMap (applyPaths T.family.projection) =
      ((addAt P f (oldBase P original)).thenMap (targetArgument P f (oldBase P original))).thenMap
        (constant (apex P f).family.total) :=
  comparison_over P f (oldBase P original) T.family.projection (originalBody P f bodyGraph original)
    (originalBody_over P f bodyGraph original) T.kan

end Compact

end
end NatCubical.Glue.Sections.SignatureNativeKanArgumentGraphTransport

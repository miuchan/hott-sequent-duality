import CubicalSignatureNativeVaryingMarkedTransportRows

namespace NatCubical.Glue.Sections.SignatureNativeVaryingMarkedTransportRows

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativeVaryingReedySpans (JointSpan transport)
open SignatureNativeVaryingSpanLineSampling (realizedLine centerRoute toLine toLine_natural)
open SignatureNativeVaryingSignedPathFunctor (paths lower upper lower_marked upper_marked)
open SignatureNativeVaryingSpanPathTransposition
  (transpose crossing half crossing_target half_target crossing_center crossing_half half_original)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open GuardedCarrierReflection RoofNerves
open SignatureTransportCommaContraction (Comma RouteLift CenterChoice)
open SignatureCocycleNerveInitiality (Contraction constant)
open SyntacticCwF.Hammock (Marking)

universe u v
noncomputable section

private theorem rowExt {J : SortCategory.{v,v}} {T : SortCategory.{u,u}} {M : Marking T}
    {A B : Functor J T} {f g : SignatureMarkedDiagramRows.Move J M A B}
    (same : ∀ x, f.component x = g.component x) : f = g := by
  cases f with
  | mk f wf =>
    cases g with
    | mk g wg =>
      cases f with
      | mk f reads =>
        cases g with
        | mk g reads' =>
          have agrees : f = g := funext same
          cases agrees
          rfl

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}
  (J : SortCategory.{u+1,u+1}) (X : JointSpan ends)

private abbrev lines := SignatureNativePrefixCodeLineModels.category ends
private abbrev spans := SignatureNativeVaryingReedySpans.category ends
private abbrev fixedDiagram := constant J (spans (ends := ends)) X
private abbrev room := Comma (row J ends) (fixedDiagram J X)

private abbrev pathsRow :=
  SignatureMarkedDiagramRows.map J (lineMarks ends) (lineMarks ends) (paths ends) (fun _ mark => mark)

private def rowLower : Transformation (pathsRow (ends := ends) J) (Nerve.identity _) where
  component Y := ⟨⟨fun i => (lower ends).component (Y.obj i), fun f => (lower ends).natural (Y.map f)⟩,
    fun i => (lower_marked (Y.obj i)).1⟩
  natural f := rowExt fun i => (lower ends).natural (f.component i)

private def rowUpper : Transformation (pathsRow (ends := ends) J) (Nerve.identity _) where
  component Y := ⟨⟨fun i => (upper ends).component (Y.obj i), fun f => (upper ends).natural (Y.map f)⟩,
    fun i => (upper_marked (Y.obj i)).1⟩
  natural f := rowExt fun i => (upper ends).natural (f.component i)

private theorem readRoute (Y : (room J X).Obj) {i j : J.Obj} (f : J.Hom i j) :
    (spans (ends := ends)).thenDo (Y.route.component i) ((transport ends).map (Y.model.map f)) =
      Y.route.component j :=
  (Y.route.natural f).symm.trans ((spans (ends := ends)).id_then _)

private theorem readMove {A B : (room J X).Obj} (f : (room J X).Hom A B) (i : J.Obj) :
    (spans (ends := ends)).thenDo (A.route.component i) ((transport ends).map (f.val.component i)) =
      B.route.component i :=
  congrArg (fun move => move.component i) f.property

private def crossRows : RouteLift (row J ends) (fixedDiagram J X) (pathsRow J) where
  route Y := ⟨⟨fun i => transpose (crossing (Y.route.component i)), fun {i _j} f =>
    ((spans (ends := ends)).id_then _).trans
      ((congrArg (fun move => transpose (crossing move)) (readRoute J X Y f)).symm.trans
        (crossing_target (Y.route.component i) (Y.model.map f)))⟩,
    fun i => Y.route.marked i⟩
  natural move := rowExt fun i => (crossing_target _ (move.val.component i)).symm.trans
    (congrArg (fun route => transpose (crossing route)) (readMove J X move i))

private def halfRows : RouteLift (row J ends) (fixedDiagram J X) (pathsRow J) where
  route Y := ⟨⟨fun i => transpose (half (Y.route.component i)), fun {i _j} f =>
    ((spans (ends := ends)).id_then _).trans
      ((congrArg (fun move => transpose (half move)) (readRoute J X Y f)).symm.trans
        (half_target (Y.route.component i) (Y.model.map f)))⟩,
    fun i => Y.route.marked i⟩
  natural move := rowExt fun i => (half_target _ (move.val.component i)).symm.trans
    (congrArg (fun route => transpose (half route)) (readMove J X move i))

private def centerRows : CenterChoice (row J ends) (fixedDiagram J X) where
  center := ⟨constant J (lines (ends := ends)) (realizedLine X),
    ⟨⟨fun _ => centerRoute X, fun _ =>
      ((spans (ends := ends)).id_then _).trans
        (((spans (ends := ends)).then_id _).symm.trans
          (congrArg ((spans (ends := ends)).thenDo (centerRoute X)) ((transport ends).map_id _).symm))⟩,
      fun _ => P.identityMarked X.span.middle.old⟩⟩
  choose Y := ⟨⟨fun i => toLine (Y.route.component i), fun {i _j} f =>
    ((lines (ends := ends)).id_then _).trans
      ((congrArg toLine (readRoute J X Y f)).symm.trans (toLine_natural (Y.route.component i) (Y.model.map f)))⟩,
      fun i => Y.route.marked i⟩
  natural move := rowExt fun i => (toLine_natural _ (move.val.component i)).symm.trans
    (congrArg toLine (readMove J X move i))

private abbrev middleRows := (crossRows J X).endpoint (rowLower (ends := ends) J)

private def inputRows : RouteLift (row J ends) (fixedDiagram J X) (Nerve.identity _) :=
  ⟨MarkedComma.Object.route, fun move => move.property⟩

private def crossToCentre :
    Transformation (crossRows J X).functor (centerRows J X).atCenter.functor :=
  (crossRows J X).project (centerRows J X).atCenter (rowUpper J)
    fun Y => rowExt fun i => crossing_center (Y.route.component i)

private def crossToHalf :
    Transformation (crossRows J X).functor (middleRows J X).functor :=
  (crossRows J X).project (middleRows J X) (rowLower J) fun _ => rfl

private def halfToMiddle :
    Transformation (halfRows J X).functor (middleRows J X).functor :=
  (halfRows J X).project (middleRows J X) (rowLower J)
    fun Y => rowExt fun i => (crossing_half (Y.route.component i)).symm

private def halfToInput :
    Transformation (halfRows J X).functor (Nerve.identity (room J X)) :=
  (halfRows J X).project (inputRows J X) (rowUpper J) fun Y => rowExt fun i => half_original (Y.route.component i)

/-- The actual classification-row comma at a constant original span
    diagram contracts for any horizontal shape. The target diagram
    need not be constant, and its horizontal arrows need not be
    marked. All five comparisons are strictly natural along them. -/
def constantDiagramContraction : Contraction (room J X) :=
  ⟨(centerRows J X).center,
    .trans (.reverse (.step (Nerve.transformationHomotopy (halfToInput J X))))
      (.trans (.step (Nerve.transformationHomotopy (halfToMiddle J X)))
        (.trans (.reverse (.step (Nerve.transformationHomotopy (crossToHalf J X))))
          (.trans (.step (Nerve.transformationHomotopy (crossToCentre J X)))
            (.reverse (.step (Nerve.transformationHomotopy (centerRows J X).centerTransformation))))))⟩

end
end NatCubical.Glue.Sections.SignatureNativeVaryingMarkedTransportRows

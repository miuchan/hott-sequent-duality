import CubicalSignatureNativePointedRoofDecorations
import CubicalSignatureNativePointedEndpointFilling

namespace NatCubical.Glue.Sections.SignatureNativePointedRoofDecorations

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePointedRoofs (Model Arrow)
open SignatureNativePointedMappingPaths (factor factor_first factor_last factor_over factor_along factor_trajectory)
open SignatureNativePointedEndpointFilling (relativeEndsUniform)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (UniformFillers)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPathFibration
  (RelativeEnds relativeEnds relativeEndsMap)

universe u

noncomputable section

namespace PathChoices

variable {B : Context.{u}} {source target : Model B} (value : DecoratedRoof source target)

private abbrev apex := value.roof.apex.family
private abbrev w := value.roof.left.value.value
private abbrev s := value.sectionArrow.value
private abbrev q := value.roof.right.value.value
private abbrev U := (apex value).family.total
private abbrev A := source.family.family.total

private def start : Map (U value) (U value) := (w value).thenMap (s value)

private theorem start_base {d : Nat} (point : (U value).At d) : ((start value).apply point).1 = point.1 :=
  (value.sectionArrow.over ((w value).apply point)).trans (value.roof.left.value.over point)

private theorem start_image {d : Nat} (point : (U value).At d) :
    (w value).apply ((start value).apply point) = (w value).apply point :=
  congrArg (fun arrow => arrow.value.apply ((w value).apply point)) value.split

private def pathShape : PathLine (U value) (apex value).family.projection where
  line point := B.restrict point.1 CubeSub.weaken
  natural point sub := restrict_weaken_lift B point.1 sub
  endpoint side := if side then Map.identityMap _ else start value
  endpoint_at side point := by
    cases side
    · exact (start_base value point).trans (restrict_weaken_close B point.1 false).symm
    · exact (restrict_weaken_close B point.1 true).symm

private abbrev Compact {d : Nat} (point : (U value).At d) :=
  SmallDisplayedPaths.Member (apex value) (pathShape value) point

private def whole {d : Nat} {point : (U value).At d} (member : Compact value point) : (U value).At (d+1) :=
  (SmallDisplayedPaths.Member.encode member).value

private theorem whole_natural {d e : Nat} {point : (U value).At d}
    (member : Compact value point) (sub : CubeSub d e) :
    (U value).restrict (whole value member) sub.lift = whole value (SmallDisplayedPaths.Member.restrict member sub) :=
  congrArg (fun output : (pathShape value).displayed.total.At e => output.2.value)
    ((SmallDisplayedPaths.encodeMap (apex value) (pathShape value)).natural ⟨point, member⟩ sub)

private def Vertical {d : Nat} {point : (U value).At d} (member : Compact value point) : Prop :=
  (w value).apply (whole value member) = (A (source := source)).restrict ((w value).apply point) CubeSub.weaken

private theorem restrict_vertical {d e : Nat} {point : (U value).At d} {member : Compact value point}
    (fits : Vertical value member) (sub : CubeSub d e) :
    Vertical value (SmallDisplayedPaths.Member.restrict member sub) := by
  unfold Vertical at fits ⊢
  rw [← whole_natural, ← (w value).natural, fits, restrict_weaken_lift, (w value).natural]

private theorem subtype_heq {P : Type (u+1)} {F : P → Type u} {G : ∀ p : P, F p → Prop}
    {p p' : P} {a : Subtype (G p)} {b : Subtype (G p')} (parameter : p = p') (value : HEq a.val b.val) :
    HEq a b := by
  cases parameter
  exact heq_of_eq (Subtype.ext (eq_of_heq value))

private abbrev verticalDisplay : Displayed.{u+1,u} (U value) where
  fibre point := {member : Compact value point // Vertical value member}
  restrict member sub := ⟨SmallDisplayedPaths.Member.restrict member.val sub, restrict_vertical value member.property sub⟩
  identity member := subtype_heq (F := Compact value) (G := fun _ member => Vertical value member) ((U value).identity _) ((SmallDisplayedPaths.displayed (apex value) (pathShape value)).identity member.val)
  compose member first next := subtype_heq (F := Compact value) (G := fun _ member => Vertical value member) ((U value).compose _ first next)
    ((SmallDisplayedPaths.displayed (apex value) (pathShape value)).compose member.val first next)
  congruent := by
    intro d e point member first next same
    exact subtype_heq (F := Compact value) (G := fun _ member => Vertical value member) ((U value).congruent point same)
      ((SmallDisplayedPaths.displayed (apex value) (pathShape value)).congruent member.val same)

private abbrev selectedDisplay : Displayed.{u+1,u} B :=
  (apex value).family.sigma (verticalDisplay value)

private def pointAt {d : Nat} (point : (selectedDisplay value).total.At d) : (U value).At d :=
  ⟨point.1, point.2.1⟩

private def pathAt {d : Nat} (point : (selectedDisplay value).total.At d) : (U value).At (d+1) :=
  whole value point.2.2.val

private def request : Map (U value) (relativeEnds (w value)) where
  apply point := ⟨(A (source := source)).restrict ((w value).apply point) CubeSub.weaken,
    fun side => if side then point else (start value).apply point,
    fun side => by
      cases side
      · exact (start_image value point).trans (restrict_weaken_close (A (source := source)) ((w value).apply point) false).symm
      · exact (restrict_weaken_close (A (source := source)) ((w value).apply point) true).symm⟩
  natural point sub := RelativeEnds.ext (w value)
    ((restrict_weaken_lift (A (source := source)) ((w value).apply point) sub).trans
      (congrArg (fun base => (A (source := source)).restrict base CubeSub.weaken) ((w value).natural point sub)))
    (funext fun side => by cases side; exact (start value).natural point sub; rfl)

abbrev Literal := (relativeEndsMap (w value)).pullback (request value)

private def pack : Map (selectedDisplay value).total (Literal value) where
  apply point := ⟨(pointAt value point, pathAt value point), RelativeEnds.ext (w value) point.2.2.property
    (funext fun side => by cases side <;> exact SmallDisplayedPaths.Member.endpoint point.2.2.val _)⟩
  natural point sub := Subtype.ext (Prod.ext rfl (whole_natural value point.2.2.val sub))

private def rawMember {d : Nat} (input : (Literal value).At d) : (pathShape value).Member input.val.1 where
  value := input.val.2
  atLine := by
    have line := congrArg (fun ends : RelativeEnds (w value) d => ends.named) input.property
    exact (value.roof.left.value.over input.val.2).symm.trans
      ((congrArg source.family.family.projection.apply line).trans
        ((source.family.family.projection.natural ((w value).apply input.val.1) CubeSub.weaken).symm.trans
          (congrArg (fun name => B.restrict name CubeSub.weaken) (value.roof.left.value.over input.val.1))))
  endpoint side := by
    cases side
    · exact congrArg (fun ends : RelativeEnds (w value) d => ends.point false) input.property
    · exact congrArg (fun ends : RelativeEnds (w value) d => ends.point true) input.property

private theorem rawMember_decodes {d : Nat} (input : (Literal value).At d) :
    whole value (SmallDisplayedPaths.Member.decode (rawMember value input)) = input.val.2 :=
  congrArg PathLine.Member.value (SmallDisplayedPaths.Member.encode_decode (family := apex value) (rawMember value input))

private def unpackPoint {d : Nat} (input : (Literal value).At d) : (selectedDisplay value).total.At d :=
  ⟨input.val.1.1, ⟨input.val.1.2, ⟨SmallDisplayedPaths.Member.decode (rawMember value input),
    (congrArg (w value).apply (rawMember_decodes value input)).trans
      (congrArg (fun ends : RelativeEnds (w value) d => ends.named) input.property)⟩⟩⟩

private theorem pack_unpack {d : Nat} (input : (Literal value).At d) :
    (pack value).apply (unpackPoint value input) = input :=
  Subtype.ext (Prod.ext rfl (rawMember_decodes value input))

private theorem unpack_pack {d : Nat} (input : (selectedDisplay value).total.At d) :
    unpackPoint value ((pack value).apply input) = input := by
  have encoded : rawMember value ((pack value).apply input) = SmallDisplayedPaths.Member.encode input.2.2.val :=
    eq_of_heq (PathLine.Member.heq_value rfl rfl)
  have member : SmallDisplayedPaths.Member.decode (rawMember value ((pack value).apply input)) = input.2.2.val :=
    (congrArg SmallDisplayedPaths.Member.decode encoded).trans (SmallDisplayedPaths.Member.decode_encode _)
  exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Subtype.ext member))))

private def unpack : Map (Literal value) (selectedDisplay value).total where
  apply := unpackPoint value
  natural point sub := by
    have named := ((pack value).natural (unpackPoint value point) sub).symm.trans
      (congrArg (fun chosen => (Literal value).restrict chosen sub) (pack_unpack value point))
    exact (unpack_pack value _).symm.trans
      (congrArg (unpackPoint value) named)

private def project : Map (selectedDisplay value).total (U value) :=
  ⟨pointAt value, fun _ _ => rfl⟩

/-- The projection comes from the original marked endpoint-pair map
by its actual pullback and the compact presentation. -/
def projectionUniform : UniformFillers (over := project value) Cofibrations.original :=
  UniformFillers.retract (larger := (relativeEndsMap (w value)).pullbackProjection (request value))
    { intoDomain := pack value
      backDomain := unpack value
      intoBase := Map.identityMap _
      backBase := Map.identityMap _
      intoSquare := fun _ => rfl
      backSquare := fun _ => rfl
      domainCancel := unpack_pack value
      baseCancel := fun _ => rfl }
    ((relativeEndsUniform (w value) (Classical.choice value.roof.cover)).pullback (request value))

def chosenFamily : Fibrant.{u+1,u} B :=
  ⟨selectedDisplay value, DependentSum.composedKan (apex value).kan (projectionUniform value).kan⟩

private def literalPoint : Map B (Literal value) where
  apply point := ⟨(value.roof.apex.point.apply point, value.pointPath.line point), RelativeEnds.ext (w value)
    ((value.pointPath.lineAt point).trans
      (congrArg (fun named => (A (source := source)).restrict (named.apply point) CubeSub.weaken) value.roof.left.point_eq.symm))
    (funext fun side => by
      cases side
      · exact (congrArg (fun named => named.apply point) value.lower).trans
          (congrArg (fun named => (s value).apply (named.apply point)) value.roof.left.point_eq.symm)
      · exact congrArg (fun named => named.apply point) value.upper)⟩
  natural point sub := Subtype.ext (Prod.ext (value.roof.apex.point.natural point sub) (value.pointPath.natural point sub))

def chosenModel : Model B where
  family := chosenFamily value
  point := (literalPoint value).thenMap (unpack value)
  sectionAt := value.roof.apex.sectionAt

/-- The exact indicated line at the chosen point is the original decoration. -/
theorem chosenPoint_path {d : Nat} (point : B.At d) :
    pathAt value ((chosenModel value).point.apply point) = value.pointPath.line point :=
  rawMember_decodes value ((literalPoint value).apply point)

def projection : Arrow (chosenModel value) value.roof.apex :=
  ⟨⟨project value, fun _ => rfl⟩, rfl⟩

theorem projection_marked : SignatureNativePointedRoofs.Marked (projection value) :=
  ⟨projectionUniform value⟩

private def qTrajectory :
    RelativeMapHomotopy (chosenFamily value).family.projection target.family.family.projection where
  line point := (q value).apply (pathAt value point)
  lineAt point := (value.roof.right.value.over (pathAt value point)).trans
    (SmallDisplayedPaths.Member.encode point.2.2.val).atLine
  natural point sub := ((q value).natural (pathAt value point) sub.lift).trans
    (congrArg (q value).apply (whole_natural value point.2.2.val sub))

private theorem qTrajectory_lower :
    ((qTrajectory value).atEnd false).value =
      ((project value).thenMap (w value)).thenMap value.evaluate.arrow.value := by
  apply Map.equal_of_apply_eq
  intro d point
  exact ((q value).natural (pathAt value point) (CubeSub.close false)).trans
    (congrArg (q value).apply (SmallDisplayedPaths.Member.endpoint point.2.2.val false))

private theorem qTrajectory_upper :
    ((qTrajectory value).atEnd true).value = (project value).thenMap (q value) := by
  apply Map.equal_of_apply_eq
  intro d point
  exact ((q value).natural (pathAt value point) (CubeSub.close true)).trans
    (congrArg (q value).apply (SmallDisplayedPaths.Member.endpoint point.2.2.val true))

private def origin : Map (chosenFamily value).family.total (A (source := source)) :=
  (project value).thenMap (w value)

private theorem origin_over :
    (origin value).thenMap source.family.family.projection = (chosenFamily value).family.projection :=
  Map.equal_of_apply_eq fun point => value.roof.left.value.over ((project value).apply point)

private def normalizationValue : Map (chosenFamily value).family.total value.evaluate.apex.family.family.total :=
  factor value.evaluate.arrow (chosenFamily value).family.projection (origin value) (origin_over value)
    (qTrajectory value) (qTrajectory_lower value)

theorem normalization_trajectory {d : Nat} (point : (chosenFamily value).family.total.At d) :
    (SignatureNativeUniverseMappingPaths.trajectory value.evaluate.arrow).line
      ((SignatureNativeUniverseMappingPaths.readTriples value.evaluate.arrow).value.apply ((normalizationValue value).apply point)) =
      (q value).apply (pathAt value point) :=
  factor_trajectory value.evaluate.arrow (chosenFamily value).family.projection (origin value) (origin_over value)
    (qTrajectory value) (qTrajectory_lower value) point

/-- Push the actual chosen vertical line along the original right leg
and name it in the canonical mapping path of the evaluated map. -/
def normalization : Arrow (chosenModel value) value.evaluate.apex where
  value := ⟨normalizationValue value, fun point => congrArg (fun name => name.apply point)
    (factor_over value.evaluate.arrow (chosenFamily value).family.projection (origin value) (origin_over value)
      (qTrajectory value) (qTrajectory_lower value))⟩
  point_eq := factor_along value.evaluate.arrow (chosenFamily value).family.projection (origin value) (origin_over value)
    (qTrajectory value) (qTrajectory_lower value) (chosenModel value).point (Map.identityMap B) source.point
    (Map.equal_of_apply_eq source.sectionAt) value.evaluate.homotopy value.evaluate.lower
    value.roof.left.point_eq (fun point => congrArg (q value).apply (chosenPoint_path value point))

theorem normalization_left : (normalization value).thenMap value.evaluate.left =
    (projection value).thenMap value.roof.left := by
  apply Arrow.ext
  apply FamilyMap.equal_of_value_eq
  intro d point
  exact congrArg (fun name => name.apply point)
    (factor_first value.evaluate.arrow (chosenFamily value).family.projection (origin value) (origin_over value)
      (qTrajectory value) (qTrajectory_lower value))

theorem normalization_right : (normalization value).thenMap value.evaluate.right =
    (projection value).thenMap value.roof.right := by
  apply Arrow.ext
  apply FamilyMap.equal_of_value_eq
  intro d point
  exact congrArg (fun name => name.apply point)
    ((factor_last value.evaluate.arrow (chosenFamily value).family.projection (origin value) (origin_over value)
      (qTrajectory value) (qTrajectory_lower value)).trans (qTrajectory_upper value))

/-- Every actual decorated roof has a common strictly pointed refinement
with the canonical roof of its own coherent evaluation. -/
def resolvedRoof : SignatureNativePointedRoofs.Roof source target :=
  ⟨chosenModel value, (projection value).thenMap value.roof.left, (projection value).thenMap value.roof.right,
    SignatureNativePointedRoofs.Marked.thenMap (projection_marked value) value.roof.cover⟩

def refineOriginal : SignatureNativePointedRoofs.Refinement (resolvedRoof value) value.roof :=
  ⟨projection value, rfl, rfl⟩

def refineGraph : SignatureNativePointedRoofs.Refinement (resolvedRoof value) (graph value.evaluate).roof :=
  ⟨normalization value, normalization_left value, normalization_right value⟩

theorem evaluated_class :
    SignatureHypercoverLocalization.ofRoof value.roof =
      SignatureHypercoverLocalization.ofRoof (graph value.evaluate).roof :=
  (SignatureHypercoverLocalization.refine_eq (refineOriginal value)).symm.trans
    (SignatureHypercoverLocalization.refine_eq (refineGraph value))

end PathChoices

end
end NatCubical.Glue.Sections.SignatureNativePointedRoofDecorations

import CubicalSignatureNativeJointRoofReplacement
import CubicalSignatureNativePrefixPathSquareAction
import CubicalSignatureMarkedRoofPathCompletionMarking
import CubicalSignatureLocalizationTransformations
import CubicalSignatureMarkedSubcategoryCofinality

namespace NatCubical.Glue.Sections.SignatureNativeJointRoofMarkedFactor

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeJointRoofReplacement (Reedy reedyCategory joint pair pair_pre)
open SignatureNativePrefixPathSquareAction (Square Action)
open SignatureMarkedRoofPathCompletionMarking (actual_right_marked pullback_ext map_marked)
open SignatureMarkedRoofTargetChange (pull pull_left pull_right)
open SignatureCocycleNerveInitiality (Contraction)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle Pullback)
open GuardedCarrierReflection.Localization (MarkedFactor includeMaps)
open RoofLocalization (Inverse)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B}

set_option hygiene false in
local infixr:72 " ≫ₘ " => P.models.thenDo

/-- The actual upper path projection is marked when the arrow
    compares two marked arrows into the same original model. -/
def AmbientRight (P : Prefix B) : Prop :=
  ∀ {X Y T : P.models.Obj} (f : P.models.Hom X Y) (after : P.models.Hom Y T),
    P.Marked (f ≫ₘ after) → P.Marked after → P.Marked (P.paths f).right

variable {source target : P.models.Obj}

abbrev Cat := reedyCategory P source target

abbrev marks {R S : (Cat (P := P) (source := source) (target := target)).Obj}
    (refinement : (Cat (P := P) (source := source) (target := target)).Hom R S) := P.Marked refinement.value

theorem joint_commutes {R S : Reedy P source target} (f : (Cat (P := P) (source := source) (target := target)).Hom R S) :
    f.value ≫ₘ joint P S.roof = joint P R.roof :=
  (pair_pre f.value S.roof.left S.roof.right).trans
    ((congrArg (fun left => pair left (f.value ≫ₘ S.roof.right)) f.left).trans
      (congrArg (pair R.roof.left) f.right))

variable (paths : Action P) (upperMark : AmbientRight P)
  {R S : Reedy P source target} (f : (Cat (P := P) (source := source) (target := target)).Hom R S)

private abbrev start := R.roof.apex
private abbrev p := joint P R.roof
private abbrev q := joint P S.roof
private abbrev leftPath := P.paths (P.models.id (start (R := R)))
private abbrev rightPath := P.paths f.value
private abbrev jointPath := P.paths (p (R := R))

private def sourceSquare : Square P (P.models.id (start (R := R))) (p (R := R)) :=
  ⟨P.models.id _, p (R := R), rfl⟩

private def targetSquare : Square P f.value (p (R := R)) :=
  ⟨P.models.id _, q (S := S), (joint_commutes f).trans (P.models.id_then _).symm⟩

private abbrev projectSource := paths.map (sourceSquare (R := R))
private abbrev projectTarget := paths.map (targetSquare f)

private theorem sourceMarked : P.Marked (projectSource (R := R) paths) :=
  paths.map_marked (sourceSquare (R := R)) (P.identityMarked _) R.fib

private theorem targetMarked : P.Marked (projectTarget paths f) :=
  paths.map_marked (targetSquare f) (P.identityMarked _) S.fib

private abbrev combined := P.markedPullback (projectTarget paths f) (projectSource (R := R) paths) (sourceMarked (R := R) paths)
private abbrev cone := (combined paths f).val.cone

private abbrev toR := (cone paths f).right ≫ₘ (leftPath (R := R)).right
private abbrev toS := (cone paths f).left ≫ₘ (rightPath f).right

include upperMark in
private theorem toR_marked : P.Marked (toR paths f) :=
  P.composeMarked (actual_right_marked P.Marked P.hypercovers (targetMarked paths f) (cone paths f))
    (upperMark (P.models.id (start (R := R))) (P.models.id _) ((P.models.id_then _).symm ▸ P.identityMarked _) (P.identityMarked _))

include upperMark in
private theorem toS_marked : P.Marked (toS paths f) :=
  P.composeMarked (combined paths f).property
    (upperMark f.value S.roof.left (f.left.symm ▸ R.roof.cover) S.roof.cover)

private theorem upperCommutes : toS paths f ≫ₘ q (S := S) = toR paths f ≫ₘ p (R := R) :=
  (P.models.assoc _ _ _).trans
    ((congrArg (P.models.thenDo (cone paths f).left) (paths.right (targetSquare f)).symm).trans
      ((P.models.assoc _ _ _).symm.trans
        ((congrArg (P.models.thenDo · (jointPath (R := R)).right) (cone paths f).square).trans
          ((P.models.assoc _ _ _).trans
            ((congrArg (P.models.thenDo (cone paths f).right) (paths.right (sourceSquare (R := R)))).trans
              (P.models.assoc _ _ _).symm)))))

private def roof : Cocycle P.Marked source target where
  apex := (cone paths f).apex
  left := toR paths f ≫ₘ R.roof.left
  right := toR paths f ≫ₘ R.roof.right
  cover := P.composeMarked (toR_marked paths upperMark f) R.roof.cover

/-- The actual synchronized middle roof has the chosen joint
    fibration: its left projection is originally marked. -/
def middle : Reedy P source target where
  roof := roof paths upperMark f
  fib := by
    change P.Fibration (pair (toR paths f ≫ₘ R.roof.left) (toR paths f ≫ₘ R.roof.right))
    exact pair_pre (toR paths f) R.roof.left R.roof.right ▸ P.composeFib (P.markedFib (toR_marked paths upperMark f)) R.fib

def lower : (Cat (P := P) (source := source) (target := target)).Hom (middle paths upperMark f) R :=
  ⟨toR paths f, rfl, rfl⟩

def upper : (Cat (P := P) (source := source) (target := target)).Hom (middle paths upperMark f) S :=
  ⟨toS paths f,
    (congrArg (P.models.thenDo (toS paths f)) (SignatureNativeJointRoofReplacement.pair_left S.roof.left S.roof.right)).symm.trans
      ((P.models.assoc _ _ _).symm.trans
        ((congrArg (P.models.thenDo · (SignatureNativeJointRoofReplacement.product P source target).left)
          (upperCommutes paths f)).trans
          ((P.models.assoc _ _ _).trans
            (congrArg (P.models.thenDo (toR paths f)) (SignatureNativeJointRoofReplacement.pair_left R.roof.left R.roof.right))))),
    (congrArg (P.models.thenDo (toS paths f)) (SignatureNativeJointRoofReplacement.pair_right S.roof.left S.roof.right)).symm.trans
      ((P.models.assoc _ _ _).symm.trans
        ((congrArg (P.models.thenDo · (SignatureNativeJointRoofReplacement.product P source target).right)
          (upperCommutes paths f)).trans
          ((P.models.assoc _ _ _).trans
            (congrArg (P.models.thenDo (toR paths f)) (SignatureNativeJointRoofReplacement.pair_right R.roof.left R.roof.right)))))⟩

theorem lower_marked : marks (lower paths upperMark f) := toR_marked paths upperMark f

theorem upper_marked : marks (upper paths upperMark f) := toS_marked paths upperMark f

private theorem graphs_agree : (rightPath f).graph ≫ₘ projectTarget paths f =
    (leftPath (R := R)).graph ≫ₘ projectSource (R := R) paths :=
  (paths.graph (targetSquare f)).trans (paths.graph (sourceSquare (R := R))).symm

private abbrev graphValue := (cone paths f).lift (rightPath f).graph (leftPath (R := R)).graph (graphs_agree paths f)

private theorem graph_lower : graphValue paths f ≫ₘ toR paths f = P.models.id (start (R := R)) :=
  (P.models.assoc _ _ _).symm.trans
    ((congrArg (P.models.thenDo · (leftPath (R := R)).right) ((cone paths f).lift_right _ _ (graphs_agree paths f))).trans
      (leftPath (R := R)).graph_right)

private theorem graph_upper : graphValue paths f ≫ₘ toS paths f = f.value :=
  (P.models.assoc _ _ _).symm.trans
    ((congrArg (P.models.thenDo · (rightPath f).right) ((cone paths f).lift_left _ _ (graphs_agree paths f))).trans
      (rightPath f).graph_right)

/-- The original refinement is the graph followed by the marked
    upper projection. Both fixed legs are preserved strictly. -/
def graph : (Cat (P := P) (source := source) (target := target)).Hom R (middle paths upperMark f) :=
  ⟨graphValue paths f,
    (P.models.assoc _ _ _).symm.trans ((congrArg (P.models.thenDo · R.roof.left) (graph_lower paths f)).trans (P.models.id_then _)),
    (P.models.assoc _ _ _).symm.trans ((congrArg (P.models.thenDo · R.roof.right) (graph_lower paths f)).trans (P.models.id_then _))⟩

theorem graph_lower_eq : (Cat (P := P) (source := source) (target := target)).thenDo (graph paths upperMark f) (lower paths upperMark f) =
    (Cat (P := P) (source := source) (target := target)).id R :=
  Cocycle.Refinement.ext P.Marked (graph_lower paths f)

theorem graph_upper_eq : (Cat (P := P) (source := source) (target := target)).thenDo (graph paths upperMark f) (upper paths upperMark f) = f :=
  Cocycle.Refinement.ext P.Marked (graph_upper paths f)

def factor : MarkedFactor (C := Cat (P := P) (source := source) (target := target)) marks f :=
  ⟨middle paths upperMark f, graph paths upperMark f, lower paths upperMark f, upper paths upperMark f,
    graph_lower_eq paths upperMark f, graph_upper_eq paths upperMark f, lower_marked paths upperMark f, upper_marked paths upperMark f⟩

section VaryTarget

private abbrev A := (jointPath (R := R)).apex
private abbrev cover := projectSource (R := R) paths

private def stageRoof (f : (Cat (P := P) (source := source) (target := target)).Hom R S) : Cocycle P.Marked (A (R := R)) (A (R := R)) :=
  ⟨(rightPath f).apex, projectTarget paths f, projectTarget paths f, targetMarked paths f⟩

variable {T : Reedy P source target}
  (later : (Cat (P := P) (source := source) (target := target)).Hom R T)
  (step : (Cat (P := P) (source := source) (target := target)).Hom S T)
  (triangle : (Cat (P := P) (source := source) (target := target)).thenDo f step = later)

private def varySquare : Square P f.value later.value :=
  ⟨P.models.id _, step.value,
    (congrArg Cocycle.Refinement.value triangle).trans (P.models.id_then _).symm⟩

private theorem square_ext {X Y U V : P.models.Obj} {f : P.models.Hom X Y} {g : P.models.Hom U V}
    {a b : Square P f g} (source_eq : a.source = b.source) (target_eq : a.target = b.target) : a = b := by
  cases a
  cases b
  cases source_eq
  cases target_eq
  rfl

private theorem varyTarget : paths.map (varySquare f later step triangle) ≫ₘ projectTarget paths later = projectTarget paths f :=
  (paths.compose (varySquare f later step triangle) (targetSquare later)).symm.trans
    (congrArg paths.map (square_ext (P.models.id_then _) (joint_commutes step)))

private def stageMove : Cocycle.Refinement P.Marked (stageRoof paths f) (stageRoof paths later) :=
  ⟨paths.map (varySquare f later step triangle), varyTarget paths f later step triangle, varyTarget paths f later step triangle⟩

private abbrev pullStages := pull P.Marked P.hypercovers (cover (R := R) paths) (sourceMarked (R := R) paths) (A (R := R))

private abbrev changed := ((pullStages (R := R) paths).map (stageMove paths f later step triangle)).value

private theorem changed_first : changed paths f later step triangle ≫ₘ (cone paths later).left =
    (cone paths f).left ≫ₘ paths.map (varySquare f later step triangle) :=
  pull_left P.Marked P.hypercovers _ _ (stageMove paths f later step triangle)

private theorem changed_second : changed paths f later step triangle ≫ₘ (cone paths later).right = (cone paths f).right :=
  pull_right P.Marked P.hypercovers _ _ (stageMove paths f later step triangle)

private theorem changed_toR : changed paths f later step triangle ≫ₘ toR paths later = toR paths f :=
  (P.models.assoc _ _ _).symm.trans (congrArg (P.models.thenDo · (leftPath (R := R)).right)
    (changed_second paths f later step triangle))

/-- Move the synchronized roof by the marked change of the actual
    target-path apex, pulled back along the fixed source-path projection. -/
def vary : (Cat (P := P) (source := source) (target := target)).Hom (middle paths upperMark f) (middle paths upperMark later) :=
  ⟨changed paths f later step triangle,
    (P.models.assoc _ _ _).symm.trans (congrArg (P.models.thenDo · R.roof.left) (changed_toR paths f later step triangle)),
    (P.models.assoc _ _ _).symm.trans (congrArg (P.models.thenDo · R.roof.right) (changed_toR paths f later step triangle))⟩

theorem vary_marked (mark : marks step) : marks (vary paths upperMark f later step triangle) :=
  map_marked P.Marked P.hypercovers (cover (R := R) paths) (sourceMarked (R := R) paths)
    (stageMove paths f later step triangle) (cover (R := R) paths)
    (paths.map_marked (varySquare f later step triangle) (P.identityMarked _) (P.markedFib mark))

theorem vary_lower : (Cat (P := P) (source := source) (target := target)).thenDo (vary paths upperMark f later step triangle)
    (lower paths upperMark later) = lower paths upperMark f :=
  Cocycle.Refinement.ext P.Marked (changed_toR paths f later step triangle)

theorem vary_upper : (Cat (P := P) (source := source) (target := target)).thenDo (vary paths upperMark f later step triangle)
    (upper paths upperMark later) = (Cat (P := P) (source := source) (target := target)).thenDo (upper paths upperMark f) step := by
  apply Cocycle.Refinement.ext P.Marked
  exact (P.models.assoc _ _ _).symm.trans
    ((congrArg (P.models.thenDo · (rightPath later).right) (changed_first paths f later step triangle)).trans
      ((P.models.assoc _ _ _).trans
        ((congrArg (P.models.thenDo (cone paths f).left) (paths.right (varySquare f later step triangle))).trans
          (P.models.assoc _ _ _).symm)))

theorem vary_graph : (Cat (P := P) (source := source) (target := target)).thenDo (graph paths upperMark f)
    (vary paths upperMark f later step triangle) = graph paths upperMark later := by
  apply Cocycle.Refinement.ext P.Marked
  apply pullback_ext (cone paths later)
  · exact (P.models.assoc _ _ _).trans
      ((congrArg (P.models.thenDo (graphValue paths f)) (changed_first paths f later step triangle)).trans
        ((P.models.assoc _ _ _).symm.trans
          ((congrArg (P.models.thenDo · (paths.map (varySquare f later step triangle))) ((cone paths f).lift_left _ _ (graphs_agree paths f))).trans
            ((paths.graph (varySquare f later step triangle)).trans
              ((P.models.id_then _).trans ((cone paths later).lift_left _ _ (graphs_agree paths later)).symm)))))
  · exact (P.models.assoc _ _ _).trans
      ((congrArg (P.models.thenDo (graphValue paths f)) (changed_second paths f later step triangle)).trans
        (((cone paths f).lift_right _ _ (graphs_agree paths f)).trans ((cone paths later).lift_right _ _ (graphs_agree paths later)).symm))

end VaryTarget

section Cofinality

private abbrev identities (R : Reedy P source target) := P.identityMarked R.roof.apex

private theorem composition {R S T : Reedy P source target}
    {f : (Cat (P := P) (source := source) (target := target)).Hom R S}
    {g : (Cat (P := P) (source := source) (target := target)).Hom S T} (first : marks f) (next : marks g) :
    marks ((Cat (P := P) (source := source) (target := target)).thenDo f g) := P.composeMarked first next

open SignatureMarkedSubcategoryCofinality (Factors Comma)

abbrev markedCategory (P : Prefix B) (source target : P.models.Obj) :=
  SignatureMarkedSubcategoryCofinality.category (marks (P := P) (source := source) (target := target)) identities composition

abbrev includeMarked (P : Prefix B) (source target : P.models.Obj) :=
  SignatureMarkedSubcategoryCofinality.include_ (marks (P := P) (source := source) (target := target)) identities composition

private theorem stage_identity (f : (Cat (P := P) (source := source) (target := target)).Hom R S)
    (eq : (Cat (P := P) (source := source) (target := target)).thenDo f ((Cat (P := P) (source := source) (target := target)).id S) = f) :
    stageMove paths f f ((Cat (P := P) (source := source) (target := target)).id S) eq =
      (Cocycle.category P.Marked (A (R := R)) (A (R := R))).id (stageRoof paths f) :=
  Cocycle.Refinement.ext P.Marked ((congrArg paths.map (square_ext rfl rfl)).trans (paths.identity f.value))

private theorem stage_comp {S' T' : Reedy P source target}
    (first : (Cat (P := P) (source := source) (target := target)).Hom R S)
    (next : (Cat (P := P) (source := source) (target := target)).Hom R S')
    (last : (Cat (P := P) (source := source) (target := target)).Hom R T')
    (step : (Cat (P := P) (source := source) (target := target)).Hom S S')
    (after : (Cat (P := P) (source := source) (target := target)).Hom S' T')
    (left : (Cat (P := P) (source := source) (target := target)).thenDo first step = next)
    (right : (Cat (P := P) (source := source) (target := target)).thenDo next after = last)
    (both : (Cat (P := P) (source := source) (target := target)).thenDo first
      ((Cat (P := P) (source := source) (target := target)).thenDo step after) = last) :
    stageMove paths first last ((Cat (P := P) (source := source) (target := target)).thenDo step after) both =
      (Cocycle.category P.Marked (A (R := R)) (A (R := R))).thenDo (stageMove paths first next step left)
        (stageMove paths next last after right) := by
  have reads : varySquare first last ((Cat (P := P) (source := source) (target := target)).thenDo step after) both =
      (varySquare first next step left).thenDo (varySquare next last after right) :=
    square_ext (P.models.id_then _).symm rfl
  exact Cocycle.Refinement.ext P.Marked ((congrArg paths.map reads).trans
    (paths.compose (varySquare first next step left) (varySquare next last after right)))

private def factors (R : Reedy P source target) : Factors
    (marks (P := P) (source := source) (target := target)) identities composition R where
  factor object := factor paths upperMark object.route
  map {first next} f := vary paths upperMark first.route next.route f.val.val f.property
  marked {first next} f := vary_marked paths upperMark first.route next.route f.val.val f.property f.val.property
  graph {first next} f := vary_graph paths upperMark first.route next.route f.val.val f.property
  left {first next} f := vary_lower paths upperMark first.route next.route f.val.val f.property
  right {first next} f := vary_upper paths upperMark first.route next.route f.val.val f.property
  identity first := by
    apply Cocycle.Refinement.ext P.Marked
    exact (congrArg (fun map => ((pullStages (R := R) paths).map map).value) (stage_identity paths first.route _)).trans
      (congrArg Cocycle.Refinement.value ((pullStages (R := R) paths).map_id (stageRoof paths first.route)))
  compose {first mid last} f g := by
    apply Cocycle.Refinement.ext P.Marked
    exact (congrArg (fun map => ((pullStages (R := R) paths).map map).value)
      (stage_comp paths first.route mid.route last.route f.val.val g.val.val f.property g.property _)).trans
      (congrArg Cocycle.Refinement.value ((pullStages (R := R) paths).map_comp
        (stageMove paths first.route mid.route f.val.val f.property) (stageMove paths mid.route last.route g.val.val g.property)))

/-- Each original comma under the marked inclusion of jointly fibrant
    roofs contracts by the synchronized factors, in all ordinal degrees. -/
def commaContraction (R : Reedy P source target) : Contraction (Comma
    (marks (P := P) (source := source) (target := target)) identities composition R) :=
  SignatureMarkedSubcategoryCofinality.contraction (factors paths upperMark R)

end Cofinality

end
end NatCubical.Glue.Sections.SignatureNativeJointRoofMarkedFactor

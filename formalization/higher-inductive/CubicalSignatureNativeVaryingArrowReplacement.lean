import CubicalSignatureNativeCoarseLineRoofReplacement
import SyntacticCwFHammockReversalData

namespace NatCubical.Glue.Sections.SignatureNativeVaryingArrowReplacement

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativeMarkedTransportRowLifts (RelativeEndpointFills earlierLine lineLift lineLift_marked)
open SignatureMarkedRowCartesianLifts (diagram_base factor_base factor_project)
open SignatureNativeSignedPathEvaluationPullback (choose evaluation choose_apex_earlier choose_left_earlier)
open SignatureNativeVaryingSignedPathFunctor (paths)
open SignatureNativeVaryingSignedPathSection (sectionMap section_evaluation)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open RoofLocalization (Inverse)
open GuardedCarrierReflection.LocalizedEquivalence (compose)
open SignatureNativeMixedCodeLineExtension (Marked)
open RoofNerves
open SyntacticCwF.Hammock.Reversals (WeakArrow)
open SignatureSimplicialFibrantReduction (nativeRealization)

universe u j

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}

private abbrev lines := SignatureNativePrefixCodeLineModels.category ends

private theorem mark_respects {X Y X' Y' : P.models.Obj}
    {first : P.models.Hom X Y} {next : P.models.Hom X' Y'}
    (source : X = X') (target : Y = Y') (same : HEq first next) (marked : P.Marked next) : P.Marked first := by
  cases source
  cases target
  exact (eq_of_heq same).symm ▸ marked

section Diagram

variable {J : SortCategory.{j,j}} {X Y : Functor J (lines (ends := ends))}
  (edge : Transformation X Y) (coarse : ∀ i, P.Marked (edge.component i).native.old)
  (fills : RelativeEndpointFills ends)

private abbrev earlier := earlierLine ends

private def onEarlier : Transformation (X.comp earlier) (Y.comp earlier) where
  component i := (edge.component i).native.old
  natural f := congrArg (fun a => a.native.old) (edge.natural f)

private abbrev chosen (i : J.Obj) :=
  lineLift ends (Y.obj i) ((edge.component i).native.old) (fills _ (coarse i))

abbrev reindexed :=
  SignatureMarkedRowCartesianLifts.diagram earlier Y (X.comp earlier) (onEarlier edge) (chosen edge coarse fills)

abbrev toTarget :=
  SignatureMarkedRowCartesianLifts.project earlier Y (X.comp earlier) (onEarlier edge) (chosen edge coarse fills)

private theorem toTarget_marked (i : J.Obj) : Marked P ends ((toTarget edge coarse fills).component i) :=
  lineLift_marked ends (Y.obj i) _ _ (coarse i)

private def identityEarlier : Transformation (X.comp earlier) (X.comp earlier) where
  component i := P.models.id (X.obj i).old
  natural _ := (P.models.then_id _).trans (P.models.id_then _).symm

def toReindexed : Transformation X (reindexed edge coarse fills) :=
  SignatureMarkedRowCartesianLifts.factor earlier Y (X.comp earlier) (onEarlier edge) (chosen edge coarse fills)
    rfl (identityEarlier (X := X)) edge (fun i => (P.models.id_then (edge.component i).native.old).symm)

theorem toReindexed_earlier (i : J.Obj) :
    ((toReindexed edge coarse fills).component i).native.old = P.models.id (X.obj i).old :=
  factor_base earlier Y (X.comp earlier) (onEarlier edge) (chosen edge coarse fills)
    rfl (identityEarlier (X := X)) edge (fun i => (P.models.id_then (edge.component i).native.old).symm) i

private theorem toReindexed_projects (i : J.Obj) :
    ((toReindexed edge coarse fills).component i).thenMap ((toTarget edge coarse fills).component i) = edge.component i :=
  factor_project earlier Y (X.comp earlier) (onEarlier edge) (chosen edge coarse fills)
    rfl (identityEarlier (X := X)) edge (fun i => (P.models.id_then (edge.component i).native.old).symm) i

abbrev chosenPath (i : J.Obj) := choose ((toReindexed edge coarse fills).component i) false
private abbrev pathCone (i : J.Obj) := (chosenPath edge coarse fills i).line

/-- The whole signed mapping path of a changing weak arrow, formed
after its actual relative signed-table reindexing. -/
def replacement : Functor J (lines (ends := ends)) :=
  SignatureDiagramPathPullback.diagram (paths ends) (evaluation ends false)
    (toReindexed edge coarse fills) (pathCone edge coarse fills)

def back : Transformation (replacement edge coarse fills) X :=
  SignatureDiagramPathPullback.back (paths ends) (evaluation ends false)
    (toReindexed edge coarse fills) (pathCone edge coarse fills)

theorem replacement_path_natural {i k : J.Obj} (f : J.Hom i k) :
    ((replacement edge coarse fills).map f).thenMap (chosenPath edge coarse fills k).line.right =
      (chosenPath edge coarse fills i).line.right.thenMap ((paths ends).map ((reindexed edge coarse fills).map f)) :=
  (chosenPath edge coarse fills k).line.lift_right _ _ _

private def toReindexedEnd : Transformation (replacement edge coarse fills) (reindexed edge coarse fills) :=
  SignatureDiagramPathPullback.forward (paths ends) (evaluation ends false) (evaluation ends true)
    (toReindexed edge coarse fills) (pathCone edge coarse fills)

def advance : Transformation (replacement edge coarse fills) Y :=
  compose (toReindexedEnd edge coarse fills) (toTarget edge coarse fills)

def graph : Transformation X (replacement edge coarse fills) :=
  SignatureDiagramPathPullback.graph (paths ends) (evaluation ends false)
    (toReindexed edge coarse fills) (pathCone edge coarse fills)
    (sectionMap ends) (fun Z => section_evaluation ends Z false)

theorem back_marked (i : J.Obj) : Marked P ends ((back edge coarse fills).component i) :=
  (chosenPath edge coarse fills i).leftMarked

theorem advance_marked (i : J.Obj) : Marked P ends ((advance edge coarse fills).component i) :=
  (SignatureNativeMarkedTransportRowLifts.lineMarks ends).compose
    (SignatureNativeVerticalPathReplacementMark.upper_marked ((toReindexed edge coarse fills).component i)
      rfl (heq_of_eq (toReindexed_earlier edge coarse fills i))) (toTarget_marked edge coarse fills i)

theorem graph_back (i : J.Obj) :
    ((graph edge coarse fills).component i).thenMap ((back edge coarse fills).component i) = Arrow.id (X.obj i) :=
  SignatureDiagramPathPullback.graph_back (paths ends) (evaluation ends false)
    (toReindexed edge coarse fills) (pathCone edge coarse fills) (sectionMap ends) (fun Z => section_evaluation ends Z false) i

theorem graph_advance (i : J.Obj) :
    ((graph edge coarse fills).component i).thenMap ((advance edge coarse fills).component i) = edge.component i :=
  ((lines (ends := ends)).assoc _ _ _).symm.trans
    ((congrArg (fun m => (lines (ends := ends)).thenDo m ((toTarget edge coarse fills).component i))
      (SignatureDiagramPathPullback.graph_forward (paths ends) (evaluation ends false) (evaluation ends true)
        (toReindexed edge coarse fills) (pathCone edge coarse fills) (sectionMap ends)
        (fun Z => section_evaluation ends Z false) (fun Z => section_evaluation ends Z true) i)).trans
        (toReindexed_projects edge coarse fills i))

theorem replacement_old (i : J.Obj) :
    ((replacement edge coarse fills).obj i).old = (X.obj i).old :=
  choose_apex_earlier _ false

theorem back_old (i : J.Obj) :
    HEq ((back edge coarse fills).component i).native.old (P.models.id (X.obj i).old) :=
  choose_left_earlier _ false

private theorem square_over_identity {C : SortCategory} {A A' D D' : C.Obj}
    (first : A = A') (next : D = D') (a : C.Hom A A') (b : C.Hom D D')
    (m : C.Hom A D) (n : C.Hom A' D') (readsA : HEq a (C.id A')) (readsD : HEq b (C.id D'))
    (commutes : C.thenDo m b = C.thenDo a n) : HEq m n := by
  cases first
  cases next
  exact heq_of_eq ((C.then_id m).symm.trans
    ((congrArg (C.thenDo m) (eq_of_heq readsD)).symm.trans
      (commutes.trans ((congrArg (fun g => C.thenDo g n) (eq_of_heq readsA)).trans (C.id_then n)))))

/-- Every original weak square is rebuilt over its unchanged earlier
source arrow. This is literal equality of earlier diagrams. -/
theorem replacement_map_old {i k : J.Obj} (f : J.Hom i k) :
    HEq ((replacement edge coarse fills).map f).native.old (X.map f).native.old :=
  square_over_identity (replacement_old edge coarse fills i) (replacement_old edge coarse fills k)
    _ _ _ _ (back_old edge coarse fills i) (back_old edge coarse fills k)
    (congrArg (fun a => a.native.old) ((back edge coarse fills).natural f))

theorem replacement_base :
    (replacement edge coarse fills).comp (earlierLine ends) = X.comp (earlierLine ends) :=
  Functor.ext_pointwise (replacement_old edge coarse fills) (replacement_map_old edge coarse fills)

private theorem split_over_identity {C : SortCategory} {A D : C.Obj} (same : D = A)
    (a : C.Hom A D) (b : C.Hom D A) (reads : HEq b (C.id A))
    (commutes : C.thenDo a b = C.id A) : HEq a (C.id A) := by
  cases same
  exact heq_of_eq ((C.then_id a).symm.trans
    ((congrArg (C.thenDo a) (eq_of_heq reads)).symm.trans commutes))

theorem graph_old (i : J.Obj) :
    HEq ((graph edge coarse fills).component i).native.old (P.models.id (X.obj i).old) :=
  split_over_identity (replacement_old edge coarse fills i) _ _ (back_old edge coarse fills i)
    (congrArg (fun a => a.native.old) (graph_back edge coarse fills i))

private theorem factors_over_identity {C : SortCategory} {A D Y : C.Obj} (same : D = A)
    (a : C.Hom A D) (b : C.Hom D Y) (f : C.Hom A Y) (reads : HEq a (C.id A))
    (factors : C.thenDo a b = f) : HEq b f := by
  cases same
  exact heq_of_eq ((C.id_then b).symm.trans
    ((congrArg (fun g => C.thenDo g b) (eq_of_heq reads)).symm.trans factors))

theorem advance_old (i : J.Obj) :
    HEq ((advance edge coarse fills).component i).native.old (edge.component i).native.old :=
  factors_over_identity (replacement_old edge coarse fills i) _ _ _ (graph_old edge coarse fills i)
    (congrArg (fun a => a.native.old) (graph_advance edge coarse fills i))

end Diagram

section AllArrows

private abbrev W := SignatureNativeVaryingMarkedTransportRows.lineMarks ends

/-- The inputs are all earlier-marked arrows between original signed
lines. A move is any actual commuting coarse-marked square. -/
abbrev Inputs (ends : Bool → Endpoint S) :=
  WeakArrow.category (SignatureNativeVaryingMarkedTransportRows.lineMarks ends)

def source : Functor (Inputs ends) (lines (ends := ends)) where
  obj f := f.source
  map square := square.source
  map_id _ := rfl
  map_comp _ _ := rfl

def target : Functor (Inputs ends) (lines (ends := ends)) where
  obj f := f.target
  map square := square.target
  map_id _ := rfl
  map_comp _ _ := rfl

def arrows : Transformation (source (ends := ends)) (target (ends := ends)) where
  component f := f.value
  natural square := square.commutes.symm

private theorem coarse (f : (Inputs ends).Obj) : P.Marked f.value.native.old :=
  f.weak

variable (fills : RelativeEndpointFills ends)

/-- Single natural choice across all varying original marked-arrow
squares, retaining both original signed endpoint equations. -/
abbrev middle := replacement (arrows (ends := ends)) coarse fills

abbrev left := back (arrows (ends := ends)) coarse fills
abbrev right := advance (arrows (ends := ends)) coarse fills
abbrev sectionOf := graph (arrows (ends := ends)) coarse fills

theorem left_marked (f : (Inputs ends).Obj) : Marked P ends ((left fills).component f) :=
  back_marked arrows coarse fills f

theorem right_marked (f : (Inputs ends).Obj) : Marked P ends ((right fills).component f) :=
  advance_marked arrows coarse fills f

theorem section_left (f : (Inputs ends).Obj) :
    ((sectionOf fills).component f).thenMap ((left fills).component f) = Arrow.id f.source :=
  graph_back arrows coarse fills f

theorem section_right (f : (Inputs ends).Obj) :
    ((sectionOf fills).component f).thenMap ((right fills).component f) = f.value :=
  graph_advance arrows coarse fills f

theorem middle_map_marked {f g : (Inputs ends).Obj} (square : (Inputs ends).Hom f g) :
    P.Marked ((middle fills).map square).native.old :=
  mark_respects (replacement_old arrows coarse fills f) (replacement_old arrows coarse fills g)
    (replacement_map_old arrows coarse fills square) square.sourceWeak

theorem section_coarse (f : (Inputs ends).Obj) : P.Marked ((sectionOf fills).component f).native.old :=
  mark_respects rfl (replacement_old arrows coarse fills f) (graph_old arrows coarse fills f)
    (P.identityMarked f.source.old)

private theorem square_ext {f g : (Inputs ends).Obj} {a b : (Inputs ends).Hom f g}
    (first : a.source = b.source) (next : a.target = b.target) : a = b := by
  cases a
  cases b
  cases first
  cases next
  rfl

/-- Original marked arrows form a full subcategory of the coarse
arrow category. The squares still allow arbitrary coarse refinements. -/
def OriginalInputs (ends : Bool → Endpoint S) : SortCategory.{u+1,u+1} where
  Obj := {f : (Inputs ends).Obj // Marked P ends f.value}
  Hom f g := (Inputs ends).Hom f.val g.val
  id f := (Inputs ends).id f.val
  thenDo := (Inputs ends).thenDo
  id_then f := (Inputs ends).id_then f
  then_id f := (Inputs ends).then_id f
  assoc f g h := (Inputs ends).assoc f g h

def includeOriginal : Functor (OriginalInputs ends) (Inputs ends) where
  obj := Subtype.val
  map := id
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Replace a varying weak arrow and every commuting weak square by
an original marked arrow and its actual commuting square. -/
def replaceArrow : Functor (Inputs ends) (OriginalInputs ends) where
  obj f := ⟨⟨(middle fills).obj f, f.target, (right fills).component f, (right_marked fills f).1⟩,
    right_marked fills f⟩
  map square := ⟨(middle fills).map square, square.target, middle_map_marked fills square, square.targetWeak,
    ((right fills).natural square).symm⟩
  map_id f := square_ext ((middle fills).map_id f) rfl
  map_comp f g := square_ext ((middle fills).map_comp f g) rfl

private def coarseUnit :
    Transformation (Nerve.identity (Inputs ends)) ((replaceArrow fills).comp includeOriginal) where
  component f := ⟨(sectionOf fills).component f, (lines (ends := ends)).id f.target,
    section_coarse fills f, P.identityMarked f.target.old,
    ((lines (ends := ends)).then_id _).trans (section_right fills f).symm⟩
  natural square := square_ext ((sectionOf fills).natural square)
    (((lines (ends := ends)).then_id _).trans ((lines (ends := ends)).id_then _).symm)

private def originalUnit :
    Transformation (Nerve.identity (OriginalInputs ends)) (includeOriginal.comp (replaceArrow fills)) where
  component f := (coarseUnit fills).component f.val
  natural square := (coarseUnit fills).natural square

/-- These are the nerves of the actual arrow categories, with both
endpoints allowed to move in each square. Their comparison uses the
strict graph transformations on the whole arrow diagrams. -/
def arrowNerveInverse :
    Inverse (nativeRealization.nerveFunctor.map (includeOriginal (ends := ends))) := by
  let eval := nativeRealization
  let F := includeOriginal (ends := ends)
  let G := replaceArrow fills
  exact ⟨eval.nerveFunctor.map G,
    (eval.nerveFunctor.map_comp F G).symm.trans
      ((eval.nerveZigzag (.step (Nerve.transformationHomotopy (originalUnit fills)))).symm.trans
        (eval.nerveFunctor.map_id _)),
    (eval.nerveFunctor.map_comp G F).symm.trans
      ((eval.nerveZigzag (.step (Nerve.transformationHomotopy (coarseUnit fills)))).symm.trans
        (eval.nerveFunctor.map_id _))⟩

end AllArrows

end
end NatCubical.Glue.Sections.SignatureNativeVaryingArrowReplacement

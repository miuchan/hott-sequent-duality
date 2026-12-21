import CubicalSignatureNativeCheckedTorusRoofDiagramRefinements
import CubicalSignatureRelativeDiagramRefinements

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusRelativeRoofs

open PrincipalMatching (SortCategory)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeSmallAttachmentRoofConnector (Roof Marks)
open SignatureNativeSmallAttachmentPhysicalRefinement (ReifiedMotion)
open SignatureNativeCheckedTorusRoofGraphFunctor (roofCategory graphRefinement)
open SignatureNativeCheckedTorusStationaryCommonRoof (refinePushed refinePushed_marked)
open SignatureNativeSmallAttachmentStationaryCommonRoof (toUpper)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor Inverse)
open RoofNerves

universe u w x

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  {X Y : Model (attachment site.input Globular.{u})}

private abbrev C := roofCategory site X Y
private abbrev W := @SignatureCocycleHypercovers.marked _ (@Marks K P site.input Globular.{u}) X Y
private abbrev H := @SignatureCocycleHypercovers.hypercovers _ (@Marks K P site.input Globular.{u})
  (SignatureNativeSmallAttachmentHypercovers.hypercovers (attachment site.input Globular.{u})) X Y

private structure Preparation (R : (C site (X := X) (Y := Y)).Obj) where
  source : (C site).Obj
  cover : (C site).Hom source R
  marked : W site cover
  upper : (C site).Obj
  read : (C site).Hom source upper

private def stationary
    (small : ∀ M : P.models.Obj, Small.{u} (site.input.space M))
    (R : Roof site.input Globular.{u} (X := X) (Y := Y))
    (motion : ReifiedMotion site.input Globular.{u} R) : Preparation site R := by
  let pull := (H site).baseChange (graphRefinement site small (R := R))
    (refinePushed site small motion) (refinePushed_marked site small motion)
  exact ⟨pull.val.apex, pull.val.left, pull.property, motion.upper,
    (C site).thenDo pull.val.right (toUpper site.input Globular.{u} motion)⟩

private def identity (R : (C site (X := X) (Y := Y)).Obj) : Preparation site R :=
  ⟨R, (C site).id R, (H site).identities R, R, (C site).id R⟩

variable (small : ∀ M : P.models.Obj, Small.{u} (site.input.space M))
  {J : SortCategory.{w,x}} (number : SignatureFiniteDiagramRefinements.FiniteOutgoing J)
  (original : Functor J (C site (X := X) (Y := Y)))
  (motions : ∀ i, ReifiedMotion site.input Globular.{u} (original.obj i))
  (boundary : J.Obj → Prop) [DecidablePred boundary]
  (closed : ∀ {i j}, J.Hom i j → boundary i → boundary j)

private def atNode (i : J.Obj) : Preparation site (original.obj i) :=
  if boundary i then identity site (original.obj i) else stationary site small (original.obj i) (motions i)

local notation "P(" i ")" => atNode site small original motions boundary i

private theorem atNode_boundary (i : J.Obj) (onBoundary : boundary i) :
    P(i) = identity site (original.obj i) := by
  unfold atNode
  exact ite_eq_left onBoundary

private theorem atNode_interior (i : J.Obj) (interior : ¬ boundary i) :
    P(i) = stationary site small (original.obj i) (motions i) := by
  unfold atNode
  exact ite_eq_right interior

private def inverted (i : J.Obj) (onBoundary : boundary i) : Inverse P(i).cover := by
  have inverse : Inverse (identity site (original.obj i)).cover :=
    ⟨(C site).id (original.obj i), (C site).id_then _, (C site).id_then _⟩
  exact (atNode_boundary site small original motions boundary i onBoundary).symm ▸ inverse

abbrev upper (i : J.Obj) := P(i).upper

theorem upper_boundary (i : J.Obj) (onBoundary : boundary i) :
    upper site small original motions boundary i = original.obj i :=
  congrArg Preparation.upper (atNode_boundary site small original motions boundary i onBoundary)

theorem upper_interior (i : J.Obj) (interior : ¬ boundary i) :
    upper site small original motions boundary i = (motions i).upper :=
  congrArg Preparation.upper (atNode_interior site small original motions boundary i interior)

open SignatureRelativeDiagramRefinements in
/-- Retain a previously specified forward-closed boundary without changing
    its roofs or its refinements, and synchronize the interior stationary covers. -/
abbrev refined := relativeFinite (W site) (H site) number original
  (fun i => P(i).source) (fun i => P(i).cover) (fun i => P(i).marked)
  boundary (@closed) (inverted site small original motions boundary)

open SignatureRelativeDiagramRefinements in
abbrev comparison := relativeComparison (W site) (H site) number original
  (fun i => P(i).source) (fun i => P(i).cover) (fun i => P(i).marked)
  boundary (@closed) (inverted site small original motions boundary)

open SignatureRelativeDiagramRefinements in
abbrev comparison_marked := relativeMarked (W site) (H site) number original
  (fun i => P(i).source) (fun i => P(i).cover) (fun i => P(i).marked)
  boundary (@closed) (inverted site small original motions boundary)

open SignatureRelativeDiagramRefinements in
abbrev fixedObject := relativeObjectAt (W site) (H site) number original
  (fun i => P(i).source) (fun i => P(i).cover) (fun i => P(i).marked)
  boundary (@closed) (inverted site small original motions boundary)

open SignatureRelativeDiagramRefinements in
abbrev fixedEdge {i j : J.Obj} (edge : J.Hom i j) := relativeMapAt (W site) (H site) number original
  (fun i => P(i).source) (fun i => P(i).cover) (fun i => P(i).marked)
  boundary (@closed) (inverted site small original motions boundary) edge

open SignatureRelativeDiagramRefinements in
abbrev fixedComponent := relativeComponentAt (W site) (H site) number original
  (fun i => P(i).source) (fun i => P(i).cover) (fun i => P(i).marked)
  boundary (@closed) (inverted site small original motions boundary)

open SignatureRelativeDiagramRefinements in
abbrev fixedRestriction {A : SortCategory} (shape : Functor A J) :=
  relativeRestriction (W site) (H site) number original
    (fun i => P(i).source) (fun i => P(i).cover) (fun i => P(i).marked)
    boundary (@closed) (inverted site small original motions boundary) shape

abbrev homotopy := Nerve.transformationHomotopy (comparison site small number original motions boundary (@closed))

open SignatureRelativeDiagramRefinements in
private abbrev branch {i j : J.Obj} (edge : J.Hom i j) :=
  relativeBranch (W site) (H site) number original (fun i => P(i).source) (fun i => P(i).cover) (fun i => P(i).marked)
    boundary (@closed) (inverted site small original motions boundary) edge

/-- At an already selected target boundary the branch reads that exact
    roof. At an interior target it reads the supplied stationary upper. -/
def upperBranch {i j : J.Obj} (edge : J.Hom i j) : (C site).Hom
    ((refined site small number original motions boundary (@closed)).obj i)
    (upper site small original motions boundary j) :=
  (C site).thenDo (branch site small number original motions boundary (@closed) edge) P(j).read

abbrev branchTriangle {i j : J.Obj} (edge : J.Hom i j) :=
  SignatureRelativeDiagramRefinements.relativeBranch_triangle (W site) (H site) number original
    (fun i => P(i).source) (fun i => P(i).cover) (fun i => P(i).marked)
    boundary (@closed) (inverted site small original motions boundary) edge

theorem upperBranch_compose {i j k : J.Obj} (first : J.Hom i j) (next : J.Hom j k) :
    (C site).thenDo ((refined site small number original motions boundary (@closed)).map first)
      (upperBranch site small number original motions boundary (@closed) next) =
    upperBranch site small number original motions boundary (@closed) (J.thenDo first next) := by
  let C := C site (X := X) (Y := Y)
  let finish := branch site small number original motions boundary (@closed) next
  let start := (refined site small number original motions boundary (@closed)).map first
  have reads := SignatureRelativeDiagramRefinements.relativeBranch_compose (W site) (H site) number original
    (fun i => P(i).source) (fun i => P(i).cover) (fun i => P(i).marked)
    boundary (@closed) (inverted site small original motions boundary) first next
  exact (C.assoc start finish P(k).read).symm.trans (congrArg (fun edge => C.thenDo edge P(k).read) reads)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusRelativeRoofs

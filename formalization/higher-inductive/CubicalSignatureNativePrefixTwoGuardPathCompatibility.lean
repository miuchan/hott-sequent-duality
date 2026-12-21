import CubicalSignatureNativeTaggedRightDeformation
import CubicalSignatureNativePrefixPathCompatibilityTests
import CubicalSignatureNativePrefixSignedCornerCharts
import CubicalSignatureNativePrefixGuardUniformity
import CubicalSignatureNativePrefixLoopPairLifting

namespace NatCubical.Glue.Sections.SignatureNativePrefixTwoGuardPathCompatibility

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism external)
open SignatureNativePrefixArityLimits (pullback left right lift productLift productProjection)
open SignatureNativePrefixPathCompatibility
  (parts operands request observe withPath withPathUniform choiceIso includeStrict includeStrict_reads)
open SignatureNativePrefixRelativeMapSpaces (Product tensor)
open SignatureNativePrefixRuleCompilation (guardShape guardInclusion)
open SignatureNativePrefixGuardUniformity (shapeUniform)
open SignatureNativePrefixSignedCornerCharts (meet)
open SignatureNativeGuardedCellFilling (faceContext pullFace inclusion)
open SignatureNativeTaggedRightDeformation (alongTag)
open SignatureNativePrefixPathCompatibilityTests (Laws)
open SignatureNativePrefixTestArities (Tests)
open SignatureNativePrefixLoopPairLifting (Mono)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownDenominators (UniformFillers)
open BrownMappingPaths (paths endpoint applyPaths)
open CubicalMaps (Iso)

universe u x y

noncomputable section

variable {B K J : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {L R D : Shape P} (l : Morphism L D) (r : Morphism R D)
  (lProfile : Morphism L (external P K)) (rProfile : Morphism R (external P J))
  (lFace : CofibrantParameterFace Cofibrations.original K) (rFace : CofibrantParameterFace Cofibrations.original J)

private abbrev GLeft := guardShape L lProfile lFace
private abbrev GRight := guardShape R rProfile rFace
private abbrev lower := (guardInclusion L lProfile lFace).thenMap l
private abbrev upper := (guardInclusion R rProfile rFace).thenMap r

/-- The actual path pullback of the two independently guarded operands. -/
abbrev Both := withPath (lower l lProfile lFace) (upper r rProfile rFace)

abbrev Strict := pullback (lower l lProfile lFace) (upper r rProfile rFace)

private abbrev original := withPath l r

private def forgetOperands : Morphism (operands (GLeft lProfile lFace) (GRight rProfile rFace)) (operands L R) :=
  productLift (parts L R) fun
    | ⟨false⟩ => (productProjection (parts (GLeft lProfile lFace) (GRight rProfile rFace)) ⟨false⟩).thenMap
        (guardInclusion R rProfile rFace)
    | ⟨true⟩ => (productProjection (parts (GLeft lProfile lFace) (GRight rProfile rFace)) ⟨true⟩).thenMap
        (guardInclusion L lProfile lFace)

private abbrev req := request (lower l lProfile lFace) (upper r rProfile rFace)

/-- Forget just the two guard witnesses. The original simultaneous
    operand names and the complete comparison path are still read exactly. -/
def forget : Morphism (Both l r lProfile rProfile lFace rFace) (original l r) :=
  lift (request l r) (observe D)
    ((left (req l r lProfile rProfile lFace rFace) (observe D)).thenMap (forgetOperands lProfile rProfile lFace rFace))
    (right (req l r lProfile rProfile lFace rFace) (observe D)) (fun _ => by
      apply Map.equal_of_apply_eq
      intro d point
      funext atEnd
      rcases atEnd with ⟨side⟩
      cases side
      · exact congrFun point.property ⟨false⟩ |>.symm
      · exact congrFun point.property ⟨true⟩ |>.symm)

variable (X : C.Obj)

private def leftParameter : Map ((original l r).space X) K :=
  ⟨fun point => (lProfile.map X).apply (point.val.1 ⟨true⟩), fun point sub =>
    (lProfile.map X).natural (point.val.1 ⟨true⟩) sub⟩

private def rightParameter : Map ((original l r).space X) J :=
  ⟨fun point => (rProfile.map X).apply (point.val.1 ⟨false⟩), fun point sub =>
    (rProfile.map X).natural (point.val.1 ⟨false⟩) sub⟩

/-- The guard over the original whole-path arity is the literal conjunction
    of the two original CCHM face conditions at their separate operand probes. -/
def combinedFace : CofibrantParameterFace Cofibrations.original ((original l r).space X) :=
  meet (pullFace lFace (leftParameter l r lProfile X)) (pullFace rFace (rightParameter l r rProfile X))

/-- No strict corner equality is substituted for the whole comparison
    path when taking the conjunction of the two original guards. -/
def combinedIso : Iso ((Both l r lProfile rProfile lFace rFace).space X)
    (faceContext (combinedFace l r lProfile rProfile lFace rFace X)) where
  forward := ⟨fun point => ⟨((forget l r lProfile rProfile lFace rFace).map X).apply point,
      (point.val.1 ⟨true⟩).property, (point.val.1 ⟨false⟩).property⟩,
    fun point sub => Subtype.ext (((forget l r lProfile rProfile lFace rFace).map X).natural point sub)⟩
  backward := ⟨fun point => ⟨((fun
      | ⟨false⟩ => ⟨point.val.val.1 ⟨false⟩, point.property.2⟩
      | ⟨true⟩ => ⟨point.val.val.1 ⟨true⟩, point.property.1⟩), point.val.val.2), funext fun
        | ⟨false⟩ => congrFun point.val.property ⟨false⟩
        | ⟨true⟩ => congrFun point.val.property ⟨true⟩⟩,
    fun _ _ => Subtype.ext (Prod.ext (funext fun | ⟨false⟩ => Subtype.ext rfl | ⟨true⟩ => Subtype.ext rfl) rfl)⟩
  backward_forward _ := Subtype.ext (Prod.ext (funext fun | ⟨false⟩ => Subtype.ext rfl | ⟨true⟩ => Subtype.ext rfl) rfl)
  forward_backward _ := Subtype.ext (Subtype.ext (Prod.ext (funext fun | ⟨false⟩ => rfl | ⟨true⟩ => rfl) rfl))

theorem combinedIso_reads : (combinedIso l r lProfile rProfile lFace rFace X).forward.thenMap
    (inclusion (combinedFace l r lProfile rProfile lFace rFace X)) =
      (forget l r lProfile rProfile lFace rFace).map X := rfl


/-- The guard proofs refine the original entire input injectively at every probe. -/
theorem forget_mono : Mono ((forget l r lProfile rProfile lFace rFace).map X) := by
  intro d first next agrees
  let chart := combinedIso l r lProfile rProfile lFace rFace X
  have same : chart.forward.apply first = chart.forward.apply next := Subtype.ext agrees
  exact (chart.backward_forward first).symm.trans
    ((congrArg chart.backward.apply same).trans (chart.backward_forward next))

section Marked

variable {X} {Y : C.Obj} (f : C.Hom X Y)

private abbrev oldGuard := (forget l r lProfile rProfile lFace rFace).map X
private abbrev nextGuard := (forget l r lProfile rProfile lFace rFace).map Y
private abbrev wholeChange := (original l r).change f
private abbrev guardedChange := (Both l r lProfile rProfile lFace rFace).change f

private theorem face_reflected {d : Nat} (point : ((original l r).space X).At d) :
    (combinedFace l r lProfile rProfile lFace rFace X).Holds point ↔
      (combinedFace l r lProfile rProfile lFace rFace Y).Holds ((wholeChange l r f).apply point) :=
  and_congr
    (Iff.of_eq (congrArg lFace.Holds
      (congrArg (fun map => map.apply (point.val.1 ⟨true⟩)) (lProfile.natural f))))
    (Iff.of_eq (congrArg rFace.Holds
      (congrArg (fun map => map.apply (point.val.1 ⟨false⟩)) (rProfile.natural f))))

private abbrev Corner := (wholeChange l r f).pullback (nextGuard l r lProfile rProfile lFace rFace (Y := Y))

private theorem inSource {d : Nat} (point : (Corner l r lProfile rProfile lFace rFace f).At d) :
    (combinedFace l r lProfile rProfile lFace rFace X).Holds point.val.2 :=
  (face_reflected l r lProfile rProfile lFace rFace f point.val.2).mpr
    ((congrArg (combinedFace l r lProfile rProfile lFace rFace Y).Holds point.property).mpr
      ((combinedIso l r lProfile rProfile lFace rFace Y).forward.apply point.val.1).property)

private def unpackGuard : Map (Corner l r lProfile rProfile lFace rFace f) ((Both l r lProfile rProfile lFace rFace).space X) where
  apply point := (combinedIso l r lProfile rProfile lFace rFace X).backward.apply
    ⟨point.val.2, inSource l r lProfile rProfile lFace rFace f point⟩
  natural point sub := (combinedIso l r lProfile rProfile lFace rFace X).backward.natural
    ⟨point.val.2, inSource l r lProfile rProfile lFace rFace f point⟩ sub

private theorem unpackGuard_reads {d : Nat} (point : (Corner l r lProfile rProfile lFace rFace f).At d) :
    (oldGuard l r lProfile rProfile lFace rFace (X := X)).apply
      ((unpackGuard l r lProfile rProfile lFace rFace f).apply point) = point.val.2 :=
  congrArg Subtype.val ((combinedIso l r lProfile rProfile lFace rFace X).forward_backward
    ⟨point.val.2, inSource l r lProfile rProfile lFace rFace f point⟩)

/-- The double-guarded inclusion is Cartesian under every strict earlier
    change, retaining the original entire comparison cube. -/
def guardPullback : TotalPullback (nextGuard l r lProfile rProfile lFace rFace (Y := Y)) (wholeChange l r f)
    (guardedChange l r lProfile rProfile lFace rFace f) (oldGuard l r lProfile rProfile lFace rFace (X := X)) where
  square := ((forget l r lProfile rProfile lFace rFace).natural f).symm
  unpack := unpackGuard l r lProfile rProfile lFace rFace f
  unpack_left := Map.equal_of_apply_eq fun point => forget_mono l r lProfile rProfile lFace rFace Y _
    ((congrArg (fun map => map.apply ((unpackGuard l r lProfile rProfile lFace rFace f).apply point))
      ((forget l r lProfile rProfile lFace rFace).natural f)).symm.trans
      ((congrArg (wholeChange l r f).apply (unpackGuard_reads l r lProfile rProfile lFace rFace f point)).trans point.property))
  unpack_right := Map.equal_of_apply_eq (unpackGuard_reads l r lProfile rProfile lFace rFace f)
  unpack_pair point := forget_mono l r lProfile rProfile lFace rFace X _
    (unpackGuard_reads l r lProfile rProfile lFace rFace f
      ⟨((guardedChange l r lProfile rProfile lFace rFace f).apply point,
        (oldGuard l r lProfile rProfile lFace rFace (X := X)).apply point),
        congrArg (fun map => map.apply point) ((forget l r lProfile rProfile lFace rFace).natural f)⟩)

/-- The two original guards each pull back their own marked operation.
    The already-proved endpoint matching lift then fills the common path. -/
def marked (leftInput : UniformFillers (over := L.change f) Cofibrations.original)
    (rightInput : UniformFillers (over := R.change f) Cofibrations.original)
    (common : UniformFillers (over := D.change f) Cofibrations.original) :
    UniformFillers (over := (Both l r lProfile rProfile lFace rFace).change f) Cofibrations.original :=
  withPathUniform (lower l lProfile lFace) (upper r rProfile rFace) f
    (shapeUniform L lProfile lFace f leftInput) (shapeUniform R rProfile rFace f rightInput) common

end Marked

/-- The right operand keeps its actual point of the right original face. -/
def tag : Map ((GRight rProfile rFace).space X) (faceContext rFace) where
  apply point := ⟨(rProfile.map X).apply point.val, point.property⟩
  natural point sub := Subtype.ext ((rProfile.map X).natural point.val sub)

private def tagComparison : FamilyMap (alongTag ((upper r rProfile rFace).map X) (tag rProfile rFace X))
    (alongTag (r.map X) (rProfile.map X)) (tensor (Map.identityMap (D.space X)) (inclusion rFace)) where
  value := (guardInclusion R rProfile rFace).map X
  over _ := rfl

private def tagLift : (tagComparison r rProfile rFace X).Lift where
  lift profile value fits := ⟨value, (congrArg rFace.Holds (congrArg Prod.snd fits)).mpr profile.2.property⟩
  lift_parameter _ _ fits := Prod.ext (congrArg (fun datum : (Product (D.space X) J).At _ => datum.1) fits)
    (Subtype.ext (congrArg (fun datum : (Product (D.space X) J).At _ => datum.2) fits))
  lift_value _ _ _ := rfl
  ext _ same := Subtype.ext same

/-- This right Kan operation comes from the actual original relative
    right matching map. The right guard itself need not be fibrant. -/
def rightKan (chosen : Kan Cofibrations.original (alongTag (r.map X) (rProfile.map X))) :
    Kan Cofibrations.original (alongTag ((upper r rProfile rFace).map X) (tag rProfile rFace X)) :=
  (tagLift r rProfile rFace X).liftKan chosen


section Rectification

local notation "L₀" => lower l lProfile lFace
local notation "R₀" => upper r rProfile rFace
local notation "P₀" => Both l r lProfile rProfile lFace rFace
local notation "S₀" => Strict l r lProfile rProfile lFace rFace

abbrev includeBoth := includeStrict L₀ R₀

variable (chosen : Kan Cofibrations.original (alongTag (r.map X) (rProfile.map X)))

private abbrev Rmap := (R₀).map X
private abbrev Lmap := (L₀).map X
private abbrev key := tag rProfile rFace X
private abbrev liftKan := rightKan r rProfile rFace X chosen
private abbrev pathChart := choiceIso L₀ R₀ X

/-- Strictify the common comparison without dropping either original guard. -/
def strictify : Map ((P₀).space X) ((S₀).space X) :=
  (pathChart l r lProfile rProfile lFace rFace X).forward.thenMap
    (SignatureNativeTaggedRightDeformation.strictify (Rmap r rProfile rFace X) (Lmap l lProfile lFace X)
      (key rProfile rFace X) (liftKan r rProfile rFace X chosen))

theorem strictify_left {d : Nat} (point : ((P₀).space X).At d) :
    ((strictify l r lProfile rProfile lFace rFace X chosen).apply point).val.1 = point.val.1 ⟨true⟩ := rfl

theorem strictify_right_profile {d : Nat} (point : ((P₀).space X).At d) :
    (tag rProfile rFace X).apply ((strictify l r lProfile rProfile lFace rFace X chosen).apply point).val.2 =
      (tag rProfile rFace X).apply (point.val.1 ⟨false⟩) :=
  SignatureNativeTaggedRightDeformation.strictify_tag
    (Rmap r rProfile rFace X) (Lmap l lProfile lFace X) (key rProfile rFace X) (liftKan r rProfile rFace X chosen)
    ((pathChart l r lProfile rProfile lFace rFace X).forward.apply point)

/-- The transported right operand is a whole line in the original
    guarded operand presheaf, with its original profile held fixed. -/
def rightTrajectory : Map ((P₀).space X) (paths ((GRight rProfile rFace).space X)) :=
  (pathChart l r lProfile rProfile lFace rFace X).forward.thenMap
    (SignatureNativeTaggedRightDeformation.rightLine (Rmap r rProfile rFace X) (Lmap l lProfile lFace X)
      (key rProfile rFace X) (liftKan r rProfile rFace X chosen))

theorem rightTrajectory_reads {d : Nat} (point : ((P₀).space X).At d) :
    (alongTag ((R₀).map X) (tag rProfile rFace X)).apply
      ((rightTrajectory l r lProfile rProfile lFace rFace X chosen).apply point) =
        (point.val.2, (faceContext rFace).restrict ((tag rProfile rFace X).apply (point.val.1 ⟨false⟩)) CubeSub.weaken) :=
  SignatureNativeTaggedRightDeformation.rightLine_reads
    (Rmap r rProfile rFace X) (Lmap l lProfile lFace X) (key rProfile rFace X) (liftKan r rProfile rFace X chosen)
    ((pathChart l r lProfile rProfile lFace rFace X).forward.apply point)

/-- The two original guards stay active through the strict round trip. -/
def strictHomotopy : Map ((S₀).space X) (paths ((S₀).space X)) :=
  SignatureNativeTaggedRightDeformation.strictHomotopy (Rmap r rProfile rFace X) (Lmap l lProfile lFace X)
    (key rProfile rFace X) (liftKan r rProfile rFace X chosen)

/-- The whole witness deformation stays within both original guards. -/
def witnessHomotopy : Map ((P₀).space X) (paths ((P₀).space X)) :=
  let chart := pathChart l r lProfile rProfile lFace rFace X
  (chart.forward.thenMap (SignatureNativeTaggedRightDeformation.witnessHomotopy
    (Rmap r rProfile rFace X) (Lmap l lProfile lFace X) (key rProfile rFace X) (liftKan r rProfile rFace X chosen))).thenMap
      (applyPaths chart.backward)

theorem strict_lower :
    (strictHomotopy l r lProfile rProfile lFace rFace X chosen).thenMap (endpoint _ false) = Map.identityMap _ :=
  SignatureNativeTaggedRightDeformation.strictHomotopy_lower (Rmap r rProfile rFace X) (Lmap l lProfile lFace X)
    (key rProfile rFace X) (liftKan r rProfile rFace X chosen)

theorem strict_upper :
    (strictHomotopy l r lProfile rProfile lFace rFace X chosen).thenMap (endpoint _ true) =
      ((includeBoth l r lProfile rProfile lFace rFace).map X).thenMap (strictify l r lProfile rProfile lFace rFace X chosen) :=
  (SignatureNativeTaggedRightDeformation.strictHomotopy_upper (Rmap r rProfile rFace X) (Lmap l lProfile lFace X)
    (key rProfile rFace X) (liftKan r rProfile rFace X chosen)).trans
    (congrArg (fun map => map.thenMap (SignatureNativeTaggedRightDeformation.strictify
      (Rmap r rProfile rFace X) (Lmap l lProfile lFace X) (key rProfile rFace X) (liftKan r rProfile rFace X chosen)))
      (includeStrict_reads L₀ R₀ X).symm)

theorem witness_lower :
    (witnessHomotopy l r lProfile rProfile lFace rFace X chosen).thenMap (endpoint _ false) = Map.identityMap _ := by
  apply Map.equal_of_apply_eq
  intro d point
  let chart := pathChart l r lProfile rProfile lFace rFace X
  let motion := SignatureNativeTaggedRightDeformation.witnessHomotopy
    (Rmap r rProfile rFace X) (Lmap l lProfile lFace X) (key rProfile rFace X) (liftKan r rProfile rFace X chosen)
  let read := chart.forward.apply point
  exact (chart.backward.natural (motion.apply read) (CubeSub.close false)).trans
    ((congrArg chart.backward.apply (congrArg (fun map => map.apply read)
      (SignatureNativeTaggedRightDeformation.witnessHomotopy_lower (Rmap r rProfile rFace X) (Lmap l lProfile lFace X)
        (key rProfile rFace X) (liftKan r rProfile rFace X chosen)))).trans (chart.backward_forward point))

theorem witness_upper :
    (witnessHomotopy l r lProfile rProfile lFace rFace X chosen).thenMap (endpoint _ true) =
      (strictify l r lProfile rProfile lFace rFace X chosen).thenMap ((includeBoth l r lProfile rProfile lFace rFace).map X) := by
  apply Map.equal_of_apply_eq
  intro d point
  let chart := pathChart l r lProfile rProfile lFace rFace X
  let motion := SignatureNativeTaggedRightDeformation.witnessHomotopy
    (Rmap r rProfile rFace X) (Lmap l lProfile lFace X) (key rProfile rFace X) (liftKan r rProfile rFace X chosen)
  let read := chart.forward.apply point
  let named := ((includeBoth l r lProfile rProfile lFace rFace).map X).apply
    ((strictify l r lProfile rProfile lFace rFace X chosen).apply point)
  have matchEnd := (congrArg (fun map => map.apply read)
    (SignatureNativeTaggedRightDeformation.witnessHomotopy_upper (Rmap r rProfile rFace X) (Lmap l lProfile lFace X)
      (key rProfile rFace X) (liftKan r rProfile rFace X chosen))).trans
    (congrArg (fun map => map.apply ((strictify l r lProfile rProfile lFace rFace X chosen).apply point))
      (includeStrict_reads L₀ R₀ X).symm)
  exact (chart.backward.natural (motion.apply read) (CubeSub.close true)).trans
    ((congrArg chart.backward.apply matchEnd).trans (chart.backward_forward named))

variable {test : Tests.{u}} (laws : Laws test)

include chosen laws in
theorem inclusion_weak : test.weak ((includeBoth l r lProfile rProfile lFace rFace).map X) :=
  laws.homotopyEquivalence _ (strictify l r lProfile rProfile lFace rFace X chosen)
    (strictHomotopy l r lProfile rProfile lFace rFace X chosen) (witnessHomotopy l r lProfile rProfile lFace rFace X chosen)
    (strict_lower l r lProfile rProfile lFace rFace X chosen) (strict_upper l r lProfile rProfile lFace rFace X chosen)
    (witness_lower l r lProfile rProfile lFace rFace X chosen) (witness_upper l r lProfile rProfile lFace rFace X chosen)

variable {U V : C.Obj} (f : C.Hom U V)

include laws in
/-- The original strict double-guarded comparison is test weak when
    the whole path comparison is test weak and the right matching pair
    is objectwise Kan at the two reached objects. -/
theorem strict_weak_of_path (old : Kan Cofibrations.original (alongTag (r.map U) (rProfile.map U)))
    (next : Kan Cofibrations.original (alongTag (r.map V) (rProfile.map V)))
    (coherentWeak : test.weak ((P₀).change f)) : test.weak ((S₀).change f) :=
  let includeMap := includeBoth l r lProfile rProfile lFace rFace
  laws.cancelRight _ _ (inclusion_weak l r lProfile rProfile lFace rFace V next laws)
    ((includeMap.natural f) ▸ laws.compose _ _ (inclusion_weak l r lProfile rProfile lFace rFace U old laws) coherentWeak)

include laws in
theorem strict_weak_of_marked (old : Kan Cofibrations.original (alongTag (r.map U) (rProfile.map U)))
    (next : Kan Cofibrations.original (alongTag (r.map V) (rProfile.map V)))
    (leftInput : UniformFillers (over := L.change f) Cofibrations.original)
    (rightInput : UniformFillers (over := R.change f) Cofibrations.original)
    (common : UniformFillers (over := D.change f) Cofibrations.original) : test.weak ((S₀).change f) :=
  strict_weak_of_path l r lProfile rProfile lFace rFace laws f old next
    (laws.uniformWeak _ (marked l r lProfile rProfile lFace rFace f leftInput rightInput common))

end Rectification

end
end NatCubical.Glue.Sections.SignatureNativePrefixTwoGuardPathCompatibility

import CubicalSignatureNativePrefixCodeLineModels
import CubicalSignatureAdaptiveRoofNerves

namespace NatCubical.Glue.Sections.SignatureNativePrefixPairedCodeLineCollapse

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCylinders (cylinder signed)
open SignatureNativePrefixCodeLineModels (pairEndpoints secondArity pairArity)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open RoofNerves.Nerve (identity)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  (S : Shape P)

local notation "UModel" => SignatureNativePrefixUniverseModels.Model
local notation "UArrow" => SignatureNativePrefixUniverseModels.Arrow
local notation "UCategory" => SignatureNativePrefixUniverseModels.category
local notation "LModel" => SignatureNativePrefixCodeLineModels.Model
local notation "LArrow" => SignatureNativePrefixCodeLineModels.Arrow

abbrev Whole := UCategory (cylinder S)

abbrev Paired := SignatureNativePrefixCodeLineModels.category (pairEndpoints S)

def collapseObject (line : LModel (pairEndpoints S)) : UModel (cylinder S) :=
  ⟨line.old.old.old, line.family⟩

def collapseArrow {first next : LModel (pairEndpoints S)} (f : LArrow first next) :
    UArrow (collapseObject S first) (collapseObject S next) :=
  ⟨f.native.old.old.old, f.native.value⟩

/-- Keep the one whole small family and its actual maps;
    the two free endpoint fields are restrictions of this family. -/
def collapse : Functor (Paired S) (Whole S) where
  obj := collapseObject S
  map f := collapseArrow S f
  map_id _ := rfl
  map_comp _ _ := rfl

section Restrict

variable {X Y Z : UModel (cylinder S)} (f : UArrow X Y) (side : Bool)

abbrev endFamily (X : UModel (cylinder S)) (side : Bool) := X.family.reindex ((signed S side).map X.old)

private abbrev endInclude (X : UModel (cylinder S)) (side : Bool) :=
  X.family.family.reindexFamilyMap ((signed S side).map X.old)

private abbrev endLift (X : UModel (cylinder S)) (side : Bool) :=
  X.family.family.reindexLift ((signed S side).map X.old)

private theorem actual_at {d : Nat} (point : (endFamily S X side).family.total.At d) :
    Y.projection.apply (f.value.value.apply ((endInclude S X side).value.apply point)) =
      ((signed S side).map Y.old).apply ((S.change f.old).apply point.1) :=
  (f.value.over ((endInclude S X side).value.apply point)).trans
    ((congrArg ((cylinder S).change f.old).apply ((endInclude S X side).over point)).trans
      (congrArg (fun map => map.apply point.1) ((signed S side).natural f.old)))

/-- Restrict the original arrow at the specified clock by the actual
    Cartesian lift, with its unaltered base parameter. -/
def restrict : FamilyMap (endFamily S X side).family.projection (endFamily S Y side).family.projection (S.change f.old) where
  value := liftMap (endLift S Y side) ((endFamily S X side).family.projection.thenMap (S.change f.old))
    ((endInclude S X side).value.thenMap f.value.value) (actual_at S f side)
  over point := (endLift S Y side).lift_parameter ((S.change f.old).apply point.1) _ (actual_at S f side point)

theorem restrict_reads :
    (restrict S f side).value.thenMap (endInclude S Y side).value = (endInclude S X side).value.thenMap f.value.value :=
  Map.equal_of_apply_eq fun point =>
    (endLift S Y side).lift_value ((S.change f.old).apply point.1) _ (actual_at S f side point)

/-- The one actual restriction is determined by the signed inclusion
    and the original base map, even if the entire map is noninvertible. -/
theorem restrict_unique (other : Map (endFamily S X side).family.total (endFamily S Y side).family.total)
    (base : other.thenMap (endFamily S Y side).family.projection =
      (endFamily S X side).family.projection.thenMap (S.change f.old))
    (reads : other.thenMap (endInclude S Y side).value = (endInclude S X side).value.thenMap f.value.value) :
    (restrict S f side).value = other :=
  Map.equal_of_apply_eq fun point => (endLift S Y side).ext
    (((restrict S f side).over point).trans (congrArg (fun map => map.apply point) base).symm)
    (congrArg (fun map => map.apply point) ((restrict_reads S f side).trans reads.symm))

theorem restrict_id (X : UModel (cylinder S)) (side : Bool) :
    (restrict S (SignatureNativePrefixUniverseModels.Arrow.id X) side).value =
      Map.identityMap (endFamily S X side).family.total :=
  restrict_unique S _ _ _ (Map.equal_of_apply_eq fun point =>
    (congrArg (fun map => map.apply point.1) (S.change_id X.old)).symm) rfl

theorem restrict_comp (g : UArrow Y Z) :
    (restrict S (f.thenMap g) side).value = (restrict S f side).value.thenMap (restrict S g side).value :=
  restrict_unique S _ _ _
    (Map.equal_of_apply_eq fun point =>
      (((restrict S g side).over ((restrict S f side).value.apply point)).trans
        (congrArg (S.change g.old).apply ((restrict S f side).over point))).trans
          (congrArg (fun map => map.apply point.1) (S.change_comp f.old g.old)).symm)
    ((congrArg (restrict S f side).value.thenMap (restrict_reads S g side)).trans
      (congrArg (fun map => map.thenMap g.value.value) (restrict_reads S f side)))

end Restrict

/-- Reconstruct the two earlier universes from the literal signed
    pullbacks, including their actual chosen Kan operations. -/
def expandObject (X : UModel (cylinder S)) : LModel (pairEndpoints S) where
  native :=
    { old :=
        { old := ⟨X.old, endFamily S X false⟩
          family := endFamily S X true }
      family := X.family }
  atEnd side := by cases side <;> rfl

def expandArrow {X Y : UModel (cylinder S)} (f : UArrow X Y) : LArrow (expandObject S X) (expandObject S Y) where
  native :=
    { old :=
        { old := ⟨f.old, restrict S f false⟩
          value := restrict S f true }
      value := f.value }
  atEnd side := by
    cases side
    · exact (restrict_reads S f false).symm
    · exact (restrict_reads S f true).symm

/-- The two signed restrictions and their unique arrows are functorial. -/
def expand : Functor (Whole S) (Paired S) where
  obj := expandObject S
  map f := expandArrow S f
  map_id X := by
    apply SignatureNativePrefixCodeLineModels.Arrow.ext
    apply SignatureNativePrefixUniverseModels.Arrow.ext
    · exact SignatureNativePrefixUniverseModels.Arrow.ext
        (SignatureNativePrefixUniverseModels.Arrow.ext rfl (restrict_id S X false))
        (restrict_id S X true)
    · rfl
  map_comp f g := by
    apply SignatureNativePrefixCodeLineModels.Arrow.ext
    apply SignatureNativePrefixUniverseModels.Arrow.ext
    · exact SignatureNativePrefixUniverseModels.Arrow.ext
        (SignatureNativePrefixUniverseModels.Arrow.ext rfl (restrict_comp S f false g))
        (restrict_comp S f true g)
    · rfl


theorem collapse_expand_object (X : UModel (cylinder S)) :
    collapseObject S (expandObject S X) = X := rfl

theorem collapse_expand_arrow {X Y : UModel (cylinder S)} (f : UArrow X Y) :
    collapseArrow S (expandArrow S f) = f := rfl

theorem expand_collapse_object (X : LModel (pairEndpoints S)) :
    expandObject S (collapseObject S X) = X := by
  rcases X with ⟨⟨⟨⟨base, lower⟩, upper⟩, family⟩, signedAt⟩
  change Fibrant.{u+1,u} (S.space base) at upper
  change Fibrant.{u+1,u} ((cylinder S).space base) at family
  have left : family.reindex ((signed S false).map base) = lower := signedAt false
  have right : family.reindex ((signed S true).map base) = upper := signedAt true
  subst lower
  subst upper
  rfl

/-- Recover both of the original signed arrow maps by Cartesian
    uniqueness, after aligning their actual prescribed endpoint families. -/
theorem expand_collapse_arrow {X Y : LModel (pairEndpoints S)} (f : LArrow X Y) :
    HEq (expandArrow S (collapseArrow S f)) f := by
  rcases X with ⟨⟨⟨⟨x, loX⟩, hiX⟩, wholeX⟩, endsX⟩
  rcases Y with ⟨⟨⟨⟨y, loY⟩, hiY⟩, wholeY⟩, endsY⟩
  change Fibrant.{u+1,u} (S.space x) at hiX
  change Fibrant.{u+1,u} ((cylinder S).space x) at wholeX
  change Fibrant.{u+1,u} (S.space y) at hiY
  change Fibrant.{u+1,u} ((cylinder S).space y) at wholeY
  have lx : wholeX.reindex ((signed S false).map x) = loX := endsX false
  have hx : wholeX.reindex ((signed S true).map x) = hiX := endsX true
  have ly : wholeY.reindex ((signed S false).map y) = loY := endsY false
  have hy : wholeY.reindex ((signed S true).map y) = hiY := endsY true
  subst loX
  subst hiX
  subst loY
  subst hiY
  apply heq_of_eq
  apply SignatureNativePrefixCodeLineModels.Arrow.ext
  apply SignatureNativePrefixUniverseModels.Arrow.ext
  · apply SignatureNativePrefixUniverseModels.Arrow.ext
    · apply SignatureNativePrefixUniverseModels.Arrow.ext
      · rfl
      · exact restrict_unique S (collapseArrow S f) false f.native.old.old.value.value
          (Map.equal_of_apply_eq f.native.old.old.value.over) (f.atEnd false).symm
    · exact restrict_unique S (collapseArrow S f) true f.native.old.value.value
        (Map.equal_of_apply_eq f.native.old.value.over) (f.atEnd true).symm
  · rfl

private theorem functor_eq {D : SortCategory.{u,x}} {E : SortCategory.{v,y}} {F G : Functor D E}
    (objects : ∀ a, F.obj a = G.obj a) (arrows : ∀ {a b} (f : D.Hom a b), HEq (F.map f) (G.map f)) :
    F = G := by
  cases F with
  | mk lhs f fi fc =>
    cases G with
    | mk rhs g gi gc =>
      have same : lhs = rhs := funext objects
      cases same
      have eqMaps : @f = @g := by
        funext a b edge
        exact eq_of_heq (arrows edge)
      cases eqMaps
      rfl

/-- One whole cylinder universe and the paired code-line block are
    strictly inverse presentations, on objects and on actual arrows. -/
theorem collapse_expand : (expand S).comp (collapse S) = identity (Whole S) :=
  functor_eq (collapse_expand_object S) (fun f => heq_of_eq (collapse_expand_arrow S f))

theorem expand_collapse : (collapse S).comp (expand S) = identity (Paired S) :=
  functor_eq (expand_collapse_object S) (expand_collapse_arrow S)

theorem collapse_over :
    (collapse S).comp (SignatureNativePrefixUniverseModels.forget (cylinder S)) =
      ((SignatureNativePrefixCodeLineModels.forget (pairEndpoints S)).comp
        (SignatureNativePrefixUniverseModels.forget (secondArity S))).comp
          (SignatureNativePrefixUniverseModels.forget S) :=
  functor_eq (fun _ => rfl) (fun _ => HEq.rfl)

end
end NatCubical.Glue.Sections.SignatureNativePrefixPairedCodeLineCollapse

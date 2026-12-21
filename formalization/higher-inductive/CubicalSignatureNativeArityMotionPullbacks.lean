import CubicalSignatureNativeGuardedCellModelsPullbacks
import CubicalSignatureNativeArityMotions

namespace NatCubical.Glue.Sections.SignatureNativeArityMotionPullbacks

open SignatureIdentityCompiler (Context)
open SignatureNativeDependentSorts (Model Arrow)
open SignatureNativeArityMotions (Shape Morphism)
open SignatureNativeDependentMappingPaths (model graph)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (Pullback)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths applyPaths endpoint constant)

universe u v

noncomputable section

section Literal

variable {L R D : Presheaf.{u}}

/-- The actual presheaf pullback has its chosen literal probe-universal lift. -/
def literalPullback (lv : Map L D) (rv : Map R D) :
    TotalPullback lv rv (rv.pullbackProjection lv) (rv.pullbackForget lv) where
  square := Map.equal_of_apply_eq fun point => point.property.symm
  unpack := Map.identityMap _
  unpack_left := rfl
  unpack_right := rfl
  unpack_pair _ := rfl

theorem paths_pullback (lv : Map L D) (rv : Map R D) :
    paths (rv.pullback lv) = (applyPaths rv).pullback (applyPaths lv) := rfl

/-- Pair complete paths with their prescribed equality in the common target. -/
def pairPaths {S : Presheaf.{v}} (lv : Map L D) (rv : Map R D)
    (l : Map S (paths L)) (r : Map S (paths R))
    (agrees : l.thenMap (applyPaths lv) = r.thenMap (applyPaths rv)) :
    Map S (paths (rv.pullback lv)) :=
  (literalPullback (applyPaths lv) (applyPaths rv)).lift l r agrees

theorem pairPaths_left {S : Presheaf.{v}} (lv : Map L D) (rv : Map R D)
    (l : Map S (paths L)) (r : Map S (paths R))
    (agrees : l.thenMap (applyPaths lv) = r.thenMap (applyPaths rv)) :
    (pairPaths lv rv l r agrees).thenMap (applyPaths (rv.pullbackProjection lv)) = l :=
  (literalPullback (applyPaths lv) (applyPaths rv)).lift_left l r agrees

theorem pairPaths_right {S : Presheaf.{v}} (lv : Map L D) (rv : Map R D)
    (l : Map S (paths L)) (r : Map S (paths R))
    (agrees : l.thenMap (applyPaths lv) = r.thenMap (applyPaths rv)) :
    (pairPaths lv rv l r agrees).thenMap (applyPaths (rv.pullbackForget lv)) = r :=
  (literalPullback (applyPaths lv) (applyPaths rv)).lift_right l r agrees

end Literal

section ShapePullback

variable {B : Context.{u}} {L R D : Shape B} (lv : Morphism L D) (rv : Morphism R D)

abbrev pullbackSpace (X : Model B) : Context.{u} :=
  (rv.map X).pullback (lv.map X)

private abbrev leftProjection (X : Model B) :=
  (rv.map X).pullbackProjection (lv.map X)

private abbrev rightProjection (X : Model B) :=
  (rv.map X).pullbackForget (lv.map X)

variable {X Y : Model B}

private def pullbackChange (f : Arrow X Y) : Map (pullbackSpace lv rv X) (pullbackSpace lv rv Y) where
  apply point := ⟨((L.change f).apply point.val.1, (R.change f).apply point.val.2),
    ((congrArg (fun move => move.apply point.val.2) (rv.natural f)).symm.trans
      (congrArg (D.change f).apply point.property)).trans
        (congrArg (fun move => move.apply point.val.1) (lv.natural f))⟩
  natural point sub := Subtype.ext (Prod.ext ((L.change f).natural point.val.1 sub)
    ((R.change f).natural point.val.2 sub))

private theorem change_id (X : Model B) :
    pullbackChange lv rv (Arrow.id X) = Map.identityMap (pullbackSpace lv rv X) :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (congrArg (fun move => move.apply point.val.1) (L.change_id X))
    (congrArg (fun move => move.apply point.val.2) (R.change_id X)))

private theorem change_comp {Z : Model B} (f : Arrow X Y) (g : Arrow Y Z) :
    pullbackChange lv rv (f.thenMap g) = (pullbackChange lv rv f).thenMap (pullbackChange lv rv g) :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (congrArg (fun move => move.apply point.val.1) (L.change_comp f g))
    (congrArg (fun move => move.apply point.val.2) (R.change_comp f g)))

private theorem paths_agree (f : Arrow X Y) :
    ((leftProjection lv rv (model f)).thenMap (L.motion f)).thenMap (applyPaths (lv.map Y)) =
      ((rightProjection lv rv (model f)).thenMap (R.motion f)).thenMap (applyPaths (rv.map Y)) :=
  Map.equal_of_apply_eq fun point =>
    ((congrArg (fun move => move.apply point.val.1) (lv.preserves f)).symm.trans
      (congrArg (D.motion f).apply point.property.symm)).trans
        (congrArg (fun move => move.apply point.val.2) (rv.preserves f))

private def pullbackMotion (f : Arrow X Y) : Map (pullbackSpace lv rv (model f)) (paths (pullbackSpace lv rv Y)) :=
  pairPaths (lv.map Y) (rv.map Y) ((leftProjection lv rv (model f)).thenMap (L.motion f))
    ((rightProjection lv rv (model f)).thenMap (R.motion f)) (paths_agree lv rv f)

private theorem motion_lower (f : Arrow X Y) :
    (pullbackMotion lv rv f).thenMap (endpoint (pullbackSpace lv rv Y) false) =
      (pullbackChange lv rv (SignatureNativeDependentMappingPaths.left f)).thenMap (pullbackChange lv rv f) :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (congrArg (fun move => move.apply point.val.1) (L.motion_lower f))
    (congrArg (fun move => move.apply point.val.2) (R.motion_lower f)))

private theorem motion_upper (f : Arrow X Y) :
    (pullbackMotion lv rv f).thenMap (endpoint (pullbackSpace lv rv Y) true) =
      pullbackChange lv rv (SignatureNativeDependentMappingPaths.right f) :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (congrArg (fun move => move.apply point.val.1) (L.motion_upper f))
    (congrArg (fun move => move.apply point.val.2) (R.motion_upper f)))

private theorem motion_graph (f : Arrow X Y) :
    (pullbackChange lv rv (graph f)).thenMap (pullbackMotion lv rv f) =
      (pullbackChange lv rv f).thenMap (constant (pullbackSpace lv rv Y)) :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (congrArg (fun move => move.apply point.val.1) (L.motion_graph f))
    (congrArg (fun move => move.apply point.val.2) (R.motion_graph f)))

/-- The literal pullback retains both paths and the entire equality in the common shape. -/
def pullback : Shape B where
  space := pullbackSpace lv rv
  change := pullbackChange lv rv
  change_id := change_id lv rv
  change_comp := change_comp lv rv
  motion := pullbackMotion lv rv
  motion_lower := motion_lower lv rv
  motion_upper := motion_upper lv rv
  motion_graph := motion_graph lv rv

def left : Morphism (pullback lv rv) L where
  map := leftProjection lv rv
  natural _ := Map.equal_of_apply_eq fun _ => rfl
  preserves _ := Map.equal_of_apply_eq fun _ => rfl

def right : Morphism (pullback lv rv) R where
  map := rightProjection lv rv
  natural _ := Map.equal_of_apply_eq fun _ => rfl
  preserves _ := Map.equal_of_apply_eq fun _ => rfl

theorem square (X : Model B) :
    ((left lv rv).map X).thenMap (lv.map X) = ((right lv rv).map X).thenMap (rv.map X) :=
  (literalPullback (lv.map X) (rv.map X)).square

section Lift

variable {S : Shape B} (l : Morphism S L) (r : Morphism S R)
  (agree : ∀ X, (l.map X).thenMap (lv.map X) = (r.map X).thenMap (rv.map X))

/-- The universal lift pairs both strict maps and both whole motions. -/
def lift : Morphism S (pullback lv rv) where
  map X := (literalPullback (lv.map X) (rv.map X)).lift (l.map X) (r.map X) (agree X)
  natural f := Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (congrArg (fun move => move.apply point) (l.natural f))
    (congrArg (fun move => move.apply point) (r.natural f)))
  preserves f := Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (congrArg (fun move => move.apply point) (l.preserves f))
    (congrArg (fun move => move.apply point) (r.preserves f)))

theorem lift_left (X : Model B) :
    ((lift lv rv l r agree).map X).thenMap ((left lv rv).map X) = l.map X :=
  (literalPullback (lv.map X) (rv.map X)).lift_left (l.map X) (r.map X) (agree X)

theorem lift_right (X : Model B) :
    ((lift lv rv l r agree).map X).thenMap ((right lv rv).map X) = r.map X :=
  (literalPullback (lv.map X) (rv.map X)).lift_right (l.map X) (r.map X) (agree X)

end Lift

theorem hom_ext {S : Shape B} {first next : Morphism S (pullback lv rv)}
    (atLeft : ∀ X, (first.map X).thenMap ((left lv rv).map X) = (next.map X).thenMap ((left lv rv).map X))
    (atRight : ∀ X, (first.map X).thenMap ((right lv rv).map X) = (next.map X).thenMap ((right lv rv).map X)) :
    first = next := by
  have maps : first.map = next.map := funext fun X =>
    (literalPullback (lv.map X) (rv.map X)).hom_ext (atLeft X) (atRight X)
  cases first
  cases next
  cases maps
  rfl

theorem lift_unique {S : Shape B} (l : Morphism S L) (r : Morphism S R)
    (agree : ∀ X, (l.map X).thenMap (lv.map X) = (r.map X).thenMap (rv.map X))
    (other : Morphism S (pullback lv rv))
    (atLeft : ∀ X, (other.map X).thenMap ((left lv rv).map X) = l.map X)
    (atRight : ∀ X, (other.map X).thenMap ((right lv rv).map X) = r.map X) :
    other = lift lv rv l r agree :=
  hom_ext lv rv
    (fun X => (atLeft X).trans (lift_left lv rv l r agree X).symm)
    (fun X => (atRight X).trans (lift_right lv rv l r agree X).symm)

end ShapePullback

def category (B : Context.{u}) : SortCategory where
  Obj := Shape B
  Hom := Morphism
  id := Morphism.id
  thenDo := Morphism.thenMap
  id_then _ := Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => rfl)
  then_id _ := Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => rfl)
  assoc _ _ _ := Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => rfl)

/-- The universal property holds in the category of shapes with their
    whole motions, rather than only on their underlying presheaves. -/
def chosenPullback {B : Context.{u}} {L R D : Shape B} (lv : Morphism L D) (rv : Morphism R D) :
    Pullback (D := category B) lv rv where
  apex := pullback lv rv
  left := left lv rv
  right := right lv rv
  square := Morphism.ext (funext (square lv rv))
  lift l r same := lift lv rv l r (fun X => congrArg (fun move => move.map X) same)
  lift_left l r same := Morphism.ext (funext (lift_left lv rv l r (fun X => congrArg (fun move => move.map X) same)))
  lift_right l r same := Morphism.ext (funext (lift_right lv rv l r (fun X => congrArg (fun move => move.map X) same)))
  unique l r same candidate atLeft atRight := lift_unique lv rv l r
    (fun X => congrArg (fun move => move.map X) same) candidate
    (fun X => congrArg (fun move => move.map X) atLeft) (fun X => congrArg (fun move => move.map X) atRight)

section Products

variable {B : Context.{u}} {J : Type u} (part : J → Shape B)

def productSpace (X : Model B) : Context.{u} where
  At d := ∀ j, ((part j).space X).At d
  restrict point sub j := ((part j).space X).restrict (point j) sub
  identity point := funext fun j => ((part j).space X).identity (point j)
  compose point first next := funext fun j => ((part j).space X).compose (point j) first next
  congruent point _ _ same := funext fun j => ((part j).space X).congruent (point j) same

private def productChange {X Y : Model B} (f : Arrow X Y) : Map (productSpace part X) (productSpace part Y) where
  apply point j := ((part j).change f).apply (point j)
  natural point sub := funext fun j => ((part j).change f).natural (point j) sub

private def productMotion {X Y : Model B} (f : Arrow X Y) : Map (productSpace part (model f)) (paths (productSpace part Y)) where
  apply point j := ((part j).motion f).apply (point j)
  natural point sub := funext fun j => ((part j).motion f).natural (point j) sub

/-- An arbitrary fixed small family of shapes moves pointwise at the same probe. -/
def product : Shape B where
  space := productSpace part
  change := productChange part
  change_id X := Map.equal_of_apply_eq fun point => funext fun j =>
    congrArg (fun move => move.apply (point j)) ((part j).change_id X)
  change_comp f g := Map.equal_of_apply_eq fun point => funext fun j =>
    congrArg (fun move => move.apply (point j)) ((part j).change_comp f g)
  motion := productMotion part
  motion_lower f := Map.equal_of_apply_eq fun point => funext fun j =>
    congrArg (fun move => move.apply (point j)) ((part j).motion_lower f)
  motion_upper f := Map.equal_of_apply_eq fun point => funext fun j =>
    congrArg (fun move => move.apply (point j)) ((part j).motion_upper f)
  motion_graph f := Map.equal_of_apply_eq fun point => funext fun j =>
    congrArg (fun move => move.apply (point j)) ((part j).motion_graph f)

def productProjection (j : J) : Morphism (product part) (part j) where
  map _ := ⟨fun point => point j, fun _ _ => rfl⟩
  natural _ := Map.equal_of_apply_eq fun _ => rfl
  preserves _ := Map.equal_of_apply_eq fun _ => rfl

def productLift {S : Shape B} (maps : ∀ j, Morphism S (part j)) : Morphism S (product part) where
  map X := ⟨fun point j => ((maps j).map X).apply point,
    fun point sub => funext fun j => ((maps j).map X).natural point sub⟩
  natural f := Map.equal_of_apply_eq fun point => funext fun j =>
    congrArg (fun move => move.apply point) ((maps j).natural f)
  preserves f := Map.equal_of_apply_eq fun point => funext fun j =>
    congrArg (fun move => move.apply point) ((maps j).preserves f)

theorem productLift_projection {S : Shape B} (maps : ∀ j, Morphism S (part j)) (j : J) :
    (productLift part maps).thenMap (productProjection part j) = maps j :=
  Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => rfl)

theorem product_ext {S : Shape B} {first next : Morphism S (product part)}
    (agree : ∀ j, first.thenMap (productProjection part j) = next.thenMap (productProjection part j)) : first = next :=
  Morphism.ext (funext fun X => Map.equal_of_apply_eq fun point => funext fun j =>
    congrArg (fun move => (move.map X).apply point) (agree j))

end Products

end
end NatCubical.Glue.Sections.SignatureNativeArityMotionPullbacks

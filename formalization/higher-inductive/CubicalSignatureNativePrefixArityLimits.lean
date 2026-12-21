import CubicalSignatureNativePrefixExpressions
import CubicalSignatureNativeArityMotionPaths
import CubicalSignatureNativeArityMotionPullbacks

namespace NatCubical.Glue.Sections.SignatureNativePrefixArityLimits

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open SignatureNativeArityMotionPullbacks (literalPullback pairPaths)
open SignatureNativeArityMotionPaths (pathMotion motion_endpoint endpoint_motion motion_constant
  motion_precompose motion_postcompose constant_motion)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint applyPaths constant)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : RoofLocalization.Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}

section ShapePullback

variable {L R D : Shape P} (lv : Morphism L D) (rv : Morphism R D)

abbrev pullbackSpace (X : C.Obj) : Context.{u} :=
  (rv.map X).pullback (lv.map X)

private abbrev leftProjection (X : C.Obj) :=
  (rv.map X).pullbackProjection (lv.map X)

private abbrev rightProjection (X : C.Obj) :=
  (rv.map X).pullbackForget (lv.map X)

variable {X Y : C.Obj}

private def pullbackChange (f : C.Hom X Y) : Map (pullbackSpace lv rv X) (pullbackSpace lv rv Y) where
  apply point := ⟨((L.change f).apply point.val.1, (R.change f).apply point.val.2),
    ((congrArg (fun move => move.apply point.val.2) (rv.natural f)).symm.trans
      (congrArg (D.change f).apply point.property)).trans
        (congrArg (fun move => move.apply point.val.1) (lv.natural f))⟩
  natural point sub := Subtype.ext (Prod.ext ((L.change f).natural point.val.1 sub)
    ((R.change f).natural point.val.2 sub))

private theorem change_id (X : C.Obj) :
    pullbackChange lv rv (C.id X) = Map.identityMap (pullbackSpace lv rv X) :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (congrArg (fun move => move.apply point.val.1) (L.change_id X))
    (congrArg (fun move => move.apply point.val.2) (R.change_id X)))

private theorem change_comp {Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z) :
    pullbackChange lv rv (C.thenDo f g) = (pullbackChange lv rv f).thenMap (pullbackChange lv rv g) :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (congrArg (fun move => move.apply point.val.1) (L.change_comp f g))
    (congrArg (fun move => move.apply point.val.2) (R.change_comp f g)))

private theorem paths_agree (f : C.Hom X Y) :
    ((leftProjection lv rv (P f).apex).thenMap (L.motion f)).thenMap (applyPaths (lv.map Y)) =
      ((rightProjection lv rv (P f).apex).thenMap (R.motion f)).thenMap (applyPaths (rv.map Y)) :=
  Map.equal_of_apply_eq fun point =>
    ((congrArg (fun move => move.apply point.val.1) (lv.preserves f)).symm.trans
      (congrArg (D.motion f).apply point.property.symm)).trans
        (congrArg (fun move => move.apply point.val.2) (rv.preserves f))

private def pullbackMotion (f : C.Hom X Y) : Map (pullbackSpace lv rv (P f).apex) (paths (pullbackSpace lv rv Y)) :=
  pairPaths (lv.map Y) (rv.map Y) ((leftProjection lv rv (P f).apex).thenMap (L.motion f))
    ((rightProjection lv rv (P f).apex).thenMap (R.motion f)) (paths_agree lv rv f)

private theorem motion_lower (f : C.Hom X Y) :
    (pullbackMotion lv rv f).thenMap (endpoint (pullbackSpace lv rv Y) false) =
      (pullbackChange lv rv (P f).left).thenMap (pullbackChange lv rv f) :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (congrArg (fun move => move.apply point.val.1) (L.motion_lower f))
    (congrArg (fun move => move.apply point.val.2) (R.motion_lower f)))

private theorem motion_upper (f : C.Hom X Y) :
    (pullbackMotion lv rv f).thenMap (endpoint (pullbackSpace lv rv Y) true) =
      pullbackChange lv rv (P f).right :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (congrArg (fun move => move.apply point.val.1) (L.motion_upper f))
    (congrArg (fun move => move.apply point.val.2) (R.motion_upper f)))

private theorem motion_graph (f : C.Hom X Y) :
    (pullbackChange lv rv (P f).graph).thenMap (pullbackMotion lv rv f) =
      (pullbackChange lv rv f).thenMap (constant (pullbackSpace lv rv Y)) :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (congrArg (fun move => move.apply point.val.1) (L.motion_graph f))
    (congrArg (fun move => move.apply point.val.2) (R.motion_graph f)))

/-- The literal pullback retains both paths and the entire equality in the common shape. -/
def pullback : Shape P where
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

theorem square (X : C.Obj) :
    ((left lv rv).map X).thenMap (lv.map X) = ((right lv rv).map X).thenMap (rv.map X) :=
  (literalPullback (lv.map X) (rv.map X)).square

section Lift

variable {S : Shape P} (l : Morphism S L) (r : Morphism S R)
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

theorem lift_left (X : C.Obj) :
    ((lift lv rv l r agree).map X).thenMap ((left lv rv).map X) = l.map X :=
  (literalPullback (lv.map X) (rv.map X)).lift_left (l.map X) (r.map X) (agree X)

theorem lift_right (X : C.Obj) :
    ((lift lv rv l r agree).map X).thenMap ((right lv rv).map X) = r.map X :=
  (literalPullback (lv.map X) (rv.map X)).lift_right (l.map X) (r.map X) (agree X)

end Lift

theorem hom_ext {S : Shape P} {first next : Morphism S (pullback lv rv)}
    (atLeft : ∀ X, (first.map X).thenMap ((left lv rv).map X) = (next.map X).thenMap ((left lv rv).map X))
    (atRight : ∀ X, (first.map X).thenMap ((right lv rv).map X) = (next.map X).thenMap ((right lv rv).map X)) :
    first = next := by
  have maps : first.map = next.map := funext fun X =>
    (literalPullback (lv.map X) (rv.map X)).hom_ext (atLeft X) (atRight X)
  cases first
  cases next
  cases maps
  rfl

theorem lift_unique {S : Shape P} (l : Morphism S L) (r : Morphism S R)
    (agree : ∀ X, (l.map X).thenMap (lv.map X) = (r.map X).thenMap (rv.map X))
    (other : Morphism S (pullback lv rv))
    (atLeft : ∀ X, (other.map X).thenMap ((left lv rv).map X) = l.map X)
    (atRight : ∀ X, (other.map X).thenMap ((right lv rv).map X) = r.map X) :
    other = lift lv rv l r agree :=
  hom_ext lv rv
    (fun X => (atLeft X).trans (lift_left lv rv l r agree X).symm)
    (fun X => (atRight X).trans (lift_right lv rv l r agree X).symm)

end ShapePullback

section Products

variable {J : Type u} (part : J → Shape P)

def productSpace (X : C.Obj) : Context.{u} where
  At d := ∀ j, ((part j).space X).At d
  restrict point sub j := ((part j).space X).restrict (point j) sub
  identity point := funext fun j => ((part j).space X).identity (point j)
  compose point first next := funext fun j => ((part j).space X).compose (point j) first next
  congruent point _ _ same := funext fun j => ((part j).space X).congruent (point j) same

private def productChange {X Y : C.Obj} (f : C.Hom X Y) : Map (productSpace part X) (productSpace part Y) where
  apply point j := ((part j).change f).apply (point j)
  natural point sub := funext fun j => ((part j).change f).natural (point j) sub

private def productMotion {X Y : C.Obj} (f : C.Hom X Y) : Map (productSpace part (P f).apex) (paths (productSpace part Y)) where
  apply point j := ((part j).motion f).apply (point j)
  natural point sub := funext fun j => ((part j).motion f).natural (point j) sub

/-- An arbitrary fixed small family of shapes moves pointwise at the same probe. -/
def product : Shape P where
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

def productLift {S : Shape P} (maps : ∀ j, Morphism S (part j)) : Morphism S (product part) where
  map X := ⟨fun point j => ((maps j).map X).apply point,
    fun point sub => funext fun j => ((maps j).map X).natural point sub⟩
  natural f := Map.equal_of_apply_eq fun point => funext fun j =>
    congrArg (fun move => move.apply point) ((maps j).natural f)
  preserves f := Map.equal_of_apply_eq fun point => funext fun j =>
    congrArg (fun move => move.apply point) ((maps j).preserves f)

theorem productLift_projection {S : Shape P} (maps : ∀ j, Morphism S (part j)) (j : J) :
    (productLift part maps).thenMap (productProjection part j) = maps j :=
  Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => rfl)

theorem product_ext {S : Shape P} {first next : Morphism S (product part)}
    (agree : ∀ j, first.thenMap (productProjection part j) = next.thenMap (productProjection part j)) : first = next :=
  Morphism.ext (funext fun X => Map.equal_of_apply_eq fun point => funext fun j =>
    congrArg (fun move => (move.map X).apply point) (agree j))

end Products

variable {A D : Shape P}

/-- Entire cubical paths form an evaluated arity, with the two path axes distinguished. -/
def pathShape (shape : Shape P) : Shape P where
  space X := paths (shape.space X)
  change f := applyPaths (shape.change f)
  change_id X := congrArg applyPaths (shape.change_id X)
  change_comp f g := congrArg applyPaths (shape.change_comp f g)
  motion f := pathMotion (shape.motion f)
  motion_lower f := (motion_endpoint (shape.motion f) false).trans
    (congrArg applyPaths (shape.motion_lower f))
  motion_upper f := (motion_endpoint (shape.motion f) true).trans
    (congrArg applyPaths (shape.motion_upper f))
  motion_graph f := (motion_precompose (shape.change (P f).graph)
    (shape.motion f)).symm.trans
      ((congrArg pathMotion (shape.motion_graph f)).trans (motion_constant (shape.change f)))

/-- Each signed endpoint is a morphism for the entire outer arity motion. -/
def endpointMorphism (shape : Shape P) (side : Bool) : Morphism (pathShape shape) shape where
  map X := endpoint (shape.space X) side
  natural f := Map.equal_of_apply_eq fun point => ((shape.change f).natural point (CubeSub.close side)).symm
  preserves f := (endpoint_motion (shape.motion f) side).symm

/-- Paths of a morphism preserve naturality and the whole motion square. -/
def pathMorphism (move : Morphism A D) : Morphism (pathShape A) (pathShape D) where
  map X := applyPaths (move.map X)
  natural f := congrArg applyPaths (move.natural f)
  preserves {_X Y} f := (motion_precompose (move.map ((P f).apex))
    (D.motion f)).symm.trans
      ((congrArg pathMotion (move.preserves f)).trans (motion_postcompose (A.motion f) (move.map Y)))

/-- Reflexivity is an evaluated morphism, with constant paths in the inner coordinate. -/
def constantMorphism (shape : Shape P) : Morphism shape (pathShape shape) where
  map X := constant (shape.space X)
  natural f := Map.equal_of_apply_eq fun point => ((shape.change f).natural point CubeSub.weaken).symm
  preserves f := constant_motion (shape.motion f)

end
end NatCubical.Glue.Sections.SignatureNativePrefixArityLimits

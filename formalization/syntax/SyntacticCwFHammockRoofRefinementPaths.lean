import SyntacticCwFHammockWeakInverses
import CubicalSignatureSimplicialHomotopyCategory
import CubicalSignatureOperationalHypercovers

namespace SyntacticCwF.Hammock.RoofRefinementPaths

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.Glue.Sections.SignatureSimplicialHomotopyCategory (Zigzag)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (M : Marking C)
local infixr:70 " ≫ " => C.thenDo

abbrev Point (A B : C.Obj) := Simplicial.Map Simplicial.Point (mappingSpace M A B)
private abbrev cp {A B C' : C.Obj} := @composePoints C M A B C'

private theorem pointAssoc {A B D E : C.Obj} (a : Point M A B) (b : Point M B D) (c : Point M D E) :
    cp M (cp M a b) c = cp M a (cp M b c) :=
  Simplicial.Map.ext fun point => associative M (a.apply point) (b.apply point) (c.apply point)

private theorem pointIdRight {A B : C.Obj} (a : Point M A B) :
    cp M a (unit M B) = a :=
  Simplicial.Map.ext fun point => right_unit M (a.apply point)

private theorem pointIdLeft {A B : C.Obj} (a : Point M A B) :
    cp M (unit M A) a = a :=
  Simplicial.Map.ext fun point => left_unit M (a.apply point)

private theorem pointForward {A B D : C.Obj} (f : C.Hom A B) (g : C.Hom B D) :
    cp M (forward M f) (forward M g) = forward M (f ≫ g) :=
  Simplicial.Map.ext fun _ => forward_comp M f g

private def leftWhisker {A B D : C.Obj} (point : Point M A B) {first next : Point M B D}
    (h : Simplicial.Homotopy first next) :
    Simplicial.Homotopy (cp M point first) (cp M point next) where
  value x t := (composition M A B D).apply (point.apply x, h.value x t)
  zero x := congrArg (fun z => (composition M A B D).apply (point.apply x, z)) (h.zero x)
  one x := congrArg (fun z => (composition M A B D).apply (point.apply x, z)) (h.one x)
  natural shape x t :=
    (congrArg (composition M A B D).apply (Prod.ext (point.natural shape x) (h.natural shape x t))).trans
      ((composition M A B D).natural shape (point.apply x, h.value x t))

private def rightWhisker {A B D : C.Obj} (point : Point M B D) {first next : Point M A B}
    (h : Simplicial.Homotopy first next) :
    Simplicial.Homotopy (cp M first point) (cp M next point) where
  value x t := (composition M A B D).apply (h.value x t, point.apply x)
  zero x := congrArg (fun z => (composition M A B D).apply (z, point.apply x)) (h.zero x)
  one x := congrArg (fun z => (composition M A B D).apply (z, point.apply x)) (h.one x)
  natural shape x t :=
    (congrArg (composition M A B D).apply (Prod.ext (h.natural shape x t) (point.natural shape x))).trans
      ((composition M A B D).natural shape (h.value x t, point.apply x))

private def retag {X Y : Simplicial.{u}} {a b a' b' : Simplicial.Map X Y}
    (h : Simplicial.Homotopy a b) (first : a = a') (last : b = b') :
    Simplicial.Homotopy a' b' := by
  cases first
  cases last
  exact h

variable {A B X : C.Obj} (a : C.Hom A X) (b : C.Hom B X) (f : C.Hom A B)
  (ma : M.weak a) (mb : M.weak b)

/-- The inverse of the first denominator followed by the original
    refinement is joined to the inverse of the second denominator
    by two actual homotopies of original reduced hammock points.
    The refinement remains an arbitrary forward arrow. -/
theorem denominator (ma : M.weak a) (mb : M.weak b) (triangle : f ≫ b = a) :
    Zigzag (cp M (backward M a ma) (forward M f)) (backward M b mb) := by
  let p := backward M a ma
  let h := forward M f
  let q := forward M b
  let t := backward M b mb
  let input := cp M p h
  have lowered := leftWhisker M input (forwardBackward M b mb)
  have composed : cp M input (cp M q t) = cp M (cp M p (forward M a)) t :=
    (pointAssoc M input q t).symm.trans
      ((congrArg (fun x => cp M x t) (pointAssoc M p h q)).trans
        (congrArg (fun x => cp M (cp M p x) t)
          ((pointForward M f b).trans (congrArg (forward M) triangle))))
  have raised := rightWhisker M t (backwardForward M a ma)
  exact .trans (.forward (retag lowered (pointIdRight M input) rfl))
    (.forward (retag raised composed.symm (pointIdLeft M t)))

variable (Y : C.Obj)

private theorem precomposePoints {first next : Point M X B} (h : Zigzag first next) :
    Zigzag (prePoint M Y first) (prePoint M Y next) := by
  induction h with
  | refl _ => exact .refl _
  | forward h => exact .forward (prePointHomotopy M Y h)
  | backward h => exact .backward (prePointHomotopy M Y h)
  | trans _ _ first next => exact .trans first next

/-- The comparison applies to every simplex of possible right legs,
    using the original precomposition operations. -/
theorem denominatorOnRight (triangle : C.thenDo f b = a) :
    Zigzag (prePoint M Y (cp M (backward M a ma) (forward M f)))
      (prePoint M Y (backward M b mb)) :=
  precomposePoints M Y (denominator M a b f ma mb triangle)

variable {V : ∀ {A B : C.Obj}, C.Hom A B → Prop}
  (keeps : ∀ {A B} (f : C.Hom A B), V f → M.weak f)
  {r s : Cocycle (D := C) V X Y}

def roofPoint (r : Cocycle (D := C) V X Y) : Point M X Y :=
  cp M (backward M r.left (keeps r.left r.cover)) (forward M r.right)

/-- Every actual strict refinement, marked or unmarked, induces an
    explicit zigzag between the two original roof points in the
    original marked hammock. -/
theorem refinement (f : Cocycle.Refinement V r s) :
    Zigzag (roofPoint M Y keeps r) (roofPoint M Y keeps s) := by
  let p := backward M r.left (keeps r.left r.cover)
  let q := forward M s.right
  have read : cp M (cp M p (forward M f.value)) q = roofPoint M Y keeps r :=
    (pointAssoc M p (forward M f.value) q).trans
      (congrArg (cp M p) ((pointForward M f.value s.right).trans (congrArg (forward M) f.right)))
  have path := denominator M r.left s.left f.value (keeps r.left r.cover) (keeps s.left s.cover) f.left
  have lift (x z : Point M X s.apex) (path : Zigzag x z) : Zigzag (cp M x q) (cp M z q) := by
    induction path with
    | refl _ => exact .refl _
    | forward h => exact .forward (rightWhisker M q h)
    | backward h => exact .backward (rightWhisker M q h)
    | trans _ _ first next => exact .trans first next
  exact read ▸ lift _ _ path

end
end SyntacticCwF.Hammock.RoofRefinementPaths

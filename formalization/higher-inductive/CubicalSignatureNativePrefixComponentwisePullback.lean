import CubicalSignatureNativePrefixUniversePullbacks

namespace NatCubical.Glue.Sections.SignatureNativePrefixComponentwisePullback

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixUniverseModels (Model Arrow matchingMap)
open SignatureNativePrefixUniversePullbacks (model left right square literalIso literal_index ext_at leftUniform)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open OperationalHypercovers (Pullback)
open BrownDenominators (UniformFillers)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {arity : Shape P} {X Y Z : Model arity} (a : Arrow X Z) (b : Arrow Y Z)
  (old : Pullback (D := C) a.old b.old) (matching : Kan Cofibrations.original (matchingMap b))

private abbrev apex := model a b old matching
private abbrev L := (left a b old matching).value
private abbrev R := (right a b old matching).value

private theorem parameter_square :
    (arity.change old.left).thenMap (arity.change a.old) =
      (arity.change old.right).thenMap (arity.change b.old) :=
  (arity.change_comp old.left a.old).symm.trans
    ((congrArg (fun f => arity.change f) old.square).trans (arity.change_comp old.right b.old))

private theorem total_square :
    (L a b old matching).value.thenMap a.value.value = (R a b old matching).value.thenMap b.value.value :=
  congrArg (fun f : Arrow (apex a b old matching) Z => f.value.value) (square a b old matching)

private theorem boxes_square {d : Nat} (box : Box (apex a b old matching).projection d) :
    a.value.mapBox ((L a b old matching).mapBox box) = b.value.mapBox ((R a b old matching).mapBox box) :=
  Box.ext_components (congrArg (fun map => map.apply box.parameter) (parameter_square a b old)) rfl
    (congrArg (fun map => map.apply box.cap) (total_square a b old matching))
    (fun sub active _ => congrArg (fun map => map.apply (box.side.value sub active)) (total_square a b old matching))

section Cube

variable {d : Nat} (index : (arity.space old.apex).At d) (first : X.total.At d) (next : Y.total.At d)
  (onLeft : X.projection.apply first = (arity.change old.left).apply index)
  (onRight : Y.projection.apply next = (arity.change old.right).apply index)
  (agrees : a.value.value.apply first = b.value.value.apply next)

private def literal : (SignatureNativePrefixUniversePullbacks.Literal a b old).At d :=
  ⟨(⟨(first, index), onLeft.symm⟩, next), Subtype.ext (Prod.ext agrees.symm onRight)⟩

private def cube : (apex a b old matching).total.At d :=
  (literalIso a b old matching).backward.apply (literal a b old index first next onLeft onRight agrees)

private theorem cube_index : (apex a b old matching).projection.apply (cube a b old matching index first next onLeft onRight agrees) = index :=
  (literal_index a b old matching _).symm.trans (congrArg (fun point => point.val.1.val.2)
    ((literalIso a b old matching).forward_backward (literal a b old index first next onLeft onRight agrees)))

private theorem cube_left : (L a b old matching).value.apply (cube a b old matching index first next onLeft onRight agrees) = first :=
  congrArg (fun point => point.val.1.val.1)
    ((literalIso a b old matching).forward_backward (literal a b old index first next onLeft onRight agrees))

private theorem cube_right : (R a b old matching).value.apply (cube a b old matching index first next onLeft onRight agrees) = next :=
  congrArg (fun point => point.val.2)
    ((literalIso a b old matching).forward_backward (literal a b old index first next onLeft onRight agrees))

end Cube

variable (keepsLeft : a.value.Preserves X.family.kan Z.family.kan) (keepsRight : b.value.Preserves Y.family.kan Z.family.kan)

private abbrev lower {d : Nat} (box : Box (apex a b old matching).projection d) := (L a b old matching).mapBox box
private abbrev upper {d : Nat} (box : Box (apex a b old matching).projection d) := (R a b old matching).mapBox box

include keepsLeft keepsRight in
private theorem composed_square {d : Nat} (box : Box (apex a b old matching).projection d)
    (allowed : Cofibrations.original.allows box.extent) :
    a.value.value.apply (X.family.kan.compose (lower a b old matching box) allowed) =
      b.value.value.apply (Y.family.kan.compose (upper a b old matching box) allowed) :=
  (keepsLeft _ allowed).trans
    ((Z.family.kan.compose_equal (boxes_square a b old matching box) allowed allowed).trans (keepsRight _ allowed).symm)

private def selected {d : Nat} (box : Box (apex a b old matching).projection d)
    (allowed : Cofibrations.original.allows box.extent) : (apex a b old matching).total.At d :=
  cube a b old matching box.upper (X.family.kan.compose (lower a b old matching box) allowed)
    (Y.family.kan.compose (upper a b old matching box) allowed)
    ((X.family.kan.atUpper _ allowed).trans ((L a b old matching).mapBox_upper box).symm)
    ((Y.family.kan.atUpper _ allowed).trans ((R a b old matching).mapBox_upper box).symm)
    (composed_square a b old matching keepsLeft keepsRight box allowed)

private theorem selected_index {d : Nat} (box : Box (apex a b old matching).projection d)
    (allowed : Cofibrations.original.allows box.extent) :
    (apex a b old matching).projection.apply (selected a b old matching keepsLeft keepsRight box allowed) = box.upper :=
  cube_index a b old matching ..

private theorem selected_left {d : Nat} (box : Box (apex a b old matching).projection d)
    (allowed : Cofibrations.original.allows box.extent) :
    (L a b old matching).value.apply (selected a b old matching keepsLeft keepsRight box allowed) =
      X.family.kan.compose (lower a b old matching box) allowed :=
  cube_left a b old matching ..

private theorem selected_right {d : Nat} (box : Box (apex a b old matching).projection d)
    (allowed : Cofibrations.original.allows box.extent) :
    (R a b old matching).value.apply (selected a b old matching keepsLeft keepsRight box allowed) =
      Y.family.kan.compose (upper a b old matching box) allowed :=
  cube_right a b old matching ..

private theorem selected_natural {d e : Nat} (box : Box (apex a b old matching).projection d)
    (allowed : Cofibrations.original.allows box.extent) (change : CubeSub d e) :
    (apex a b old matching).total.restrict (selected a b old matching keepsLeft keepsRight box allowed) change =
      selected a b old matching keepsLeft keepsRight (box.pull change) (Cofibrations.original.pull allowed change) := by
  apply ext_at a b old matching
  · exact ((apex a b old matching).projection.natural _ change).symm.trans
      ((congrArg (fun p => (arity.space old.apex).restrict p change) (selected_index a b old matching keepsLeft keepsRight box allowed)).trans
        ((Box.end_restrict box.parameter change true).trans (selected_index a b old matching keepsLeft keepsRight (box.pull change) (Cofibrations.original.pull allowed change)).symm))
  · exact ((L a b old matching).value.natural _ change).symm.trans
      ((congrArg (fun p => X.total.restrict p change) (selected_left a b old matching keepsLeft keepsRight box allowed)).trans
        ((X.family.kan.natural _ allowed change).trans
          ((X.family.kan.compose_equal ((L a b old matching).mapBox_pull box change) _ _).trans
            (selected_left a b old matching keepsLeft keepsRight (box.pull change) (Cofibrations.original.pull allowed change)).symm)))
  · exact ((R a b old matching).value.natural _ change).symm.trans
      ((congrArg (fun p => Y.total.restrict p change) (selected_right a b old matching keepsLeft keepsRight box allowed)).trans
        ((Y.family.kan.natural _ allowed change).trans
          ((Y.family.kan.compose_equal ((R a b old matching).mapBox_pull box change) _ _).trans
            (selected_right a b old matching keepsLeft keepsRight (box.pull change) (Cofibrations.original.pull allowed change)).symm)))

private theorem selected_full {d : Nat} (box : Box (apex a b old matching).projection d)
    (allowed : Cofibrations.original.allows box.extent) (active : box.extent.holds CubeSub.identity) :
    selected a b old matching keepsLeft keepsRight box allowed = (box.side.endpoint true).value CubeSub.identity active := by
  apply ext_at a b old matching
  · let stock := (apex a b old matching).family.kan
    exact (selected_index a b old matching keepsLeft keepsRight box allowed).trans
      ((stock.atUpper box allowed).symm.trans
        (congrArg (apex a b old matching).projection.apply (stock.full box allowed active)))
  · exact (selected_left a b old matching keepsLeft keepsRight box allowed).trans
      ((X.family.kan.full (lower a b old matching box) allowed active).trans
        ((L a b old matching).value.natural _ (CubeSub.close true)))
  · exact (selected_right a b old matching keepsLeft keepsRight box allowed).trans
      ((Y.family.kan.full (upper a b old matching box) allowed active).trans
        ((R a b old matching).value.natural _ (CubeSub.close true)))

/-- The same native small pullback display carries a chosen composition
    obtained by computing on the two original legs. -/
def chosen : Kan Cofibrations.original (apex a b old matching).projection where
  compose := selected a b old matching keepsLeft keepsRight
  atUpper _ _ := cube_index a b old matching ..
  natural := selected_natural a b old matching keepsLeft keepsRight
  full := selected_full a b old matching keepsLeft keepsRight

theorem left_preserves :
    (L a b old matching).Preserves (chosen a b old matching keepsLeft keepsRight) X.family.kan :=
  fun _ _ => cube_left a b old matching ..

theorem right_preserves :
    (R a b old matching).Preserves (chosen a b old matching keepsLeft keepsRight) Y.family.kan :=
  fun _ _ => cube_right a b old matching ..

/-- The two projected choices and the actual arity determine the
    chosen operation on this display uniquely. -/
theorem chosen_unique (candidate : Kan Cofibrations.original (apex a b old matching).projection)
    (keepsFirst : (L a b old matching).Preserves candidate X.family.kan)
    (keepsNext : (R a b old matching).Preserves candidate Y.family.kan) :
    candidate = chosen a b old matching keepsLeft keepsRight := by
  have operations : @Kan.compose _ _ _ _ candidate =
      @Kan.compose _ _ _ _ (chosen a b old matching keepsLeft keepsRight) := by
    funext d box allowed
    exact ext_at a b old matching
      ((candidate.atUpper box allowed).trans (selected_index a b old matching keepsLeft keepsRight box allowed).symm)
      ((keepsFirst box allowed).trans (selected_left a b old matching keepsLeft keepsRight box allowed).symm)
      ((keepsNext box allowed).trans (selected_right a b old matching keepsLeft keepsRight box allowed).symm)
  cases candidate
  generalize chosen a b old matching keepsLeft keepsRight = next at *
  cases next
  rw [Kan.mk.injEq]
  exact operations

/-- Keep the original relative matching map and marking when assigning
    the componentwise operations to its existing small display. -/
def chosenModel : Model arity :=
  ⟨old.apex, ⟨(apex a b old matching).family.family, chosen a b old matching keepsLeft keepsRight⟩⟩

def chosenLeft : Arrow (chosenModel a b old matching keepsLeft keepsRight) X :=
  ⟨old.left, L a b old matching⟩

def chosenRight : Arrow (chosenModel a b old matching keepsLeft keepsRight) Y :=
  ⟨old.right, R a b old matching⟩

def chosenLeft_uniform (uniform : UniformFillers (over := matchingMap b) Cofibrations.original) :
    UniformFillers (over := matchingMap (chosenLeft a b old matching keepsLeft keepsRight)) Cofibrations.original :=
  leftUniform a b old matching uniform

section Cone

variable {U : Model arity} (p : Arrow U X) (q : Arrow U Y) (commutes : p.thenMap a = q.thenMap b)

private abbrev originalLift :=
  SignatureNativePrefixUniversePullbacks.lift a b old matching p q commutes

def chosenLift : Arrow U (chosenModel a b old matching keepsLeft keepsRight) :=
  ⟨(originalLift a b old matching p q commutes).old, (originalLift a b old matching p q commutes).value⟩

theorem chosenLift_left :
    (chosenLift a b old matching keepsLeft keepsRight p q commutes).thenMap
      (chosenLeft a b old matching keepsLeft keepsRight) = p :=
  SignatureNativePrefixUniversePullbacks.lift_left a b old matching p q commutes

theorem chosenLift_right :
    (chosenLift a b old matching keepsLeft keepsRight p q commutes).thenMap
      (chosenRight a b old matching keepsLeft keepsRight) = q :=
  SignatureNativePrefixUniversePullbacks.lift_right a b old matching p q commutes

theorem chosenLift_unique (other : Arrow U (chosenModel a b old matching keepsLeft keepsRight))
    (onLeft : other.thenMap (chosenLeft a b old matching keepsLeft keepsRight) = p)
    (onRight : other.thenMap (chosenRight a b old matching keepsLeft keepsRight) = q) :
    other = chosenLift a b old matching keepsLeft keepsRight p q commutes := by
  let stock : Arrow U (apex a b old matching) := ⟨other.old, other.value⟩
  have onStockLeft : stock.thenMap (left a b old matching) = p := onLeft
  have onStockRight : stock.thenMap (right a b old matching) = q := onRight
  have uniqueness := SignatureNativePrefixUniversePullbacks.lift_unique a b old matching p q commutes stock
    onStockLeft onStockRight
  apply Arrow.ext
  · exact congrArg (fun (arrow : Arrow U (apex a b old matching)) => arrow.old) uniqueness
  · exact congrArg (fun (arrow : Arrow U (apex a b old matching)) => arrow.value.value) uniqueness

private theorem mapped_box {A B C : Model arity}
    (first : Arrow A B) (next : Arrow B C) (result : Arrow A C)
    (same : first.thenMap next = result) {d : Nat} (box : Box A.projection d) :
    next.value.mapBox (first.value.mapBox box) = result.value.mapBox box := by
  have base := (arity.change_comp first.old next.old).symm.trans
    (congrArg (fun f => arity.change (Arrow.old f)) same)
  exact Box.ext_components (congrArg (fun map => map.apply box.parameter) base) rfl
    (congrArg (fun f => f.value.value.apply box.cap) same)
    (fun sub active _ => congrArg (fun f => f.value.value.apply (box.side.value sub active)) same)

/-- The universal arrow in the original strict cone also preserves
    chosen operations when both input legs do. -/
theorem chosenLift_preserves
    (first : p.value.Preserves U.family.kan X.family.kan)
    (next : q.value.Preserves U.family.kan Y.family.kan) :
    (chosenLift a b old matching keepsLeft keepsRight p q commutes).value.Preserves U.family.kan
      (chosenModel a b old matching keepsLeft keepsRight).family.kan := by
  intro d box allowed
  let middle := chosenLift a b old matching keepsLeft keepsRight p q commutes
  let l := chosenLeft a b old matching keepsLeft keepsRight
  let r := chosenRight a b old matching keepsLeft keepsRight
  let sent := middle.value.mapBox box
  have onLeft := chosenLift_left a b old matching keepsLeft keepsRight p q commutes
  have onRight := chosenLift_right a b old matching keepsLeft keepsRight p q commutes
  apply ext_at a b old matching
  · exact (middle.value.over _).trans
      ((congrArg (arity.change middle.old).apply (U.family.kan.atUpper box allowed)).trans
        ((middle.value.mapBox_upper box).trans (selected_index a b old matching keepsLeft keepsRight sent allowed).symm))
  · exact (congrArg (fun f => f.value.value.apply (U.family.kan.compose box allowed)) onLeft).trans
      ((first box allowed).trans
        ((X.family.kan.compose_equal (mapped_box middle l p onLeft box).symm allowed allowed).trans
          (selected_left a b old matching keepsLeft keepsRight sent allowed).symm))
  · exact (congrArg (fun f => f.value.value.apply (U.family.kan.compose box allowed)) onRight).trans
      ((next box allowed).trans
        ((Y.family.kan.compose_equal (mapped_box middle r q onRight box).symm allowed allowed).trans
          (selected_right a b old matching keepsLeft keepsRight sent allowed).symm))

end Cone

/-- Retain the strict pullback of the original displays and its actual
    left matching map while using componentwise chosen operations. -/
def chosenPullback : Pullback (D := SignatureNativePrefixUniverseModels.category arity) a b where
  apex := chosenModel a b old matching keepsLeft keepsRight
  left := chosenLeft a b old matching keepsLeft keepsRight
  right := chosenRight a b old matching keepsLeft keepsRight
  square := Arrow.ext old.square (total_square a b old matching)
  lift := chosenLift a b old matching keepsLeft keepsRight
  lift_left := chosenLift_left a b old matching keepsLeft keepsRight
  lift_right := chosenLift_right a b old matching keepsLeft keepsRight
  unique := chosenLift_unique a b old matching keepsLeft keepsRight

end
end NatCubical.Glue.Sections.SignatureNativePrefixComponentwisePullback

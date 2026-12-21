import CubicalSignatureSimplicialPushoutRealization

namespace NatCubical.Glue.Sections.SignatureSimplicialFiniteUnion

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)
open SignatureSimplicialRealization (Simplicial Realization)
open SignatureSimplicialBoundaryProduct (Subobject)
open SignatureSimplicialFiltrationLifting (Pushout)
open SignatureSimplicialDoubleMappingCylinder (Span SpanMap Cocone)
open SignatureSimplicialPushoutRealization (preservesPushout)

universe u v w i

noncomputable section

variable {X Y : Simplicial.{u}}

/-- The literal intersection of two simplicial subobjects. -/
def intersect (A B : Subobject X) : Subobject X where
  holds x := A.holds x ∧ B.holds x
  restrict a x inside := ⟨A.restrict a x inside.1, B.restrict a x inside.2⟩

/-- The literal union. Each simplex comes with membership in one of the subobjects. -/
def union (A B : Subobject X) : Subobject X where
  holds x := A.holds x ∨ B.holds x
  restrict a x inside := inside.imp (A.restrict a x) (B.restrict a x)

abbrev Preserves (f : Simplicial.Map X Y) (A : Subobject X) (B : Subobject Y) :=
  ∀ {n} (x : X.grade n), A.holds x → B.holds (f.apply x)

/-- Restrict a map to its exact subobjects. -/
def restrictMap (f : Simplicial.Map X Y) {A : Subobject X} {B : Subobject Y} (keeps : Preserves f A B) :
    Simplicial.Map A.domain B.domain :=
  ⟨fun x => ⟨f.apply x.val, keeps x.val x.property⟩, fun a x => Subtype.ext (f.natural a x.val)⟩

private def admit {A B : Subobject X} (inside : ∀ {n} (x : X.grade n), A.holds x → B.holds x) :
    Simplicial.Map A.domain B.domain :=
  restrictMap (Simplicial.Map.identity X) inside

variable (A B : Subobject X)

def intersectionLeft : Simplicial.Map (intersect A B).domain A.domain := admit fun _ h => h.1

def intersectionRight : Simplicial.Map (intersect A B).domain B.domain := admit fun _ h => h.2

def unionLeft : Simplicial.Map A.domain (union A B).domain := admit fun _ h => Or.inl h

def unionRight : Simplicial.Map B.domain (union A B).domain := admit fun _ h => Or.inr h

section Pushout

variable {Z : Simplicial.{u}} (left : Simplicial.Map A.domain Z) (right : Simplicial.Map B.domain Z)
  (agrees : (intersectionLeft A B).thenMap left = (intersectionRight A B).thenMap right)

private def read {n : Nat} (x : (union A B).domain.grade n) : Z.grade n := by
  classical
  exact if old : A.holds x.val then left.apply ⟨x.val, old⟩
    else right.apply ⟨x.val, x.property.resolve_left old⟩

private theorem readLeft {n : Nat} (x : A.domain.grade n) :
    read A B left right ((unionLeft A B).apply x) = left.apply x := by
  have inside : A.holds ((unionLeft A B).apply x).val := x.property
  simp only [read, dite_eq_left inside]
  rfl

include agrees in
private theorem readRight {n : Nat} (x : B.domain.grade n) :
    read A B left right ((unionRight A B).apply x) = right.apply x := by
  by_cases old : A.holds ((unionRight A B).apply x).val
  · simp only [read, dite_eq_left old]
    exact congrArg (fun r : Simplicial.Map (intersect A B).domain Z => r.apply ⟨x.val, old, x.property⟩) agrees
  · simp only [read, dite_eq_right old]
    rfl

/-- Glue using the strict equality on the actual intersection. -/
def unionGlue : Simplicial.Map (union A B).domain Z where
  apply := read A B left right
  natural a x := by
    rcases x with ⟨x, inside⟩
    rcases inside with inA | inB
    · let named : A.domain.grade _ := ⟨x, inA⟩
      change read A B left right ((unionLeft A B).apply (A.domain.restrict a named)) =
        Z.restrict a (read A B left right ((unionLeft A B).apply named))
      rw [readLeft, readLeft]
      exact left.natural a named
    · let named : B.domain.grade _ := ⟨x, inB⟩
      change read A B left right ((unionRight A B).apply (B.domain.restrict a named)) =
        Z.restrict a (read A B left right ((unionRight A B).apply named))
      rw [readRight A B left right agrees, readRight A B left right agrees]
      exact right.natural a named

end Pushout

/-- The actual binary union square is a strict simplicial pushout. -/
def unionPushout : Pushout (intersectionLeft A B) (intersectionRight A B) (unionLeft A B) (unionRight A B) where
  square := rfl
  glue := unionGlue A B
  readsLeft left right _ := Simplicial.Map.ext (readLeft A B left right)
  readsRight left right agrees := Simplicial.Map.ext (readRight A B left right agrees)
  unique first next left right := by
    apply Simplicial.Map.ext
    rintro n ⟨x, inside⟩
    rcases inside with old | old
    · exact congrArg (fun r : Simplicial.Map A.domain _ => r.apply (n := n) ⟨x, old⟩) left
    · exact congrArg (fun r : Simplicial.Map B.domain _ => r.apply (n := n) ⟨x, old⟩) right

variable {E : SortCategory.{v,w}} (eval : Realization.{u,v,w} E)

private def spanOf (A B : Subobject X) : Span.{u} :=
  ⟨(intersect A B).domain, A.domain, B.domain, intersectionLeft A B, intersectionRight A B⟩

private def coconeOf (A B : Subobject X) : Cocone (spanOf A B) (union A B).domain :=
  ⟨unionLeft A B, unionRight A B, rfl⟩

variable {A B} {C D : Subobject Y} (f : Simplicial.Map X Y)
  (left : Preserves f A C) (right : Preserves f B D)

abbrev keepsIntersect : Preserves f (intersect A B) (intersect C D) := fun x h => ⟨left x h.1, right x h.2⟩
abbrev keepsUnion : Preserves f (union A B) (union C D) := fun x h => h.imp (left x) (right x)

private def spanMap : SpanMap (spanOf A B) (spanOf C D) :=
  ⟨restrictMap f (keepsIntersect f left right), restrictMap f left, restrictMap f right, rfl, rfl⟩

/-- Realized equivalences on both pieces and their literal intersection
    imply a realized equivalence on the actual binary union. -/
def binaryUnionInverse
    (leftInv : Inverse (eval.functor.map (restrictMap f left))) (rightInv : Inverse (eval.functor.map (restrictMap f right)))
    (overlapInv : Inverse (eval.functor.map (restrictMap f (keepsIntersect f left right)))) :
    Inverse (eval.functor.map (restrictMap f (keepsUnion f left right))) :=
  preservesPushout eval (spanMap f left right) (coconeOf A B) (coconeOf C D) (unionPushout A B) (unionPushout C D)
    (fun d _ _ equal => Subtype.ext (congrArg (fun x : A.domain.grade d => x.val) equal))
    (fun d _ _ equal => Subtype.ext (congrArg (fun x : C.domain.grade d => x.val) equal))
    overlapInv leftInv rightInv (restrictMap f (keepsUnion f left right)) rfl rfl

/-- Replace pointwise equivalent descriptions of the source and target.
    The resulting strict isomorphisms commute with the ambient map. -/
def restrictInverseOfIff {A A' : Subobject X} {B B' : Subobject Y}
    (f : Simplicial.Map X Y) (keeps : Preserves f A B) (keeps' : Preserves f A' B')
    (source : ∀ {n} (x : X.grade n), A.holds x ↔ A'.holds x)
    (target : ∀ {n} (x : Y.grade n), B.holds x ↔ B'.holds x)
    (inverted : Inverse (eval.functor.map (restrictMap f keeps))) :
    Inverse (eval.functor.map (restrictMap f keeps')) := by
  let back : Simplicial.Map A'.domain A.domain := admit fun x => (source x).mpr
  let forward : Simplicial.Map B.domain B'.domain := admit fun x => (target x).mp
  let backInv := eval.strictInverse back (admit fun x => (source x).mp) rfl rfl
  let forwardInv := eval.strictInverse forward (admit fun x => (target x).mpr) rfl rfl
  exact eval.composed (eval.composed backInv inverted) forwardInv

private def empty (X : Simplicial.{u}) : Subobject X := ⟨fun _ => False, fun _ _ h => h⟩
private def full (X : Simplicial.{u}) : Subobject X := ⟨fun _ => True, fun _ _ h => h⟩

/-- A finite union with `[]` interpreted as the empty subobject. -/
def finiteUnion {I : Type i} (family : I → Subobject X) : List I → Subobject X
  | [] => empty X
  | id :: rest => union (family id) (finiteUnion family rest)

/-- A finite intersection with `[]` interpreted as the full subobject. -/
def finiteIntersection {I : Type i} (family : I → Subobject X) : List I → Subobject X
  | [] => full X
  | id :: rest => intersect (family id) (finiteIntersection family rest)

theorem finiteUnion_iff {I : Type i} (family : I → Subobject X) (indices : List I) {n : Nat} (x : X.grade n) :
    (finiteUnion family indices).holds x ↔ ∃ j ∈ indices, (family j).holds x := by
  induction indices with
  | nil => simp [finiteUnion, empty]
  | cons id rest previous =>
    change (family id).holds x ∨ (finiteUnion family rest).holds x ↔ _
    rw [previous]
    constructor
    · rintro (atHead | ⟨j, found, within⟩)
      · exact ⟨id, List.mem_cons_self, atHead⟩
      · exact ⟨j, List.mem_cons_of_mem id found, within⟩
    · rintro ⟨j, found, within⟩
      rcases List.mem_cons.mp found with rfl | inTail
      · exact Or.inl within
      · exact Or.inr ⟨j, inTail, within⟩

theorem finiteIntersection_iff {I : Type i} (family : I → Subobject X) (indices : List I) {n : Nat} (x : X.grade n) :
    (finiteIntersection family indices).holds x ↔ ∀ j ∈ indices, (family j).holds x := by
  induction indices with
  | nil => simp [finiteIntersection, full]
  | cons id rest previous =>
    change (family id).holds x ∧ (finiteIntersection family rest).holds x ↔ _
    rw [previous]
    constructor
    · rintro ⟨atHead, atTail⟩ j found
      rcases List.mem_cons.mp found with rfl | inTail
      · exact atHead
      · exact atTail j inTail
    · intro within
      exact ⟨within id List.mem_cons_self, fun j found => within j (List.mem_cons_of_mem id found)⟩

abbrev keepsFiniteUnion {I : Type i} (f : Simplicial.Map X Y) {F : I → Subobject X} {G : I → Subobject Y}
    (keeps : ∀ j, Preserves f (F j) (G j)) (indices : List I) : Preserves f (finiteUnion F indices) (finiteUnion G indices) :=
  fun x h => (finiteUnion_iff G indices (f.apply x)).mpr
    (let ⟨j, found, within⟩ := (finiteUnion_iff F indices x).mp h; ⟨j, found, keeps j x within⟩)

abbrev keepsFiniteIntersection {I : Type i} (f : Simplicial.Map X Y) {F : I → Subobject X} {G : I → Subobject Y}
    (keeps : ∀ j, Preserves f (F j) (G j)) (indices : List I) :
    Preserves f (finiteIntersection F indices) (finiteIntersection G indices) :=
  fun x h => (finiteIntersection_iff G indices (f.apply x)).mpr
    (fun j found => keeps j x ((finiteIntersection_iff F indices x).mp h j found))

private theorem unionIntersect {I : Type i} (head : Subobject X) (F : I → Subobject X) (indices : List I)
    {n : Nat} (x : X.grade n) :
    (finiteUnion (fun j => intersect head (F j)) indices).holds x ↔ (intersect head (finiteUnion F indices)).holds x := by
  rw [finiteUnion_iff]
  change (∃ j ∈ indices, head.holds x ∧ (F j).holds x) ↔ head.holds x ∧ (finiteUnion F indices).holds x
  rw [finiteUnion_iff]
  exact ⟨fun ⟨j, found, main, within⟩ => ⟨main, j, found, within⟩,
    fun ⟨main, j, found, within⟩ => ⟨j, found, main, within⟩⟩

private theorem intersectionCons {I : Type i} (head : I) (F : I → Subobject X) {indices : List I}
    (nonempty : indices ≠ []) {n : Nat} (x : X.grade n) :
    (finiteIntersection F (head :: indices)).holds x ↔ (finiteIntersection (fun j => intersect (F head) (F j)) indices).holds x := by
  rw [finiteIntersection_iff (fun j => intersect (F head) (F j)) indices x]
  change (F head).holds x ∧ (finiteIntersection F indices).holds x ↔ ∀ j ∈ indices, (F head).holds x ∧ (F j).holds x
  rw [finiteIntersection_iff F indices x]
  refine ⟨fun ⟨old, rest⟩ j found => ⟨old, rest j found⟩, fun all => ⟨?_, fun j found => (all j found).2⟩⟩
  cases indices with
  | nil => exact (nonempty rfl).elim
  | cons first rest => exact (all first List.mem_cons_self).1

private theorem intersectionSingleton {I : Type i} (F : I → Subobject X) (head : I) {n : Nat} (x : X.grade n) :
    (finiteIntersection F [head]).holds x ↔ (F head).holds x := ⟨And.left, fun inside => ⟨inside, trivial⟩⟩

/-- The actual finite union comparison is invertible if every nonempty
    finite intersection of the selected pieces is inverted. Repetitions
    or ordering of indices impose no further conditions. -/
def finiteUnionInverse {I : Type i} (f : Simplicial.Map X Y) {F : I → Subobject X} {G : I → Subobject Y}
    (keeps : ∀ j, Preserves f (F j) (G j)) (indices : List I)
    (intersections : ∀ sub : List I, sub ≠ [] → (∀ j ∈ sub, j ∈ indices) →
      Inverse (eval.functor.map (restrictMap f (keepsFiniteIntersection f keeps sub)))) :
    Inverse (eval.functor.map (restrictMap f (keepsFiniteUnion f keeps indices))) := by
  induction indices generalizing F G with
  | nil =>
    let back : Simplicial.Map (finiteUnion G []).domain (finiteUnion F []).domain :=
      ⟨fun x => x.property.elim, fun _ x => x.property.elim⟩
    exact eval.strictInverse (restrictMap f (keepsFiniteUnion f keeps [])) back
      (Simplicial.Map.ext fun x => x.property.elim) (Simplicial.Map.ext fun x => x.property.elim)
  | cons head rest prior =>
    let leftInv := restrictInverseOfIff eval f (keepsFiniteIntersection f keeps [head]) (keeps head)
      (intersectionSingleton F head) (intersectionSingleton G head)
      (intersections [head] (by simp) (fun j found => by
        have here := List.mem_singleton.mp found
        exact here ▸ List.mem_cons_self))
    let rightInv := prior keeps (fun sub positive smaller => intersections sub positive
      (fun j found => List.mem_cons_of_mem head (smaller j found)))
    let meetKeeps : ∀ j, Preserves f (intersect (F head) (F j)) (intersect (G head) (G j)) :=
      fun j => keepsIntersect f (keeps head) (keeps j)
    let meeting := prior meetKeeps (fun sub positive smaller =>
      restrictInverseOfIff eval f (keepsFiniteIntersection f keeps (head :: sub)) (keepsFiniteIntersection f meetKeeps sub)
        (intersectionCons head F positive) (intersectionCons head G positive)
        (intersections (head :: sub) (by simp) (fun j found => by
          rcases List.mem_cons.mp found with rfl | lower
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem head (smaller j lower))))
    let overlapInv := restrictInverseOfIff eval f (keepsFiniteUnion f meetKeeps rest)
      (keepsIntersect f (keeps head) (keepsFiniteUnion f keeps rest))
      (unionIntersect (F head) F rest) (unionIntersect (G head) G rest) meeting
    exact binaryUnionInverse eval f (keeps head) (keepsFiniteUnion f keeps rest) leftInv rightInv overlapInv

end
end NatCubical.Glue.Sections.SignatureSimplicialFiniteUnion

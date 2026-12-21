import CubicalSignatureSimplicialDoubleMappingCylinder

namespace NatCubical.Glue.Sections.SignatureSimplicialSpanPushout

open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialFiltrationLifting (Pushout)
open SignatureSimplicialDoubleMappingCylinder (Span SpanMap Cocone)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve (OrdinalMap)

universe u

variable (S : Span.{u})

abbrev Vertices (d : Nat) := S.left.grade d ⊕ S.right.grade d

/-- The degreewise identifications for the actual pushout are the endpoint pairs. -/
inductive Link (d : Nat) : Vertices S d → Vertices S d → Prop where
  | edge (x : S.centre.grade d) : Link d (.inl (S.toLeft.apply x)) (.inr (S.toRight.apply x))

abbrev Grade (d : Nat) := Quot (Link S d)

def left {d : Nat} (x : S.left.grade d) : Grade S d := Quot.mk _ (.inl x)

def right {d : Nat} (x : S.right.grade d) : Grade S d := Quot.mk _ (.inr x)

theorem linked {d : Nat} (x : S.centre.grade d) : left S (S.toLeft.apply x) = right S (S.toRight.apply x) :=
  Quot.sound (.edge x)

def restrictVertices {m n : Nat} (a : OrdinalMap m n) : Vertices S n → Vertices S m
  | .inl x => .inl (S.left.restrict a x)
  | .inr x => .inr (S.right.restrict a x)

private theorem restrictLink {m n : Nat} (a : OrdinalMap m n) {x y : Vertices S n} (link : Link S n x y) :
    Link S m (restrictVertices S a x) (restrictVertices S a y) := by
  cases link with
  | edge point =>
    change Link S m (.inl (S.left.restrict a (S.toLeft.apply point))) (.inr (S.right.restrict a (S.toRight.apply point)))
    rw [← S.toLeft.natural, ← S.toRight.natural]
    exact .edge (S.centre.restrict a point)

/-- A literal simplicial pushout, with no monicity requirement for the construction. -/
def pushout : Simplicial.{u} where
  grade := Grade S
  restrict a := Quot.lift (fun x => Quot.mk _ (restrictVertices S a x)) (fun _ _ edge => Quot.sound (restrictLink S a edge))
  ident := by
    intro d x
    induction x using Quot.ind with
    | mk vertices =>
      cases vertices with
      | inl point => exact congrArg (left S) (S.left.ident point)
      | inr point => exact congrArg (right S) (S.right.ident point)
  comp := by
    intro k m n a b x
    induction x using Quot.ind with
    | mk vertices =>
      cases vertices with
      | inl point => exact congrArg (left S) (S.left.comp a b point)
      | inr point => exact congrArg (right S) (S.right.comp a b point)

def cocone : Cocone S (pushout S) where
  left := ⟨left S, fun _ _ => rfl⟩
  right := ⟨right S, fun _ _ => rfl⟩
  agrees := Simplicial.Map.ext (linked S)

variable {S} {P : Simplicial.{u}} (target : Cocone S P)

private def recipient {d : Nat} : Vertices S d → P.grade d
  | .inl x => target.left.apply x
  | .inr y => target.right.apply y

def descend : Simplicial.Map (pushout S) P where
  apply := Quot.lift (recipient target) (fun _ _ link => by
    cases link with
    | edge point => exact congrArg (fun map : Simplicial.Map S.centre P => map.apply point) target.agrees)
  natural a x := by
    induction x using Quot.ind with
    | mk vertices =>
      cases vertices with
      | inl point => exact target.left.natural a point
      | inr point => exact target.right.natural a point

@[simp] theorem descend_left : (cocone S).left.thenMap (descend target) = target.left := rfl
@[simp] theorem descend_right : (cocone S).right.thenMap (descend target) = target.right := rfl

theorem unique (first next : Simplicial.Map (pushout S) P)
    (left : (cocone S).left.thenMap first = (cocone S).left.thenMap next)
    (right : (cocone S).right.thenMap first = (cocone S).right.thenMap next) : first = next := by
  apply Simplicial.Map.ext
  intro d x
  induction x using Quot.ind with
  | mk vertices =>
    cases vertices with
    | inl point => exact congrArg (fun map : Simplicial.Map S.left P => map.apply point) left
    | inr point => exact congrArg (fun map : Simplicial.Map S.right P => map.apply point) right

def universal (S : Span.{u}) : Pushout S.toLeft S.toRight (cocone S).left (cocone S).right where
  square := (cocone S).agrees
  glue first next reads := descend ⟨first, next, reads⟩
  readsLeft _ _ _ := rfl
  readsRight _ _ _ := rfl
  unique := unique

variable {T : Span.{u}} (f : SpanMap S T) {Q : Simplicial.{u}} (next : Cocone T Q)

def precompose : Cocone S Q where
  left := f.left.thenMap next.left
  right := f.right.thenMap next.right
  agrees := (congrArg (fun map => map.thenMap next.left) f.readsLeft).trans
    ((congrArg f.centre.thenMap next.agrees).trans (congrArg (fun map => map.thenMap next.right) f.readsRight.symm))

def induced (f : SpanMap S T) : Simplicial.Map (pushout S) (pushout T) := descend (precompose f (cocone T))

end NatCubical.Glue.Sections.SignatureSimplicialSpanPushout

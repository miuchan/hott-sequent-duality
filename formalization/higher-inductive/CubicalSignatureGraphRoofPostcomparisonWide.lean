import CubicalSignatureGraphRoofPostcomparison
import CubicalSignatureLocalizedGraphSquares
import CubicalSignatureNativePullbackDescent

namespace NatCubical.Glue.Sections.SignatureGraphRoofPostcomparison

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Pullback HypercoverSystem)
open RoofLocalization (Functor)
open GuardedCarrierReflection
open SignatureNativePullbackDescent (restricted forget retag)
open SignatureLocalizedGraphSquares (Squares)

universe u v w x

/-- Identify a full universal cone with the two rendered projections of
    the restricted cone. The apex is transported along its exact read. -/
def FullPullback.ofCone {S : SortCategory.{u,v}} {C : SortCategory.{w,x}} (view : Functor S C)
    {A B Y : S.Obj} {a : S.Hom A Y} {b : S.Hom B Y} (p : Pullback a b)
    (q : Pullback (view.map a) (view.map b)) (apex : q.apex = view.obj p.apex)
    (left : (retag q apex).left = view.map p.left) (right : (retag q apex).right = view.map p.right) :
    FullPullback view p where
  lift := (retag q apex).lift
  left first next same :=
    (congrArg (C.thenDo ((retag q apex).lift first next same)) left).symm.trans ((retag q apex).lift_left first next same)
  right first next same :=
    (congrArg (C.thenDo ((retag q apex).lift first next same)) right).symm.trans ((retag q apex).lift_right first next same)
  unique first next same arrow readsLeft readsRight :=
    (retag q apex).unique first next same arrow
      ((congrArg (C.thenDo arrow) left).trans readsLeft) ((congrArg (C.thenDo arrow) right).trans readsRight)

/-- Retaining a pullback in a wide subcategory retains its exact
    universal lift for arbitrary strict cones in the original category. -/
def FullPullback.ofRestricted {C : SortCategory.{u,v}}
    (operational : ∀ {A B}, C.Hom A B → Prop) (identities : ∀ A, operational (C.id A))
    (composition : ∀ {A B Y : C.Obj} {a : C.Hom A B} {b : C.Hom B Y}, operational a → operational b → operational (C.thenDo a b))
    {A B Y : C.Obj} (a : (restricted operational identities (@composition)).Hom A Y)
    (b : (restricted operational identities (@composition)).Hom B Y)
    (cone : Pullback a.val b.val) (left : operational cone.left) (right : operational cone.right)
    (lift : ∀ {T : C.Obj} (p : C.Hom T A) (q : C.Hom T B) (same : C.thenDo p a.val = C.thenDo q b.val),
      operational p → operational q → operational (cone.lift p q same)) :
    FullPullback (forget operational identities (@composition))
      (SignatureNativePullbackDescent.restrictPullback operational identities (@composition) a b cone left right (@lift)) :=
  ⟨cone.lift, cone.lift_left, cone.lift_right, cone.unique⟩

namespace Wide

variable {C : SortCategory.{u,v}} (mark operational : ∀ {A B}, C.Hom A B → Prop)
    (identities : ∀ A, operational (C.id A))
    (composition : ∀ {A B D : C.Obj} {a : C.Hom A B} {b : C.Hom B D}, operational a → operational b → operational (C.thenDo a b))

private abbrev S := restricted operational identities (@composition)
private abbrev view := forget operational identities (@composition)
private abbrev weak {A B : (S operational identities (@composition)).Obj} (f : (S operational identities (@composition)).Hom A B) :=
  mark f.val

variable (system : HypercoverSystem (D := S operational identities (@composition)) (weak mark operational identities (@composition)))
  (X : C.Obj) {Y Z H V : C.Obj} (f : C.Hom Y Z) (data : Squares mark operational (H := H) (V := V) f)

abbrev anchor : (S operational identities (@composition)).Hom H Y := ⟨data.anchor, data.anchor_keeps⟩
abbrev left : (S operational identities (@composition)).Hom V Y := ⟨data.left, data.left_keeps⟩
abbrev right : (S operational identities (@composition)).Hom V Z := ⟨data.right, data.right_keeps⟩

abbrev through := throughAnchor (view operational identities (@composition))
  (@weak C mark operational identities (@composition)) mark (fun {_ _} _ marked => marked)
  system X f (anchor mark operational identities (@composition) f data) data.anchor_marked

abbrev original := unrestrictedPost (view operational identities (@composition))
  (@weak C mark operational identities (@composition)) mark (fun {_ _} _ marked => marked) X f

abbrev preserving := preservingPost (view operational identities (@composition))
  (@weak C mark operational identities (@composition)) mark (fun {_ _} _ marked => marked)
  system X (left mark operational identities (@composition) f data) (right mark operational identities (@composition) f data)
  data.left_marked

abbrev originalComparison := unrestrictedComparison (view operational identities (@composition))
  (@weak C mark operational identities (@composition)) mark (fun {_ _} _ marked => marked)
  system X f (anchor mark operational identities (@composition) f data) data.anchor_marked

variable (full : ∀ {A : C.Obj} (into : (S operational identities (@composition)).Hom A Y),
  FullPullback (view operational identities (@composition))
    (system.baseChange into (left mark operational identities (@composition) f data) data.left_marked).val)

abbrev chosenComparison := preservingComparison (view operational identities (@composition))
  (@weak C mark operational identities (@composition)) mark (fun {_ _} _ marked => marked)
  system X f (anchor mark operational identities (@composition) f data)
  (left mark operational identities (@composition) f data) (right mark operational identities (@composition) f data)
  data.anchor_marked data.left_marked data.bridge data.left_triangle data.right_triangle (@full)

end Wide
end NatCubical.Glue.Sections.SignatureGraphRoofPostcomparison

import CubicalSignatureNativePrefixComponentwisePullback
import CubicalSignatureNativeSmallAttachmentHypercovers

namespace NatCubical.Glue.Sections.SignatureNativeAttachmentComponentwisePullback

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow Marked category)
open SignatureNativePrefixUniverseModels (matchingMap)
open SignatureNativePrefixComponentwisePullback
  (chosenModel chosenLeft chosenRight chosenLift chosenLeft_uniform left_preserves right_preserves chosenLift_preserves)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Pullback)
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths} (attached : Attachment arity)
  {X Y Z : Model attached} (a : Arrow X Z) (b : Arrow Y Z)
  (old : Pullback (D := P.models) a.old b.old) (matching : Kan Cofibrations.original (matchingMap b.display))
  (keepsLeft : a.display.value.Preserves X.family.kan Z.family.kan)
  (keepsRight : b.display.value.Preserves Y.family.kan Z.family.kan)

private abbrev stored := SignatureNativeSmallAttachmentHypercovers.model attached a b old matching
private abbrev storedLeft := SignatureNativeSmallAttachmentHypercovers.left attached a b old matching
private abbrev storedRight := SignatureNativeSmallAttachmentHypercovers.right attached a b old matching

/-- Keep the literal old pullback name, on the same small display with
    the componentwise choice of composition. -/
def model : Model attached :=
  ⟨chosenModel a.display b.display old matching keepsLeft keepsRight, (stored attached a b old matching).name⟩

def left : Arrow (model attached a b old matching keepsLeft keepsRight) X :=
  ⟨chosenLeft a.display b.display old matching keepsLeft keepsRight, (storedLeft attached a b old matching).reads⟩

def right : Arrow (model attached a b old matching keepsLeft keepsRight) Y :=
  ⟨chosenRight a.display b.display old matching keepsLeft keepsRight, (storedRight attached a b old matching).reads⟩

theorem left_keeps :
    (left attached a b old matching keepsLeft keepsRight).display.value.Preserves
      (model attached a b old matching keepsLeft keepsRight).family.kan X.family.kan :=
  left_preserves a.display b.display old matching keepsLeft keepsRight

theorem right_keeps :
    (right attached a b old matching keepsLeft keepsRight).display.value.Preserves
      (model attached a b old matching keepsLeft keepsRight).family.kan Y.family.kan :=
  right_preserves a.display b.display old matching keepsLeft keepsRight

/-- Over a fixed exterior parameter, the two physical projection maps
    jointly determine every point of the componentwise pullback. -/
theorem relative_joint {d : Nat}
    {first next : (model attached a b old matching keepsLeft keepsRight).total.At d}
    (atIndex : (model attached a b old matching keepsLeft keepsRight).project.apply first =
      (model attached a b old matching keepsLeft keepsRight).project.apply next)
    (atLeft : (left attached a b old matching keepsLeft keepsRight).value.apply first =
      (left attached a b old matching keepsLeft keepsRight).value.apply next)
    (atRight : (right attached a b old matching keepsLeft keepsRight).value.apply first =
      (right attached a b old matching keepsLeft keepsRight).value.apply next) : first = next :=
  SignatureNativePrefixUniversePullbacks.ext_at a.display b.display old matching atIndex atLeft atRight

theorem square :
    (left attached a b old matching keepsLeft keepsRight).thenDo a =
      (right attached a b old matching keepsLeft keepsRight).thenDo b := by
  have storedSquare := SignatureNativeSmallAttachmentHypercovers.square attached a b old matching
  exact Arrow.ext old.square
    (congrArg (fun (f : Arrow (stored attached a b old matching) Z) => f.value) storedSquare)

theorem left_marked (earlier : P.Marked old.left) (mark : UniformFillers (over := matchingMap b.display) Cofibrations.original) :
    Marked attached (left attached a b old matching keepsLeft keepsRight) :=
  ⟨earlier, ⟨chosenLeft_uniform a.display b.display old matching keepsLeft keepsRight mark⟩⟩

section Cone

variable {V : Model attached} (p : Arrow V X) (q : Arrow V Y) (commutes : p.thenDo a = q.thenDo b)

private abbrev storedLift := SignatureNativeSmallAttachmentHypercovers.lift attached a b old matching p q commutes

def lift : Arrow V (model attached a b old matching keepsLeft keepsRight) :=
  ⟨chosenLift a.display b.display old matching keepsLeft keepsRight p.display q.display (congrArg Arrow.display commutes),
    (storedLift attached a b old matching p q commutes).reads⟩

theorem lift_left :
    (lift attached a b old matching keepsLeft keepsRight p q commutes).thenDo (left attached a b old matching keepsLeft keepsRight) = p :=
  SignatureNativeSmallAttachmentHypercovers.lift_left attached a b old matching p q commutes

theorem lift_right :
    (lift attached a b old matching keepsLeft keepsRight p q commutes).thenDo (right attached a b old matching keepsLeft keepsRight) = q :=
  SignatureNativeSmallAttachmentHypercovers.lift_right attached a b old matching p q commutes

theorem lift_unique (next : Arrow V (model attached a b old matching keepsLeft keepsRight))
    (leftReads : next.thenDo (left attached a b old matching keepsLeft keepsRight) = p)
    (rightReads : next.thenDo (right attached a b old matching keepsLeft keepsRight) = q) :
    next = lift attached a b old matching keepsLeft keepsRight p q commutes := by
  let raw : Arrow V (stored attached a b old matching) := ⟨⟨next.old, next.display.value⟩, next.reads⟩
  have rawLeft : raw.thenDo (storedLeft attached a b old matching) = p := leftReads
  have rawRight : raw.thenDo (storedRight attached a b old matching) = q := rightReads
  have unique := SignatureNativeSmallAttachmentHypercovers.lift_unique attached a b old matching p q commutes
    raw rawLeft rawRight
  exact Arrow.ext (congrArg (fun (f : Arrow V (stored attached a b old matching)) => f.old) unique)
    (congrArg (fun (f : Arrow V (stored attached a b old matching)) => f.value) unique)

/-- The strict universal lift preserves chosen operations whenever both
    legs of the given cone do. -/
theorem lift_keeps (first : p.display.value.Preserves V.family.kan X.family.kan)
    (next : q.display.value.Preserves V.family.kan Y.family.kan) :
    (lift attached a b old matching keepsLeft keepsRight p q commutes).display.value.Preserves V.family.kan
      (model attached a b old matching keepsLeft keepsRight).family.kan :=
  chosenLift_preserves a.display b.display old matching keepsLeft keepsRight p.display q.display
    (congrArg Arrow.display commutes) first next

end Cone

def pullback : Pullback (D := category attached) a b where
  apex := model attached a b old matching keepsLeft keepsRight
  left := left attached a b old matching keepsLeft keepsRight
  right := right attached a b old matching keepsLeft keepsRight
  square := square attached a b old matching keepsLeft keepsRight
  lift := lift attached a b old matching keepsLeft keepsRight
  lift_left := lift_left attached a b old matching keepsLeft keepsRight
  lift_right := lift_right attached a b old matching keepsLeft keepsRight
  unique := lift_unique attached a b old matching keepsLeft keepsRight

end
end NatCubical.Glue.Sections.SignatureNativeAttachmentComponentwisePullback

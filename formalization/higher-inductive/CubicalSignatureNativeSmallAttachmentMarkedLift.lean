import CubicalSignatureNativeSmallAttachmentProducts
import CubicalSignatureNativeKanLeftLifting
import CubicalSignatureMarkedComma

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentMarkedLift

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixRelativeMapSpaces (tensor)
open SignatureNativePrefixUniverseModels (matchingMap matchingTarget)
open SignatureNativeSmallAttachmentProducts (attachment restrictModel restrictArrow restrict)
open SignatureNativeSmallAttachmentModels (Model Arrow Marked category)
open SignatureNativeKanLeftLifting (Lifts)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection
open RoofLocalization (Functor Inverse)

universe u v w

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths} {A D : Context.{u}} (along : Map A D)
  (lifts : ∀ X : P.models.Obj, Lifts (tensor (Map.identityMap (arity.space X)) along))

abbrev Old := Model (attachment arity A)

structure Extension (X : Old (arity := arity) (A := A)) where
  name : FamilyMap ((attachment arity D).project X.old) X.project (Map.identityMap _)
  reads : (tensor (Map.identityMap (arity.space X.old)) along).thenMap name.value = X.name.value

variable {along}

def Extension.model {X : Old (arity := arity) (A := A)} (data : Extension along X) : Model (attachment arity D) :=
  ⟨X.display, data.name⟩

theorem Extension.restricts {X : Old (arity := arity) (A := A)} (data : Extension along X) : restrictModel arity along data.model = X := by
  cases X with
  | mk display name =>
    exact congrArg (fun next => (⟨display, next⟩ : Old (arity := arity)))
      (FamilyMap.equal_of_value_eq fun point => congrArg (fun map => map.apply point) data.reads)

variable (along) (X : Old (arity := arity) (A := A))

include lifts in
private theorem extensionExists : ∃ value : Map ((attachment arity D).total X.old) X.total,
    (tensor (Map.identityMap (arity.space X.old)) along).thenMap value = X.name.value ∧
      value.thenMap X.project = (attachment arity D).project X.old :=
  lifts X.old X.project X.family.kan X.name.value ((attachment arity D).project X.old) (Map.equal_of_apply_eq X.name.over)

/-- Extend the names without changing the chosen display. -/
def extend : Extension along X :=
  let value := Classical.choose (extensionExists along lifts X)
  let laws := Classical.choose_spec (extensionExists along lifts X)
  ⟨⟨value, fun point => congrArg (fun map => map.apply point) laws.2⟩, laws.1⟩

section ArrowLift

variable {X Y : Old (arity := arity) (A := A)} (f : Arrow X Y) (marked : Marked (attachment arity A) f)
  (target : Extension along Y)

private def request : Map ((attachment arity D).total X.old) (matchingTarget f.display) where
  apply point := ⟨(target.name.value.apply ((arity.change f.old).apply point.1, point.2), point.1),
    (target.name.over ((arity.change f.old).apply point.1, point.2)).symm⟩
  natural point sub := Subtype.ext (Prod.ext
    ((target.name.value.natural ((arity.change f.old).apply point.1, point.2) sub).trans
      (congrArg target.name.value.apply (Prod.ext ((arity.change f.old).natural point.1 sub) rfl))) rfl)

private theorem reads_request : X.name.value.thenMap (matchingMap f.display) =
    (tensor (Map.identityMap (arity.space X.old)) along).thenMap (request along f target) := by
  apply Map.equal_of_apply_eq
  intro d point
  exact Subtype.ext (Prod.ext
    ((congrArg (fun map => map.apply point) f.reads).trans
      (congrArg (fun map => map.apply ((arity.change f.old).apply point.1, point.2)) target.reads.symm)) (X.name.over point))

include lifts marked in
private theorem sourceExists : ∃ value : Map ((attachment arity D).total X.old) X.total,
    (tensor (Map.identityMap (arity.space X.old)) along).thenMap value = X.name.value ∧
      value.thenMap (matchingMap f.display) = request along f target :=
  lifts X.old (matchingMap f.display) (Classical.choice marked.2).kan X.name.value (request along f target) (reads_request along f target)

private abbrev chosen := Classical.choose (sourceExists along lifts f marked target)

private abbrev chosen_reads := Classical.choose_spec (sourceExists along lifts f marked target)

def sourceExtension : Extension along X where
  name := ⟨chosen along lifts f marked target, fun point =>
    congrArg (fun map => (map.apply point).val.2) (chosen_reads along lifts f marked target).2⟩
  reads := (chosen_reads along lifts f marked target).1

/-- Lift an actual marked arrow through the shape restriction. The
    selected target names are prescribed and the original display map
    is retained exactly. -/
def arrow : Arrow (sourceExtension along lifts f marked target).model target.model where
  display := f.display
  reads := Map.equal_of_apply_eq fun point =>
    congrArg (fun map => (map.apply point).val.1) (chosen_reads along lifts f marked target).2

theorem arrow_marked : Marked (attachment arity D) (arrow along lifts f marked target) := marked

end ArrowLift

section Inverts

variable {C : SortCategory.{v,w}} (F : Functor (category (attachment arity A)) C)
  (chosen : ∀ {X Y : Model (attachment arity D)} (f : Arrow X Y), Marked (attachment arity D) f →
    Inverse (F.map (restrictArrow arity along f)))

private abbrev castArrow {X Y X' Y' : Old (arity := arity) (A := A)} (x : X = X') (y : Y = Y') (f : Arrow X Y) : Arrow X' Y' :=
  MarkedComma.castArrow (A := category (attachment arity A)) x y f

private theorem castArrow_display {X Y X' Y' : Old (arity := arity) (A := A)} (x : X = X') (y : Y = Y') (f : Arrow X Y) :
    HEq (castArrow x y f).display f.display := by
  cases x
  cases y
  rfl

/-- The lift has exactly the prescribed source and target after
    restriction, including the entire marked arrow. -/
def certificate {X Y : Old (arity := arity) (A := A)} (f : Arrow X Y) (marked : Marked (attachment arity A) f) :
    MarkedComma.MarkLift (forget := restrict arity along) (fun {_ _} f => Marked (attachment arity D) f) f := by
  let bigger := extend along lifts Y
  let smaller := sourceExtension along lifts f marked bigger
  let lifted := arrow along lifts f marked bigger
  let down := restrictArrow arity along lifted
  have same : castArrow smaller.restricts bigger.restricts down = f := by
    have named : (castArrow smaller.restricts bigger.restricts down).display = f.display :=
      eq_of_heq (castArrow_display smaller.restricts bigger.restricts down)
    exact Arrow.ext (congrArg SignatureNativePrefixUniverseModels.Arrow.old named)
      (congrArg (fun move => move.value.value) named)
  exact ⟨smaller.model, bigger.model, lifted, smaller.restricts, bigger.restricts, same, arrow_marked along lifts f marked bigger⟩

/-- A functor inverting restrictions of larger marked maps already
    inverts every actual mark of the smaller attachment models. -/
def inverts {X Y : Old (arity := arity) (A := A)} (f : Arrow X Y) (marked : Marked (attachment arity A) f) : Inverse (F.map f) :=
  (certificate along lifts f marked).inverts F chosen

end Inverts
end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentMarkedLift

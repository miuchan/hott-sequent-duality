import CubicalSignatureNativePrefixCellAttachment

namespace NatCubical.Glue.Sections.SignatureNativePrefixCellAttachmentBaseChange

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixCellAttachment (Identify pushout seed cell glue descend over)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

section Pullback

variable {A N X Y : Context.{u}} (base : Map N A) (source : Map X A) (target : Map Y A)
  (map : Map X Y) (agrees : map.thenMap target = source)

/-- The actual map on literal pullbacks, keeping the original new parameter. -/
def pullMap : Map (source.pullback base) (target.pullback base) where
  apply point := ⟨(point.val.1, map.apply point.val.2),
    (congrArg (fun arrow => arrow.apply point.val.2) agrees).trans point.property⟩
  natural point sub := Subtype.ext (Prod.ext rfl (map.natural point.val.2 sub))

end Pullback

variable {A N K D S : Context.{u}} (includeGuard : Map K D) (boundary : Map K S)
  (overS : Map S A) (overD : Map D A) (fits : boundary.thenMap overS = includeGuard.thenMap overD) (base : Map N A)

abbrev overGuard := boundary.thenMap overS

abbrev guardPull := pullMap base (overGuard boundary overS) overD includeGuard fits.symm

abbrev boundaryPull := pullMap base (overGuard boundary overS) overS boundary rfl

abbrev moved := pushout (guardPull includeGuard boundary overS overD fits base) (boundaryPull boundary overS base)

abbrev attachmentOver := over includeGuard boundary overS overD fits

abbrev oldSeed := pullMap base overS (attachmentOver includeGuard boundary overS overD fits) (seed includeGuard boundary) rfl

abbrev oldCell := pullMap base overD (attachmentOver includeGuard boundary overS overD fits) (cell includeGuard boundary) rfl

private theorem compatible : (boundaryPull boundary overS base).thenMap (oldSeed includeGuard boundary overS overD fits base) =
    (guardPull includeGuard boundary overS overD fits base).thenMap (oldCell includeGuard boundary overS overD fits base) :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext rfl (congrArg (fun map => map.apply point.val.2) (glue includeGuard boundary)))

private def forward : Map (moved includeGuard boundary overS overD fits base)
    ((attachmentOver includeGuard boundary overS overD fits).pullback base) :=
  descend (guardPull includeGuard boundary overS overD fits base) (boundaryPull boundary overS base)
    (oldSeed includeGuard boundary overS overD fits base) (oldCell includeGuard boundary overS overD fits base)
    (compatible includeGuard boundary overS overD fits base)

private theorem function_heq {P Q : Prop} {T : Type u} (same : P = Q) (first : P → T) (next : Q → T)
    (agrees : ∀ a b, first a = next b) : HEq first next := by
  cases same
  exact heq_of_eq (funext fun point => agrees point point)

private def rawBack {d : Nat} (parameter : N.At d) (site : S.At d ⊕ D.At d)
    (over : (attachmentOver includeGuard boundary overS overD fits).apply (Quot.mk _ site) = base.apply parameter) :
    (moved includeGuard boundary overS overD fits base).At d :=
  match site, over with
  | .inl old, over => (seed (guardPull includeGuard boundary overS overD fits base) (boundaryPull boundary overS base)).apply
      ⟨(parameter, old), over⟩
  | .inr added, over => (cell (guardPull includeGuard boundary overS overD fits base) (boundaryPull boundary overS base)).apply
      ⟨(parameter, added), over⟩

private def backAt {d : Nat} (parameter : N.At d) (site : (pushout includeGuard boundary).At d) :
    (attachmentOver includeGuard boundary overS overD fits).apply site = base.apply parameter →
      (moved includeGuard boundary overS overD fits base).At d :=
  Quot.hrecOn (motive := fun (site : (pushout includeGuard boundary).At d) =>
      (attachmentOver includeGuard boundary overS overD fits).apply site = base.apply parameter →
        (moved includeGuard boundary overS overD fits base).At d)
    site (rawBack includeGuard boundary overS overD fits base parameter) (fun _ _ same => by
    cases same with
    | guard point =>
      have exactBase : (overS.apply (boundary.apply point) = base.apply parameter) =
          (overD.apply (includeGuard.apply point) = base.apply parameter) :=
        congrArg (fun value => value = base.apply parameter) (congrArg (fun map => map.apply point) fits)
      refine function_heq exactBase _ _ ?_
      intro old added
      let source : ((overGuard boundary overS).pullback base).At d := ⟨(parameter, point), old⟩
      exact Quot.sound (Identify.guard source))

private def backward : Map ((attachmentOver includeGuard boundary overS overD fits).pullback base)
    (moved includeGuard boundary overS overD fits base) where
  apply point := backAt includeGuard boundary overS overD fits base point.val.1 point.val.2 point.property
  natural point sub := by
    rcases point with ⟨⟨parameter, site⟩, indexed⟩
    induction site using Quot.ind with
    | mk site => cases site <;> rfl

/-- Pulling the actual raw attachment back along any new slice base
    is strictly the raw attachment of the pulled seed, guard and cell. -/
def compare : Iso (moved includeGuard boundary overS overD fits base)
    ((attachmentOver includeGuard boundary overS overD fits).pullback base) where
  forward := forward includeGuard boundary overS overD fits base
  backward := backward includeGuard boundary overS overD fits base
  backward_forward point := by
    induction point using Quot.ind with
    | mk site => cases site <;> rfl
  forward_backward point := by
    rcases point with ⟨⟨parameter, site⟩, indexed⟩
    induction site using Quot.ind with
    | mk site => cases site <;> rfl

theorem compare_seed : (seed (guardPull includeGuard boundary overS overD fits base) (boundaryPull boundary overS base)).thenMap
    (compare includeGuard boundary overS overD fits base).forward = oldSeed includeGuard boundary overS overD fits base := rfl

theorem compare_cell : (cell (guardPull includeGuard boundary overS overD fits base) (boundaryPull boundary overS base)).thenMap
    (compare includeGuard boundary overS overD fits base).forward = oldCell includeGuard boundary overS overD fits base := rfl

abbrev movedOver := over (guardPull includeGuard boundary overS overD fits base) (boundaryPull boundary overS base)
  (overS.pullbackProjection base) (overD.pullbackProjection base) rfl

theorem compare_over : (compare includeGuard boundary overS overD fits base).forward.thenMap
    ((attachmentOver includeGuard boundary overS overD fits).pullbackProjection base) =
      movedOver includeGuard boundary overS overD fits base :=
  SignatureNativePrefixCellAttachment.ext (guardPull includeGuard boundary overS overD fits base)
    (boundaryPull boundary overS base) rfl rfl

theorem guardPull_mono (mono : ∀ d, Function.Injective (@includeGuard.apply d)) :
    ∀ d, Function.Injective (@(guardPull includeGuard boundary overS overD fits base).apply d) := by
  intro d first next same
  have coordinates := congrArg (fun point : (overD.pullback base).At d => point.val) same
  exact Subtype.ext (Prod.ext (congrArg (fun point : N.At d × D.At d => point.1) coordinates)
    (mono d (congrArg (fun point : N.At d × D.At d => point.2) coordinates)))

end
end NatCubical.Glue.Sections.SignatureNativePrefixCellAttachmentBaseChange

import SyntacticCwFHammockAdjoinTerminal
import SyntacticCwFTelescopePullbacks

namespace SyntacticCwF.Hammock.AdjoinTerminal

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Pullback HypercoverSystem)
open RoofLocalization (Inverse)

universe u

variable {C : SortCategory.{u,u}}

private def liftOldCone {X Y Z : C.Obj} {a : C.Hom X Z} {b : C.Hom Y Z} (cone : Pullback a b) :
    Pullback (D := category C) ((includeOld C).map a) ((includeOld C).map b) where
  apex := some cone.apex
  left := cone.left
  right := cone.right
  square := cone.square
  lift {W} l r agrees := by
    cases W
    · exact l.elim
    · exact cone.lift l r agrees
  lift_left {W} l r agrees := by
    cases W
    · exact l.elim
    · exact cone.lift_left l r agrees
  lift_right {W} l r agrees := by
    cases W
    · exact l.elim
    · exact cone.lift_right l r agrees
  unique {W} l r agrees candidate first next := by
    cases W
    · exact l.elim
    · exact cone.unique l r agrees candidate first next

variable (V : Marking C)

/-- The extension retains the original chosen pullbacks along old covers.
    Pullback along the new terminal's identity just retains the other source. -/
def hypercovers (covers : HypercoverSystem (D := C) V.weak) :
    HypercoverSystem (D := category C) (marking V).weak where
  identities := (marking V).identity
  composition := (marking V).compose
  isomorphisms {A B f} witness := by
    obtain ⟨inverse⟩ := witness
    cases A <;> cases B
    · trivial
    · exact f.elim
    · exact inverse.inv.elim
    · exact covers.isomorphisms ⟨⟨inverse.inv, inverse.forward_inv, inverse.inv_forward⟩⟩
  baseChange {A B T} a b mark := by
    cases T with
    | none =>
      cases B
      · have named : b = (category C).id none := AdjoinTerminal.terminal_unique C b _
        exact named.symm ▸ ⟨SyntacticCwF.identityPullback (D := category C) a, (marking V).identity A⟩
      · contradiction
    | some T =>
      cases B with
      | none => exact b.elim
      | some B =>
        cases A with
        | none => exact a.elim
        | some A =>
          let old := covers.baseChange a b mark
          exact ⟨liftOldCone old.val, old.property⟩

variable (M : Marking C)

theorem keepExtended (keep : ∀ {A B} (f : C.Hom A B), V.weak f → M.weak f)
    {A B : (category C).Obj} (f : (category C).Hom A B) (marked : (marking V).weak f) :
    (marking M).weak f := by
  cases A <;> cases B <;> first | exact keep f marked | exact marked

theorem cancelExtendedRight
    (cancel : ∀ {A B T} {f : C.Hom A B} {g : C.Hom B T}, M.weak g → M.weak (C.thenDo f g) → M.weak f)
    {A B T : (category C).Obj} {f : (category C).Hom A B} {g : (category C).Hom B T}
    (right : (marking M).weak g) (both : (marking M).weak ((category C).thenDo f g)) : (marking M).weak f := by
  cases A <;> cases B <;> cases T <;> first | exact cancel right both | contradiction | exact f.elim | exact g.elim | trivial

theorem cancelExtendedLeft
    (cancel : ∀ {A B T} {f : C.Hom A B} {g : C.Hom B T}, M.weak f → M.weak (C.thenDo f g) → M.weak g)
    {A B T : (category C).Obj} {f : (category C).Hom A B} {g : (category C).Hom B T}
    (left : (marking M).weak f) (both : (marking M).weak ((category C).thenDo f g)) : (marking M).weak g := by
  cases A <;> cases B <;> cases T <;> first | exact cancel left both | contradiction | exact f.elim | exact g.elim | trivial

end SyntacticCwF.Hammock.AdjoinTerminal

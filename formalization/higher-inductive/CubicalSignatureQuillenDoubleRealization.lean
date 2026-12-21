import CubicalSignatureQuillenDoubleNerveFibres
import CubicalSignatureSimplicialRealization

namespace NatCubical.Glue.Sections.SignatureQuillenDoubleNerve

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open RoofNerves
open SignatureSimplicialRealization (Simplicial Bisimplicial)

universe u

variable {A B : SortCategory.{u,u}} (F : Functor A B)

/-- Use the base ordinal as the outer index and the source ordinal
    as the inner index of the double resolution. -/
def double : Bisimplicial.{u} where
  row p := ⟨Resolution F p, fun shape value => restrictSource value shape,
    restrictSource_id, fun a b value => restrictSource_comp value b a⟩
  restrict shape := ⟨fun value => restrictBase value shape, fun a value => (restrict_commutes value shape a).symm⟩
  ident _ := Simplicial.Map.ext restrictBase_id
  comp one next := Simplicial.Map.ext (fun value => restrictBase_comp value next one)

/-- Forget the complete inner source chain, retaining the original
    base simplex in its own ordinal degree. -/
def baseAugmentation : Bisimplicial.Map (double F) (.outer (Simplicial.nerve B)) where
  row _ := ⟨Resolution.base, fun _ _ => rfl⟩
  natural _ := Simplicial.Map.ext fun _ => rfl

/-- Forget the outer base chain and read the entire source simplex. -/
def sourceAugmentation : Bisimplicial.Map (double F) (.inner (Simplicial.nerve A)) where
  row _ := ⟨Resolution.source, fun _ _ => rfl⟩
  natural _ := Simplicial.Map.ext fun _ => rfl

theorem diagonal_restriction {p q : Nat} (shape : Nerve.OrdinalMap q p) (value : Resolution F p p) :
    (double F).diagonal.restrict shape value = restrictDiagonal value shape := rfl

end NatCubical.Glue.Sections.SignatureQuillenDoubleNerve

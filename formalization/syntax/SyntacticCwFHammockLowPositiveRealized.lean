import SyntacticCwFHammockLowInsertionLayout
import SyntacticCwFHoTTJudgmentalLowCompression

namespace SyntacticCwF.Hammock.LowCompression.InsertionLayout

open IdentitySeam (Short)
open SyntacticCwF.HoTTComprehension (TelescopeContext)
open SyntacticCwF.HoTTComprehension.Judgmental
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Inverse)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.Glue.Sections.SignatureSimplicialFibrantReduction (nativeRealization)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection (composeInverse)
open NatCubical.Glue.Sections.SignatureSimplicialKanHomotopyCategory (category)

private abbrev M := HammockRoofWords.contextualMarking

/-- Native realization inverts the literal insertion between the two original
    numbered contextual ladder categories. The inverse reads the long ladder,
    applies the decorated compression inverse, and draws the short ladder. -/
noncomputable def realizedInverse (k l : Nat) (X Y : TelescopeContext) :
    Inverse (nativeRealization.functor.map
      (Simplicial.nerveMap (PositiveInsertion.insertion (M := M) (X := X) (Y := Y)
        (short_backward (k := k) (l := l))))) := by
  let r := nativeRealization.nerveFunctor
  let shortRead := ShortLayout.fromFixed M k l X Y
  let shortDraw := ShortLayout.toFixed M k l X Y
  let longRead := LongLayout.fromFixed M k l X Y
  let longDraw := LongLayout.toFixed M k l X Y
  let shortInsertion := Short.insertion M k l X Y
  let fixedInsertion := PositiveInsertion.insertion (M := M) (X := X) (Y := Y)
    (short_backward (k := k) (l := l))
  have shortInverse : Inverse (r.map shortRead) :=
    ⟨r.map shortDraw,
      (r.map_comp shortRead shortDraw).symm.trans
        ((congrArg r.map (ShortLayout.fromFixed_toFixed M k l X Y)).trans (r.map_id _)),
      (r.map_comp shortDraw shortRead).symm.trans
        ((congrArg r.map (ShortLayout.toFixed_fromFixed M k l X Y)).trans (r.map_id _))⟩
  have longInverse : Inverse (r.map longDraw) :=
    ⟨r.map longRead,
      (r.map_comp longDraw longRead).symm.trans
        ((congrArg r.map (LongLayout.toFixed_fromFixed M k l X Y)).trans (r.map_id _)),
      (r.map_comp longRead longDraw).symm.trans
        ((congrArg r.map (LongLayout.fromFixed_toFixed M k l X Y)).trans (r.map_id _))⟩
  have square : (shortRead.comp shortInsertion).comp longDraw = fixedInsertion := by
    calc
      (shortRead.comp shortInsertion).comp longDraw =
          shortRead.comp (shortInsertion.comp longDraw) := rfl
      _ = shortRead.comp (shortDraw.comp fixedInsertion) :=
        congrArg (Functor.comp shortRead) (insertion_commutes M k l X Y).symm
      _ = (shortRead.comp shortDraw).comp fixedInsertion := rfl
      _ = fixedInsertion := by
        rw [ShortLayout.fromFixed_toFixed]
        rfl
  have inserted : Inverse (r.map shortInsertion) :=
    SyntacticCwF.HoTTComprehension.Judgmental.LowCompression.insertionRealizedInverse k l X Y
  have inverse := composeInverse (composeInverse shortInverse inserted) longInverse
  have equality := (congrArg r.map square).symm.trans ((r.map_comp (shortRead.comp shortInsertion) longDraw).trans
    (congrArg (fun f => category.thenDo f (r.map longDraw)) (r.map_comp shortRead shortInsertion))
    )
  change Inverse (r.map fixedInsertion)
  rw [equality]
  exact inverse

end SyntacticCwF.Hammock.LowCompression.InsertionLayout

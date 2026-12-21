import CubicalSignatureNativeDependentKanPullbacks
import CubicalSignatureNativeGuardedCellModelsPullbacks

namespace NatCubical.Glue.Sections.SignatureNativeGuardedCellKanPullbacks

open SignatureIdentityCompiler (Context)
open SignatureNativeGuardedCellModels (Rule Model Arrow category)
open SignatureNativeGuardedCellModelsPullbacks (nativeCarrier Preserved)
open SignatureNativeDependentSorts (matchingMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (Pullback)

universe u

noncomputable section

variable {B : Context.{u}} {rule : Rule (nativeCarrier B)} {X Y Z : Model rule}
  (a : Arrow X Z) (b : Arrow Y Z)
  (atIndex : Kan Cofibrations.original b.old.index.value)
  (atMatching : Kan Cofibrations.original (matchingMap b.old))

abbrev old := SignatureNativeDependentKanPullbacks.chosenPullback a.old b.old atIndex atMatching

def preserved : Preserved (carrier := nativeCarrier B) (old a b atIndex atMatching) :=
  ⟨(SignatureNativeDependentKanPullbacks.presheafIndex a.old b.old atIndex atMatching).jointlyMonic,
    SignatureNativeDependentKanPullbacks.presheafTotal a.old b.old atIndex atMatching⟩

/-- The strict guarded pullback uses the actual Kan pullback of the prefix. -/
def chosen : Pullback (D := category rule) a b :=
  SignatureNativeGuardedCellModelsPullbacks.chosenPullback a b
    (old a b atIndex atMatching) (preserved a b atIndex atMatching)

def leftIndexKan : Kan Cofibrations.original (chosen a b atIndex atMatching).left.old.index.value :=
  SignatureNativeDependentKanPullbacks.leftIndexKan a.old b.old atIndex atMatching

def leftMatchingKan : Kan Cofibrations.original (matchingMap (chosen a b atIndex atMatching).left.old) :=
  SignatureNativeDependentKanPullbacks.leftMatchingKan a.old b.old atIndex atMatching

end
end NatCubical.Glue.Sections.SignatureNativeGuardedCellKanPullbacks

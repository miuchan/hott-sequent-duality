import CubicalSignatureNativeDependentMappingPaths
import CubicalSignatureNativeDependentKanPullbacks

namespace NatCubical.Glue.Sections.SignatureNativeDependentFibrations

open SignatureIdentityCompiler (Context)
open SignatureNativeDependentSorts (Model Arrow matchingMap matchingTarget Marked category)
open SignatureNativeGuardedCellRoofRectification (JointPoint jointTarget jointMap)
open SignatureNativeDependentMappingPaths (left right jointKan)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPathFibration
  (pullbackKan)

universe u

noncomputable section

variable {B : Context.{u}} {P X Y : Model B}

/-- The two original relative Kan tests for a map of native dependent sorts. -/
structure Chosen (arrow : Arrow X Y) where
  index : Kan Cofibrations.original arrow.index.value
  matching : Kan Cofibrations.original (matchingMap arrow)

def Chosen.ofMarked {arrow : Arrow X Y} (marked : Marked arrow) : Chosen arrow :=
  ⟨(Classical.choice marked.1).kan, (Classical.choice marked.2).kan⟩

def Chosen.thenMap {Z : Model B} {first : Arrow X Y} {next : Arrow Y Z}
    (one : Chosen first) (two : Chosen next) : Chosen (first.thenMap next) :=
  ⟨DependentSum.composedKan two.index one.index,
    SignatureNativeDependentSorts.matchingComposeKan first next one.matching two.matching⟩

private def forgetLeft (p : Arrow P X) (q : Arrow P Y) : Map (jointTarget p q) (matchingTarget q) where
  apply point := ⟨(point.right, point.index), point.rightAt⟩
  natural _ _ := rfl

private def leftIndex (p : Arrow P X) (q : Arrow P Y) : Map (matchingTarget q) X.index.family.total where
  apply point := p.index.value.apply point.val.2
  natural point sub := p.index.value.natural point.val.2 sub

private abbrev literal (p : Arrow P X) (q : Arrow P Y) :=
  X.projection.value.pullback (leftIndex p q)

private def pack (p : Arrow P X) (q : Arrow P Y) : Map (jointTarget p q) (literal p q) where
  apply point := ⟨((forgetLeft p q).apply point, point.left), point.leftAt.symm⟩
  natural _ _ := rfl

private def unpack (p : Arrow P X) (q : Arrow P Y) : Map (literal p q) (jointTarget p q) where
  apply point := ⟨point.val.1.val.2, point.val.2, point.val.1.val.1, point.property.symm, point.val.1.property⟩
  natural _ _ := rfl

private def literalIso (p : Arrow P X) (q : Arrow P Y) : Iso (jointTarget p q) (literal p q) where
  forward := pack p q
  backward := unpack p q
  backward_forward _ := rfl
  forward_backward _ := rfl

/-- Forgetting the first member in a joint request is a Kan pullback of the first output sort. -/
def forgetLeftKan (p : Arrow P X) (q : Arrow P Y) : Kan Cofibrations.original (forgetLeft p q) :=
  (literalIso p q).readKan (forgetLeft p q) (pullbackKan X.projection.value (leftIndex p q) X.kan)

/-- A joint Kan operation also gives a Kan operation for the second relative matching map. -/
def matchingKan_of_joint (p : Arrow P X) (q : Arrow P Y)
    (joint : Kan Cofibrations.original (jointMap p q)) :
    Kan Cofibrations.original (matchingMap q) :=
  DependentSum.composedKan (first := forgetLeft p q) (second := jointMap p q) (forgetLeftKan p q) joint

/-- The upper arrow of the actual two-sort mapping path is a fibration on both levels. -/
def mappingPathRight (f : Arrow X Y) : Chosen (right f) where
  index := SignatureNativeUniverseMappingPaths.nativeLastKan f.index
  matching := matchingKan_of_joint (left f) (right f) (jointKan f)

end
end NatCubical.Glue.Sections.SignatureNativeDependentFibrations

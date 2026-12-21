import CubicalSignatureNativeGuardResolutionExtension

namespace NatCubical.Glue.Sections.SignatureNativeGuardResolutionSections

open DependentProduct (Section)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism external)
open SignatureNativePrefixRuleCompilation (guardShape)
open SignatureNativePrefixSharedResolutions (Resolution)
open SignatureNativeGuardResolutionExtension (full argument guarded evaluateGuard projectTable coordinate)
open SignatureNativeGuardTableAnchor (anchor slot)
open SignatureNativeGuardedCellFilling (inclusion)
open SignatureNativeArityMotionTables (mapTables mapTables_evaluate)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u x y

noncomputable section

variable {B K : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S : Shape P} (parameter : Morphism S (external P K)) (face : CofibrantParameterFace Cofibrations.original K)
  (localResolution : Resolution (guardShape S parameter face)) (X : C.Obj)
  (choice : Map ((guardShape S parameter face).space X) (localResolution.arity.space X))
  (over : choice.thenMap (localResolution.toArgument.map X) = Map.identityMap _)

include over in
private theorem slot_over : choice.thenMap ((coordinate parameter face localResolution).map X) = (slot parameter face).map X :=
  congrArg (fun read => read.thenMap ((slot parameter face).map X)) over

private abbrev table := ((anchor parameter face).map X).thenMap
  (mapTables (inclusion face) choice (slot_over parameter face localResolution X choice over))

private theorem fits : (anchor parameter face).map X =
    (table parameter face localResolution X choice over).thenMap ((projectTable parameter face localResolution).map X) := by
  apply Map.equal_of_apply_eq
  intro d point
  refine Sigma.ext rfl (heq_of_eq (Section.ext ?_))
  intro e sub position named
  exact (congrArg (fun map => map.apply ((((anchor parameter face).map X).apply point).2.apply sub position named)) over).symm

/-- A modelwise choice on the guard extends to the whole input by using
its exact value at every guarded probe in the table. -/
def selected : Map (S.space X) ((full parameter face localResolution).space X) where
  apply point := ⟨(point, (table parameter face localResolution X choice over).apply point),
    (congrArg (fun map => map.apply point) (fits parameter face localResolution X choice over)).symm⟩
  natural point sub := Subtype.ext (Prod.ext rfl ((table parameter face localResolution X choice over).natural point sub))

theorem selected_over : (selected parameter face localResolution X choice over).thenMap
    ((argument parameter face localResolution).map X) = Map.identityMap _ := rfl

def onGuard : Map ((guardShape S parameter face).space X) ((guarded parameter face localResolution).space X) where
  apply point := ⟨(selected parameter face localResolution X choice over).apply point.val, point.property⟩
  natural point sub := Subtype.ext ((selected parameter face localResolution X choice over).natural point.val sub)

theorem onGuard_reads : (onGuard parameter face localResolution X choice over).thenMap
    ((evaluateGuard parameter face localResolution).map X) = choice := by
  apply Map.equal_of_apply_eq
  intro d point
  let tab := ((anchor parameter face).map X).apply point.val
  let idx := ((slot parameter face).map X).apply point
  exact (mapTables_evaluate (inclusion face) choice (slot_over parameter face localResolution X choice over) tab idx rfl).trans
    (congrArg choice.apply (Subtype.ext ((S.space X).identity point.val)))

end
end NatCubical.Glue.Sections.SignatureNativeGuardResolutionSections

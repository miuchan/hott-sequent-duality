import CubicalSignatureNativeReindexedEndpointPathActions
import CubicalSignatureNativePrefixCodeLinePairPath

namespace NatCubical.Glue.Sections.SignatureNativeExactSubstitutedEndpointMotions

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeLineEndpointPaths (ExactPaths readSame interpretedArrow)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex includeFamily change_reads exactPaths)
open SignatureNativePrefixEndpointTotals (Motions ofExact total)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions reindexMotions_reads)
open SignatureNativePrefixUniversePaths (apex trajectory)
open SignatureNativePrefixCodeLinePairPath (apex_reindex apex_reindex_trajectory)
open SignatureNativeGeneratedPathSquares (Compatible)
open SignatureNativeGeneratedPathReversal (Reverses)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownMappingPaths (applyPaths)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {A D : Shape P} (E : Endpoint D) (site : Morphism A D) (exact : ExactPaths E)

private theorem read_reindexed {K L : Context.{u}} (move : Map K L)
    {F G : Fibrant.{u+1,u} L} {H : Fibrant.{u+1,u} K}
    (base : F.reindex move = H) (same : F = G) :
    (readSame (base.symm.trans (congrArg (·.reindex move) same))).thenMap
        (F.family.realizedMap move (congrArg Fibrant.family base)).value =
      (G.family.reindexFamilyMap move).value.thenMap (readSame same) := by
  cases base
  cases same
  rfl

section Paths

variable {X Y : C.Obj} (f : C.Hom X Y)

private abbrev high := interpretedArrow E f
private abbrev low := interpretedArrow (reindex E site) f

private theorem canonicity :
    (apex (high E f)).family.reindex (site.map (P f).apex) = (apex (low E site f)).family :=
  apex_reindex site f (E.family X) (E.family Y) (E.change f)
    (SignatureNativePrefixCodeLineEndpointSubstitution.change E site f) (change_reads E site f)

private def includeApex :=
  (apex (high E f)).family.family.realizedMap (site.map (P f).apex)
    (congrArg Fibrant.family (canonicity E site f))

private theorem inclusion_trajectory :
    (includeApex E site f).value.thenMap (trajectory (high E f)) =
      (trajectory (low E site f)).thenMap (applyPaths (includeFamily E site Y).value) :=
  apex_reindex_trajectory site f (E.family X) (E.family Y) (E.change f)
    (SignatureNativePrefixCodeLineEndpointSubstitution.change E site f) (change_reads E site f)

/-- The complete literal exact motion of the substituted display
    reads into the original exact motion through its actual chart. -/
theorem exact_reads :
    ((ofExact (reindex E site) (exactPaths E site exact)).value f).thenMap
        (applyPaths (includeFamily E site Y).value) =
      (includeFamily E site (P f).apex).value.thenMap ((ofExact E exact).value f) :=
  (congrArg (readSame ((exactPaths E site exact).family f)).thenMap (inclusion_trajectory E site f).symm).trans
    (congrArg (fun map => map.thenMap (trajectory (high E f)))
      (read_reindexed (site.map (P f).apex) (canonicity E site f) (exact.family f)))

/-- Substituting an exact endpoint commutes with taking its selected
    full motion. Both the arity trajectory and all decoded values
    agree, before any signed evaluation. -/
theorem exact_value :
    (ofExact (reindex E site) (exactPaths E site exact)).value f =
      (reindexMotions E site (ofExact E exact)).value f := by
  apply Map.equal_of_apply_eq
  intro d point
  apply ((E.family Y).family.reindexLift (site.map Y)).ext
  · exact congrArg (fun map => map.apply point)
      (((ofExact (reindex E site) (exactPaths E site exact)).projects f).trans
        ((reindexMotions E site (ofExact E exact)).projects f).symm)
  · exact congrArg (fun map => map.apply point) ((exact_reads E site exact f).trans
      (reindexMotions_reads E site (ofExact E exact) f).symm)

end Paths

private theorem motions_ext {entry : Endpoint A} {first next : Motions entry}
    (value : ∀ {X Y} (f : C.Hom X Y), first.value f = next.value f) : first = next := by
  cases first
  cases next
  have names := funext (fun X => funext (fun Y => funext (fun f => @value X Y f)))
  cases names
  rfl

/-- Equality of the full motion packages; all other fields express
    exact equations on their common trajectory. -/
theorem exact_motions :
    ofExact (reindex E site) (exactPaths E site exact) = reindexMotions E site (ofExact E exact) :=
  motions_ext (exact_value E site exact)

/-- Old squares propagate to the actual endpoint motion chosen by
    the checked literal installation, rather than a separately
    transported representative. -/
theorem compatible {X Y X' Y' : C.Obj} {f : C.Hom X Y} {g : C.Hom X' Y'}
    {target : C.Hom Y Y'} {pathApex : C.Hom (P f).apex (P g).apex}
    (base : Compatible f g target pathApex A) (value : Compatible f g target pathApex (total E (ofExact E exact))) :
    Compatible f g target pathApex (total (reindex E site) (ofExact (reindex E site) (exactPaths E site exact))) :=
  (exact_motions E site exact).symm ▸
    SignatureNativeReindexedEndpointPathActions.compatible E site (ofExact E exact) base value

theorem reverses {X Y : C.Obj} {f : C.Hom X Y} {flip : C.Hom (P f).apex (P f).apex}
    (base : Reverses f flip A) (value : Reverses f flip (total E (ofExact E exact))) :
    Reverses f flip (total (reindex E site) (ofExact (reindex E site) (exactPaths E site exact))) :=
  (exact_motions E site exact).symm ▸
    SignatureNativeReindexedEndpointPathActions.reverses E site (ofExact E exact) base value

end
end NatCubical.Glue.Sections.SignatureNativeExactSubstitutedEndpointMotions

import CubicalSignatureNativeCheckedGuardedTelescope
import CubicalSignatureNativePrefixCartesianEndpoints
import CubicalSignatureNativePrefixSignedClockSystems

namespace NatCubical.Glue.Sections.SignatureNativeFixedSeedAdmission

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawType)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureNativeMixedRecipeCompiler (Opening)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape Morphism external)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixExternalEndpointArguments (fixed)
open SignatureNativePrefixCartesianEndpoints (fixedReindex)
open SignatureNativeCheckedOpeningCartesian (Cartesian Requirements identity)
open SignatureNativeCheckedGuardedTelescope (CheckedHead ResultGeometry Admission)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativePrefixSignedClockSystems (ClockCube)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (UniformFillers)

universe u v

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}}

/-- Every representable clock cube has a lower-universe presentation
    indexed by its actual clocks and quotient substitutions. -/
theorem clockSmall (rank : Nat) : Small.{u} (ClockCube.{u} rank) := by
  intro degree
  exact ⟨⟨ULift.{u,0} ((representable rank).At degree), fun name => ⟨name.down⟩, fun point => ⟨⟨point.down⟩, rfl⟩⟩⟩

def fixedGeometry (K : Context.{u}) (small : Small.{u} K) : ResultGeometry (external P.paths K) where
  supports := P.generated_supported (.fixed K)
  small _ := small
  uniform _ _ := UniformFillers.identity K Cofibrations.original

def clockGeometry (rank : Nat) : ResultGeometry (external P.paths (ClockCube.{u} rank)) :=
  fixedGeometry (ClockCube rank) (clockSmall rank)

/-- The outer product spine only uses the original external zone. -/
def ExternalOnly : RawType → Prop
  | .externalProduct _ body => ExternalOnly body
  | .positiveProduct _ _ => False
  | _ => True

variable {X Y : P.models.Obj} (arrow : P.models.Hom X Y)

/-- An external-only written opening supplies all of its local
    Cartesian requirements from the checked external pullbacks. -/
def externalRequirements :
    {scope : Scope.{u}} → {written : RawType} → {formed : TypeForm scope.total} →
    {recipe : Recipe host scope written formed} → {site : Site P.paths scope} →
    {lastScope : Scope.{u}} → {terminal : RawType} → {lastForm : TypeForm lastScope.total} →
    {last : Recipe host lastScope terminal lastForm} → {atLast : Site P.paths lastScope} →
    (steps : Opening host P recipe site last atLast) → ExternalOnly written → Requirements arrow steps
  | _, _, _, _, _, _, _, _, _, _, .done _ _, _ => PUnit.unit
  | _, _, _, _, _, _, _, _, _, _, .positive _ _ _ _, impossible => False.elim impossible
  | _, _, _, _, _, _, _, _, _, _, .external _ _ _ tail, checked => externalRequirements tail checked

variable {scope : Scope.{u}} {site : Site P.paths scope} {written : RawType} {formed : TypeForm scope.total}
  (head : CheckedHead.{u,v} host site written formed)

/-- The selected terminal seed is the original external family along
    the actual evaluated parameter. -/
structure SeedProfile where
  context : Context.{u}
  profile : Morphism head.result (external P.paths context)
  family : Fibrant.{u+1,u} context
  exactSeed : head.seed = reindex (fixed family) profile

def SeedProfile.lift (seed : SeedProfile head) : (head.seed.change arrow).Lift :=
  seed.exactSeed.symm ▸ fixedReindex seed.profile seed.family arrow

private def identityCartesian {A D : Shape P.paths} (map : Morphism A D) (same : D = A)
    (over : same ▸ map = Morphism.id A) : Cartesian arrow map := by
  cases same
  cases over
  exact identity arrow A

/-- The original checked head can be admitted with no extra Cartesian
    or seed-lift data when its argument is its result index, its cuts
    are external, and its seed is an evaluated fixed external family. -/
def admit (result : ResultGeometry head.result) (same : head.result = site.input)
    (index : same ▸ head.originalIndex = Morphism.id site.input)
    (externalOnly : ExternalOnly written) (seed : SeedProfile head) : Admission head where
  result := result
  beforeSmall model := (congrArg (fun shape => shape.space model) same) ▸ result.small model
  beforeCartesian arrow _ := identityCartesian arrow head.originalIndex same index
  positive arrow _ := externalRequirements arrow head.opened externalOnly
  seed arrow _ := seed.lift arrow

end
end NatCubical.Glue.Sections.SignatureNativeFixedSeedAdmission

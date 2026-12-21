import CubicalSmallDisplayedProducts
import CubicalSignatureNativePrefixTableUniformity

namespace NatCubical.Glue.Sections.SignatureNativeSignedTableUniformity

open DependentProduct (Section)
open SignatureIdentityCompiler (Context)
open SignatureNativeArityMotionTables (mapTables)
open SignatureNativePrefixTableUniformity (tableUniform)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {A : Context.{u}} (D : Displayed.{u+1,0} A) (E : Displayed.{u+1,u} D.total)

private abbrev IdentityTables := DependentProduct.displayed D.projection (Map.identityMap D.total)

private def identitySection {d : Nat} (point : A.At d) : Section D.projection (Map.identityMap D.total) point where
  apply _ arg _ := arg
  atArgument _ _ _ := rfl
  natural _ _ _ _ _ := rfl
  congruent _ _ _ _ := rfl

private def chosen : Map A (IdentityTables D).total where
  apply point := ⟨point, identitySection D point⟩
  natural _ _ := Sigma.ext rfl (heq_of_eq (Section.ext fun _ _ _ => rfl))

private def identityUniform : UniformFillers (over := (IdentityTables D).projection) Cofibrations.original :=
  UniformFillers.retract (larger := Map.identityMap A) {
    intoDomain := (IdentityTables D).projection
    backDomain := chosen D
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare := fun _ => rfl
    backSquare := fun _ => rfl
    domainCancel := fun point => Sigma.ext rfl (heq_of_eq (Section.ext fun sub arg over =>
      (point.2.atArgument sub arg over).symm))
    baseCancel := fun _ => rfl } (UniformFillers.identity A Cofibrations.original)

/-- Tabulation over a possibly non-fibrant small domain preserves uniform
    projection fillers. The inverse pair compares the exact large and
    small coordinate tables, with the same parameter. -/
def uniform (fill : UniformFillers (over := E.projection) Cofibrations.original) :
    UniformFillers (over := (SmallDisplayedProducts.displayed D E).projection) Cofibrations.original := by
  let large := DependentProduct.displayed D.projection E.projection
  let encode := SmallDisplayedProducts.encodeMap D E
  let decode := SmallDisplayedProducts.decodeMap D E
  have over : E.projection.thenMap (Map.identityMap D.total) = E.projection := rfl
  have lifted : UniformFillers (over := large.projection) Cofibrations.original :=
    (tableUniform D.projection E.projection over fill).compose (identityUniform D)
  exact UniformFillers.retract (larger := large.projection) {
    intoDomain := encode
    backDomain := decode
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare := fun _ => rfl
    backSquare := fun _ => rfl
    domainCancel := SmallDisplayedProducts.decodeMap_encodeMap D E
    baseCancel := fun _ => rfl } lifted

end
end NatCubical.Glue.Sections.SignatureNativeSignedTableUniformity

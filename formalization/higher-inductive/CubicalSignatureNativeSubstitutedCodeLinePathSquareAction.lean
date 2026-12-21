import CubicalSignatureNativeCodeLinePathSquareAction
import CubicalSignatureNativePrefixUniversePathSquareAction
import CubicalSignatureNativeExactSubstitutedEndpointMotions

namespace NatCubical.Glue.Sections.SignatureNativeSubstitutedCodeLinePathSquareAction

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixExactExpressions (Generated)
open SignatureNativeGeneratedPathSquares (Compatible)
open SignatureNativePrefixPathSquareAction (Action Square)
open SignatureNativePrefixUniverseShapes (weaken)
open SignatureNativePrefixUniversePathSquareAction (adjoinUniverse declared_motion)
open SignatureNativePrefixEndpointTotals (ofExact total)
open SignatureNativePrefixCodeLineMatchingGlue (Repairs)
open SignatureNativeMixedCodeLineEvaluated
  (declared declared_paths substituted substituted_paths substituted_matching checkedSubstitution adjoin)

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B}
  (action : Action old) {A : Shape old.paths} (original : Generated old.paths A)

private abbrev previous := old.adjoinUniverse A
private abbrev previousAction := adjoinUniverse action original

variable {T : Shape (previous (A := A)).paths} (generated : Generated (previous (A := A)).paths T)
  (sites : Bool → Morphism T (weaken A A))

variable {X Y U V : (previous (A := A)).models.Obj}
  {f : (previous (A := A)).models.Hom X Y} {g : (previous (A := A)).models.Hom U V}

include generated in
/-- The exact two endpoint motions follow independently from the
    actual substituted arity and the whole preceding declared path. -/
theorem signs (square : Square (previous (A := A)) f g) (side : Bool) :
    Compatible f g square.target ((previousAction action original).map square)
      (total (substituted old A (sites side))
        (ofExact (substituted old A (sites side)) (substituted_paths old A (sites side)))) :=
  SignatureNativeExactSubstitutedEndpointMotions.compatible (declared old A) (sites side) (declared_paths old A)
    ((previousAction action original).generatedMotion square generated)
    (declared_motion action original square)

variable (supported : old.Supported A) (input : (previous (A := A)).Supported T)
  (repair : Repairs (previous (A := A)) (fun side => substituted old A (sites side)) input
    (fun side => substituted_matching old A (sites side) supported input))

/-- Install the full marked action on the existing checked substitution
    with its original chosen matching repairs. -/
def install : Action (adjoin (previous (A := A)) (checkedSubstitution old A sites supported input repair)) :=
  SignatureNativeCodeLinePathSquareAction.installGenerated (previousAction action original)
    (checkedSubstitution old A sites supported input repair) (signs action original generated sites) generated

end
end NatCubical.Glue.Sections.SignatureNativeSubstitutedCodeLinePathSquareAction

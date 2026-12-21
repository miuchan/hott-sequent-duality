import CubicalSignatureNativeWrittenMatchingProofGraph

namespace NatCubical.Glue.Sections.SignatureNativeWrittenMatchingGraphMarks

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixUniverseModels (Model matchingMap)
open SignatureNativePrefixUniverseTerminal (arrow matchingIso)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {arity : Shape P.paths}
  (source : Model arity) {old : P.models.Obj} (previous : P.models.Hom source.old old)

/-- The original unit graph matching request has precisely the source
    display's uniform original-face problem. -/
def matchingUniform (sourceUniform : UniformFillers (over := source.projection) Cofibrations.original) :
    UniformFillers (over := matchingMap (arrow arity source previous)) Cofibrations.original :=
  let names := matchingIso arity source previous
  UniformFillers.retract (larger := source.projection)
    { intoDomain := Map.identityMap _
      backDomain := Map.identityMap _
      intoBase := names.backward
      backBase := names.forward
      intoSquare point := (names.backward_forward (source.projection.apply point)).symm
      backSquare _ := rfl
      domainCancel _ := rfl
      baseCancel := names.forward_backward }
    sourceUniform

/-- Conversely, a uniform original mark into the selected graph has
    already supplied all the source display's original-face lifts. -/
def sourceUniform
    (matching : UniformFillers (over := matchingMap (arrow arity source previous)) Cofibrations.original) :
    UniformFillers (over := source.projection) Cofibrations.original :=
  let names := matchingIso arity source previous
  UniformFillers.retract (larger := matchingMap (arrow arity source previous))
    { intoDomain := Map.identityMap _
      backDomain := Map.identityMap _
      intoBase := names.forward
      backBase := names.backward
      intoSquare _ := rfl
      backSquare point := names.backward_forward (source.projection.apply point)
      domainCancel _ := rfl
      baseCancel := names.backward_forward }
    matching

/-- The original mark into a selected-proof graph is generated from the
    earlier original mark and the actual source display fillers. -/
theorem marked_iff :
    (P.adjoinUniverse arity).Marked (arrow arity source previous) ↔
      P.Marked previous ∧ Nonempty (UniformFillers (over := source.projection) Cofibrations.original) :=
  ⟨fun h => ⟨h.1, h.2.elim fun uniform => ⟨sourceUniform source previous uniform⟩⟩,
    fun h => ⟨h.1, h.2.elim fun uniform => ⟨matchingUniform source previous uniform⟩⟩⟩

end
end NatCubical.Glue.Sections.SignatureNativeWrittenMatchingGraphMarks

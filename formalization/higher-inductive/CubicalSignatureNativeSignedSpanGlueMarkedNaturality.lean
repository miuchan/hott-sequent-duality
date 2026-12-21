import CubicalGlueUniformComparison
import CubicalSignatureNativeSignedSpanGlueNaturality

namespace NatCubical.Glue.Sections.SignatureNativeSignedSpanGlueMarkedNaturality

open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model Marked)
open SignatureNativeCodeLineClockSpan (intervalDrop)
open SignatureNativeCodeLinePullbacks (reindexMarked)
open SignatureNativeSignedSpanGlueData (sign_presented)
open SignatureNativeSignedSpanGlueLine (newLineToRaw)
open SignatureNativeSignedSpanGlueNaturality (SectionedSpan Move extension rawComparison rawMap mapLine)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {A : Context.{u}} {ends : Bool → Model A} {X Y : SectionedSpan ends} (f : Move ends X Y)

private abbrev chart (X : SectionedSpan ends) := newLineToRaw X.span X.sections (extension X)

def rawUniform (marked : Marked f.span.value) :
    UniformFillers (over := rawMap f) Cofibrations.original := by
  let comparison := rawComparison f
  have lift : comparison.part.Lift := FamilyMap.identityLift _
  exact comparison.uniformGlue lift
    (fun parameter => (sign_presented A parameter).elim (fun formula same => ⟨formula, same.symm⟩))
    (Classical.choice (reindexMarked (intervalDrop A) f.span.value marked))

/-- The signed-line realization is relative for section-preserving
    refinements whose original apex map has uniform fillers. -/
theorem map_marked (marked : Marked f.span.value) : Marked (mapLine f).whole :=
  ⟨UniformFillers.retract (larger := rawMap f) {
    intoDomain := (chart X).forward
    backDomain := (chart X).backward
    intoBase := (chart Y).forward
    backBase := (chart Y).backward
    intoSquare point := ((chart Y).forward_backward ((rawMap f).apply ((chart X).forward.apply point))).symm
    backSquare point := congrArg (fun raw => (chart Y).backward.apply ((rawMap f).apply raw)) ((chart X).forward_backward point)
    domainCancel := (chart X).backward_forward
    baseCancel := (chart Y).backward_forward } (rawUniform f marked)⟩

end
end NatCubical.Glue.Sections.SignatureNativeSignedSpanGlueMarkedNaturality

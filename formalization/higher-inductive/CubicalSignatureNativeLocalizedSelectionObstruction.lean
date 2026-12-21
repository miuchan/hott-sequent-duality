import CubicalSignatureNativeLocalizedEndpointFactorization
import CubicalSignatureNativeVaryingMarkedCommaObstruction
import CubicalSignatureStructuralPathModels

namespace NatCubical.Glue.Sections.SignatureNativeLocalizedSelectionObstruction

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Morphism external)
open SignatureNativePrefixSharedResolutions (Resolution)
open SignatureNativeLocalizedPointSelection (Selection)
open SignatureNativeVaryingMarkedCommaObstruction (emptyModel unitModel openIndex)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.StructuralPathModels.ProbeTables

noncomputable section

abbrev base : Context.{0} := onePoint.{1}
abbrev old := Prefix.native base
abbrev input := external old.paths base
abbrev labels : Context.{0} := space 0 (ULift.{1} Bool)
abbrev lifted := external old.paths labels

def site : Site old.paths (Scope.empty base) where
  input := input
  generated := .fixed base
  parameter := Morphism.id _
  chart _ := Map.identityMap _
  over _ := rfl

private def projection : Morphism lifted input where
  map _ := forget 0 (ULift.{1} Bool)
  natural _ := Map.equal_of_apply_eq fun _ => rfl
  preserves _ := Map.equal_of_apply_eq fun _ => rfl

def resolution : Resolution input where
  arity := lifted
  toArgument := projection
  uniform _ := uniform (probeDegree := 0) (ULift.up false)

private theorem emptyIndex : ¬ Nonempty (emptyModel.index.family.total.At 0) := by
  rintro ⟨point⟩
  exact point.2.elim

private theorem unitIndex : Nonempty (unitModel.index.family.total.At 0) := ⟨⟨PUnit.unit, PUnit.unit⟩⟩

private theorem distinct : unitModel ≠ emptyModel := by
  intro same
  exact emptyIndex (same ▸ unitIndex)

private def bit (X : old.models.Obj) : Bool := by
  classical
  exact if X = emptyModel then false else true

/-- A literal uniformly filled resolution with a selected section
    in each actual native model. Its choices at the empty and unit
    models use distinct constant labels. -/
def selection : Selection site where
  resolution := resolution
  supported := old.generated_supported (.fixed labels)
  select X :=
    ⟨fun _ _ => ULift.up (bit X), fun _ _ => rfl⟩
  over _ := Map.equal_of_apply_eq fun point => by cases point; rfl

/-- The actual arrow from the empty native model to the unit model
    detects failure of naturality of these specified selections. -/
theorem not_natural :
    (selection.select emptyModel).thenMap (resolution.arity.change openIndex) ≠
      (input.change openIndex).thenMap (selection.select unitModel) := by
  intro same
  have read := congrArg (fun q : Map base labels => (q.apply (d := 0) PUnit.unit) (genericCube 0)) same
  have readBit := congrArg ULift.down read
  change bit emptyModel = bit unitModel at readBit
  have low : bit emptyModel = false := by unfold bit; exact ite_eq_left rfl
  have high : bit unitModel = true := by unfold bit; exact ite_eq_right distinct
  exact Bool.noConfusion (low.symm.trans (readBit.trans high))

/-- Uniform resolution alone does not turn its chosen objectwise
    sections into a strict evaluated substitution. -/
theorem no_strict_selected_section :
    ¬ ∃ chosen : Morphism site.input resolution.arity, ∀ X, chosen.map X = selection.select X := by
  rintro ⟨chosen, reads⟩
  have square := chosen.natural openIndex
  rw [reads emptyModel, reads unitModel] at square
  exact not_natural square

end
end NatCubical.Glue.Sections.SignatureNativeLocalizedSelectionObstruction

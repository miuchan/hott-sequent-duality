import CubicalSignatureNativeFixedCompiledCells
import CubicalSignatureNativeLocalTorusBoundaryExample

namespace NatCubical.Glue.Sections.SignatureNativeFixedTorusFreeCell

open SignatureNativeFixedCompiledCells (Algebra AlgebraMaps SeedMaps ofCompiled compiledSeed free freeIso unit operation
  compiled_attachment)
open SignatureNativeLocalTorusBoundaryExample (actual reads_both_written_faces)
open SignatureNativeCompiledBoundaryRefinementExample (clocks site entry)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixGuardedCellAttachment (includeGuard)
open SignatureNativeCompiledAttachmentTower (rawAttached)
open SignatureNativePrefixResolutionDescent (enter)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

noncomputable section

variable (X : (Prefix.native clocks).models.Obj)

abbrev rule := ofCompiled actual.rule X

abbrev original := compiledSeed (entry := entry) X

/-- The independently checked torus clauses give the complete free
    fixed operation under their actual original seed at each model. -/
def model : Algebra (rule X) := free (rule X) (original X)

theorem carrier : (model X).old.carrier = rawAttached actual.rule X :=
  compiled_attachment actual.rule X

/-- Both written signed guards read their own native clause in the
    same literal raw free attachment. -/
theorem reads_faces (i : Bool) :
    ((((enter site.parameter actual.cover i).map X).thenMap (includeGuard actual.rule X)).thenMap
      (operation (rule X) (original X)).val) =
      (((actual.clauses i).read.native.map X).thenMap (unit (rule X) (original X)).val) :=
  reads_both_written_faces X i

/-- Strict relative universality for the actual local torus rule at
    each exterior parameter degree. -/
def mappingIso (target : Algebra (rule X)) :
    Iso (AlgebraMaps (rule X) (model X) target) (SeedMaps (original X) target.old) :=
  freeIso (rule X) (original X) target

end
end NatCubical.Glue.Sections.SignatureNativeFixedTorusFreeCell

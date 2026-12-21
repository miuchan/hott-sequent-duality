import CubicalSignatureNativeCompiledTableTower
import CubicalVertexLabelKernel

namespace NatCubical.Glue.Sections.SignatureNativeCompiledBinaryTableExample

open SignatureNativeCompiledTableTower (Index entry signedRule binaryGuard binaryBoundary_first binaryTheory completion
  binaryFirstChart mappingIso)
open SignatureNativeDependentSortDisplays (ofDisplay sigmaIso)
open SignatureNativePointedRoofs (unitFamily)
open SignatureNativeCompiledAttachmentTower (rawGuard rawSeed)
open SignatureNativePrefixRecursiveCellTower (Algebra Object)
open SignatureNativeGuardedCellFilling (faceContext)
open SignatureNativePrefixRelativeMapSpaces (Product)
open SignatureNativePathInputRule (Clock clockGuard)
open SignatureNativeClockEndpoints (clockGuard_iff)
open SignatureNativeGuardRelativeAlgebraMaps (binaryTableGuardedAction)
open SignatureNativeRecursiveAlgebraMapSpaces (StrictMaps)
open RelativeMapHomotopy (endPosition)
open PrincipalMatching (OrdinalShape)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

noncomputable section

abbrev index := unitFamily Index.{0}

private def labels : Fibrant.{1,0} index.family.total :=
  (show Fibrant.{0,0} Russell.terminalContext from VertexLabelKernel.family Bool).reindex
    ⟨fun _ => (), fun _ _ => rfl⟩

def model : SignatureNativeDependentSorts.Model Index.{0} := ofDisplay index labels

def vertex (bit : Bool) : model.total.family.total.At 0 :=
  (sigmaIso index labels).forward.apply ⟨⟨PUnit.unit, PUnit.unit⟩, fun _ => bit⟩

theorem distinct : vertex false ≠ vertex true := by
  intro agrees
  have named := congrArg (fun value => ((sigmaIso index labels).backward.apply value).2 Fin.elim0) agrees
  change false = true at named
  cases named

private abbrev arguments := Product (Product model.total.family.total model.total.family.total) (faceContext clockGuard.{0})

def signed (side : Bool) : arguments.At 0 :=
  ((vertex false, vertex true), ⟨(show Clock.{0}.At 0 from ⟨endPosition side⟩), (clockGuard_iff.{0} _).mpr ⟨side, rfl⟩⟩)

def actual (side : Bool) : (rawGuard signedRule model).total.At 0 :=
  (binaryGuard clockGuard model).backward.apply (signed side)

theorem reads_both (side : Bool) :
    (binaryGuard clockGuard model).forward.apply (actual side) = signed side :=
  (binaryGuard clockGuard model).forward_backward (signed side)

/-- Both guards read the first of the two actual distinct values in
    the recursively varying arity. -/
theorem reads_first (side : Bool) :
    (signedRule.boundary.map model).apply (actual side) = vertex false :=
  (binaryBoundary_first clockGuard model (actual side)).trans
    (congrArg (fun point : arguments.At 0 => point.1.1) (reads_both side))

theorem second_distinct (side : Bool) :
    ((binaryGuard clockGuard model).forward.apply (actual side)).1.2 ≠
      (signedRule.boundary.map model).apply (actual side) := by
  rw [reads_both, reads_first]
  exact distinct.symm

private abbrev seed : Object Index.{0} := rawSeed (entry := entry) model
private abbrev action := binaryTableGuardedAction clockGuard.{0}

/-- Projection to the first coordinate is a genuine algebra of the
    raw binary rule at the original seed. -/
def evaluated : Algebra (binaryTheory clockGuard.{0}) where
  carrier := seed
  operation := ⟨⟨fun point => ((SignatureNativePrefixBinaryRawTable.arityIso clockGuard seed).forward.apply point).1.1,
    fun point sub => (congrArg (fun value => value.1.1) ((SignatureNativePrefixBinaryRawTable.arityIso clockGuard seed).forward.natural point sub))⟩,
    Map.equal_of_apply_eq fun point => by
      cases seed.project.apply ((SignatureNativePrefixBinaryRawTable.arityIso clockGuard seed).forward.apply point).1.1
      cases ((binaryTheory clockGuard.{0}).input.obj seed).project.apply point
      rfl⟩
  agrees := Map.equal_of_apply_eq fun point =>
    (SignatureNativePrefixBinaryRawTable.boundary_reads clockGuard seed point).symm

variable {O : OrdinalShape.{0}} {start : O.Index}
  (noLast : ∀ stage, ∃ later, O.before stage later) (least : ∀ stage, O.atOrBefore start stage)

/-- The concrete signed binary table uses the genuine completed tower
    and the original seed and attachment in every cubical rank. -/
def allRanks : Iso (StrictMaps action.input (completion clockGuard model start noLast).algebra evaluated)
    ((binaryFirstChart clockGuard model).AttachmentCubes action evaluated) :=
  mappingIso clockGuard model noLast least evaluated

end
end NatCubical.Glue.Sections.SignatureNativeCompiledBinaryTableExample

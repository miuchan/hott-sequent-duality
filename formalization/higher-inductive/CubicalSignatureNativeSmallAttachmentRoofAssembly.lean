import CubicalSignatureNativeAttachmentMappingContraction
import CubicalSignatureNativeSmallAttachmentRoofSectionContraction
import CubicalSignatureRankedSectionedRoofEvaluation
import CubicalSignatureNativeSmallAttachmentRoofRealizationComparison
import CubicalSignatureVerticalLineRealizationData

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentRoofAssembly

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeSmallAttachmentModels (Attachment Model Marked)
open SignatureNativeSmallAttachmentCompletion (candidate)
open SignatureNativeSmallAttachmentCotensor (cotensorAlgebra)
open SignatureNativeSmallAttachmentRankedRoofs (substitution)
open SignatureNativeSmallAttachmentSectionedRoofNerve (rankedNerve sectionedNerve forgetNerve)
open SignatureNativeAttachmentMappingContraction
  (Maps RankedArrowOver toRanked fromRanked toRanked_fromRanked fromRanked_toRanked restrictRanked
    toRanked_restrict fromRanked_restrict centre centre_natural contract contract_lower contract_upper contract_natural)
open SignatureRankedArrowCalculus.Cotensor (Cube)
open SignatureRankedSectionedRoofNerve
  (evaluateSimplex evaluateSimplex_restrict graphFunctor evaluation evaluation_graph augmentation startingVertex)
open SignatureNativeSmallAttachmentHypercovers (hypercovers)
open SignatureNativeSmallAttachmentRoofRealizationComparison (NerveEquivalence constantToRanked constantToRankedAt)
open SignatureNativeSmallAttachmentRoofSectionContraction (forgetContracted)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedDerivedInitiality (Initial)
open BrownDenominators (ContractedFibres)
open SignatureVerticalLineRealizationData (interval face interval_face)
open RoofNerves

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {arity : Shape P.paths} {attached : Attachment arity}
  (base : ∀ X : P.models.Obj, Small.{u} (arity.space X)) {start : P.models.Obj}
  (small : Small.{u} (attached.total start)) (initial : Initial (D := P.models) start)
  (target : Model attached)

private abbrev source := candidate base small
private abbrev old := initial.arrow target.old
private abbrev mapping := Maps base small target (old initial target)

abbrev MapCube (rank : Nat) := Cube (cotensorAlgebra attached rank) (source base small) target

/-- The strict earlier initial object fixes the old component of every
    actual map into the native target cotensor. -/
def readCube {rank : Nat} (arrow : MapCube base small target rank) : (mapping base small initial target).At rank :=
  fromRanked base small target (old initial target) ⟨arrow, initial.unique target.old arrow.old⟩

def nameCube {rank : Nat} (cube : (mapping base small initial target).At rank) : MapCube base small target rank :=
  (toRanked base small target (old initial target) cube).val

theorem read_nameCube {rank : Nat} (cube : (mapping base small initial target).At rank) :
    readCube base small initial target (nameCube base small initial target cube) = cube :=
  fromRanked_toRanked base small target (old initial target) cube

theorem name_readCube {rank : Nat} (arrow : MapCube base small target rank) :
    nameCube base small initial target (readCube base small initial target arrow) = arrow :=
  congrArg Subtype.val
    (toRanked_fromRanked base small target (old initial target) ⟨arrow, initial.unique target.old arrow.old⟩)

theorem nameCube_restrict {rank degree : Nat} (cube : (mapping base small initial target).At rank)
    (sub : CubeSub rank degree) :
    nameCube base small initial target ((mapping base small initial target).restrict cube sub) =
      (substitution attached sub).cube (nameCube base small initial target cube) :=
  congrArg Subtype.val (toRanked_restrict base small target (old initial target) cube sub)

theorem readCube_restrict {rank degree : Nat} (cube : MapCube base small target rank) (sub : CubeSub rank degree) :
    readCube base small initial target ((substitution attached sub).cube cube) =
      (mapping base small initial target).restrict (readCube base small initial target cube) sub :=
  fromRanked_restrict base small target (old initial target) ⟨cube, initial.unique target.old cube.old⟩ sub

/-- Evaluate the complete sectioned roof chain in the actual native map
    presheaf. This is a map of exterior cubes. -/
def evaluateNerve (m : Nat) : Map (sectionedNerve attached (source base small) target m)
    (mapping base small initial target) where
  apply chain := readCube base small initial target (evaluateSimplex chain)
  natural chain sub :=
    ((congrArg (readCube base small initial target)
      (evaluateSimplex_restrict (substitution attached sub) chain)).trans
      (readCube_restrict base small initial target (evaluateSimplex chain) sub)).symm

theorem evaluate_ordinal {rank a b : Nat} (chain : (sectionedNerve attached (source base small) target b).At rank)
    (shape : Nerve.OrdinalMap a b) :
    (evaluateNerve base small initial target a).apply (Nerve.restrict chain shape) =
      (evaluateNerve base small initial target b).apply chain :=
  congrArg (readCube base small initial target) (SignatureRankedSectionedRoofNerve.evaluate_ordinal chain shape)

def mappingCentre (rank : Nat) : (mapping base small initial target).At rank :=
  centre base small target (old initial target) rank

theorem mappingCentre_natural {rank degree : Nat} (sub : CubeSub rank degree) :
    (mapping base small initial target).restrict (mappingCentre base small initial target rank) sub =
      mappingCentre base small initial target degree :=
  centre_natural base small target (old initial target) sub

theorem forget_ordinal {rank a b : Nat} (chain : (sectionedNerve attached (source base small) target b).At rank)
    (shape : Nerve.OrdinalMap a b) :
    (forgetNerve attached (source base small) target a).apply (Nerve.restrict chain shape) =
      Nerve.restrict ((forgetNerve attached (source base small) target b).apply chain) shape := rfl

/-- At a fixed exterior rank the evaluation has the actual graph as
    inverse on nerves, including vertical homotopies in all degrees. -/
def evaluationAt (rank : Nat) : NerveEquivalence
    (evaluation (T := cotensorAlgebra attached rank) (weak := Marked attached) (X := source base small) (Y := target)) :=
  let identity := (hypercovers attached).identities (source base small)
  ⟨graphFunctor identity, .step (Nerve.transformationHomotopy (augmentation identity)),
    (evaluation_graph identity).symm ▸ .refl _⟩

theorem evaluate_at_rank {rank m : Nat} (chain : (sectionedNerve attached (source base small) target m).At rank) :
    nameCube base small initial target ((evaluateNerve base small initial target m).apply chain) =
      (Nerve.map (evaluation (T := cotensorAlgebra attached rank) (weak := Marked attached)
        (X := source base small) (Y := target)) chain).obj (startingVertex m) :=
  name_readCube base small initial target (evaluateSimplex chain)

theorem mapping_lower {rank : Nat} (cube : (mapping base small initial target).At rank) :
    (mapping base small initial target).restrict (contract base small target (old initial target) cube)
      (CubeSub.close false) = mappingCentre base small initial target rank :=
  contract_lower base small target (old initial target) cube

theorem mapping_upper {rank : Nat} (cube : (mapping base small initial target).At rank) :
    (mapping base small initial target).restrict (contract base small target (old initial target) cube)
      (CubeSub.close true) = cube :=
  contract_upper base small target (old initial target) cube

theorem mapping_restrict {rank degree : Nat} (cube : (mapping base small initial target).At rank) (sub : CubeSub rank degree) :
    (mapping base small initial target).restrict (contract base small target (old initial target) cube) sub.lift =
      contract base small target (old initial target) ((mapping base small initial target).restrict cube sub) :=
  contract_natural base small target (old initial target) cube sub

def mappingConstant : Map (mapping base small initial target) (mapping base small initial target) where
  apply {rank} _ := mappingCentre base small initial target rank
  natural _ sub := mappingCentre_natural base small initial target sub

def mappingInterval := interval (contract base small target (old initial target)) (mapping_restrict base small initial target)

theorem mappingInterval_lower : (face false).thenMap (mappingInterval base small initial target) =
    mappingConstant base small initial target :=
  Map.equal_of_apply_eq fun cube =>
    (interval_face (contract base small target (old initial target)) (mapping_restrict base small initial target) false cube).trans
      (mapping_lower base small initial target cube)

theorem mappingInterval_upper : (face true).thenMap (mappingInterval base small initial target) =
    Map.identityMap (mapping base small initial target) :=
  Map.equal_of_apply_eq fun cube =>
    (interval_face (contract base small target (old initial target)) (mapping_restrict base small initial target) true cube).trans
      (mapping_upper base small initial target cube)

/-- The inputs for comparing the ordinary roof realization to the
    sectioned realization and then to the native mapping presheaf. -/
structure Comparisons where
  ranked : ∀ rank, NerveEquivalence ((constantToRanked attached (source base small) target).atRank rank)
  sections : ∀ m, ContractedFibres (forgetNerve attached (source base small) target m)
  evaluation : ∀ rank, NerveEquivalence
    (SignatureRankedSectionedRoofNerve.evaluation (T := cotensorAlgebra attached rank) (weak := Marked attached)
      (X := source base small) (Y := target))

def comparisons : Comparisons base small target where
  ranked := constantToRankedAt attached (source base small) target
  sections := forgetContracted base small initial target
  evaluation := evaluationAt base small target

end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentRoofAssembly

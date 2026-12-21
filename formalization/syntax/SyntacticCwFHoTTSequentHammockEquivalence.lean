import SyntacticCwFHammockFunctoriality
import SyntacticCwFHoTTSequentJudgmentalContexts
import SyntacticCwFHoTTJudgmentalHammockRoofWords

namespace SyntacticCwF.HoTTSequent.JudgmentalHammock

open SyntacticCwF.Hammock
open HoTTComprehension (TelescopeContext)
open HoTTComprehension.Judgmental.HammockRoofWords (contextualMarking)
open JudgmentalContexts (termPresentation sequentPresentation)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)

/-- Both actual substitution categories mark precisely the contextual
    weak substitutions found by their original readback. -/
def termMarking : Marking termPresentation.category :=
  contextualMarking.pullback termPresentation.readFunctor

def sequentMarking : Marking sequentPresentation.category :=
  contextualMarking.pullback sequentPresentation.readFunctor

variable {X Y : TelescopeContext}

theorem compile_marked (f : termPresentation.Map X Y) (weak : termMarking.weak f) :
    sequentMarking.weak (JudgmentalContexts.compile.map f) := by
  change contextualMarking.weak (sequentPresentation.read (JudgmentalContexts.compile.map f))
  exact (termPresentation.translateMap_reads sequentPresentation TermTuple.compile f).symm ▸ weak

theorem reverse_marked (f : sequentPresentation.Map X Y) (weak : sequentMarking.weak f) :
    termMarking.weak (JudgmentalContexts.reverse.map f) := by
  change contextualMarking.weak (termPresentation.read (JudgmentalContexts.reverse.map f))
  exact (sequentPresentation.translateMap_reads termPresentation SubstitutionProof.toTermTuple f).symm ▸ weak

/-- Apply the original compiler to whole marked columns and reduce the
    resulting hammock. -/
noncomputable def compileMappingSpace (X Y : TelescopeContext) :
    Simplicial.Map (mappingSpace termMarking X Y) (mappingSpace sequentMarking X Y) :=
  mapMappingSpace sequentMarking JudgmentalContexts.compile compile_marked X Y

/-- The corresponding simplicial map applies the original reverse
    reading to each substitution of the source hammock. -/
noncomputable def reverseMappingSpace (X Y : TelescopeContext) :
    Simplicial.Map (mappingSpace sequentMarking X Y) (mappingSpace termMarking X Y) :=
  mapMappingSpace termMarking JudgmentalContexts.reverse reverse_marked X Y

/-- Actual lexical and sequent hammock mapping spaces are simplicially
    isomorphic, using the strict inverses on their written tuples. -/
noncomputable def compileMappingInverse (X Y : TelescopeContext) :
    Inverse (E := Simplicial.category) (compileMappingSpace X Y) :=
  inverseMappingSpace sequentMarking JudgmentalContexts.compile compile_marked
    JudgmentalContexts.reverse reverse_marked JudgmentalContexts.compile_reverse JudgmentalContexts.reverse_compile X Y

@[simp] theorem compileMappingInverse_inv (X Y : TelescopeContext) :
    (compileMappingInverse X Y).inv = reverseMappingSpace X Y := rfl

@[simp] theorem compile_reverse (X Y : TelescopeContext) :
    (compileMappingSpace X Y).thenMap (reverseMappingSpace X Y) = Simplicial.Map.identity (mappingSpace termMarking X Y) :=
  (compileMappingInverse X Y).forward_inv

@[simp] theorem reverse_compile (X Y : TelescopeContext) :
    (reverseMappingSpace X Y).thenMap (compileMappingSpace X Y) = Simplicial.Map.identity (mappingSpace sequentMarking X Y) :=
  (compileMappingInverse X Y).inv_forward

end SyntacticCwF.HoTTSequent.JudgmentalHammock

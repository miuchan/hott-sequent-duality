import CubicalSignatureNativePrefixDecodedDeclarationCertificates

namespace NatCubical.Glue.Sections.SignatureNativePrefixCodeLineCertificates

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeDerivation (CodeDerivation)
open SignatureNativePrefixCodeLineEndpointPaths (ExactPaths)
open SignatureNativePrefixCodeLineEndpointSubstitution (exactPaths)
open SignatureNativePrefixCodeMeaningSubstitution (freshUniverse_paths retainUniverse_paths shiftVariable_endpoint)
open SignatureNativePrefixDecodedDeclarationCertificates (Requirements synthesize)
open SignatureNativePrefixCodeLineMatchingGlue (Repairs)
open SignatureNativeCheckedMixedTelescope (lineEnds)
open SignatureNativeMixedCodeLineEvaluated (Endpoints)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {source first last : RawTerm}

/-- The exact code-line comparison needs a stronger condition than whole path
    naming. Known leaves and external products keep their exact path
    presentations as local inputs. -/
def PathRequirements (tree : CodeDerivation host site source) : Prop := by
  induction tree with
  | known meaning => exact ExactPaths meaning.endpoint
  | fresh _ => exact True
  | retainUniverse _ ih => exact ih
  | shift _ _ _ _ ih => exact ih
  | positive _ _ ih => exact ih
  | decodedPositive _ _ ih => exact ih
  | externalProduct lookup body _ =>
    exact ExactPaths (SignatureNativePrefixInfinitaryCodeSemantics.product lookup body.evaluate).endpoint

/-- Compute exact signed and whole paths through the same actual evaluated
    substitutions used at every retained variable and positive application. -/
theorem synthesizePaths (tree : CodeDerivation host site source) (requirements : PathRequirements tree) :
    ExactPaths tree.evaluate.endpoint := by
  induction tree with
  | known _ => exact requirements
  | fresh opening => exact freshUniverse_paths host opening
  | retainUniverse older ih => exact retainUniverse_paths older.evaluate (ih requirements)
  | shift sub weakening over older ih =>
    exact (shiftVariable_endpoint sub _ older.evaluate weakening over).symm ▸
      exactPaths older.evaluate.endpoint sub.arity (ih requirements)
  | positive step body ih => exact step.preservesPaths body.evaluate (ih requirements)
  | decodedPositive step body ih => exact step.preservesPaths body.evaluate (ih requirements)
  | externalProduct _ _ _ => exact requirements

variable (low : CodeDerivation host site first) (high : CodeDerivation host site last)
  (lowLeaves : low.LeafMotions) (highLeaves : high.LeafMotions)
  (lowInputs : Requirements low lowLeaves) (highInputs : Requirements high highLeaves)

abbrev arity : P.Supported site.input := P.generated_supported site.generated

def matching :
    ∀ side, SignatureNativePrefixCodeLineMatchingGlue.EndpointSupport P (lineEnds low.evaluate high.evaluate side)
  | false => (synthesize low lowLeaves lowInputs).support
  | true => (synthesize high highLeaves highInputs).support

/-- Install the two actually checked endpoint diagrams. The remaining
    local data are the choice of Kan operations on their realigned pullbacks. -/
def compile (lowPaths : PathRequirements low) (highPaths : PathRequirements high)
    (kan : Repairs P (lineEnds low.evaluate high.evaluate) (arity (site := site))
      (matching low high lowLeaves highLeaves lowInputs highInputs)) :
    Endpoints P (lineEnds low.evaluate high.evaluate) where
  unitEnds
    | false => (synthesize low lowLeaves lowInputs).terminal
    | true => (synthesize high highLeaves highInputs).terminal
  paths
    | false => synthesizePaths low lowPaths
    | true => synthesizePaths high highPaths
  arity := arity (site := site)
  matching := matching low high lowLeaves highLeaves lowInputs highInputs
  kan := kan

end
end NatCubical.Glue.Sections.SignatureNativePrefixCodeLineCertificates

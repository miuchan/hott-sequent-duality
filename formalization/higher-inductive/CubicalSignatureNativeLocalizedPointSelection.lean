import CubicalSignatureNativeLocalizedDecodedPoint
import CubicalSignatureNativeCodeLineGeometry
import CubicalSignatureNativeResolutionLocalization

namespace NatCubical.Glue.Sections.SignatureNativeLocalizedPointSelection

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureSurface (Term)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixSharedResolutions (Resolution)
open SignatureNativeGuardFibreCertificates (FibreCertificate)
open SignatureNativeRawTapeCompiler (ResolvedEndpoint)
open SignatureNativeLocalizedDecodedPoint (Checked resolved)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}

/-- A common resolution with the kernel's chosen generalized section
    in each model. The choices carry their original argument exactly. -/
structure Selection (site : Site P.paths scope) where
  resolution : Resolution site.input
  supported : P.Supported resolution.arity
  select : ∀ X, Map (site.input.space X) (resolution.arity.space X)
  over : ∀ X, (select X).thenMap (resolution.toArgument.map X) = Map.identityMap _

namespace Selection

variable (prior : Selection site) (next : Resolution prior.resolution.arity) (support : P.Supported next.arity)
  (lift : ∀ X, Map (site.input.space X) (next.arity.space X))
  (along : ∀ X, (lift X).thenMap (next.toArgument.map X) = prior.select X)

/-- A later resolution can depend on the complete earlier choice.
    Its selected lift need only lie over the earlier selected section. -/
def extend : Selection site where
  resolution := SignatureNativeResolutionLocalization.extend prior.resolution next
  supported := support
  select := lift
  over X := (congrArg (fun map => map.thenMap (prior.resolution.toArgument.map X)) (along X)).trans (prior.over X)

/-- Every earlier whole payload retains its original selected value
    after adding a further dependent resolution. -/
theorem extend_reads {T : Shape P.paths} (payload : Morphism prior.resolution.arity T) (X : P.models.Obj) :
    ((extend prior next support lift along).select X).thenMap ((next.toArgument.thenMap payload).map X) =
      (prior.select X).thenMap (payload.map X) :=
  congrArg (fun map => map.thenMap (payload.map X)) (along X)

end Selection

variable (chosen : Selection site) (entry : Endpoint chosen.resolution.arity) (motion : Motions entry)
  (certificate : FibreCertificate (P := P) entry motion)

abbrev Named (code : Term scope.total russellUniverse.{u}) :=
  ∀ X, ((entry.family X).reindex (chosen.select X)).classify = (site.chart X).thenMap code.name

/-- Keep the whole terminal family of the specialized installed body.
    Its selected section reads the ordinary final code of the written call. -/
def checked {source : RawTerm} {code : Term scope.total russellUniverse.{u}}
    (atSource : RawTerm.code host scope source = some code)
    (named : Named chosen entry code) : Checked host site source where
  resolution := chosen.resolution
  endpoint := entry
  motion := motion
  support := chosen.supported
  certificate := certificate
  code := code
  checked := atSource
  select := chosen.select
  selects := chosen.over
  decodes X := (Russell.decodeFibrant_classify _).symm.trans (congrArg Russell.decodeFibrant (named X))

def readAtCode {source : RawTerm} {code : Term scope.total russellUniverse.{u}}
    (atSource : RawTerm.code host scope source = some code) : Option (ResolvedEndpoint host site source) := by
  classical
  exact if named : Named chosen entry code then
    some (resolved (checked chosen entry motion certificate atSource named))
  else none

def read (source : RawTerm) : Option (ResolvedEndpoint host site source) :=
  (RawTerm.code host scope source).attach.bind fun code =>
    readAtCode chosen entry motion certificate code.property

theorem readAtCode_replays {source : RawTerm} {code : Term scope.total russellUniverse.{u}}
    (atSource : RawTerm.code host scope source = some code) (named : Named chosen entry code) :
    readAtCode chosen entry motion certificate atSource =
      some (resolved (checked chosen entry motion certificate atSource named)) := by
  classical
  unfold readAtCode
  rw [dite_eq_left named]

theorem read_replays {source : RawTerm} {code : Term scope.total russellUniverse.{u}}
    (atSource : RawTerm.code host scope source = some code) (named : Named chosen entry code) :
    read chosen entry motion certificate source = some (resolved (checked chosen entry motion certificate atSource named)) := by
  rw [read, Option.attach_eq_some _ ⟨code, atSource⟩, Option.bind_some,
    readAtCode_replays chosen entry motion certificate atSource named]

end
end NatCubical.Glue.Sections.SignatureNativeLocalizedPointSelection

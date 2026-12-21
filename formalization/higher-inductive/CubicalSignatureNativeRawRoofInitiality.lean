import CubicalSignatureCocycleNerveInitiality
import CubicalSignatureStrictAdjunctionRoofNerves
import CubicalSignatureNativeRawLocalizedTelescopeInitiality

namespace NatCubical.Glue.Sections.SignatureNativeRawRoofInitiality

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawSignature)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeRawTapeCompiler (Head Tape Resolver ResolvedEndpoint Result)
open SignatureNativeRawLocalizedTelescopeInitiality (FreeStep Fibres universeStep endpointStep universes)
open SignatureCocycleNerveInitiality (InitialAt ofStrict)
open SignatureStrictAdjunctionRoofNerves (leftRoofs rightRoofs roofCounitHomotopy)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedDerivedInitiality (Initial)

universe u

noncomputable section

variable {B : Context.{u}} {P Q : Prefix B}

/-- The actual marked cocycle nerves from the selected object contract
    in all simplicial degrees. -/
structure Model (P : Prefix B) where
  object : P.models.Obj
  outgoing : InitialAt (C := P.models) P.Marked object

def Model.ofInitial {object : P.models.Obj} (initial : Initial (D := P.models) object) : Model P :=
  ⟨object, ofStrict P.Marked initial (P.identityMarked object)⟩

/-- A strict adjunction usable on actual roof categories has both
    functors preserve the original marks. -/
structure Step (P Q : Prefix B) extends FreeStep P Q where
  forgetMarked : ∀ {X Y : Q.models.Obj} (f : Q.models.Hom X Y), Q.Marked f → P.Marked (forget.map f)

def Step.apply (step : Step P Q) (prior : Model P) : Model Q where
  object := step.free.obj prior.object
  outgoing target :=
    let leftMarked {X Y : P.models.Obj} {f : P.models.Hom X Y} (marked : P.Marked f) := step.marked f marked
    let rightMarked {X Y : Q.models.Obj} {f : Q.models.Hom X Y} (marked : Q.Marked f) := step.forgetMarked f marked
    let before := rightRoofs step.adjunction P.Marked Q.Marked leftMarked rightMarked P.hypercovers prior.object target
    let after := leftRoofs step.adjunction P.Marked Q.Marked leftMarked prior.object target
    (prior.outgoing (step.forget.obj target)).retractAlong before after
      (.step (roofCounitHomotopy step.adjunction P.Marked Q.Marked leftMarked rightMarked P.hypercovers prior.object target))

def sortStep (arity : Shape P.paths) : Step P (P.adjoinUniverse arity) where
  toFreeStep := universeStep arity
  forgetMarked _ marked := marked.1

def resolvedEndpointStep {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope} {source}
    (head : ResolvedEndpoint host site source) (fibres : Fibres head) : Step P head.next where
  toFreeStep := endpointStep head fibres
  forgetMarked _ marked := marked

/-- Evidence of a marked adjunction along the exact installed raw tape.
    Universe steps and singleton resolved endpoints supply their own
    comparison of the actual roof nerves. -/
inductive Admits (host : Host.{u}) :
    ∀ {P Q : Prefix B} {scope final : Scope.{u}} {site : Site P.paths scope} {finish : Site Q.paths final}
      {written : RawSignature}, Tape host site written finish → Type (u+3) where
  | nil {P : Prefix B} {scope : Scope.{u}} (site : Site P.paths scope) : Admits host (.nil site)
  | sort {P Q : Prefix B} {scope final : Scope.{u}}
      {site : Site P.paths scope} {finish : Site Q.paths final} {rest : RawSignature}
      {tail : Tape host (Head.universe (site := site)).bound rest finish} :
      Admits host tail → Admits host (.cons .universe tail)
  | endpoint {P Q : Prefix B} {scope final : Scope.{u}}
      {site : Site P.paths scope} {finish : Site Q.paths final} {rest : RawSignature} {source : SignatureKaposiKovacsSyntax.RawTerm}
      {head : ResolvedEndpoint host site source} {tail : Tape host (Head.resolvedEndpoint head).bound rest finish} :
      Fibres head → Admits host tail → Admits host (.cons (.resolvedEndpoint head) tail)
  | free {P Q : Prefix B} {scope final : Scope.{u}}
      {site : Site P.paths scope} {finish : Site Q.paths final} {written : SignatureKaposiKovacsSyntax.RawType} {rest : RawSignature}
      {head : Head host site written} {tail : Tape host head.bound rest finish} :
      Step P head.next → Admits host tail → Admits host (.cons head tail)

namespace Admits

variable {host : Host.{u}} {scope final : Scope.{u}} {site : Site P.paths scope} {finish : Site Q.paths final}
  {written : RawSignature} {tape : Tape host site written finish} (admitted : Admits host tape)

def apply (prior : Model P) : Model Q := by
  revert prior
  induction admitted with
  | nil _ => exact id
  | sort _ next => exact fun prior => next ((sortStep _).apply prior)
  | endpoint fibres _ next => exact fun prior => next ((resolvedEndpointStep _ fibres).apply prior)
  | free step _ next => exact fun prior => next (step.apply prior)

end Admits

variable {host : Host.{u}} (resolver : Resolver B host)

/-- The ordinary compiler's actual universe suffix admits the corresponding
    all-degree extension, independently of its earlier semantic history. -/
def universeCoverage : ∀ {P : Prefix B} {scope : Scope.{u}} (site : Site P.paths scope)
    (state : resolver.State site) (length : Nat), Admits host (universes resolver site state length).result.tape
  | _, _, site, _, 0 => .nil site
  | _, _, site, state, length + 1 =>
    let head : Head host site .typeUniverse := .universe
    .sort (universeCoverage head.bound (resolver.advance state head) length)

variable {scope : Scope.{u}} {site : Site P.paths scope} {written : RawSignature}

def ofCompilation (result : Result resolver site written) (admitted : Admits host result.tape) (prior : Model P) :
    Model result.finalPrefix :=
  admitted.apply prior

end
end NatCubical.Glue.Sections.SignatureNativeRawRoofInitiality

import CubicalSignatureNativeCheckedTorusMarkedRoofChains
import CubicalSignatureNativeCheckedTorusOrdinalFunctor

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusMarkedRoofChainFunctor

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusMarkedRoofChains (StepData)
open SignatureNativeCheckedTorusOrdinalMatching (ordinal ranked)
open SignatureNativeCheckedTorusRecordedArrows.Native (recorded)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusShapeModels (forgetPrefix)
open SignatureCocycleHypercovers (apexFunctor)
open SignatureNativeTorusWedgeEquivalences (globularWedge)
open SignatureNativeCheckedTorusSelectedName (ChecksJ)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentRoofConnector (Marks)
open SignatureNativeTorusRecordedModels (Globular)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope) (n : Nat)
  {X Y : Model (attachment site.input Globular.{u})}
  (roofs : Functor (ordinal.{u} n) (Cocycle.category (@Marks K P site.input Globular.{u}) X Y))
  (steps : StepData site n roofs)
  (host : Host.{u}) (converts : Reflexive host)
  (boundary : (ranked.{u} n).Node → Prop) [DecidablePred boundary]
  (closed : ∀ {i j}, (ranked.{u} n).Edge i j → boundary i → boundary j)
  (selectedBoundary : ∀ i, boundary i → ChecksJ site host converts (roofs.obj i).apex)

attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option maxHeartbeats 900000

private abbrev vertex (i : (ordinal.{u} n).Obj) : (recorded site host converts).Obj :=
  SignatureNativeCheckedTorusMarkedRoofChains.model site n roofs steps host converts boundary (@closed) selectedBoundary i

private abbrev proper {i j : (ranked.{u} n).Node} (edge : (ranked.{u} n).Edge i j) :
    (recorded site host converts).Hom
      (vertex site n roofs steps host converts boundary (@closed) selectedBoundary i)
      (vertex site n roofs steps host converts boundary (@closed) selectedBoundary j) :=
  SignatureNativeCheckedTorusMarkedRoofChains.map site n roofs steps host converts boundary (@closed) selectedBoundary edge

private theorem proper_comp {i j k : (ranked.{u} n).Node} (first : (ranked.{u} n).Edge i j)
    (next : (ranked.{u} n).Edge j k) :
    proper site n roofs steps host converts boundary (@closed) selectedBoundary ((ranked.{u} n).compose first next) =
      (recorded site host converts).thenDo
        (proper site n roofs steps host converts boundary (@closed) selectedBoundary first)
        (proper site n roofs steps host converts boundary (@closed) selectedBoundary next) :=
  SignatureNativeCheckedTorusMarkedRoofChains.map_comp site n roofs steps host converts boundary (@closed) selectedBoundary first next

/-- The normalized actual roof chain is a functor into the native checked-recorded
    category, with strict composition and identities. -/
def selected : Functor (ordinal.{u} n) (recorded site host converts) :=
  @SignatureNativeCheckedTorusOrdinalFunctor.extend.{u,u+1,u+1} n (recorded site host converts)
    (vertex site n roofs steps host converts boundary (@closed) selectedBoundary)
    (no_implicit_lambda% fun {i j} edge =>
      proper site n roofs steps host converts boundary (@closed) selectedBoundary (i := i) (j := j) edge)
    (no_implicit_lambda% fun {i j k} first next =>
      proper_comp site n roofs steps host converts boundary (@closed) selectedBoundary
        (i := i) (j := j) (k := k) first next)

/-- On every proper ordinal arrow the functor uses the whole checked map
    constructed by relative rank selection. -/
theorem selected_map {i j : (ranked.{u} n).Node} (edge : (ranked.{u} n).Edge i j) :
    (selected site n roofs steps host converts boundary (@closed) selectedBoundary).map ((ranked.{u} n).arrow edge) =
      proper site n roofs steps host converts boundary (@closed) selectedBoundary edge :=
  @SignatureNativeCheckedTorusOrdinalFunctor.map_proper.{u,u+1,u+1} n (recorded site host converts)
    (vertex site n roofs steps host converts boundary (@closed) selectedBoundary)
    (no_implicit_lambda% fun {i j} edge =>
      proper site n roofs steps host converts boundary (@closed) selectedBoundary (i := i) (j := j) edge)
    (no_implicit_lambda% fun {i j k} first next =>
      proper_comp site n roofs steps host converts boundary (@closed) selectedBoundary
        (i := i) (j := j) (k := k) first next) i j edge


private def prefixFunctor : Functor (recorded site host converts) (installed site host converts).models where
  obj X := X.old
  map f := f.old
  map_id _ := rfl
  map_comp _ _ := rfl

private abbrev originalPrefix := (roofs.comp (apexFunctor (@Marks K P site.input Globular.{u}) X Y)).comp
  (forgetPrefix site host converts globularWedge.{u})

/-- Reading only the prefix of the selected native diagram recovers the
    original strict apex diagram, including the diagonal arrows. -/
theorem prefix_reads :
    (selected site n roofs steps host converts boundary (@closed) selectedBoundary).comp
        (prefixFunctor site host converts) = originalPrefix site n roofs host converts :=
  @SignatureNativeCheckedTorusOrdinalFunctor.read n (recorded site host converts)
    (vertex site n roofs steps host converts boundary (@closed) selectedBoundary)
    (no_implicit_lambda% fun {i j} edge =>
      proper site n roofs steps host converts boundary (@closed) selectedBoundary (i := i) (j := j) edge)
    (no_implicit_lambda% fun {i j k} first next =>
      proper_comp site n roofs steps host converts boundary (@closed) selectedBoundary
        (i := i) (j := j) (k := k) first next)
    (installed site host converts).models (prefixFunctor site host converts) (originalPrefix site n roofs host converts)
    (fun _ => rfl) (no_implicit_lambda% fun {_ _} _ => HEq.rfl)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusMarkedRoofChainFunctor

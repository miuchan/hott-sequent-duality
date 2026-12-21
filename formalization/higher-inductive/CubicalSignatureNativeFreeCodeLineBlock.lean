import CubicalSignatureNativeMixedTelescopeInitiality
import CubicalSignatureNativeExternalSortRestriction
import CubicalSignatureNativeAutomaticPointQueries

namespace NatCubical.Glue.Sections.SignatureNativeFreeCodeLineBlock

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawSignature checkSignature)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeDerivation (CodeDerivation)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow category forget)
open SignatureNativePrefixCodeLineEmptyRoofInitiality (EmptyEnds emptyModel emptyWhole_model emptyArrow emptyArrow_ext marked_toEmpty)
open SignatureNativePrefixCodeMeaningSubstitution (freshSite freshUniverse freshUniverse_endpoint retainUniverse retainUniverse_endpoint)
open SignatureNativeRawRoofInitiality (Step sortStep)
open SignatureNativeMixedTelescopeInitiality (lineSignature lineTape lineCompilation lineCompiles)
open SignatureNativeCheckedMixedTelescope (lineEnds)
open SignatureNativePrefixRestrictions (ofTelescope)
open SignatureNativeExternalSortRestriction (FreeRestriction)
open SignatureNativeMixedCodeLineEvaluated (Endpoints adjoin)
open SignatureNativeRawTapeCompiler (Head Tape Result compile readHead)
open SignatureNativeAutomaticPointQueries (native)
open SignatureNativeRawMemberSlotIdentityCompiler (State)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureMemberConversionReplay (ConversionReplay)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open CertifiedRoofEndpointChange (StrictAdjunction)

universe u

noncomputable section

variable {B : Context.{u}} {A P : Prefix B}
variable {S : Shape P.paths} (ends : Bool → Endpoint S)
variable {E : Endpoints P ends}
variable (prior : Step A P)
variable (empty : ∀ X, EmptyEnds ends (prior.free.obj X))

/-- Extend the whole varying prefix first. If both endpoint families
    on its free object are empty, the old hom and both actual signed
    endpoint restrictions determine the unique empty whole line. -/
def free : Functor A.models (category ends) where
  obj X := emptyModel ends (prior.free.obj X) (empty X)
  map {X _} f := emptyArrow ends (emptyWhole_model ends _ (empty X)) (prior.free.map f)
  map_id X := emptyArrow_ext ends (emptyWhole_model ends _ (empty X)) (prior.free.map_id X)
  map_comp {X _ _} f g := emptyArrow_ext ends (emptyWhole_model ends _ (empty X)) (prior.free.map_comp f g)

def restriction : Functor (category ends) A.models :=
  (forget ends).comp prior.forget

/-- This is an adjunction over the original earlier models. In
    particular, the two endpoints on a target are not fixed in
    advance to the endpoints chosen on its free source. -/
def adjunction : StrictAdjunction (free ends prior empty) (restriction ends prior) where
  raise f := prior.adjunction.raise f.native.old
  lower {X _} f := emptyArrow ends (emptyWhole_model ends _ (empty X)) (prior.adjunction.lower f)
  lower_raise {X _} f := emptyArrow_ext ends (emptyWhole_model ends _ (empty X)) (prior.adjunction.lower_raise f.native.old)
  raise_lower f := prior.adjunction.raise_lower f
  pre {X _ _} f g := emptyArrow_ext ends (emptyWhole_model ends _ (empty X)) (prior.adjunction.pre f g)
  post {X _ _} f g := emptyArrow_ext ends (emptyWhole_model ends _ (empty X)) (prior.adjunction.post f g.native.old)

/-- Both functors preserve the actual marks. The whole matching
    target of the free map is empty, so its new uniform lift is exact. -/
def step (checked : Endpoints P ends) : Step A (adjoin P checked) where
  free := free ends prior empty
  forget := restriction ends prior
  adjunction := adjunction ends prior empty
  marked {_ Y} f mark := marked_toEmpty P ends ((free ends prior empty).map f)
    (emptyWhole_model ends (prior.free.obj Y) (empty Y)) (prior.marked f mark)
  forgetMarked f mark := prior.forgetMarked f.native.old mark.1

section ActualTape

variable {scope : Scope.{u}} (site : Site A.paths scope) (host : Host.{u})

private abbrev middle := A.adjoinUniverse site.input
private abbrev beforeLine := (middle site).adjoinUniverse (freshSite site).input
private abbrev lower := CodeDerivation.fresh (host := host) (P := middle site) (freshSite site)
private abbrev upper := (CodeDerivation.fresh (host := host) (P := A) site).retainUniverse
private abbrev chosenEnds :=
  lineEnds (old := beforeLine site) (site := freshSite (freshSite site))
    (lower site host).evaluate (upper site host).evaluate
private abbrev checkedLine := SignatureNativePrefixCodeLineKanRealignment.checkedLine
  (lower site host) (upper site host) PUnit.unit PUnit.unit PUnit.unit PUnit.unit True.intro True.intro

private def pairStep : Step A (beforeLine site) :=
  let first := sortStep site.input
  let next := sortStep (freshSite site).input
  ⟨⟨first.free.comp next.free, next.forget.comp first.forget,
      first.adjunction.compose next.adjunction, fun f mark => next.marked _ (first.marked f mark)⟩,
    fun f mark => first.forgetMarked _ (next.forgetMarked f mark)⟩

private theorem freeEndsEmpty (X : A.models.Obj) :
    EmptyEnds (chosenEnds site host) ((pairStep site).free.obj X) := by
  intro side rank value
  cases side
  · change ((freshUniverse host (freshSite site)).endpoint.family _).family.total.At rank at value
    rw [freshUniverse_endpoint] at value
    exact value.2.elim
  · change ((retainUniverse (freshUniverse host site)).endpoint.family _).family.total.At rank at value
    rw [retainUniverse_endpoint] at value
    change ((freshUniverse host site).endpoint.family _).family.total.At rank at value
    rw [freshUniverse_endpoint] at value
    exact value.2.elim

/-- The code line is the one in the actual replayed three-head compiler
    tape. Its free extension is relative to any earlier model at the
    original lexical site. -/
def lineStep : Step A (lineCompilation site host).finalPrefix :=
  step (chosenEnds site host) (pairStep site) (freeEndsEmpty site host) (checkedLine site host)

/-- The right adjoint is the actual prefix projection of the installed
    telescope, including the original named code line. -/
def lineFreeRestriction : FreeRestriction (lineTape site host).models where
  extend := (lineStep site host).free
  adjunction := (lineStep site host).adjunction
  extendMarked {_ _} {f} := (lineStep site host).marked f
  restrictMarked {_ _} {f} := (lineStep site host).forgetMarked f

/-- In all nerve degrees the original earlier roofs present the maps
    from the free native line block into any actual extended model. -/
def lineRoofEquivalence (X : A.models.Obj) (Y : (lineCompilation site host).finalPrefix.models.Obj) :=
  (lineFreeRestriction site host).roofEquivalence X Y

private abbrev firstHead : Head host site .typeUniverse := .universe
private abbrev secondHead : Head host (firstHead site host).bound .typeUniverse := .universe
private abbrev identityHead :
    Head host (secondHead site host).bound (.codeIdentity (.variable 0) (.variable 1)) :=
  .codeLine ⟨lower site host, upper site host, checkedLine site host⟩

variable {Allowed : ∀ {next old : Context.{u}}, Map next old → Prop}
variable (converts : ConversionReplay host.identity host.identity) (external : Kernel host host Allowed)
variable (applications : ApplicationReads host host Allowed) (identity : ∀ base : Context.{u}, Allowed (Map.identityMap base))

local notation "Driver" => native (B := B) converts external applications identity

/-- The default unannotated resolver reads the two newly installed
    lexical slots, independently of the earlier compiler state. -/
theorem selects_line (state : State host site) :
    readHead Driver ((Driver).advance ((Driver).advance state (firstHead site host)) (secondHead site host))
      (.codeIdentity (.variable 0) (.variable 1)) = some (identityHead site host) := by
  rcases state with ⟨codes, members, certificates, externalCodes, positiveCodes, universes, decoded, paths⟩
  cases certificates <;> rfl

def nativeResult (state : State host site) : Result Driver site lineSignature :=
  ⟨_, _, _, lineTape site host, (lineTape site host).finalState Driver state⟩

/-- Compilation of this raw block uses the ordinary driver with its
    actual state transitions. Both fresh universes and the original
    identity declaration are retained. -/
theorem compile_block (state : State host site) :
    compile Driver site state lineSignature = some (nativeResult site host converts external applications identity state) :=
  (lineTape site host).compile_replays Driver state
    ⟨rfl, rfl, selects_line site host converts external applications identity state, True.intro⟩

end ActualTape
end
end NatCubical.Glue.Sections.SignatureNativeFreeCodeLineBlock

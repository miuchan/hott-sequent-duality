import CubicalSignatureNativeFreeRestrictionAppend
import CubicalSignatureNativeCheckedPointedUniverse

namespace NatCubical.Glue.Sections.SignatureNativePointedUniverseFreeTape

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawSignature RawType)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCheckedPointedUniverse (freshTree declaration boundary installed finish)
open SignatureNativeRawTapeCompiler (Head Tape Result compile compile_after_head readHead)
open SignatureNativeRawMemberSlotIdentityCompiler (State)
open SignatureNativeAutomaticPointQueries (native)
open SignatureNativeExternalSortRestriction (FreeRestriction)
open SignatureNativeIntrinsicTapeCoverage (StateReady)
open SignatureNativePrefixUniverseSource (bind)
open SignatureNativePrefixUniverseShapes (weaken)
open SignatureNativeMixedCodeLineEvaluated (declared declared_paths)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeMeaningSubstitution (freshUniverse_endpoint freshUniverse_paths)
open SignatureNativePrefixCodeLineEndpointPaths (ExactPaths)
open SignatureNativePrefixGuardedEndpoints (Rule category forget)
open SignatureNativePrefixEndpointTotals (ofExact)
open SignatureNativePrefixBoundarySystems (empty)
open SignatureNativePrefixUniverseModels (matchingMap matchingTarget)
open SignatureNativePointedRoofs (unitFamily)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)
open BrownDenominators (UniformFillers)
open CertifiedRoofEndpointChange (StrictAdjunction)
open RoofLocalization (Functor)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} (site : Site P.paths scope)

abbrev sort : Head host site .typeUniverse := .universe

abbrev point : Head host (sort (host := host) site).bound (.decode (.variable 0)) :=
  .represented ⟨freshTree site host, PUnit.unit, boundary site host, declaration site host⟩

/-- The original two declarations are retained as one free block. -/
def written : RawSignature := [.typeUniverse, .decode (.variable 0)]

def tape : Tape host site written (finish site host) :=
  .cons (sort site) (.cons (point site) (.nil _))

private def unitMatchingIso {X Y : P.models.Obj}
    (arrow : SignatureNativePrefixUniverseModels.Arrow
      (⟨X, unitFamily (site.input.space X)⟩ : SignatureNativePrefixUniverseModels.Model site.input)
      ⟨Y, unitFamily (site.input.space Y)⟩) :
    Iso (unitFamily (site.input.space X)).family.total (matchingTarget arrow) where
  forward := matchingMap arrow
  backward := ⟨fun point => ⟨point.val.2, PUnit.unit⟩, fun _ _ => rfl⟩
  backward_forward _ := Sigma.ext rfl (heq_of_eq (Subsingleton.elim (α := PUnit.{u+1}) _ _))
  forward_backward point := Subtype.ext (Prod.ext
    (Sigma.ext ((arrow.value.over _).trans point.property) (heq_of_eq (Subsingleton.elim (α := PUnit.{u+1}) _ _))) rfl)

private def unitMatching {X Y : P.models.Obj}
    (arrow : SignatureNativePrefixUniverseModels.Arrow
      (⟨X, unitFamily (site.input.space X)⟩ : SignatureNativePrefixUniverseModels.Model site.input)
      ⟨Y, unitFamily (site.input.space Y)⟩) :
    UniformFillers (over := matchingMap arrow) Cofibrations.original :=
  let iso := unitMatchingIso site arrow
  UniformFillers.retract (larger := Map.identityMap (matchingTarget arrow))
    ⟨iso.forward, iso.backward, Map.identityMap _, Map.identityMap _, fun _ => rfl, iso.forward_backward,
      iso.backward_forward, fun _ => rfl⟩ (UniformFillers.identity _ Cofibrations.original)

private def pointRule {entry : Endpoint (weaken site.input site.input)} (exact : ExactPaths entry) :
    Rule entry (ofExact entry exact) where
  profile := scope.base
  input := weaken site.input site.input
  parameter := (bind site).parameter
  face := empty scope.base
  result := Morphism.id _
  boundary := {
    map _ := ⟨fun point => (Extent.empty_elim point.property).elim, fun point _ => (Extent.empty_elim point.property).elim⟩
    natural _ := Map.equal_of_apply_eq fun point => (Extent.empty_elim point.property).elim
    preserves _ := Map.equal_of_apply_eq fun point => (Extent.empty_elim point.property).elim }
  describes := Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun point => (Extent.empty_elim point.property).elim)

private theorem exact_unique {entry : Endpoint (weaken site.input site.input)} (first next : ExactPaths entry) :
    first = next := by
  cases first
  cases next
  rfl

private structure BlockAdjunction {entry : Endpoint (weaken site.input site.input)} (exact : ExactPaths entry) where
  extend : Functor P.models (category (pointRule site exact))
  adjunction : StrictAdjunction extend
    ((forget (pointRule site exact)).comp (SignatureNativePrefixUniverseModels.forget site.input))
  marked : ∀ {X Y : P.models.Obj} {f : P.models.Hom X Y}, P.Marked f →
    (P.adjoinUniverse site.input).Marked (extend.map f).old

private def freePoint {entry : Endpoint (weaken site.input site.input)}
    (reads : entry = declared P site.input) (chosen : ExactPaths entry) : BlockAdjunction site chosen := by
  subst entry
  have exact : chosen = declared_paths P site.input := exact_unique site _ _
  subst chosen
  let profile := (bind site).parameter
  let extend := SignatureNativePrefixPointedUniverseFree.Profile.free P site.input profile
  exact ⟨extend, SignatureNativePrefixPointedUniverseFree.Profile.adjunction P site.input profile,
    fun mark => ⟨mark, ⟨unitMatching site (extend.map _).old⟩⟩⟩

/-- The native free functor for the original block changes the newly chosen
universe to the unit family containing the point. Its right adjoint is the
literal restriction of both installed declarations to their common prefix. -/
def free : FreeRestriction (tape (host := host) site).models :=
  let adj := freePoint site (freshUniverse_endpoint host site) (freshUniverse_paths host site)
  ⟨adj.extend, adj.adjunction, adj.marked, fun mark => mark.1⟩

/-- At an inhabited argument, the freshly declared point cannot retain the
empty display chosen by freeing the universe alone. The relative free
statement belongs to the two-declaration block. -/
theorem empty_universe_cannot_extend (source : P.models.Obj) {d : Nat} (probe : (site.input.space source).At d) :
    ¬ ∃ model : (installed site host).models.Obj,
      model.old = SignatureNativePrefixUniverseInitiality.freeAt site.input source := by
  rintro ⟨⟨old, value, _, _⟩, reads⟩
  change old = SignatureNativePrefixUniverseInitiality.freeAt site.input source at reads
  subst old
  have chosen := congrArg (fun entry => entry.family (SignatureNativePrefixUniverseInitiality.freeAt site.input source))
    (freshUniverse_endpoint host site)
  let impossible := (congrArg (fun family : Fibrant.{u+1,u} (site.input.space source) => family.family.total.At d)
    chosen) ▸ value.apply probe
  exact impossible.2.elim

variable {Allowed : ∀ {next old : Context.{u}}, Map next old → Prop}
variable (converts : ConversionReplay host.identity host.identity) (external : Kernel host host Allowed)
variable (applications : ApplicationReads host host Allowed) (identity : ∀ base : Context.{u}, Allowed (Map.identityMap base))

local notation "Driver" => native (B := B) converts external applications identity

/-- The default unannotated resolver selects exactly the fresh code and
declares its written point, even with an arbitrary earlier state. -/
theorem selects_point (state : State host site) :
    readHead Driver ((Driver).advance state (sort site)) (.decode (.variable 0)) = some (point site) := rfl

def result (state : State host site) : Result Driver site written :=
  ⟨_, _, _, tape site, (Driver).advance ((Driver).advance state (sort site)) (point site)⟩

theorem compile_block (state : State host site) :
    compile Driver site state written = some (result site converts external applications identity state) := by
  unfold written
  rw [compile_after_head Driver state (head := sort site) rfl,
    compile_after_head Driver _ (selects_point site converts external applications identity state)]
  rfl

/-- The compiled point block includes its freely extended marked model
category and can be concatenated with another actual free compilation. -/
def compiled (state : State host site) : FreeRestriction.Compiled Driver state written :=
  ⟨result site converts external applications identity state, compile_block site converts external applications identity state, free site⟩

theorem compiled_ready (state : State host site) (ready : StateReady state) :
    StateReady (compiled site converts external applications identity state).result.state :=
  StateReady.advance converts external applications identity _
    (StateReady.advance converts external applications identity state ready (head := sort site) rfl)
    (selects_point site converts external applications identity state)

end
end NatCubical.Glue.Sections.SignatureNativePointedUniverseFreeTape

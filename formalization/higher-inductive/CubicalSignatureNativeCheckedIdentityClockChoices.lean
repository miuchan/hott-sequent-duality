import CubicalSignatureNativeCheckedExternalClockChoices
import CubicalSignatureNativeMemberIdentityCartesian
import CubicalSignatureNativeDiagonalCarrierClock

namespace NatCubical.Glue.Sections.SignatureNativeCheckedIdentityClockChoices

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism projection totals)
open SignatureNativePrefixArityLimits (lift constantMorphism)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead binder sourceType ends typed prior proofAtSite sourceLine
  reads_source_line chart_reads_parameter decoded_agrees)
open SignatureNativePrefixIdentityInputs (identityArity prescribed observed line)
open SignatureNativeMemberIdentityCartesian (ambient rawLift)
open SignatureNativeCheckedOpeningCartesian (Cartesian ofArityLift)
open SignatureNativeCheckedExternalClockChoices
  (boundary_iff nativeChoices nativeChoices_reads nativeUniform nativeChoiceUniform nativeContracted parameterMap)
open SignatureNativeCheckedClockChoiceTelescope (Kind)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativeClockChoiceCoherence (boundaryFace space)
open SignatureNativeClockGraphPrescription (cofibrations)
open SignatureNativePiClockComparison (GraphArguments SignedChoiceAgreement)
open SignatureNativeThinIndexClockSections (signedMap signed_base_read)
open SignatureNativeCheckedClockChoiceReindex (reindexedOrdinary reindexedSigned reindexedGraph reindexedSignedAgreement)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open CubicalMaps (Iso)
open BrownDenominators (UniformFillers)
open BrownMappingPaths (endpoint)
open DependentProduct (ArgumentSection matchingArgument)

universe u x y
noncomputable section
set_option maxHeartbeats 1500000

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {scope : Scope.{u}} {site : Site P scope} {host : Host.{u}} {written first last : RawTerm}
  (read : CodeRead host site written)
  (a : SignatureNativePrefixSourceIdentity.Endpoint read first) (b : SignatureNativePrefixSourceIdentity.Endpoint read last)

abbrev opened := binder read a b

abbrev older : Morphism (opened read a b).input site.input :=
  prior read a b

private theorem endpoints_fit (side : Bool) :
    (ends read a b side).thenMap (projection P) = read.index :=
  Morphism.ext (funext fun Z => typed read a b Z side)

theorem lexical_old (Z : C.Obj) :
    ((opened read a b).chart Z).thenMap (Russell.decodeFibrant (sourceType read a b).name).family.projection =
      ((older read a b).map Z).thenMap (site.chart Z) :=
  chart_reads_parameter read a b Z


private abbrev decoder := Russell.decodeFibrant (sourceType read a b).name

private def familyCast {A : Context.{u}} {F G : Fibrant.{u+1,u} A} (same : F = G) :
    Map F.family.total G.family.total :=
  same ▸ Map.identityMap _

private theorem familyCast_parameter {A : Context.{u}} {F G : Fibrant.{u+1,u} A} (same : F = G)
    {d : Nat} (point : F.family.total.At d) :
    G.family.projection.apply ((familyCast same).apply point) = F.family.projection.apply point := by
  cases same
  rfl

private def familyCastIso {A : Context.{u}} {F G : Fibrant.{u+1,u} A} (same : F = G) :
    Iso F.family.total G.family.total where
  forward := familyCast same
  backward := familyCast same.symm
  backward_forward point := by cases same; rfl
  forward_backward point := by cases same; rfl

private def localLexicalIso (Z : C.Obj) :
    Iso ((opened read a b).input.space Z) (((decoder read a b).reindex (site.chart Z)).family.total) :=
  let selected := SignatureNativePrefixIdentityDisplays.literalIso Z read.index (ends read a b) (typed read a b Z)
  let lexical := familyCastIso (decoded_agrees read a b Z).symm
  { forward := selected.forward.thenMap lexical.forward
    backward := lexical.backward.thenMap selected.backward
    backward_forward point :=
      (congrArg selected.backward.apply (lexical.backward_forward (selected.forward.apply point))).trans
        (selected.backward_forward point)
    forward_backward point :=
      (congrArg lexical.forward.apply (selected.forward_backward (lexical.backward.apply point))).trans
        (lexical.forward_backward point) }

private theorem localLexicalParameter (Z : C.Obj) {d : Nat} (point : ((opened read a b).input.space Z).At d) :
    (((decoder read a b).reindex (site.chart Z)).family.projection).apply
      ((localLexicalIso read a b Z).forward.apply point) = ((older read a b).map Z).apply point :=
  (familyCast_parameter (decoded_agrees read a b Z).symm
    ((SignatureNativePrefixIdentityDisplays.literalIso Z read.index (ends read a b) (typed read a b Z)).forward.apply point)).trans
    (congrArg (fun map => map.apply point)
      (SignatureNativePrefixIdentityDisplays.reads_projection Z read.index (ends read a b) (typed read a b Z)))

private def localLexicalMap (Z : C.Obj) :
    FamilyMap ((older read a b).map Z) (((decoder read a b).reindex (site.chart Z)).family.projection)
      (Map.identityMap (site.input.space Z)) :=
  ⟨(localLexicalIso read a b Z).forward, localLexicalParameter read a b Z⟩

private def localLexicalLift (Z : C.Obj) : (localLexicalMap read a b Z).Lift where
  lift _ value _ := (localLexicalIso read a b Z).backward.apply value
  lift_parameter _ value fits :=
    (localLexicalParameter read a b Z ((localLexicalIso read a b Z).backward.apply value)).symm.trans
      ((congrArg (((decoder read a b).reindex (site.chart Z)).family.projection).apply
        ((localLexicalIso read a b Z).forward_backward value)).trans fits)
  lift_value _ value _ := (localLexicalIso read a b Z).forward_backward value
  ext _ same := Function.LeftInverse.injective (localLexicalIso read a b Z).backward_forward same

/-- The original lexical chart with its earlier parameter is the
    actual map of displayed selected proofs at each native model. -/
def lexicalFamily (Z : C.Obj) :
    FamilyMap ((older read a b).map Z) (decoder read a b).family.projection (site.chart Z) :=
  ⟨(opened read a b).chart Z, fun point => congrArg (fun map => map.apply point) (lexical_old read a b Z)⟩

/-- The scope of the actual bound proof is Cartesian over the
    original lexical decoder at both endpoint models and at the apex. -/
def lexicalLift (Z : C.Obj) : (lexicalFamily read a b Z).Lift :=
  (localLexicalLift read a b Z).thenLift ((decoder read a b).family.reindexLift (site.chart Z))

/-- Both ends are the actual selected source endpoints, and the
    lexical proof reads the entire relative native line. -/
theorem lexical_whole (Z : C.Obj) :
    (proofAtSite read a b Z).thenMap (sourceLine read a b Z) =
      (line (projection P) read.index (ends read a b)).map Z :=
  reads_source_line read a b Z

/-- Reading either actual end of the lexical proof recovers the
    original selected member at the older parameter. -/
theorem lexical_signed (Z : C.Obj) (side : Bool) :
    ((proofAtSite read a b Z).thenMap (sourceLine read a b Z)).thenMap (endpoint _ side) =
      ((older read a b).map Z).thenMap ((ends read a b side).map Z) :=
  (congrArg (fun map => map.thenMap (endpoint _ side)) (lexical_whole read a b Z)).trans
    (Map.equal_of_apply_eq fun point =>
      (SignatureNativePrefixIdentityInputs.read (projection P) read.index (ends read a b) point).endpoint side)

/-- Lifting the whole named proof in the ambient carrier makes the
    actual checked identity projection Cartesian. Both written
    endpoints are retained by the relative proof lift. -/
def identityCartesian {X Y : C.Obj} (f : C.Hom X Y) (liftCarrier : (ambient (projection P) f).Lift) :
    Cartesian f (older read a b) :=
  ofArityLift f (older read a b)
    (rawLift (projection P) read.index (ends read a b) (endpoints_fit read a b) f liftCarrier)

section Reflexive

/-- At equal checked endpoints, choose the actual constant native
    proof after retaining the original lexical parameter. -/
def diagonal : Morphism site.input (opened read a a).input :=
  lift (prescribed read.index (ends read a a)) (observed (projection P))
    (Morphism.id site.input) (a.value.thenMap (constantMorphism (totals P))) fun Z => by
      apply Map.equal_of_apply_eq
      intro d point
      funext part
      cases part with
      | endpoint side =>
        cases side
        · exact (restrict_weaken_close ((totals P).space Z) ((a.value.map Z).apply point) false).symm
        · exact (restrict_weaken_close ((totals P).space Z) ((a.value.map Z).apply point) true).symm
      | index =>
        exact (congrArg (fun named => ((SignatureNativePrefixExpressions.indices P).space Z).restrict named CubeSub.weaken)
          (congrArg (fun map => map.apply point) (a.typed Z))).symm.trans
          (((projection P).map Z).natural ((a.value.map Z).apply point) CubeSub.weaken)

theorem diagonal_old : (diagonal read a).thenMap (older read a a) = Morphism.id site.input :=
  Morphism.ext (funext fun _ => rfl)

theorem diagonal_whole : (diagonal read a).thenMap (line (projection P) read.index (ends read a a)) =
    a.value.thenMap (constantMorphism (totals P)) :=
  Morphism.ext (funext fun _ => rfl)

/-- The actual lexical diagonal keeps the original earlier context. -/
theorem diagonal_chart_old (Z : C.Obj) :
    (((diagonal read a).map Z).thenMap ((opened read a a).chart Z)).thenMap
      (Russell.decodeFibrant (sourceType read a a).name).family.projection = site.chart Z :=
  (congrArg ((diagonal read a).map Z).thenMap (lexical_old read a a Z)).trans
    (congrArg (fun morphism : Morphism site.input site.input => (morphism.map Z).thenMap (site.chart Z))
      (diagonal_old read a))

/-- The proof in the lexical decoder at the actual diagonal names
    precisely the weakened chosen member in every degree. -/
theorem diagonal_chart_proof (Z : C.Obj) :
    (((diagonal read a).map Z).thenMap (proofAtSite read a a Z)).thenMap (sourceLine read a a Z) =
      (a.value.thenMap (constantMorphism (totals P))).map Z :=
  (congrArg ((diagonal read a).map Z).thenMap (lexical_whole read a a Z)).trans
    (congrArg (fun morphism => morphism.map Z) (diagonal_whole read a))

end Reflexive

section Clock

variable (entry : SignatureNativePrefixCodeLineModels.Endpoint site.input) (motion : Motions entry)
  {X Y : C.Obj} (f : C.Hom X Y)

abbrev pulled := reindex entry (older read a b)

abbrev pulledMotion := reindexMotions entry (older read a b) motion

private abbrev originalMatching := Kind.matching f entry motion .clock

private abbrev localMatching := Kind.matching f (pulled read a b entry) (pulledMotion read a b entry motion) .clock

private abbrev comparison := Kind.chart f entry motion (older read a b) .clock

abbrev OldClass := cofibrations (V := entry.family Y) (site.input.motion f) (site.input.motion_graph f)

abbrev NewClass :=
  cofibrations (V := (pulled read a b entry).family Y) ((opened read a b).input.motion f) ((opened read a b).input.motion_graph f)

variable (liftGraph : (ambient (projection P) (P f).graph).Lift)

include liftGraph in
/-- For the actual checked relative identity binder, the signs and
    stationary graph are exactly the original boundary at the
    projected request. -/
theorem identityBoundary {d : Nat} (point : (Kind.Request .clock f (pulled read a b entry)).At d) :
    (boundaryFace (V := (pulled read a b entry).family Y)
      ((opened read a b).input.motion f) ((opened read a b).input.motion_graph f)).Holds point ↔
    (boundaryFace (V := entry.family Y) (site.input.motion f) (site.input.motion_graph f)).Holds
      ((comparison read a b entry motion f).request.apply point) :=
  boundary_iff entry motion (older read a b) f point (identityCartesian read a b (P f).graph liftGraph)

variable (anchor : ArgumentSection (originalMatching entry motion f))

/-- Transport the entire prescribed clock-choice space to the
    actually checked scope with a new bound proof. -/
def identityChoices :=
  nativeChoices entry motion (older read a b) f (identityCartesian read a b (P f).graph liftGraph) anchor

theorem identityChoices_reads {rank : Nat}
    (chosen : (space (site.input.motion f) (motion.value f) (motion.projects f) (site.input.motion_graph f) anchor).At rank) :
    ((identityChoices read a b entry motion f liftGraph anchor).apply chosen).cube.thenMap
      (comparison read a b entry motion f).member.value =
    (parameterMap (comparison read a b entry motion f) rank).thenMap chosen.cube :=
  nativeChoices_reads entry motion (older read a b) f (identityCartesian read a b (P f).graph liftGraph) anchor chosen


/-- Retain the actual ordinary choice and its stationary graph equation
    under the checked identity binder. -/
theorem identityGraph (ordinary : ArgumentSection (entry.change f))
    (agrees : GraphArguments (site.input.motion f) (motion.value f) (motion.projects f)
      (entry.change (P f).graph) (entry.change f) anchor ordinary) :
    GraphArguments ((opened read a b).input.motion f) ((pulledMotion read a b entry motion).value f)
      ((pulledMotion read a b entry motion).projects f) ((pulled read a b entry).change (P f).graph)
      ((pulled read a b entry).change f) (Kind.transport f entry motion (older read a b) .clock anchor)
      (reindexedOrdinary entry (older read a b) f ordinary) :=
  reindexedGraph entry motion (older read a b) f ordinary anchor agrees

/-- At either literal face, both the source prescription and its
    equality to the restricted clock choice are retained. -/
theorem identitySigned (side : Bool) (signed : ArgumentSection (signedMap entry f side))
    (agrees : SignedChoiceAgreement (site.input.motion f) (motion.value f) (motion.projects f)
      side (signedMap entry f side) (signed_base_read (S := site.input) f side) anchor signed) :
    SignedChoiceAgreement ((opened read a b).input.motion f) ((pulledMotion read a b entry motion).value f)
      ((pulledMotion read a b entry motion).projects f) side (signedMap (pulled read a b entry) f side)
      (signed_base_read (S := (opened read a b).input) f side)
      (Kind.transport f entry motion (older read a b) .clock anchor) (reindexedSigned entry (older read a b) f side signed) :=
  reindexedSignedAgreement entry motion (older read a b) f anchor side signed agrees

variable (uniform : UniformFillers (over := matchingArgument (originalMatching entry motion f)) (OldClass entry f))

def identityUniform : UniformFillers (over := matchingArgument (localMatching read a b entry motion f))
    (NewClass read a b entry f) :=
  nativeUniform entry motion (older read a b) f (identityCartesian read a b (P f).graph liftGraph) uniform

def identityChoiceUniform :=
  nativeChoiceUniform entry motion (older read a b) f (identityCartesian read a b (P f).graph liftGraph) anchor uniform

def identityContracted :=
  nativeContracted entry motion (older read a b) f (identityCartesian read a b (P f).graph liftGraph) anchor uniform

end Clock

section DiagonalPrefix

open SignatureNativeDiagonalCarrierClock (prefixModel)

/-- In the concrete varying-index diagonal prefix, the raw carrier
    projections are identity maps, so every old arrow supplies its
    Cartesian lift directly. -/
def diagonalCarrierLift (base : Context.{u}) {U V : (prefixModel base).models.Obj}
    (g : (prefixModel base).models.Hom U V) :
    (ambient (projection (prefixModel base).paths) g).Lift where
  lift parameter _ _ := parameter
  lift_parameter _ _ _ := rfl
  lift_value _ _ fits := fits.symm
  ext parameter _ := parameter

variable {base : Context.{u}} {Γ : Scope.{u}} {caller : Site (prefixModel base).paths Γ}
  {checker : Host.{u}} {domain lower upper : RawTerm}
  (selected : CodeRead checker caller domain)
  (low : SignatureNativePrefixSourceIdentity.Endpoint selected lower)
  (high : SignatureNativePrefixSourceIdentity.Endpoint selected upper)
  (family : SignatureNativePrefixCodeLineModels.Endpoint caller.input) (moves : Motions family)
  {U V : (prefixModel base).models.Obj} (g : (prefixModel base).models.Hom U V)

/-- This actual varying-index native prefix compares all cubical
    choices without any extra graph-lift premise. -/
def diagonalPrefixChoices (chosen : ArgumentSection (originalMatching family moves g)) :=
  identityChoices selected low high family moves g (diagonalCarrierLift base ((prefixModel base).paths g).graph) chosen

/-- The strong identity projection holds for every earlier arrow in
    the diagonal prefix, even when its index paths are nonstationary. -/
def diagonalPrefixCartesian :
    Cartesian g (older selected low high) :=
  identityCartesian selected low high g (diagonalCarrierLift base g)

def diagonalPrefixContracted (chosen : ArgumentSection (originalMatching family moves g))
    (uniform : UniformFillers (over := matchingArgument (originalMatching family moves g)) (OldClass family g)) :=
  identityContracted selected low high family moves g (diagonalCarrierLift base ((prefixModel base).paths g).graph) chosen uniform

end DiagonalPrefix

end
end NatCubical.Glue.Sections.SignatureNativeCheckedIdentityClockChoices

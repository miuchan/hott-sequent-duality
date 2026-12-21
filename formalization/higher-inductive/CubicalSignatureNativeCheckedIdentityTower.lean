import CubicalSignatureNativeMemberIdentityCartesian
import CubicalSignatureNativePrefixCartesianEndpoints

namespace NatCubical.Glue.Sections.SignatureNativeCheckedIdentityTower

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixMemberIdentitySemantics (SelectedMember evaluatedIdentity meaning meaning_endpoint members)
open SignatureNativeMemberIdentityCartesian (checkedLift)
open SignatureNativeDependentProofGraphTargets
  (identityMotion admissible graphArrow graphArrow_marked_iff graphArrow_payload original originalArrow read payloadIso
    identityArity identityWhole identityWhole_end)
open SignatureNativeIndexedMemberProofGraph (decode)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (endpoint)
open SignatureNativePrefixCartesianEndpoints (reindexedLift)

universe u v w

noncomputable section
set_option maxHeartbeats 1200000

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}}

/-- A stage retains the written code, its actual checked meaning in
    the selected lexical site, and the motion of its decoded family. -/
structure Stage (P : Prefix B) (host : Host.{u}) where
  scope : Scope.{u}
  site : Site P.paths scope
  written : RawTerm
  meaning : Meaning host site written
  motion : Motions meaning.endpoint

namespace Stage

variable (stage : Stage P host)

abbrev endpoint := stage.meaning.endpoint

/-- The next written identity is checked using the two actual members
    of the preceding stage. Its motion comes from the relative proof
    display, including both original endpoint sections. -/
def memberIdentity {first last : RawTerm}
    (left : SelectedMember stage.meaning stage.motion first)
    (right : SelectedMember stage.meaning stage.motion last) : Stage P host :=
  ⟨stage.scope, stage.site, .memberIdentity stage.written first last,
    SignatureNativePrefixMemberIdentitySemantics.meaning _ _ left right,
    (meaning_endpoint stage.meaning stage.motion left right).symm ▸
      identityMotion stage.meaning stage.motion left right⟩

/-- An already checked code on a new site, with its actual change of
    arity and exact decoded-family comparison. -/
structure Substitution where
  scope : Scope.{u}
  site : Site P.paths scope
  written : RawTerm
  meaning : Meaning host site written
  arity : Morphism site.input stage.site.input
  reads : meaning.endpoint = reindex stage.endpoint arity

def changeSite (step : stage.Substitution) : Stage P host :=
  ⟨step.scope, step.site, step.written, step.meaning,
    step.reads.symm ▸ reindexMotions stage.endpoint step.arity stage.motion⟩

private theorem identity_read (X : P.models.Obj) {d : Nat} (point : (stage.endpoint.family X).family.total.At d) :
    (stage.endpoint.change (P.models.id X)).value.apply point = point :=
  congrArg (fun m => m.apply point) (stage.endpoint.map_id X)

/-- The Cartesian lift of the actual identity model comparison. -/
def identityLift (X : P.models.Obj) : (stage.endpoint.change (P.models.id X)).Lift where
  lift _ value _ := value
  lift_parameter parameter _ fits :=
    fits.trans (congrArg (fun m => m.apply parameter) (stage.site.input.change_id X))
  lift_value _ value _ := identity_read stage X value
  ext _ same := (identity_read stage X _).symm.trans (same.trans (identity_read stage X _))

/-- Compose the chosen Cartesian lifts on the actual endpoint
    comparison of two composable earlier model maps. -/
def composeLift {X Y Z : P.models.Obj} (f : P.models.Hom X Y) (g : P.models.Hom Y Z)
    (first : (stage.endpoint.change f).Lift) (next : (stage.endpoint.change g).Lift) :
    (stage.endpoint.change (P.models.thenDo f g)).Lift where
  lift parameter value fits := (first.thenLift next).lift parameter value
    (fits.trans (congrArg (fun m => m.apply parameter) (stage.site.input.change_comp f g)))
  lift_parameter parameter value fits :=
    (first.thenLift next).lift_parameter parameter value
      (fits.trans (congrArg (fun m => m.apply parameter) (stage.site.input.change_comp f g)))
  lift_value parameter value fits :=
    let pull := (first.thenLift next).lift parameter value
      (fits.trans (congrArg (fun m => m.apply parameter) (stage.site.input.change_comp f g)))
    (congrArg (fun m => m.apply pull) (stage.endpoint.map_comp f g)).trans
      ((first.thenLift next).lift_value parameter value _)
  ext := by
    intro d left right sameBase sameValue
    apply (first.thenLift next).ext sameBase
    let comp := stage.endpoint.map_comp f g
    exact (congrArg (fun m => m.apply left) comp).symm.trans (sameValue.trans (congrArg (fun m => m.apply right) comp))

abbrev proofArity := admissible stage.endpoint stage.motion

private abbrev payloadRead {X : P.models.Obj} (payload : Fibrant.{u+1,u} (stage.proofArity.space X)) :=
  (decode (read stage.endpoint stage.motion payload)).thenMap (payloadIso stage.endpoint stage.motion payload).forward

/-- At a stage, every dependent payload comparison has its exact graph
    mark equivalence and original member map. -/
structure Graphs {X Y : P.models.Obj} (f : P.models.Hom X Y) : Type where
  marks : ∀ (before : Fibrant.{u+1,u} (stage.proofArity.space X))
    (after : Fibrant.{u+1,u} (stage.proofArity.space Y))
    (payload : FamilyMap before.family.projection after.family.projection (stage.proofArity.change f)),
    (P.adjoinUniverse stage.proofArity).Marked (graphArrow stage.endpoint stage.motion before after f payload) ↔
      (P.adjoinUniverse stage.site.input).Marked (originalArrow stage.endpoint stage.motion before after f payload)
  reads : ∀ (before : Fibrant.{u+1,u} (stage.proofArity.space X))
    (after : Fibrant.{u+1,u} (stage.proofArity.space Y))
    (payload : FamilyMap before.family.projection after.family.projection (stage.proofArity.change f)),
    (graphArrow stage.endpoint stage.motion before after f payload).value.value.thenMap (payloadRead stage after) =
      (payloadRead stage before).thenMap payload.value

def graphs {X Y : P.models.Obj} (f : P.models.Hom X Y) (cartesian : (stage.endpoint.change f).Lift) :
    stage.Graphs f :=
  ⟨fun before after payload => graphArrow_marked_iff stage.endpoint stage.motion before after f payload cartesian,
    fun before after payload => graphArrow_payload stage.endpoint stage.motion before after f payload⟩

end Stage

private def changeLift {S : Shape P.paths} {A D : Endpoint S} (same : A = D)
    {X Y : P.models.Obj} (f : P.models.Hom X Y) (lift : (A.change f).Lift) : (D.change f).Lift :=
  same ▸ lift

/-- A finite dependent tower. The next endpoints are selected members
    of the literal previous stage, after any actual substitution. -/
inductive Tower (root : Stage P host) : Nat → Stage P host → Type (u+3) where
  | root : Tower root 0 root
  | identity {n stage} (prior : Tower root n stage) {first last : RawTerm}
      (left : SelectedMember stage.meaning stage.motion first)
      (right : SelectedMember stage.meaning stage.motion last) :
      Tower root (n+1) (stage.memberIdentity left right)
  | substitute {n stage} (prior : Tower root n stage) (step : stage.Substitution) :
      Tower root n (stage.changeSite step)

namespace Tower

variable {root current : Stage P host} {n : Nat}

/-- Propagate the one ambient Cartesian lift through every checked
    member identity and every actual change of earlier arity. -/
def transport {X Y : P.models.Obj} (f : P.models.Hom X Y) (seed : (root.endpoint.change f).Lift) :
    {n : Nat} → {current : Stage P host} → Tower root n current → (current.endpoint.change f).Lift
  | _, _, .root => seed
  | _, _, .identity (stage := stage) prior left right =>
    changeLift (meaning_endpoint stage.meaning stage.motion left right).symm f
      (checkedLift stage.meaning stage.motion left right f (transport f seed prior))
  | _, _, .substitute (stage := stage) prior step =>
    changeLift step.reads.symm f (reindexedLift stage.endpoint step.arity f (transport f seed prior))

/-- A dependent family of witnesses at each actual stage in the tower. -/
def AtEveryStage (witness : Stage P host → Type v) :
    {n : Nat} → {current : Stage P host} → Tower root n current → Type v
  | _, _, .root => witness root
  | _, _, .identity (stage := stage) prior left right => AtEveryStage witness prior × witness (stage.memberIdentity left right)
  | _, _, .substitute (stage := stage) prior step => AtEveryStage witness prior × witness (stage.changeSite step)

/-- Retain all the constructed Cartesian lifts, in the order of the
    original checked tower. -/
def allTransport {X Y : P.models.Obj} (f : P.models.Hom X Y) (seed : (root.endpoint.change f).Lift) :
    {n : Nat} → {current : Stage P host} → (tower : Tower root n current) →
      tower.AtEveryStage (fun stage => (stage.endpoint.change f).Lift)
  | _, _, .root => seed
  | _, _, tower@(.identity prior _ _) => ⟨allTransport f seed prior, transport f seed tower⟩
  | _, _, tower@(.substitute prior _) => ⟨allTransport f seed prior, transport f seed tower⟩

variable (tower : Tower root n current)

theorem transport_id (X : P.models.Obj) :
    transport (P.models.id X) (root.identityLift X) tower = current.identityLift X :=
  FamilyMap.Lift.proofs_unique _ _

/-- Successive earlier model maps and their combined map select the
    same Cartesian operation at the actual end of the tower. -/
theorem transport_then {X Y Z : P.models.Obj} (f : P.models.Hom X Y) (g : P.models.Hom Y Z)
    (first : (root.endpoint.change f).Lift) (next : (root.endpoint.change g).Lift) :
    transport (P.models.thenDo f g) (root.composeLift f g first next) tower =
      current.composeLift f g (transport f first tower) (transport g next tower) :=
  FamilyMap.Lift.proofs_unique _ _

private def mapStages {witness : Stage P host → Type v} {result : Stage P host → Type w} (step : ∀ stage, witness stage → result stage) :
    {n : Nat} → {current : Stage P host} → (tower : Tower root n current) →
      tower.AtEveryStage witness → tower.AtEveryStage result
  | _, _, .root, value => step root value
  | _, _, .identity (stage := stage) prior left right, value =>
      ⟨mapStages step prior value.1, step (stage.memberIdentity left right) value.2⟩
  | _, _, .substitute (stage := stage) prior next, value =>
      ⟨mapStages step prior value.1, step (stage.changeSite next) value.2⟩

/-- All actual graph comparisons are obtained from the one earlier
    Cartesian lift. Each comparison retains its own payload read. -/
def allGraphs {X Y : P.models.Obj} (f : P.models.Hom X Y) (seed : (root.endpoint.change f).Lift) :
    tower.AtEveryStage (fun stage => stage.Graphs f) :=
  mapStages (fun stage lift => stage.graphs f lift) tower (allTransport f seed tower)

/-- Both originally selected endpoint sections of a new identity are
    recovered by restricting the whole proof, at every model and with
    every allowed displayed payload. -/
def SignedReads (stage : Stage P host) {first last : RawTerm}
    (left : SelectedMember stage.meaning stage.motion first)
    (right : SelectedMember stage.meaning stage.motion last) : Prop :=
  ∀ (X : P.models.Obj)
    (payload : Fibrant.{u+1,u} ((identityArity stage.meaning stage.motion left right).space X)) (side : Bool),
      (identityWhole stage.meaning stage.motion left right payload).thenMap (endpoint _ side) =
        (original (evaluatedIdentity stage.meaning stage.motion left right)
          (identityMotion stage.meaning stage.motion left right) payload).projection.thenMap
          ((members stage.meaning stage.motion left right side).map X)

/-- Keep the signed proof reads for every earlier identity constructor,
    even when later steps change the arity. -/
def AllSignedReads : {n : Nat} → {current : Stage P host} → Tower root n current → Prop
  | _, _, .root => True
  | _, _, .identity (stage := stage) prior left right => AllSignedReads prior ∧ SignedReads stage left right
  | _, _, .substitute prior _ => AllSignedReads prior

theorem allSignedReads : tower.AllSignedReads := by
  induction tower with
  | root => trivial
  | @identity _ stage prior _ _ left right ih =>
    exact ⟨ih, fun _ payload side => identityWhole_end stage.meaning stage.motion left right payload side⟩
  | substitute _ _ ih => exact ih

end Tower

end
end NatCubical.Glue.Sections.SignatureNativeCheckedIdentityTower

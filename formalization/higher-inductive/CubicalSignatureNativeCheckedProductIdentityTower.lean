import CubicalSignatureNativeCheckedIdentityTower
import CubicalSignatureNativePrefixExternalPiMotions

namespace NatCubical.Glue.Sections.SignatureNativeCheckedProductIdentityTower

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning product productEndpoint product_endpoint)
open SignatureNativePrefixCartesianEndpoints (productLift)
open SignatureNativePrefixExternalPiMotions (productMotions)
open SignatureNativeCheckedIdentityTower (Stage Tower)
open SignatureNativePrefixExternalEndpointArguments (lower upper readOpened upper_reads cartesian)
open SignatureNativePrefixPiEndpoints (argument argument_at compact_probe)
open SmallDisplayedProducts (encodeMap)

universe u

noncomputable section
set_option maxHeartbeats 1200000

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}}

section External

variable {scope : Scope.{u}} {caller : Site P.paths scope}
  {domain : Fibrant.{u+1,u} scope.base} {token : Nat} {source : RawTerm}
  (lookup : host.external.type scope.base token = some domain)
  (body : Meaning host (caller.externalBinder domain) source) (motion : Motions body.endpoint)

/-- The current stage before abstracting the actually opened external
    member. -/
def openedStage : Stage P host :=
  ⟨scope.underExternal domain, caller.externalBinder domain, source, body, motion⟩

/-- Close the actual external argument as the written small product.
    The compiled function retains the whole motion of its checked body. -/
def externalStage : Stage P host :=
  ⟨scope, caller, .infinitaryProduct token source, product lookup body, productMotions lookup body motion⟩

theorem checked :
    RawTerm.code host scope (.infinitaryProduct token source) = (some (externalStage lookup body motion).meaning.code) :=
  (externalStage lookup body motion).meaning.checked

theorem endpoint_exact :
    (externalStage lookup body motion).endpoint = productEndpoint body :=
  product_endpoint lookup body

/-- The actual external product lifts the entire checked body family
    along the original earlier model comparison. -/
def externalLift {X Y : P.models.Obj} (f : P.models.Hom X Y)
    (bodyLift : ((openedStage body motion).endpoint.change f).Lift) :
    ((externalStage lookup body motion).endpoint.change f).Lift :=
  productLift lookup body f bodyLift

variable {X Y : P.models.Obj} (f : P.models.Hom X Y)

private abbrev readBody (Z : P.models.Obj) :=
  (body.endpoint.family Z).family.reindexFamilyMap (readOpened caller domain Z) |>.value

/-- Read the original checked body member at the actual pulled
    external argument of a generalized product probe. -/
theorem external_probe {d e : Nat} (sectionValue : ((productEndpoint body).family X).family.total.At d)
    (sub : CubeSub d e) (demand : ((lower caller domain).family Y).family.total.At e)
    (fits : ((lower caller domain).family Y).family.projection.apply demand =
      (caller.input.space Y).restrict ((caller.input.change f).apply sectionValue.1) sub) :
    let lifted := argument ((lower caller domain).change f) (cartesian caller domain f) sectionValue.1 sub demand fits
    (readBody body Y).apply
      (((encodeMap ((lower caller domain).family Y).family ((upper caller domain body.endpoint).family Y).family).apply
        (((productEndpoint body).change f).value.apply sectionValue)).2.apply sub demand fits) =
    (body.endpoint.change f).value.apply ((readBody body X).apply
      (((encodeMap ((lower caller domain).family X).family ((upper caller domain body.endpoint).family X).family).apply
        sectionValue).2.apply sub lifted (argument_at ((lower caller domain).change f) (cartesian caller domain f) _ _ _ fits))) := by
  let lifted := argument ((lower caller domain).change f) (cartesian caller domain f) sectionValue.1 sub demand fits
  let result := (((encodeMap ((lower caller domain).family X).family ((upper caller domain body.endpoint).family X).family).apply
    sectionValue).2.apply sub lifted (argument_at ((lower caller domain).change f) (cartesian caller domain f) _ _ _ fits))
  exact (congrArg (readBody body Y).apply
      (compact_probe ((lower caller domain).change f) ((upper caller domain body.endpoint).change f)
        (cartesian caller domain f) sectionValue sub demand fits)).trans
      (congrArg (fun map => map.apply result) (upper_reads caller domain body.endpoint f))

end External

/-- A finite sequence can close an actual checked external product and
    then continue with any checked dependent identity tower. Identity
    blocks retain their own intervening checked arity substitutions. -/
inductive MixedTower (root : Stage P host) : Stage P host → Type (u+3) where
  | root : MixedTower root root
  | identities {before after : Stage P host} {length : Nat}
      (prior : MixedTower root before) (block : Tower before length after) : MixedTower root after
  | external {scope : Scope.{u}} {caller : Site P.paths scope}
      {domain : Fibrant.{u+1,u} scope.base} {token : Nat} {source : RawTerm}
      (lookup : host.external.type scope.base token = some domain)
      (body : Meaning host (caller.externalBinder domain) source) (motion : Motions body.endpoint)
      (prior : MixedTower root (openedStage body motion)) : MixedTower root (externalStage lookup body motion)

namespace MixedTower

variable {root last : Stage P host}

/-- One initial Cartesian comparison propagates through every actual
    external product and every dependent block of checked identities. -/
def transport {X Y : P.models.Obj} (f : P.models.Hom X Y) (seed : (root.endpoint.change f).Lift) :
    {last : Stage P host} → MixedTower root last → (last.endpoint.change f).Lift
  | _, .root => seed
  | _, .identities prior block => Tower.transport f (transport f seed prior) block
  | _, .external lookup body motion prior => externalLift lookup body motion f (transport f seed prior)

variable (tower : MixedTower root last)

theorem transport_id (X : P.models.Obj) :
    transport (P.models.id X) (root.identityLift X) tower = last.identityLift X :=
  FamilyMap.Lift.proofs_unique _ _

theorem transport_then {X Y Z : P.models.Obj} (f : P.models.Hom X Y) (g : P.models.Hom Y Z)
    (first : (root.endpoint.change f).Lift) (next : (root.endpoint.change g).Lift) :
    transport (P.models.thenDo f g) (root.composeLift f g first next) tower =
      last.composeLift f g (transport f first tower) (transport g next tower) :=
  FamilyMap.Lift.proofs_unique _ _

/-- Record the original graph comparisons at external closures and at
    every checked stage of an identity block. -/
def GraphHistory {X Y : P.models.Obj} (f : P.models.Hom X Y) :
    {last : Stage P host} → MixedTower root last → Type
  | _, .root => root.Graphs f
  | _, .identities prior block => GraphHistory f prior × block.AtEveryStage (fun stage => stage.Graphs f)
  | _, .external lookup body motion prior => GraphHistory f prior × (externalStage lookup body motion).Graphs f

def graphs {X Y : P.models.Obj} (f : P.models.Hom X Y) (seed : (root.endpoint.change f).Lift) :
    {last : Stage P host} → (tower : MixedTower root last) → tower.GraphHistory f
  | _, .root => root.graphs f seed
  | _, .identities prior block => ⟨graphs f seed prior, block.allGraphs f (transport f seed prior)⟩
  | _, .external lookup body motion prior =>
      ⟨graphs f seed prior, (externalStage lookup body motion).graphs f
        (externalLift lookup body motion f (transport f seed prior))⟩

/-- Every written identity step keeps its original signed projections,
    including the identities selected after closing a product. -/
def SignedHistory : {last : Stage P host} → MixedTower root last → Prop
  | _, .root => True
  | _, .identities prior block => SignedHistory prior ∧ block.AllSignedReads
  | _, .external _ _ _ prior => SignedHistory prior

theorem signedHistory : tower.SignedHistory := by
  induction tower with
  | root => trivial
  | identities _ block ih => exact ⟨ih, block.allSignedReads⟩
  | external _ _ _ _ ih => exact ih

end MixedTower

end
end NatCubical.Glue.Sections.SignatureNativeCheckedProductIdentityTower

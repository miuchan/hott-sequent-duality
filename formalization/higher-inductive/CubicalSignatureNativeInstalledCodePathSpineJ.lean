import CubicalSignatureNativeInstalledCodePathSpineSupport
import CubicalSignatureNativePrefixBasedCodeMotiveSite

namespace NatCubical.Glue.Sections.SignatureNativeInstalledCodePathSpineJ

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape Morphism external)
open SignatureNativePrefixArityLimits (product pathShape pathMorphism endpointMorphism constantMorphism)
open SignatureNativePrefixCylinders (Clock cylinder signed)
open SignatureNativeCodeLinePullbacks (endpointMap readLine)
open SignatureNativeCodeLineGeometry (classify_reindex)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex)
open SignatureNativePrefixCodeLineEndpointReindex (reindexSupport)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativeInstalledCodePathSpines (Packet)
open SignatureNativePrefixBasedCodeMotiveSite (Universe Center CallPath)
open SignatureNativePrefixCodeJSource (Elimination)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}

private inductive CylinderPart : Type u where
  | arity
  | clock

private def parts (input : Shape P.paths) : CylinderPart.{u} → Shape P.paths
  | .arity => input
  | .clock => external P.paths Clock

private abbrev presented (input : Shape P.paths) := product (parts input)

private def pack (input : Shape P.paths) : Morphism (cylinder input) (presented input) where
  map X := {
    apply point
      | .arity => point.1
      | .clock => ⟨point.2⟩
    natural _ _ := funext fun part => by cases part <;> rfl }
  natural _ := Map.equal_of_apply_eq fun _ => funext fun part => by cases part <;> rfl
  preserves _ := Map.equal_of_apply_eq fun _ => funext fun part => by cases part <;> rfl

private def unpack (input : Shape P.paths) : Morphism (presented input) (cylinder input) where
  map _ := ⟨fun point => (point .arity, (point .clock).down), fun _ _ => rfl⟩
  natural _ := Map.equal_of_apply_eq fun _ => rfl
  preserves _ := Map.equal_of_apply_eq fun _ => rfl

/-- The generic inner clock commutes with the independent whole model motion. -/
private def genericClock (input : Shape P.paths) : Morphism input (pathShape (cylinder input)) where
  map X :=
    let line := readLine (Map.identityMap ((cylinder input).space X))
    ⟨line.value, line.natural⟩
  natural f := Map.equal_of_apply_eq fun point => Prod.ext ((input.change f).natural point CubeSub.weaken).symm rfl
  preserves f := Map.equal_of_apply_eq fun point => Prod.ext
    (congrArg (fun map => map.apply point) ((constantMorphism input).preserves f)) rfl

private theorem genericEndpoint (input : Shape P.paths) (side : Bool) :
    ((genericClock input).thenMap (pathMorphism (pack input))).thenMap
      (endpointMorphism (presented input) side) = (signed input side).thenMap (pack input) := by
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d point
  let line := readLine (Map.identityMap ((cylinder input).space X))
  exact (((pack input).map X).natural (line.value point) (CubeSub.close side)).trans
    (congrArg ((pack input).map X).apply (line.end_at point side))

variable {source : RawTerm} (packet : Packet host site source)

/-- The specialized classifier of the actual installed line is the
    observation of this generated arity, with a retained moving parameter. -/
def codes : Universe P where
  arity := presented site.input
  generated := .products (parts site.input) fun
    | .arity => site.generated
    | .clock => .fixed Clock
  observe X := ((unpack site.input).map X).thenMap (packet.display.family X).classify

abbrev display := reindex packet.display (unpack site.input)

abbrev motion := reindexMotions packet.display (unpack site.input) packet.motion

theorem display_names (X : P.models.Obj) : ((display packet).family X).classify = (codes packet).observe X :=
  classify_reindex (packet.display.family X) ((unpack site.input).map X)

def displaySupport : EndpointSupport P (display packet) :=
  reindexSupport (unpack site.input) packet.display (P.generated_supported (codes packet).generated)
    (SignatureNativeInstalledCodePathSpineSupport.cylinderSupported (P.generated_supported site.generated))
    (SignatureNativeInstalledCodePathSpineSupport.ofPacket packet)

variable {start motive method reached : RawTerm} (found : Elimination host scope start motive method reached source)

def center : Center host site (codes packet) start found.first where
  checked := found.startAt
  native := (signed site.input false).thenMap (pack site.input)
  observes X := by
    change (endpointMap (site.input.space X) false).thenMap (packet.display.family X).classify = _
    rw [packet.family_exact X]
    exact packet.startsJ found X

/-- The evaluated J proof uses the original whole installed function
    application, at the same native caller parameter and generic clock. -/
def callPath : CallPath found (center packet found) where
  value := (genericClock site.input).thenMap (pathMorphism (pack site.input))
  starts := genericEndpoint site.input false
  observation := by
    intro X d point
    change (packet.display.family X).classify.apply (((genericClock site.input).map X).apply point) = _
    rw [packet.family_exact X]
    exact congrArg (fun line => line.value point) (packet.observesJ found X)

theorem callPath_endpoint (X : P.models.Obj) (side : Bool) :
    ((((callPath packet found).value).thenMap (endpointMorphism (codes packet).arity side)).map X).thenMap
      ((codes packet).observe X) = (packet.whole X).line.endpoint side := by
  have signedAt := congrArg (fun move : Morphism site.input (codes packet).arity =>
    (move.map X).thenMap ((codes packet).observe X)) (genericEndpoint site.input side)
  refine signedAt.trans ?_
  change (endpointMap (site.input.space X) side).thenMap (packet.display.family X).classify = _
  rw [packet.family_exact X]
  rfl

end
end NatCubical.Glue.Sections.SignatureNativeInstalledCodePathSpineJ

import CubicalSignatureNativeIndexedMemberProofGraph
import CubicalSignatureNativePrefixMemberIdentitySemantics

namespace NatCubical.Glue.Sections.SignatureNativeDependentProofGraphTargets

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixUniverseModels (Model Arrow)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions total projection)
open SignatureNativeIndexedMemberProofGraph (Read parameterMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)
open BrownMappingPaths (paths endpoint)

universe u

noncomputable section

section Payload

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths}
  (proofs : Endpoint S) (motion : Motions proofs)

abbrev admissible := total proofs motion
abbrev forgetProof := projection proofs motion

variable {X : P.models.Obj} (payload : Fibrant.{u+1,u} ((admissible proofs motion).space X))

/-- A genuine dependent sum of the actual proof parameters and the
    payload admissible at each of them. -/
def original : Model S := ⟨X, (proofs.family X).sigma payload⟩

/-- The exact nested presentation of this dependent sum. -/
def payloadIso : Iso (original proofs motion payload).total payload.family.total where
  forward := ((proofs.family X).family.sigmaNested payload.family).value
  backward := ⟨fun point => ⟨point.1.1, ⟨point.1.2, point.2⟩⟩, fun _ _ => rfl⟩
  backward_forward _ := rfl
  forward_backward _ := rfl

/-- The proof coordinate uses the supported dependent parameter, with
    its earlier argument read automatically. -/
def read : Read (forgetProof proofs motion) (original proofs motion payload) where
  name := (payloadIso proofs motion payload).forward.thenMap payload.family.projection
  parameter := rfl

/-- The joint proof-and-argument Kan operation is the chosen payload
    operation transported through literal dependent-sum packing. -/
def jointKan : Kan Cofibrations.original (read proofs motion payload).name :=
  (payloadIso proofs motion payload).symm.moveKan payload.family.projection payload.kan

/-- The resulting graph uses the original chosen proof family over its
    varying earlier argument. -/
def generated : Model (admissible proofs motion) :=
  SignatureNativeIndexedMemberProofGraph.model (read proofs motion payload) (jointKan proofs motion payload)

variable {Y : P.models.Obj} (target : Fibrant.{u+1,u} ((admissible proofs motion).space Y))
  (old : P.models.Hom X Y)
  (members : FamilyMap payload.family.projection target.family.projection ((admissible proofs motion).change old))

/-- Transport the actual payload arrow to the original dependent sums. -/
def originalArrow : Arrow (original proofs motion payload) (original proofs motion target) where
  old := old
  value := ⟨(((payloadIso proofs motion payload).forward.thenMap members.value).thenMap
    (payloadIso proofs motion target).backward), fun point =>
      (congrArg (fun value => value.1)
        (members.over ((payloadIso proofs motion payload).forward.apply point))).trans
        ((proofs.change old).over ⟨point.1, point.2.1⟩)⟩

theorem originalArrow_names :
    (originalArrow proofs motion payload target old members).value.value.thenMap (read proofs motion target).name =
      (read proofs motion payload).name.thenMap ((admissible proofs motion).change old) :=
  Map.equal_of_apply_eq fun point => members.over ((payloadIso proofs motion payload).forward.apply point)

theorem originalArrow_parameter :
    parameterMap (over := forgetProof proofs motion) (originalArrow proofs motion payload target old members) =
      proofs.change old :=
  FamilyMap.equal_of_value_eq fun _ => rfl

/-- The actual dependent payload comparison induces the graph arrow
    using the joint Kan operations already supplied by the two payloads. -/
def graphArrow : Arrow (generated proofs motion payload) (generated proofs motion target) :=
  SignatureNativeIndexedMemberProofGraph.write (originalArrow proofs motion payload target old members)
    (read proofs motion payload) (read proofs motion target)
    (originalArrow_names proofs motion payload target old members)
    (jointKan proofs motion payload) (jointKan proofs motion target)

/-- With the original Cartesian proof comparison, the actual mark of
    the dependent sum is exactly the mark of the graph arrow. -/
theorem graphArrow_marked_iff (cartesian : (proofs.change old).Lift) :
    (P.adjoinUniverse (admissible proofs motion)).Marked (graphArrow proofs motion payload target old members) ↔
      (P.adjoinUniverse S).Marked (originalArrow proofs motion payload target old members) :=
  SignatureNativeIndexedMemberProofGraph.marked_iff (originalArrow proofs motion payload target old members)
    (read proofs motion payload) (read proofs motion target)
    (originalArrow_names proofs motion payload target old members)
    (jointKan proofs motion payload) (jointKan proofs motion target) cartesian

private abbrev payloadRead :=
  (SignatureNativeIndexedMemberProofGraph.decode (read proofs motion payload)).thenMap
    (payloadIso proofs motion payload).forward

/-- Read the exact payload in the original selected family. -/
theorem graphArrow_payload :
    (graphArrow proofs motion payload target old members).value.value.thenMap (payloadRead proofs motion target) =
      (payloadRead proofs motion payload).thenMap members.value := by
  refine (congrArg (fun m => m.thenMap (payloadIso proofs motion target).forward)
    (SignatureNativeIndexedMemberProofGraph.write_member (originalArrow proofs motion payload target old members)
      (read proofs motion payload) (read proofs motion target)
      (originalArrow_names proofs motion payload target old members)
      (jointKan proofs motion payload) (jointKan proofs motion target))).trans ?_
  exact Map.equal_of_apply_eq fun point =>
    (payloadIso proofs motion target).forward_backward (members.value.apply ((payloadRead proofs motion payload).apply point))

end Payload

section CheckedIdentity

open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixMemberIdentitySemantics
  (SelectedMember evaluated members members_at evaluatedIdentity evaluatedProofLine presentation sourceCode source_checks)

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {written first last : RawTerm} (code : Meaning host site written) (motion : Motions code.endpoint)
  (a : SelectedMember code motion first) (b : SelectedMember code motion last)

private abbrev identity := evaluatedIdentity code motion a b

/-- The admissible proof parameters are the literal relative identity
    family of the two actually checked member endpoints. -/
def identityMotion : Motions (identity code motion a b) :=
  (presentation (evaluated code motion) (Morphism.id site.input)
    (members code motion a b) (members_at code motion a b)).motions

abbrev identityArity := admissible (identity code motion a b) (identityMotion code motion a b)

variable {X : P.models.Obj} (payload : Fibrant.{u+1,u} ((identityArity code motion a b).space X))

/-- A checked member-identity formation admits the whole dependent
    proof family with an arbitrary chosen fibrant payload over it. -/
def identityGraph : Model (identityArity code motion a b) :=
  generated (identity code motion a b) (identityMotion code motion a b) payload

/-- In the original dependent sum, this is the actual whole relative
    member path selected by its solution of the typed request. -/
def identityWhole :
    Map (original (identity code motion a b) (identityMotion code motion a b) payload).total
      (paths ((SignatureNativePrefixMemberIdentitySemantics.evaluatedTotal code motion).space X)) :=
  (read (identity code motion a b) (identityMotion code motion a b) payload).name.thenMap
    (evaluatedProofLine code motion a b X)

theorem identityWhole_end (side : Bool) :
    (identityWhole code motion a b payload).thenMap (endpoint _ side) =
      (original (identity code motion a b) (identityMotion code motion a b) payload).projection.thenMap
        ((members code motion a b side).map X) :=
  congrArg ((read (identity code motion a b) (identityMotion code motion a b) payload).name).thenMap
    (SignatureNativePrefixMemberIdentitySemantics.proofLine_end (evaluated code motion)
      (Morphism.id site.input) (members code motion a b) (members_at code motion a b) X side)

/-- The runtime graph uses the family decoded from the exact written
    member identity, with its literal chosen Kan. -/
theorem identity_decodes :
    ((identity code motion a b).family X) = Russell.decodeFibrant
      ((site.chart X).thenMap (sourceCode code motion a b).name) :=
  SignatureNativePrefixMemberIdentitySemantics.evaluatedIdentity_family code motion a b X

end CheckedIdentity

end
end NatCubical.Glue.Sections.SignatureNativeDependentProofGraphTargets

import CubicalSignatureKaposiKovacsDisplayedIdentityFields
import CubicalSignatureKaposiKovacsDisplayedUniverse

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedRelativeIdentity

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context MemberIdentity)
open SignatureKaposiKovacsSyntax (Scope)
open SignatureKaposiKovacsDisplayedTelescope
open SignatureKaposiKovacsDisplayedRules (Endpoints displayedIdentity)
open SignatureKaposiKovacsDisplayedIdentityFields (memberFormation)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open SignatureLargeFormations (Formed)

universe u v

section Path

variable {Γ Δ Ω : Context.{u}} (parameters : Map Δ Γ)
  (ambient : Fibrant.{u+1,v} Γ) (line : PathLine Γ ambient.family.projection)
  (homogeneous : ∀ {d} (point : Γ.At d), line.line point = Γ.restrict point CubeSub.weaken)

/-- A homogeneous underlying path can be read over the entire varying
record of previously displayed parameters. The new ambient family
is the actual decoded family pulled back to that record. -/
def shape : PathLine.LinePull line parameters parameters where
  line point := Δ.restrict point CubeSub.weaken
  natural := restrict_weaken_lift Δ
  over point := (parameters.natural point CubeSub.weaken).symm.trans (homogeneous (parameters.apply point)).symm

abbrev ambientMap := ambient.family.reindexFamilyMap parameters
abbrev ambientLift := ambient.family.reindexLift parameters

def relativePath : PathLine Δ (ambient.reindex parameters).family.projection :=
  (shape parameters ambient line homogeneous).path (ambientMap parameters ambient) (ambientLift parameters ambient)

def proofProjection : FamilyMap (relativePath parameters ambient line homogeneous).displayed.projection
    line.displayed.projection parameters :=
  (shape parameters ambient line homogeneous).pathMap (ambientMap parameters ambient) (ambientLift parameters ambient)

def proofLifter : (proofProjection parameters ambient line homogeneous).Lift :=
  (shape parameters ambient line homogeneous).pathLift (ambientMap parameters ambient) (ambientLift parameters ambient)

theorem endpoint_exact (side : Bool) {d : Nat} (point : Δ.At d) :
    (ambientMap parameters ambient).value.apply
      (((relativePath parameters ambient line homogeneous).endpoint side).apply point) =
      (line.endpoint side).apply (parameters.apply point) :=
  (shape parameters ambient line homogeneous).endpoint_maps
    (ambientMap parameters ambient) (ambientLift parameters ambient) side point

variable (point : Map Ω Δ) (proof : Map Ω line.displayed.total)
  (aligned : ∀ {d} (cube : Ω.At d), (proof.apply cube).1 = parameters.apply (point.apply cube))

/-- Keep the entire original proof and its chosen underlying parameter
while reading it in the displayed prefix. -/
def liftProof : Map Ω (relativePath parameters ambient line homogeneous).displayed.total :=
  liftMap (proofLifter parameters ambient line homogeneous) point proof aligned

theorem liftProof_exact :
    (liftProof parameters ambient line homogeneous point proof aligned).thenMap
      (proofProjection parameters ambient line homogeneous).value = proof :=
  Map.equal_of_apply_eq fun cube =>
    (proofLifter parameters ambient line homogeneous).lift_value (point.apply cube) (proof.apply cube) (aligned cube)

theorem liftProof_parameter :
    (liftProof parameters ambient line homogeneous point proof aligned).thenMap
      (relativePath parameters ambient line homogeneous).displayed.projection = point :=
  Map.equal_of_apply_eq fun cube =>
    (proofLifter parameters ambient line homogeneous).lift_parameter (point.apply cube) (proof.apply cube) (aligned cube)

end Path

section MemberField

variable {scope : Scope.{u}} {Δ : Context.{u}} (over : Map Δ scope.total)
  (identity : MemberIdentity scope.total)

noncomputable abbrev memberPath := relativePath over identity.ambient identity.line (fun _ => rfl)

private noncomputable def rawProof :
    Map (FieldContext (memberFormation identity) over) (Russell.decodeFibrant identity.code).family.total :=
  ((baseProjection (memberFormation identity)).pullbackForget over).thenMap
    (((Russell.decodeFibrant identity.code).family.reindexFamilyMap (Map.identityMap scope.total)).value)

private def familyCast {Γ A : Context.{u}} {first next : Fibrant.{u+1,u} Γ}
    (same : first = next) (map : Map A first.family.total) : Map A next.family.total := same ▸ map

private theorem familyCast_over {Γ A : Context.{u}} {first next : Fibrant.{u+1,u} Γ}
    (same : first = next) (map : Map A first.family.total) :
    (familyCast same map).thenMap next.family.projection = map.thenMap first.family.projection := by
  cases same
  rfl

noncomputable def underlyingProof : Map (FieldContext (memberFormation identity) over) identity.line.displayed.total :=
  (familyCast identity.code_decodes (rawProof over identity)).thenMap
    (SmallDisplayedPaths.encodeMap identity.ambient identity.line)

private noncomputable abbrev previous :=
  (baseProjection (memberFormation identity)).pullbackProjection over

private theorem underlyingProof_parameter {d : Nat} (cube : (FieldContext (memberFormation identity) over).At d) :
    ((underlyingProof over identity).apply cube).1 = over.apply ((previous over identity).apply cube) := by
  have decodeOver := congrArg (fun map => map.apply cube) (familyCast_over identity.code_decodes (rawProof over identity))
  exact decodeOver.trans cube.property

noncomputable def proofInPrefix :
    Map (FieldContext (memberFormation identity) over) (memberPath over identity).displayed.total :=
  liftProof over identity.ambient identity.line (fun _ => rfl) (previous over identity)
    (underlyingProof over identity) (underlyingProof_parameter over identity)

theorem proofInPrefix_exact :
    (proofInPrefix over identity).thenMap
      (proofProjection over identity.ambient identity.line (fun _ => rfl)).value = underlyingProof over identity :=
  liftProof_exact over identity.ambient identity.line (fun _ => rfl) (previous over identity)
    (underlyingProof over identity) (underlyingProof_parameter over identity)

variable (motive : Fibrant.{u+1,u} (identity.ambient.reindex over).family.total)
  (ends : Endpoints (memberPath over identity) motive)

/-- The selected family may depend on all previously displayed
parameters, and the proof in the source declaration is retained. -/
noncomputable def memberField : Formed (FieldContext (memberFormation identity) over) :=
  .large ((displayedIdentity (memberPath over identity) motive ends).reindex (proofInPrefix over identity))

end MemberField

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedRelativeIdentity

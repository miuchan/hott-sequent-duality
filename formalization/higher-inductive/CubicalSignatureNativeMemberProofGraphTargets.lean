import CubicalSignatureNativeMemberProofMatchingGraph
import CubicalSignatureNativePrefixUniversePullbacks

namespace NatCubical.Glue.Sections.SignatureNativeMemberProofGraphTargets

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixUniverseModels (Model)
open SignatureNativeMemberProofMatchingGraph (arity name model)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {Q : Context.{u}} {old : P.models.Obj}
  (parameters : Fibrant.{u+1,u} (S.space old))
  (chart : Iso parameters.family.total ((arity S Q).space old))
  (payload : Fibrant.{u+1,u} ((arity S Q).space old))

private abbrev localPayload := payload.reindex chart.forward

/-- The original model is the dependent sum of the permitted proof
    parameters and the actual payload available at each such parameter. -/
def original : Model S := ⟨old, parameters.sigma (localPayload parameters chart payload)⟩

private def nested : Iso (original parameters chart payload).total (localPayload parameters chart payload).family.total where
  forward := (parameters.family.sigmaNested (localPayload parameters chart payload).family).value
  backward := ⟨fun point => ⟨point.1.1, ⟨point.1.2, point.2⟩⟩, fun _ _ => rfl⟩
  backward_forward _ := rfl
  forward_backward _ := rfl

private abbrev named := ((nested parameters chart payload).forward.thenMap (localPayload parameters chart payload).family.projection).thenMap chart.forward

/-- Read the permitted proof coordinate of the supplied dependent
    member, with the original payload still in the total space. -/
def proof : Map (original parameters chart payload).total Q :=
  (named parameters chart payload).thenMap ⟨fun point => point (⟨true⟩ : ULift.{u} Bool), fun _ _ => rfl⟩

variable (earlier : ∀ {d} (point : parameters.family.total.At d),
  (chart.forward.apply point) (⟨false⟩ : ULift.{u} Bool) = point.1)

include earlier in
/-- The actual joint member read has its original argument and the
    permitted proof coordinate of the small presentation. -/
theorem name_exact : name (proof parameters chart payload) = named parameters chart payload :=
  Map.equal_of_apply_eq fun point => funext fun
    | ⟨false⟩ => (earlier ⟨point.1, point.2.1⟩).symm
    | ⟨true⟩ => rfl

private def chartUniform : UniformFillers (over := chart.forward) Cofibrations.original :=
  UniformFillers.retract (larger := Map.identityMap ((arity S Q).space old))
    { intoDomain := chart.forward
      backDomain := chart.backward
      intoBase := Map.identityMap _
      backBase := Map.identityMap _
      intoSquare _ := rfl
      backSquare := chart.forward_backward
      domainCancel := chart.backward_forward
      baseCancel _ := rfl }
    (UniformFillers.identity _ Cofibrations.original)

/-- The chosen target joint Kan is generated from the actual
    small proof-parameter presentation and its fibrant payload. -/
def jointKan : Kan Cofibrations.original (name (proof parameters chart payload)) :=
  (name_exact parameters chart payload (@earlier)).symm ▸
    (nested parameters chart payload).symm.moveKan _
      (DependentSum.composedKan (chartUniform parameters chart).kan (localPayload parameters chart payload).kan)

/-- This supplies a native member-retaining proof graph for any such
    small allowed proof family with arbitrary displayed payload. -/
def generated : Model (arity S Q) :=
  model (proof parameters chart payload) (jointKan parameters chart payload (@earlier))

end
end NatCubical.Glue.Sections.SignatureNativeMemberProofGraphTargets

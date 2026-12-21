import CubicalSignatureNativeSetProfileComponentReadback
import CubicalSignatureNativeBooleanProfileRows

namespace NatCubical.Glue.Sections.SignatureNativeSetProfileInstances

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeBooleanProfileModels (BooleanEndpoints)
open SignatureNativeSetTransportProfiles (discrete)
open SignatureNativeSetProfileModels (SetEndpoints)
open SignatureNativeSetMatchingBijections (onFibre uniformOfBijections)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths}

/-- Literal constant endpoint sets are permitted over any evaluated
arity and any earlier prefix. No assumption on the arity changes
is required for this specialization. -/
def constant (D : Bool → Type u) : SetEndpoints S where
  payload _ := D
  change {_ _ _} f := ⟨⟨fun p => ⟨(S.change f).apply p.1, p.2⟩,
    fun p sub => Sigma.ext ((S.change f).natural p.1 sub) HEq.rfl⟩, fun _ => rfl⟩
  change_id _ X := Map.equal_of_apply_eq fun p =>
    Sigma.ext (congrArg (fun m => m.apply p.1) (S.change_id X)) HEq.rfl
  change_comp _ {_ _ _} f g := Map.equal_of_apply_eq fun p =>
    Sigma.ext (congrArg (fun m => m.apply p.1) (S.change_comp f g)) HEq.rfl

/-- Reusing a fixed literal set makes every actual lower relative
matching lift uniform, including along noninvertible arity changes. -/
def constantLowerFills (D : Bool → Type u) : SignatureNativeSetProfileRows.LowerFills (constant (S := S) D) :=
  fun f _ => uniformOfBijections ((constant (S := S) D).change false f)
    (fun _ => ⟨fun _ _ eq => eq, fun p => ⟨p, rfl⟩⟩)

/-- The earlier Boolean theorem is the literal two-element
specialization of these moving sets. -/
def fromBoolean (E : BooleanEndpoints S) : SetEndpoints S where
  payload _ _ := ULift Bool
  change := E.change
  change_id := E.change_id
  change_comp := E.change_comp

theorem fromBoolean_evaluated (E : BooleanEndpoints S) :
    SignatureNativeSetProfileModels.evaluated (fromBoolean E) = SignatureNativeBooleanProfileModels.evaluated E :=
  rfl

theorem fromBoolean_fills (E : BooleanEndpoints S) :
    SignatureNativeSetProfileRows.LowerFills (fromBoolean E) = SignatureNativeBooleanProfileRows.LowerFills E :=
  rfl

end
end NatCubical.Glue.Sections.SignatureNativeSetProfileInstances

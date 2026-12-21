import CubicalSignatureNativeRealizedInitiality
import CubicalSignatureNativeMixedTelescopeInitiality
import CubicalSignatureSimplicialFibrantReduction

namespace NatCubical.Glue.Sections.SignatureNativeKanAdmission

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawSignature checkSignature)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeRawTapeCompiler (Tape Resolver Result compile)
open SignatureNativeRealizedInitiality (Admitted Outgoing Model ofContraction)
open SignatureSimplicialFibrantReduction (nativeRealization completedContraction)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialKanHomotopyCategory (complete)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (Cocycle)

universe u

noncomputable section

def emptySeed (B : Context.{u}) : Model nativeRealization.{u+1} (Prefix.native B) :=
  ofContraction nativeRealization (SignatureNativeRawRoofInitiality.Model.ofInitial
    (SignatureNativeMixedTelescopeInitiality.native B).initial)

theorem outgoingContraction {B : Context.{u}} {P : Prefix B} (initial : Model nativeRealization.{u+1} P)
    (target : P.models.Obj) :
    let roofs := Simplicial.nerve.{u+1}
      (Cocycle.category.{u+1,u+1} (D := P.models) P.Marked initial.object target)
    let space := (complete roofs).val
    ∃ centre : Simplicial.Map Simplicial.Point space,
      Nonempty (Simplicial.Homotopy ((Simplicial.point space).thenMap centre) (Simplicial.Map.identity space)) :=
  completedContraction _ (initial.outgoing target)

variable {B : Context.{u}} {P Q : Prefix B} {host : Host.{u}} {first last : Scope.{u}}
  {site : Site P.paths first} {finish : Site Q.paths last}
  {written : RawSignature} {tape : Tape host site written finish} {start : P.models.Obj}

/-- The original compiler preserves its checked scope and exact earlier
    model while producing homotopy initiality in the concrete Kan
    completion, for the supplied geometric head admissions. -/
theorem compile_admitted (ready : Admitted nativeRealization.{u+1} host tape start)
    (prior : Outgoing nativeRealization P start) (resolver : Resolver B host) (state : resolver.State site)
    (selected : tape.Fits resolver state) :
    ∃ result : Result resolver site written,
      compile resolver site state written = some result ∧ result.finalScope = last ∧
      checkSignature host first written = some result.finalScope ∧
      ∃ model : Model nativeRealization result.finalPrefix, result.tape.replay.restriction.functor.obj model.object = start :=
  ready.compile_admitted nativeRealization prior resolver state selected

end
end NatCubical.Glue.Sections.SignatureNativeKanAdmission

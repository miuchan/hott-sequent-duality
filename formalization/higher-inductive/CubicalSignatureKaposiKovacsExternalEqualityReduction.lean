import CubicalSignatureNativeRootSections
import CubicalPresheafNatElimination

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsExternalEqualityReduction

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType checkSignature)
open SignatureLexicalTypeClosure (Value TypeForm)
open SignatureExternalProducts (Argument)
open SignatureNativeBoundaryApplications (Section)
open SignatureSurface (Term)

noncomputable section

def base : Context.{0} where
  At _ := ULift Nat
  restrict point _ := point
  identity _ := rfl
  compose _ _ _ := rfl
  congruent := by intros; rfl

def numeral : Map base PresheafNat.naturals :=
  ⟨ULift.down, fun _ _ => rfl⟩

def fibre : Bool → Type
  | true => Unit
  | false => Bool

def chosen : (bit : Bool) → fibre bit
  | true => ()
  | false => false

/-- Each fibre is inhabited and discrete; it varies only with the numeral. -/
def domain (bits : Nat → Bool) : Fibrant.{1,0} base :=
  (PresheafNat.discreteMotive (fun index => fibre (bits index))).reindex numeral

def argument (bits : Nat → Bool) : Argument (domain bits) :=
  ⟨Term.named ⟨fun value => ⟨value, chosen (bits value.down)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

abbrev fixed := domain (fun _ => true)

abbrev initial := Scope.empty base
abbrev functionDomain := fixed.reindex initial.parameters
abbrev functionType := TypeForm.externalProduct functionDomain .universeType
abbrev functionScope := initial.bind functionType

private def constBody : Section (TypeForm.universeType (Γ := functionDomain.family.total)) where
  name := ⟨fun point => ⟨point, fixed.classify.apply point.1⟩, fun point sub =>
    Sigma.ext rfl (heq_of_eq (fixed.classify.natural point.1 sub))⟩
  over _ := rfl

/-- An actual function section supplies a sample of the bound function at every numeral. -/
def sample : Map base functionScope.total :=
  constBody.abstractExternal.name

theorem sample_projects : sample.thenMap functionScope.parameters = Map.identityMap base :=
  Map.equal_of_apply_eq fun point => constBody.abstractExternal.over point

private theorem pulled_index (bits : Nat → Bool) (index : Nat) :
    ((domain bits).reindex functionScope.parameters).family.fibre (d := 0) (sample.apply ⟨index⟩) =
      fibre (bits index) := rfl

private theorem fibre_is_unit {bit : Bool} (equal : fibre bit = Unit) : bit = true := by
  cases bit with
  | true => rfl
  | false =>
    have types : Unit = Bool := equal.symm
    have subsingle : Subsingleton Bool := types ▸ (inferInstance : Subsingleton Unit)
    exact False.elim (Bool.noConfusion (subsingle.allEq true false))

theorem pulled_domain_iff (bits : Nat → Bool) :
    (domain bits).reindex functionScope.parameters =
       functionDomain.reindex functionType.formed.projection ↔ ∀ index, bits index = true := by
  constructor
  · intro same index
    exact fibre_is_unit ((pulled_index bits index).symm.trans
      (congrArg (fun family : Fibrant.{1,0} functionScope.total =>
        family.family.fibre (d := 0) (sample.apply ⟨index⟩)) same))
  · intro all
    have exactBits : bits = fun _ => true := funext all
    rw [exactBits]
    exact (fixed.reindex_compose initial.parameters functionType.formed.projection).symm

/-- One host interprets all argument tokens; each token denotes a specified sequence of finite probes. -/
def host (probes : Nat → Nat → Bool) : Host.{0} where
  external := {
    type := fun X _ => by
      classical
      exact if agrees : base = X then some (agrees ▸ fixed) else none
    term := fun X token => by
      classical
      exact if agrees : base = X then some (agrees ▸ ⟨domain (probes token), argument (probes token)⟩) else none
  }
  identity := {
    lookup := fun _ _ => none
    names := fun _ _ _ => False
    lookup_exact := by simp
    converts := Eq
    decide := fun _ _ => Classical.propDecidable _
    sound := id
  }
  smallProduct := fun _ _ => none

def writtenFunction : RawType := .externalProduct 0 .typeUniverse

def writtenApplication (token : Nat) : RawTerm := .externalApply (.variable 0) token

def written (token : Nat) : List RawType := [writtenFunction, .decode (writtenApplication token)]

theorem function_checks (probes : Nat → Nat → Bool) :
    RawType.elaborate (host probes) initial writtenFunction = some functionType := by
  simp [RawType.elaborate, writtenFunction, host, initial, Scope.empty] <;> rfl

private theorem reads_argument (probes : Nat → Nat → Bool) (token : Nat) :
    (host probes).external.term functionScope.base token = some ⟨domain (probes token), argument (probes token)⟩ := by
  simp [host, functionScope, Scope.bind, initial, Scope.empty]

open SignatureLexicalTypeClosure (TypeAt)

theorem application_checks (probes : Nat → Nat → Bool) (token : Nat) :
    (RawTerm.code (host probes) functionScope (writtenApplication token)).isSome ↔
      ∀ index, probes token index = true := by
  classical
  rw [← pulled_domain_iff]
  unfold RawTerm.code writtenApplication
  rw [RawTerm.elaborate]
  change ((((host probes).largeApply functionScope (Value.boundVariable (TypeAt.here functionType)) token)
    |>.bind SignatureKaposiKovacsSyntax.Host.asCode).isSome ↔ _)
  unfold SignatureKaposiKovacsSyntax.Host.largeApply
  rw [reads_argument]
  change (((if equal : ((domain (probes token)).reindex functionScope.parameters =
    functionDomain.reindex functionType.formed.projection) then
      some (Value.applyAt _ TypeForm.universeType _ _
        (SignatureLargeApplication.externalArgument _ _ (equal ▸
          SignatureKaposiKovacsSyntax.ExternalTheory.pullArgument functionScope.parameters (argument (probes token)))) _)
    else none).bind SignatureKaposiKovacsSyntax.Host.asCode).isSome ↔ _)
  split
  · rename_i equal
    exact ⟨fun _ => equal, fun _ => rfl⟩
  · rename_i denied
    constructor
    · intro absent
      cases absent
    · intro impossible
      exact (denied impossible).elim

/-- Acceptance of two actual written declarations reflects equality of
    the entire external family, despite each local fibre being discrete. -/
theorem signature_checks (probes : Nat → Nat → Bool) (token : Nat) :
    (checkSignature (host probes) initial (written token)).isSome ↔
      ∀ index, probes token index = true := by
  rw [← application_checks]
  unfold written checkSignature
  rw [function_checks]
  change ((RawType.elaborate (host probes) functionScope (.decode (writtenApplication token))).bind
    (fun formed => some (functionScope.bind formed))).isSome ↔ _
  rw [RawType.elaborate]
  cases RawTerm.code (host probes) functionScope (writtenApplication token) <;> rfl

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsExternalEqualityReduction

import CubicalSignatureKaposiKovacsDeclarativeFormations
import CubicalSignatureCompleteSignature

namespace NatCubical.Glue.Sections.SignatureNativeIdentityTranslation

open PrincipalMatching PrincipalMatching.DecodedConstructors LedgerIteration
open SignatureIdentityCompiler (Context Binder)
open SignatureSurface (Term MemberAt Synthesized)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsSyntax (Host Scope)

universe m u v w

noncomputable section

/-- Every actual successful read on the left is returned unchanged on the right. -/
def Supplies {α : Type v} (source target : Option α) : Prop :=
  ∀ {value}, source = some value → target = some value

namespace Supplies

theorem self {α : Type v} (read : Option α) : Supplies read read := fun exactRead => exactRead

theorem bind {α : Type v} {β : Type w} {source target : Option α} {first next : α → Option β}
    (entry : Supplies source target) (body : ∀ value, Supplies (first value) (next value)) :
    Supplies (source.bind first) (target.bind next) := by
  intro _ found
  obtain ⟨value, entered, selected⟩ := Option.bind_eq_some_iff.mp found
  exact Option.bind_eq_some_iff.mpr ⟨value, entry entered, body value selected⟩

theorem map {α : Type v} {β : Type w} {source target : Option α} (f : α → β) (entry : Supplies source target) :
    Supplies (source.map f) (target.map f) := by
  intro _ found
  obtain ⟨value, entered, rfl⟩ := Option.map_eq_some_iff.mp found
  exact Option.map_eq_some_iff.mpr ⟨value, entry entered, rfl⟩

end Supplies

variable {Γ : Context.{u}} (host : Host.{u})

/-- The native annotated check transports a member along equality of its actual code.
    After erasure the original native core is exactly the one used by the annotated rule. -/
theorem erase_member {domain : Term Γ russellUniverse.{u}} {value : Value Γ}
    {member : MemberAt domain.name} (checked : host.atMember domain value = some member) :
    value.eraseCore = some (.member domain.name member) := by
  obtain ⟨core, erased, tested⟩ := Option.bind_eq_some_iff.mp checked
  cases core with
  | member actual input =>
    obtain ⟨converts, rfl⟩ := (host.identity.member_eq_some input member).mp tested
    have same := host.identity.sound converts
    cases same
    exact erased
  | code _ | codePath _ _ => cases tested

def codeView (reads : Option (Synthesized Γ)) : Option (Term Γ russellUniverse.{u}) :=
  reads.bind fun entry => match entry with
  | .code code => some code
  | _ => none

theorem codeView_erased (reads : Option (Value Γ)) :
    codeView (reads.bind Value.eraseCore) = reads.bind Host.asCode := by
  cases reads with
  | none => rfl
  | some value =>
    unfold codeView Host.asCode
    cases value.eraseCore with
    | none => rfl
    | some core => cases core <;> rfl

/-- The two original term frontends open exactly the same two variables of the motive. -/
theorem binder_locals (external : SignatureExternalProducts.Host.{u}) (scope : Scope.{u}) (binder : Binder scope.total) :
    (SignatureCompleteSignature.termAdapter host.identity external).extendBinder binder scope.locals =
      (scope.underMotive binder).locals := rfl

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {signature : InterleavedSignature J} {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  (environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows)
  (agrees : environment.localCompiler.identity = host.identity)

include agrees in
/-- Both J rules read the same motive and method, then call the same kernel on the same arguments. -/
theorem j_kernel (start : Synthesized Γ) (motive : (binder : Binder Γ) → Option (Synthesized binder.scope))
    (method endpoint proof : Option (Synthesized Γ)) :
    SignatureNestedInfinitary.checkJ environment start motive method endpoint proof =
      host.checkedJ start (fun binder => codeView (motive binder)) method endpoint proof := by
  unfold SignatureNestedInfinitary.checkJ Host.checkedJ
  rw [agrees]
  apply congrArg ((SignatureSurface.Binding.binderView start).bind)
  funext selected
  cases reading : motive selected.val with
  | none => simp [codeView, reading]
  | some value => cases value <;> simp [codeView, reading]

include agrees in
theorem beta_kernel (start : Synthesized Γ) (motive : (binder : Binder Γ) → Option (Synthesized binder.scope))
    (method : Option (Synthesized Γ)) :
    SignatureNestedInfinitary.checkJBeta environment start motive method =
      host.checkedBeta start (fun binder => codeView (motive binder)) method := by
  unfold SignatureNestedInfinitary.checkJBeta Host.checkedBeta
  rw [agrees]
  apply congrArg ((SignatureSurface.Binding.fromPoint start).bind)
  funext selected
  cases reading : motive selected with
  | none => simp [codeView, reading]
  | some value => cases value <;> simp [codeView, reading]

theorem j_replays (start : Synthesized Γ)
    {native lexical : (binder : Binder Γ) → Option (Term binder.scope russellUniverse.{u})}
    {method methodAt endpoint endpointAt proof proofAt : Option (Synthesized Γ)}
    (motive : ∀ binder, Supplies (native binder) (lexical binder))
    (methods : Supplies method methodAt) (endpoints : Supplies endpoint endpointAt) (paths : Supplies proof proofAt) :
    Supplies (host.checkedJ start native method endpoint proof) (host.checkedJ start lexical methodAt endpointAt proofAt) := by
  unfold Host.checkedJ
  exact Supplies.bind (Supplies.self _) fun binder =>
    Supplies.bind (motive binder.val) fun code =>
      Supplies.bind methods fun selected =>
        Supplies.bind (Supplies.self (SignatureSurface.Binding.motive host.identity binder.val code selected)) fun _ =>
          Supplies.bind endpoints fun _ => Supplies.bind paths fun _ => Supplies.self _

theorem beta_replays (start : Synthesized Γ)
    {native lexical : (binder : Binder Γ) → Option (Term binder.scope russellUniverse.{u})}
    {method methodAt : Option (Synthesized Γ)}
    (motive : ∀ binder, Supplies (native binder) (lexical binder)) (methods : Supplies method methodAt) :
    Supplies (host.checkedBeta start native method) (host.checkedBeta start lexical methodAt) := by
  unfold Host.checkedBeta
  exact Supplies.bind (Supplies.self _) fun binder =>
    Supplies.bind (motive binder) fun code =>
      Supplies.bind methods fun selected =>
        Supplies.bind (Supplies.self (SignatureSurface.Binding.motive host.identity binder code selected)) fun _ => Supplies.self _

end
end NatCubical.Glue.Sections.SignatureNativeIdentityTranslation

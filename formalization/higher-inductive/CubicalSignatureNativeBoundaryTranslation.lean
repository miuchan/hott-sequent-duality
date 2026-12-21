import CubicalSignatureNativeIdentityTranslation

namespace NatCubical.Glue.Sections.SignatureNativeBoundaryTranslation

open PrincipalMatching PrincipalMatching.DecodedConstructors LedgerIteration
open SignatureIdentityCompiler (Context Binder)
open SignatureSurface (Term MemberAt Synthesized)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDeclarativeFormations (memberRefl_exact codeRefl_exact memberReflexivity codeReflexivity)
open SignatureNativeIdentityTranslation (Supplies erase_member codeView codeView_erased j_kernel beta_kernel j_replays beta_replays)

universe m u

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  {registry : HeadResolution.Registry signature}

/-- Translate the native term, keeping lexical indices and advancing the depth of locally bound
    signature variables under the two motive binders. A selected constructor spelling can replace its spine. -/
def translate (select : Nat → RawTerm → Option (SignatureCompleteTerms.Raw registry)) :
    Nat → RawTerm → SignatureCompleteTerms.Raw registry
  | depth, source =>
    match select depth source with
    | some selected => selected
    | none => match source with
      | .variable index => .localVar index
      | .positiveApply function argument => .positiveApply (translate select depth function) (translate select depth argument)
      | .memberIdentity _ first next => .memberIdentity (translate select depth first) (translate select depth next)
      | .memberRefl _ point | .codeRefl point => .refl (translate select depth point)
      | .memberJ _ point motive method endpoint proof | .codeJ point motive method endpoint proof =>
        .j (translate select depth point) (translate select (depth + 2) motive) (translate select depth method)
          (translate select depth endpoint) (translate select depth proof)
      | .memberBeta _ point motive method | .codeBeta point motive method =>
        .jBeta (translate select depth point) (translate select (depth + 2) motive) (translate select depth method)
      | .externalApply function token => .externalLargeApply (translate select depth function) token
      | .infinitaryProduct token body => .externalProduct token (translate select depth body)
      | .infinitaryApply function token => .externalApply (translate select depth function) token
termination_by structural _depth source => source

noncomputable section

variable (host : Host.{u}) {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  (environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows)
  (external : SignatureExternalProducts.Host.{u}) (full : FullTarget rows (domains.templates C))
  (supplier : SignatureCompleteTerms.Supplier registry environment Value)
  (output : SignatureCompleteTerms.OutputReader environment Value)
  (select : Nat → RawTerm → Option (SignatureCompleteTerms.Raw registry))

set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter environment.localCompiler.identity external
set_option hygiene false in
local notation "Native" current:arg source:arg => RawTerm.elaborate host current source
set_option hygiene false in
local notation "Target" current:arg source:arg => SignatureCompleteTerms.elaborateWithOutput registry environment external
  full supplier (Adapter) output (current).total (current).locals source
set_option hygiene false in
local notation "Replay" depth:arg current:arg source:arg => Supplies (Native current source)
  (Target current (translate select depth source))

/-- The small application in the guarded frontend sees only the visible product head and the
    contextual argument chosen by its external host. -/
def smallApplication (external : SignatureExternalProducts.Host.{u}) {Γ : Context.{u}} (function : Value Γ) (token : Nat) :
    Option (Value Γ) := do
  let .member code member ← function.eraseCore | none
  let head ← external.product Γ code
  let argument ← external.argument Γ head.product.domain token
  return .core (head.apply member argument)

/-- Compare the host operations used by the ordinary term rules at reached contexts. -/
structure PrimitiveRules (admitted : Nat → Scope.{u} → Prop) : Prop where
  identity : environment.localCompiler.identity = host.identity
  reflexive : ∀ {Γ : Context.{u}} (code : Map Γ russellUniverse.{u}), host.identity.converts code code
  motiveScope : ∀ {depth scope}, admitted depth scope → ∀ binder : Binder scope.total,
    admitted (depth + 2) (scope.underMotive binder)
  externalScope : ∀ {depth scope} (token : Nat) {domain}, admitted depth scope →
    host.external.type scope.base token = some domain → admitted depth (scope.underExternal domain)
  externalDomain : ∀ {depth scope} (token : Nat) {domain}, admitted depth scope →
    host.external.type scope.base token = some domain → external.domain scope.total token = some (domain.reindex scope.parameters)
  largeApplication : ∀ {depth scope} (function : Value scope.total) (token : Nat), admitted depth scope →
    Supplies (host.largeApply scope function token) (Value.externalLargeApply external function token)
  smallApplication : ∀ {depth scope} (written : RawTerm) (function : Value scope.total) (token : Nat),
    admitted depth scope → Supplies ((host.smallApplyWithOrigin scope function token).orElse fun _ => host.smallApplyComputed scope function token
      fun _ => (RawTerm.readComputedProductProvenance host scope written).map Host.ComputedProductProvenance.head)
      (smallApplication external function token)
/-- The selected-spelling rule can use already checked proper source subterms. -/
def ProperReads (admitted : Nat → Scope.{u} → Prop) (source : RawTerm) : Prop :=
  ∀ child, sizeOf child < sizeOf source → ∀ depth scope, admitted depth scope → Replay depth scope child

def SelectedRules (admitted : Nat → Scope.{u} → Prop) : Prop :=
  ∀ (depth : Nat) (scope : Scope.{u}) (source : RawTerm) {written : SignatureCompleteTerms.Raw registry},
    admitted depth scope → select depth source = some written →
    ProperReads host environment external full supplier output select admitted source →
    Supplies (Native scope source) (Target scope written)

structure Rules (admitted : Nat → Scope.{u} → Prop) : Prop extends PrimitiveRules host environment external admitted where
  selected : ∀ (depth : Nat) (scope : Scope.{u}) (source : RawTerm) {written : SignatureCompleteTerms.Raw registry},
    admitted depth scope → select depth source = some written → Supplies (Native scope source) (Target scope written)

private theorem erased {Γ : Context.{u}} {source target : Option (Value Γ)} (body : Supplies source target) :
    Supplies (source.bind Value.eraseCore) (target.bind Value.eraseCore) :=
  Supplies.bind body (fun actual => Supplies.self actual.eraseCore)

private theorem code_erased {Γ : Context.{u}} {source target : Option (Value Γ)} (body : Supplies source target) :
    Supplies (source.bind Host.asCode) (codeView (target.bind Value.eraseCore)) := by
  rw [codeView_erased]
  exact Supplies.bind body (fun actual => Supplies.self (Host.asCode actual))

private theorem member_erased {Γ : Context.{u}} {source target : Option (Value Γ)} (agrees : Supplies source target)
    {code : Term Γ russellUniverse.{u}} {member : MemberAt code.name}
    (found : source.bind (host.atMember code) = some member) :
    target.bind Value.eraseCore = some (.member code.name member) := by
  obtain ⟨value, read, checked⟩ := Option.bind_eq_some_iff.mp found
  exact Option.bind_eq_some_iff.mpr ⟨value, agrees read, erase_member host checked⟩

private theorem code_origin {Γ : Context.{u}} {source target : Option (Value Γ)} (agrees : Supplies source target)
    {code : Term Γ russellUniverse.{u}} (found : source.bind Host.asCode = some code) :
    target.bind Value.eraseCore = some (.code code) := by
  obtain ⟨value, read, checked⟩ := Option.bind_eq_some_iff.mp found
  refine Option.bind_eq_some_iff.mpr ⟨value, agrees read, ?_⟩
  unfold Host.asCode at checked
  obtain ⟨core, actual, selected⟩ := Option.bind_eq_some_iff.mp checked
  cases core with
  | code name =>
    cases Option.some.inj selected
    exact actual
  | member _ _ | codePath _ _ => cases selected

private theorem ordinary_same_code {Γ : Context.{u}} {code : Map Γ russellUniverse.{u}}
    (reflexive : host.identity.converts code code) (first next : MemberAt code) :
    SignatureSurface.Binding.ordinaryIdentity host.identity (.member code first) (.member code next) =
      some (.named (SignatureSurface.Binding.memberMeaning first next).code) := by
  have found : host.identity.member next = some next :=
    (host.identity.member_eq_some next next).mpr ⟨reflexive, rfl⟩
  change (host.identity.member next).bind (fun member => some (Term.named (SignatureSurface.Binding.memberMeaning first member).code)) = _
  rw [found]
  rfl

variable {admitted : Nat → Scope.{u} → Prop}
  (rules : PrimitiveRules host environment external admitted)

include rules in
set_option maxHeartbeats 1800000 in
private theorem elaborate_step
    (selectedRules : SelectedRules host environment external full supplier output select admitted)
    (source : RawTerm) (depth : Nat) (scope : Scope.{u})
    (entered : admitted depth scope)
    (recursive : ProperReads host environment external full supplier output select admitted source) : Replay depth scope source := by
  cases source with
  | «variable» index =>
    rw [translate]
    split
    · rename_i written selected
      exact @selectedRules depth scope (.variable index) written entered selected recursive
    · exact Supplies.self _
  | positiveApply function argument =>
    have fnIH := @recursive function (by simp_wf <;> omega)
    have argIH := @recursive argument (by simp_wf <;> omega)
    rw [translate]
    split
    · rename_i written selected
      exact @selectedRules depth scope (_ : RawTerm) written entered selected recursive
    · rw [RawTerm.elaborate, SignatureCompleteTerms.elaborateWithOutput]
      exact @Supplies.bind _ _ _ _ _ _ (fnIH depth scope entered) fun fn => Supplies.bind (argIH depth scope entered) fun arg => by
        change Supplies (Value.positiveApply host.identity fn arg) (Value.positiveApply environment.localCompiler.identity fn arg)
        rw [rules.identity]
        exact Supplies.self _
  | memberIdentity code first next =>
    have firstIH := @recursive first (by simp_wf <;> omega)
    have nextIH := @recursive next (by simp_wf <;> omega)
    rw [translate]
    split
    · rename_i written selected
      exact @selectedRules depth scope (_ : RawTerm) written entered selected recursive
    · intro value found
      obtain ⟨domain, _, left, right, leftAt, rightAt, rfl⟩ := (RawTerm.member_identity_iff host scope _ _ _ _).mp found
      rw [SignatureCompleteTerms.elaborateWithOutput]
      change ((Target scope (translate select depth first)).bind Value.eraseCore).bind (fun a =>
        ((Target scope (translate select depth next)).bind Value.eraseCore).bind (fun b =>
          (SignatureSurface.Binding.ordinaryIdentity environment.localCompiler.identity a b).bind fun term =>
          some (Value.core (.code term)))) = _
      rw [member_erased host (firstIH depth scope entered) leftAt, Option.bind_some,
        member_erased host (nextIH depth scope entered) rightAt, Option.bind_some, rules.identity,
        ordinary_same_code host (rules.reflexive domain.name) left right]
      rfl
  | memberRefl code point =>
    have pointIH := @recursive point (by simp_wf <;> omega)
    rw [translate]
    split
    · rename_i written selected
      exact @selectedRules depth scope (_ : RawTerm) written entered selected recursive
    · intro value found
      obtain ⟨domain, member, _, named, rfl⟩ := (memberRefl_exact host scope).mp found
      rw [SignatureCompleteTerms.elaborateWithOutput]
      change ((Target scope (translate select depth point)).bind Value.eraseCore).bind _ = _
      rw [member_erased host (pointIH depth scope entered) named]
      rfl
  | codeRefl point =>
    have pointIH := @recursive point (by simp_wf <;> omega)
    rw [translate]
    split
    · rename_i written selected
      exact @selectedRules depth scope (_ : RawTerm) written entered selected recursive
    · intro value found
      obtain ⟨code, selected, rfl⟩ := (codeRefl_exact host scope).mp found
      rw [SignatureCompleteTerms.elaborateWithOutput]
      change ((Target scope (translate select depth point)).bind Value.eraseCore).bind _ = _
      rw [code_origin (pointIH depth scope entered) selected]
      rfl
  | memberJ code point motive method endpoint proof =>
    have pointIH := @recursive point (by simp_wf <;> omega)
    have motiveIH := @recursive motive (by simp_wf <;> omega)
    have methodIH := @recursive method (by simp_wf <;> omega)
    have endpointIH := @recursive endpoint (by simp_wf <;> omega)
    have proofIH := @recursive proof (by simp_wf <;> omega)
    rw [translate]
    split
    · rename_i written selected
      exact @selectedRules depth scope (_ : RawTerm) written entered selected recursive
    · intro value found
      obtain ⟨domain, member, _, named, result, kernel, rfl⟩ := (RawTerm.member_j_iff host scope _ _ _ _ _ _ _).mp found
      rw [SignatureCompleteTerms.elaborateWithOutput]
      change ((Target scope (translate select depth point)).bind Value.eraseCore).bind _ = _
      rw [member_erased host (pointIH depth scope entered) named, Option.bind_some, j_kernel host environment rules.identity]
      exact Supplies.map Value.core
        (j_replays host (.member domain.name member) (fun binder => code_erased (motiveIH (depth + 2) (scope.underMotive binder) (rules.motiveScope entered binder)))
          (erased (methodIH depth scope entered)) (erased (endpointIH depth scope entered)) (erased (proofIH depth scope entered)))
        (congrArg (Option.map Value.core) kernel)
  | codeJ point motive method endpoint proof =>
    have pointIH := @recursive point (by simp_wf <;> omega)
    have motiveIH := @recursive motive (by simp_wf <;> omega)
    have methodIH := @recursive method (by simp_wf <;> omega)
    have endpointIH := @recursive endpoint (by simp_wf <;> omega)
    have proofIH := @recursive proof (by simp_wf <;> omega)
    rw [translate]
    split
    · rename_i written selected
      exact @selectedRules depth scope (_ : RawTerm) written entered selected recursive
    · intro value found
      rw [RawTerm.elaborate] at found
      obtain ⟨code, named, kernel⟩ := Option.bind_eq_some_iff.mp found
      rw [SignatureCompleteTerms.elaborateWithOutput]
      change ((Target scope (translate select depth point)).bind Value.eraseCore).bind _ = _
      rw [code_origin (pointIH depth scope entered) named, Option.bind_some, j_kernel host environment rules.identity]
      exact Supplies.map Value.core
        (j_replays host (.code code) (fun binder => code_erased (motiveIH (depth + 2) (scope.underMotive binder) (rules.motiveScope entered binder)))
          (erased (methodIH depth scope entered)) (erased (endpointIH depth scope entered)) (erased (proofIH depth scope entered))) kernel
  | memberBeta code point motive method =>
    have pointIH := @recursive point (by simp_wf <;> omega)
    have motiveIH := @recursive motive (by simp_wf <;> omega)
    have methodIH := @recursive method (by simp_wf <;> omega)
    rw [translate]
    split
    · rename_i written selected
      exact @selectedRules depth scope (_ : RawTerm) written entered selected recursive
    · intro value found
      rw [RawTerm.elaborate] at found
      obtain ⟨domain, _, success⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨member, named, kernel⟩ := Option.bind_eq_some_iff.mp success
      rw [SignatureCompleteTerms.elaborateWithOutput]
      change ((Target scope (translate select depth point)).bind Value.eraseCore).bind _ = _
      rw [member_erased host (pointIH depth scope entered) named, Option.bind_some, beta_kernel host environment rules.identity]
      exact Supplies.map Value.core
        (beta_replays host (.member domain.name member)
          (fun binder => code_erased (motiveIH (depth + 2) (scope.underMotive binder) (rules.motiveScope entered binder))) (erased (methodIH depth scope entered))) kernel
  | codeBeta point motive method =>
    have pointIH := @recursive point (by simp_wf <;> omega)
    have motiveIH := @recursive motive (by simp_wf <;> omega)
    have methodIH := @recursive method (by simp_wf <;> omega)
    rw [translate]
    split
    · rename_i written selected
      exact @selectedRules depth scope (_ : RawTerm) written entered selected recursive
    · intro value found
      rw [RawTerm.elaborate] at found
      obtain ⟨code, named, kernel⟩ := Option.bind_eq_some_iff.mp found
      rw [SignatureCompleteTerms.elaborateWithOutput]
      change ((Target scope (translate select depth point)).bind Value.eraseCore).bind _ = _
      rw [code_origin (pointIH depth scope entered) named, Option.bind_some, beta_kernel host environment rules.identity]
      exact Supplies.map Value.core
        (beta_replays host (.code code) (fun binder => code_erased (motiveIH (depth + 2) (scope.underMotive binder) (rules.motiveScope entered binder)))
          (erased (methodIH depth scope entered))) kernel
  | externalApply function token =>
    have fnIH := @recursive function (by simp_wf <;> omega)
    rw [translate]
    split
    · rename_i written selected
      exact @selectedRules depth scope (_ : RawTerm) written entered selected recursive
    · rw [RawTerm.elaborate, SignatureCompleteTerms.elaborateWithOutput]
      exact @Supplies.bind _ _ _ _ _ _ (fnIH depth scope entered) fun actual => rules.largeApplication actual token entered
  | infinitaryProduct token body =>
    have bodyIH := @recursive body (by simp_wf <;> omega)
    rw [translate]
    split
    · rename_i written selected
      exact @selectedRules depth scope (_ : RawTerm) written entered selected recursive
    · intro value found
      obtain ⟨domain, named, codomain, accepted, rfl⟩ := (RawTerm.infinitary_product_iff host scope _ _ _).mp found
      rw [SignatureCompleteTerms.elaborateWithOutput, rules.externalDomain token entered named]
      change ((Target (scope.underExternal domain) (translate select depth body)).bind Value.eraseCore).bind _ = _
      rw [code_origin (bodyIH depth (scope.underExternal domain) (rules.externalScope token entered named)) accepted]
      rfl
  | infinitaryApply function token =>
    have fnIH := @recursive function (by simp_wf <;> omega)
    rw [translate]
    split
    · rename_i written selected
      exact @selectedRules depth scope (_ : RawTerm) written entered selected recursive
    · rw [RawTerm.elaborate, SignatureCompleteTerms.elaborateWithOutput]
      simp only [Option.bind_eq_bind, Option.bind_assoc]
      exact @Supplies.bind _ _ _ _ _ _ (fnIH depth scope entered) fun actual => rules.smallApplication function actual token entered

include rules in
/-- Replay at a selected constructor obtains the recursive agreement by well-founded descent along
    its actual source operands. Ordinary rules still use their original contextual children. -/
theorem elaborate_replays_with_proper
    (selectedRules : SelectedRules host environment external full supplier output select admitted)
    (source : RawTerm) (depth : Nat) (scope : Scope.{u}) (entered : admitted depth scope) : Replay depth scope source :=
  elaborate_step host environment external full supplier output select rules selectedRules source depth scope entered
    (fun child _proper childDepth childScope inside =>
      elaborate_replays_with_proper selectedRules child childDepth childScope inside)
termination_by sizeOf source
decreasing_by exact _proper

/-- Replay with an independently checked selected-spelling comparison. -/
theorem elaborate_replays (rules : Rules host environment external full supplier output select admitted)
    (source : RawTerm) (depth : Nat) (scope : Scope.{u}) (entered : admitted depth scope) : Replay depth scope source :=
  elaborate_replays_with_proper host environment external full supplier output select rules.toPrimitiveRules
    (fun depth scope source {_} entered found _ => rules.selected depth scope source entered found) source depth scope entered

end
end NatCubical.Glue.Sections.SignatureNativeBoundaryTranslation

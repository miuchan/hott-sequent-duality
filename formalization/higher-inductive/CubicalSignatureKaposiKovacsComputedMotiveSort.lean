import CubicalSignatureKaposiKovacsSyntax

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsSyntax

open SignatureIdentityCompiler SignatureSurface SignatureLexicalTypeClosure

universe u

private theorem applyCode_not_code {Γ : Context.{u}} (host : SignatureSurface.Host.{u})
    (start : Term Γ russellUniverse.{u}) (motive : MotiveJudgement (.codes start.name))
    (body : Expr motive.code) (method : Expr motive.method) (endpoint proof : Synthesized Γ)
    (result : Term Γ russellUniverse.{u}) :
    Binding.applyCode host start motive body method endpoint proof ≠ some (.code result) := by
  intro found
  cases endpoint <;> cases proof <;> simp [Binding.applyCode, Option.bind_eq_some_iff] at found
  rename_i endpoint identity proof
  obtain ⟨lower, _, upper, _, impossible⟩ := found
  cases impossible

private theorem applyMember_not_code {Γ : Context.{u}} (host : SignatureSurface.Host.{u})
    {code : Map Γ russellUniverse.{u}} (start : MemberAt code)
    (motive : MotiveJudgement (.members code start.term.name start.atParameter))
    (body : Expr motive.code) (method : Expr motive.method) (endpoint proof : Synthesized Γ)
    (result : Term Γ russellUniverse.{u}) :
    Binding.applyMember host start motive body method endpoint proof ≠ some (.code result) := by
  intro found
  cases endpoint <;> cases proof <;> simp [Binding.applyMember, Option.bind_eq_some_iff] at found
  rename_i endpointCode endpoint proofCode proof
  obtain ⟨target, _, equal, _, impossible⟩ := found
  cases impossible

private theorem eliminate_not_code {Γ : Context.{u}} (host : SignatureSurface.Host.{u})
    (point : Synthesized Γ) (binder : Binder Γ) (formed : Binding.fromPoint point = some binder)
    (motive : MotiveJudgement binder) (body : Expr motive.code) (method : Expr motive.method)
    (endpoint proof : Synthesized Γ) (result : Term Γ russellUniverse.{u}) :
    Binding.eliminate host point binder formed motive body method endpoint proof ≠ some (.code result) := by
  cases point with
  | code start =>
    cases Option.some.inj formed
    exact applyCode_not_code host start motive body method endpoint proof result
  | member code start =>
    cases Option.some.inj formed
    exact applyMember_not_code host start motive body method endpoint proof result
  | codePath _ _ => cases formed

/-- Based elimination in either identity sort returns a decoded member. The
    code reader must therefore decline the result of that elimination. -/
theorem Host.checkedJ_asCode {Γ : Context.{u}} (host : Host.{u}) (start : Synthesized Γ)
    (motive : (binder : Binder Γ) → Option (Term binder.scope russellUniverse.{u}))
    (method endpoint proof : Option (Synthesized Γ)) :
    ((host.checkedJ start motive method endpoint proof).map Value.core).bind Host.asCode = none := by
  cases outcome : host.checkedJ start motive method endpoint proof with
  | none => rfl
  | some result =>
    cases result with
    | member _ _ => rfl
    | codePath _ _ => rfl
    | code result =>
      simp only [Host.checkedJ, Option.bind_eq_bind, Option.bind_eq_some_iff] at outcome
      obtain ⟨binder, _, body, _, methodValue, _, extracted, _, target, _, identity, _, evaluated⟩ := outcome
      rcases extracted with ⟨prepared, interpreted, checkedMethod⟩
      exact (eliminate_not_code host.identity start binder.val binder.property prepared interpreted checkedMethod
        target identity result evaluated).elim

/-- A syntactic (J) on a universe path is an ordinary member at its
    selected motive code, so it does not itself form an infinitary codomain. -/
theorem RawTerm.code_codeJ {Γ : Scope.{u}} (host : Host.{u}) (point motive method endpoint proof : RawTerm) :
    RawTerm.code host Γ (.codeJ point motive method endpoint proof) = none := by
  change ((RawTerm.elaborate host Γ (.codeJ point motive method endpoint proof)).bind Host.asCode) = none
  rw [RawTerm.elaborate]
  cases atPoint : (RawTerm.elaborate host Γ point).bind Host.asCode with
  | none => rfl
  | some code =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    exact host.checkedJ_asCode (.code code) _ _ _ _

/-- A syntactic (J) on a decoded path likewise does not return a code. -/
theorem RawTerm.code_memberJ {Γ : Scope.{u}} (host : Host.{u})
    (type point motive method endpoint proof : RawTerm) :
    RawTerm.code host Γ (.memberJ type point motive method endpoint proof) = none := by
  change ((RawTerm.elaborate host Γ (.memberJ type point motive method endpoint proof)).bind Host.asCode) = none
  rw [RawTerm.elaborate]
  cases atType : (RawTerm.elaborate host Γ type).bind Host.asCode with
  | none => rfl
  | some code =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    cases atPoint : (RawTerm.elaborate host Γ point).bind (host.atMember code) with
    | none => rfl
    | some pointValue =>
      simp only [Option.bind_some]
      exact host.checkedJ_asCode (.member code.name pointValue) _ _ _ _

/-- The external domain may exist, but a bare universe-identity eliminator
    in the written codomain cannot form a small product. -/
theorem RawTerm.code_infinitaryProduct_codeJ {Γ : Scope.{u}} (host : Host.{u})
    (token : Nat) (point motive method endpoint proof : RawTerm) :
    RawTerm.code host Γ (.infinitaryProduct token (.codeJ point motive method endpoint proof)) = none := by
  change ((RawTerm.elaborate host Γ (.infinitaryProduct token (.codeJ point motive method endpoint proof))).bind
    Host.asCode) = none
  rw [RawTerm.elaborate]
  cases selected : host.external.type Γ.base token with
  | none => rfl
  | some domain =>
    change ((RawTerm.code host (Γ.underExternal domain) (.codeJ point motive method endpoint proof)).map
      (fun body => Value.core (.code (SignatureExternalProducts.Product.form ⟨domain.reindex Γ.parameters, body⟩)))).bind
        Host.asCode = none
    rw [RawTerm.code_codeJ]
    rfl

end NatCubical.Glue.Sections.SignatureKaposiKovacsSyntax

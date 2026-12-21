import CubicalSignatureLargeFormations

namespace NatCubical.Glue.Sections.SignatureLargeApplication

open SignatureIdentityCompiler SignatureLargeFormations SignatureSurface
open ConstructorIdentityIntegration (NamedLine)
open BoundSides (CubeSub)

universe u

abbrev Over {Γ Δ A : Context.{u}} (projection : Map A Γ) (change : Map Δ Γ) (value : Term Δ A) :=
  ∀ {d} (parameter : Δ.At d), projection.apply (value.name.apply parameter) = change.apply parameter

section Evaluation

variable {Γ Δ : Context.{u}} {A B : Context.{u}} (a : Map A Γ) (b : Map B A)

private abbrev applicationScope := a.pullback (DependentProduct.displayed a b).projection

/-- The evaluation head acts on the actual paired function and
argument, together with their agreement over the parameters. -/
private def evaluate : Map (applicationScope a b) B where
  apply pair := DependentProduct.evaluate pair.val.1 pair.val.2 pair.property
  natural pair sub := DependentProduct.evaluate_natural pair.val.1 pair.val.2 pair.property sub
    ((applicationScope a b).restrict pair sub).property

private def pair (function : Map Δ (DependentProduct.displayed a b).total)
    (argument : Map Δ A)
    (agree : ∀ {d} (parameter : Δ.At d), a.apply (argument.apply parameter) = (function.apply parameter).1) :
    Map Δ (applicationScope a b) where
  apply parameter := ⟨(function.apply parameter, argument.apply parameter), agree parameter⟩
  natural parameter sub := Subtype.ext (Prod.ext (function.natural parameter sub) (argument.natural parameter sub))

private def applyNames (function : Map Δ (DependentProduct.displayed a b).total) (argument : Map Δ A)
    (agree : ∀ {d} (parameter : Δ.At d), a.apply (argument.apply parameter) = (function.apply parameter).1) : Term Δ B :=
  ⟨(pair a b function argument agree).thenMap (evaluate a b), .substitute (.named (evaluate a b)) (.named _)⟩

end Evaluation

section Product

variable {Γ Δ : Context.{u}} {domain : Fibrant.{u+1,u} Γ}
  (change : Map Δ Γ) (codomain : Formed domain.family.total)
  (function : Term Δ (Formed.product domain codomain).total)
  (functionOver : Over (Formed.product domain codomain).projection change function)
  (argument : Term Δ domain.family.total) (argumentOver : Over domain.family.projection change argument)

def apply : Term Δ codomain.total := by
  cases codomain with
  | small value =>
    exact applyNames domain.family.projection value.family.projection function.name argument.name
      (fun parameter => (argumentOver parameter).trans (functionOver parameter).symm)
  | large value =>
    exact applyNames domain.family.projection value.family.projection function.name argument.name
      (fun parameter => (argumentOver parameter).trans (functionOver parameter).symm)

theorem apply_at : Over codomain.projection argument.name
    (apply change codomain function functionOver argument argumentOver) := by
  intro d parameter
  cases codomain <;> exact DependentProduct.evaluate_at (function.name.apply parameter) (argument.name.apply parameter)
    ((argumentOver parameter).trans (functionOver parameter).symm)

theorem apply_compiles_cut :
    ∃ (scope : Context.{u}) (head : Map scope codomain.total) (incoming : Map Δ scope),
      (apply change codomain function functionOver argument argumentOver).expr.compile.code =
        .cut (.read head) (.read incoming) := by
  cases codomain with
  | small value =>
    exact ⟨_, evaluate domain.family.projection value.family.projection,
      pair domain.family.projection value.family.projection function.name argument.name
        (fun parameter => (argumentOver parameter).trans (functionOver parameter).symm), rfl⟩
  | large value =>
    exact ⟨_, evaluate domain.family.projection value.family.projection,
      pair domain.family.projection value.family.projection function.name argument.name
        (fun parameter => (argumentOver parameter).trans (functionOver parameter).symm), rfl⟩

theorem apply_executes_at (parameter : Δ.At d) :
    codomain.projection.apply ((apply change codomain function functionOver argument argumentOver).expr.compile.code.execute.apply
      parameter) = argument.name.apply parameter := by
  rw [(apply change codomain function functionOver argument argumentOver).expr.compile.exactName]
  exact apply_at change codomain function functionOver argument argumentOver parameter

def weakenTerm {Ω A : Context.{u}} (next : Map Ω Δ) (value : Term Δ A) : Term Ω A :=
  ⟨next.thenMap value.name, .substitute value.expr (.named next)⟩

theorem apply_weaken {Ω : Context.{u}} (next : Map Ω Δ) :
    (apply (next.thenMap change) codomain (weakenTerm next function) (fun point => functionOver (next.apply point))
      (weakenTerm next argument) (fun point => argumentOver (next.apply point))).name =
      next.thenMap (apply change codomain function functionOver argument argumentOver).name := by
  cases codomain <;> apply Map.equal_of_apply_eq <;> intro d point <;> rfl

/-- Execute the cut after two arbitrary weakenings. Both operands are
the original checked names precomposed with the actual substitutions. -/
theorem apply_executes_composite {Ω Ξ : Context.{u}} (first : Map Ω Δ) (next : Map Ξ Ω) :
    let localFunction := weakenTerm next (weakenTerm first function)
    let localArgument := weakenTerm next (weakenTerm first argument)
    let base := next.thenMap (first.thenMap change)
    (apply base codomain localFunction (fun point => functionOver (first.apply (next.apply point)))
      localArgument (fun point => argumentOver (first.apply (next.apply point)))).expr.compile.code.execute =
      next.thenMap (first.thenMap (apply change codomain function functionOver argument argumentOver).expr.compile.code.execute) := by
  simp only [Compilation.exactName]
  cases codomain <;> apply Map.equal_of_apply_eq <;> intro d parameter <;> rfl

end Product

section Arguments

variable {Γ Δ : Context.{u}} (change : Map Δ Γ)

/-- An external argument checked in the reindexed domain supplies its
actual value in the original domain, over the current parameters. -/
def externalArgument (domain : Fibrant.{u+1,u} Γ)
    (argument : SignatureExternalProducts.Argument (domain.reindex change)) :
    Term Δ domain.family.total :=
  argument.term.follow (domain.family.reindexFamilyMap change).value

theorem externalArgument_at (domain : Fibrant.{u+1,u} Γ)
    (argument : SignatureExternalProducts.Argument (domain.reindex change)) :
    Over domain.family.projection change (externalArgument change domain argument) := by
  intro d parameter
  exact ((domain.family.reindexFamilyMap change).over (argument.term.name.apply parameter)).trans
    (congrArg change.apply (argument.over parameter))

/-- An argument checked at the transported Russell code also reads
back as a section in the original decoded domain. -/
def decodedArgument (code : Term Γ russellUniverse.{u}) (argument : MemberAt (change.thenMap code.name)) :
    Term Δ (Russell.decodeFibrant code.name).family.total :=
  argument.term.follow (SignatureLexical.decodedMap change code.name).value

theorem decodedArgument_at (code : Term Γ russellUniverse.{u}) (argument : MemberAt (change.thenMap code.name)) :
    Over (Russell.decodeFibrant code.name).family.projection change (decodedArgument change code argument) := by
  intro d parameter
  exact ((SignatureLexical.decodedMap change code.name).over (argument.term.name.apply parameter)).trans
    (congrArg change.apply (argument.atParameter parameter))

end Arguments

section CodePath

variable {Γ Δ : Context.{u}} (change : Map Δ Γ) (identity : CodeIdentity Γ)
  (proof : Term Δ identity.family.total) (over : Over identity.family.projection change proof)

/-- Recover the actual named line from a code path at a changed base
parameter. The projected proof determines the original endpoints. -/
def codePathLine : NamedLine Δ russellUniverse.{u} where
  value parameter := (proof.name.apply parameter).2.value.2
  natural parameter sub :=
    congrArg (fun value : identity.family.total.At _ => value.2.value.2) (proof.name.natural parameter sub)
  endpoint side := if side then change.thenMap identity.next else change.thenMap identity.first
  end_at parameter side := by
    let member := (proof.name.apply parameter).2
    have ends := congrArg (fun value : identity.binder.pointed.total.At _ => value.2) (member.endpoint side)
    cases side
    · exact ends.trans (congrArg identity.first.apply (over parameter))
    · exact ends.trans (congrArg identity.next.apply (over parameter))

def reflectCodePath : Synthesized Δ :=
  let line := codePathLine change identity proof over
  .codePath line.codeIdentity ⟨Term.named line.codeProof, fun _ => rfl⟩

theorem codePathLine_first : (codePathLine change identity proof over).codeIdentity.first = change.thenMap identity.first := rfl

theorem codePathLine_next : (codePathLine change identity proof over).codeIdentity.next = change.thenMap identity.next := rfl

end CodePath

end NatCubical.Glue.Sections.SignatureLargeApplication

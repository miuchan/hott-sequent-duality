import CubicalSignatureComputationScopeReindex

namespace NatCubical.Glue.Sections.SignatureLexicalRecheckAssembly

open SignatureIdentityCompiler (Context)
open SignatureSurface
open SignatureLexicalTypeClosure (Value)
open SignatureComputationScopeReindex (ValueRelation)

universe u p q

noncomputable section

/-- A successful old option has a related actual target result. -/
def ReadAgrees {A : Type p} {B : Type q} (related : A → B → Prop) (old : Option A) (next : Option B) : Prop :=
  ∀ value, old = some value → ∃ shifted, next = some shifted ∧ related value shifted

theorem ReadAgrees.bind {A C : Type p} {B D : Type q} {between : A → B → Prop} {result : C → D → Prop}
    {old : Option A} {next : Option B} {first : A → Option C} {second : B → Option D}
    (reads : ReadAgrees between old next)
    (kernel : ∀ value shifted, between value shifted → ReadAgrees result (first value) (second shifted)) :
    ReadAgrees result (old.bind first) (next.bind second) := by
  intro prior found
  obtain ⟨value, atOperand, atResult⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨shifted, targetOperand, compared⟩ := reads value atOperand
  obtain ⟨computed, targetResult, agrees⟩ := kernel value shifted compared prior atResult
  exact ⟨computed, Option.bind_eq_some_iff.mpr ⟨shifted, targetOperand, targetResult⟩, agrees⟩

theorem ReadAgrees.map {A C : Type p} {B D : Type q} {between : A → B → Prop} {result : C → D → Prop}
    {old : Option A} {next : Option B} {first : A → C} {second : B → D}
    (reads : ReadAgrees between old next)
    (kernel : ∀ value shifted, between value shifted → result (first value) (second shifted)) :
    ReadAgrees result (old.map first) (next.map second) := by
  intro prior found
  obtain ⟨value, atOperand, rfl⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨shifted, targetOperand, compared⟩ := reads value atOperand
  exact ⟨second shifted, Option.map_eq_some_iff.mpr ⟨shifted, targetOperand, rfl⟩, kernel value shifted compared⟩

abbrev CoreRelation := ∀ {Γ Δ : Context.{u}}, Map Δ Γ → Synthesized Γ → Synthesized Δ → Prop

/-- Reflecting and erasing the actual native values respect their
respective comparison relations. -/
structure CoreReads (values : ValueRelation.{u}) (cores : CoreRelation.{u}) : Prop where
  reflect : ∀ {Γ Δ : Context.{u}} {change : Map Δ Γ} {old : Synthesized Γ} {next : Synthesized Δ},
    cores change old next → values change (.core old) (.core next)
  erase : ∀ {Γ Δ : Context.{u}} {change : Map Δ Γ} {old : Value Γ} {next : Value Δ},
    values change old next → ReadAgrees (cores change) old.eraseCore next.eraseCore

/-- The native member-identity check returned as a synthesized code. -/
def identityCode {Γ : Context.{u}} (host : Host.{u}) (first next : Synthesized Γ) : Option (Synthesized Γ) :=
  (Binding.ordinaryIdentity host first next).map Synthesized.code

theorem identityCode_reflect {Γ : Context.{u}} (host : Host.{u}) (first next : Synthesized Γ) :
    (identityCode host first next).map Value.core =
      (Binding.ordinaryIdentity host first next).bind (fun code => some (Value.core (.code code))) := by
  unfold identityCode
  cases Binding.ordinaryIdentity host first next <;> rfl

/-- The native small external product formed from a selected domain
and an accepted universe code in the displayed domain. -/
def productCode {Γ : Context.{u}} (domain : Fibrant.{u+1,u} Γ) (
    body : Synthesized domain.family.total) : Option (Synthesized Γ) :=
  match body with
  | .code code => some (.code (SignatureExternalProducts.Product.form ⟨domain, code⟩))
  | _ => none

end

end NatCubical.Glue.Sections.SignatureLexicalRecheckAssembly

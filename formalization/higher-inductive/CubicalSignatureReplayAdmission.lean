import CubicalSignatureComputationScopeReindex

namespace NatCubical.Glue.Sections.SignatureReplayAdmission

open SignatureIdentityCompiler (Context)
open SignatureComputationScopes (State)
open SignatureComputationScopeReindex (ScopeMap ValueRelation)
open SignatureLexicalTypeClosure (Value)

universe u

abbrev MapCondition := ∀ {Γ Δ : Context.{u}}, Map Δ Γ → Prop

def unrestricted : MapCondition.{u} := fun _ => True

/-- An actual lexical comparison and the evidence that its context
map permits the configured native reads. -/
structure ReachedScope (values : ValueRelation.{u}) (condition : MapCondition.{u}) (old next : State.{u} Value) where
  scope : ScopeMap values old next
  allowed : condition scope.change

namespace ReachedScope

variable {values : ValueRelation.{u}} {condition : MapCondition.{u}} {old next : State.{u} Value}
  (scope : ReachedScope values condition old next)

abbrev change := scope.scope.change
abbrev locals := scope.scope.locals

def ofScopeMap (comparison : ScopeMap values old next) : ReachedScope values unrestricted old next :=
  ⟨comparison, trivial⟩

def bind {first : Value old.context} {second : Value next.context} (compares : values scope.change first second) :
    ReachedScope values condition (old.bind first) (next.bind second) :=
  ⟨scope.scope.bind compares, scope.allowed⟩

def under {A B : Context.{u}} {first : Map A old.context} {second : Map B next.context}
    (over : FamilyMap second first scope.change) (weaken : ScopeMap.RespectsWeakening values)
    (allowed : condition over.value) :
    ReachedScope values condition ⟨A, old.locals.map (Value.weaken first)⟩ ⟨B, next.locals.map (Value.weaken second)⟩ :=
  ⟨scope.scope.under over weaken, allowed⟩

end ReachedScope

end NatCubical.Glue.Sections.SignatureReplayAdmission

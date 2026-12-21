import CubicalSignatureNativeCommonArgumentSpine

namespace NatCubical.Glue.Sections.SignatureNativeJointApplicationPlan

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (RawTerm Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativeInstalledUniverseSpines (Operand)
open SignatureNativeCommonArgumentSpine (Cut Payload)

universe u v

noncomputable section

variable {Component : Type v} {source : Component → RawTerm}

/-- Mark prepared arguments by their written position. A selected
    component can only replace its own original positive operand. -/
inductive Plan (source : Component → RawTerm) : List Operand → Type v where
  | nil : Plan source []
  | ordinary {rest : List Operand} (operand : Operand) (tail : Plan source rest) : Plan source (operand :: rest)
  | localized {rest : List Operand} (component : Component) (tail : Plan source rest) :
      Plan source (.positive (source component) :: rest)

namespace Plan

def components : {operands : List Operand} → Plan source operands → List Component
  | _, .nil => []
  | _, .ordinary _ tail => tail.components
  | _, .localized component tail => component :: tail.components

variable {B : Context.{u}} {P : Prefix B} {A : Shape P.paths}
  {scope : Scope.{u}} {site : Site P.paths scope} {project : Morphism A site.input}

/-- Project each marked position from its own component of the common
    resolution, in the original argument order. -/
def cuts : {operands : List Operand} → (plan : Plan source operands) →
    (Fin plan.components.length → Payload project) → List (Cut project)
  | _, .nil, _ => []
  | _, .ordinary operand tail, read => .ordinary operand :: tail.cuts read
  | _, .localized component tail, read =>
    .localized (source component) (read ⟨0, Nat.zero_lt_succ _⟩) :: tail.cuts (fun index => read index.succ)

theorem cuts_written : {operands : List Operand} → (plan : Plan source operands) →
    (read : Fin plan.components.length → Payload project) →
    (plan.cuts read).map (Cut.operand project) = operands
  | _, .nil, _ => rfl
  | _, .ordinary operand tail, read => congrArg (operand :: ·) (cuts_written tail read)
  | _, .localized component tail, read =>
    congrArg (fun rest => Operand.positive (source component) :: rest) (cuts_written tail (fun index => read index.succ))

end Plan
end
end NatCubical.Glue.Sections.SignatureNativeJointApplicationPlan

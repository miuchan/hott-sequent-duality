import CubicalSignatureKaposiKovacsAddressedOperandReplay
import CubicalSignatureKaposiKovacsPairedJProductReplay

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsAddressedProductFormation

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureExternalProducts (Product)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsScopedVariableReplay (code_iff_erase)
open SignatureKaposiKovacsRawRenaming (term)
open SignatureKaposiKovacsExternalParameterReplay (ScopeChange)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveSignatureReplay (CodeReplay)
open SignatureKaposiKovacsComputedProductReplay (ProductAlong)
open SignatureKaposiKovacsPairedProductTails (TailChart Replays)
open SignatureKaposiKovacsPairedProductFormation (no_new_literal)
open SignatureKaposiKovacsAddressedOperandReplay (readAt selected_code firstAddress_rechecks)
open SignatureKaposiKovacsOrderedOperandReplay (operandSources)
open SignatureKaposiKovacsProductOperandCatalogue (operandCode)

universe u

noncomputable section

variable {scope : Scope.{u}}

/-- Retain the original historical product of a checked computed body
    at the actual locally accepted universe code. -/
def selectedProduct (domain : Fibrant.{u+1,u} scope.base)
    (code : Term (scope.underExternal domain).total russellUniverse.{u})
    (selected : Host.ComputedProductProvenance (scope.underExternal domain)) (named : operandCode selected = code.name) :
    Host.ProductReading scope.total :=
  ⟨⟨domain.reindex scope.parameters, code⟩, .transported selected.head.product selected.head.substitution named selected.tail⟩

/-- A computed body can be checked at a recorded native operand
    position. Its ordinary code is synthesized by the original checker. -/
def readFormationAt (host : Host.{u}) (scope : Scope.{u}) (token : Nat) (body : RawTerm) (position : Nat) :
    Option (Host.ProductReading scope.total) :=
  (host.external.type scope.base token).bind fun domain =>
    (RawTerm.code host (scope.underExternal domain) body).bind fun code =>
      match RawTerm.readProductFormation host (scope.underExternal domain) body with
      | some _ => none
      | none => (readAt host (scope.underExternal domain) code.name body position).attach.bind fun selected =>
          some (selectedProduct domain code selected.val (selected_code selected.property))

theorem readFormationAt_replays {host : Host.{u}} {token : Nat} {body : RawTerm} {position : Nat}
    {domain : Fibrant.{u+1,u} scope.base} {code : Term (scope.underExternal domain).total russellUniverse.{u}}
    {selected : Host.ComputedProductProvenance (scope.underExternal domain)}
    (domainAt : host.external.type scope.base token = some domain)
    (codeAt : RawTerm.code host (scope.underExternal domain) body = some code)
    (computed : RawTerm.readProductFormation host (scope.underExternal domain) body = none)
    (selectedAt : readAt host (scope.underExternal domain) code.name body position = some selected) :
    readFormationAt host scope token body position = some (selectedProduct domain code selected (selected_code selectedAt)) := by
  unfold readFormationAt
  simp only [domainAt, codeAt, computed, Option.bind_some]
  rw [Option.attach_eq_some _ ⟨selected, selectedAt⟩]
  rfl

theorem nativeFormation_replays {host : Host.{u}} {token : Nat} {body : RawTerm}
    {domain : Fibrant.{u+1,u} scope.base} {code : Term (scope.underExternal domain).total russellUniverse.{u}}
    {selected : Host.ComputedProductProvenance (scope.underExternal domain)}
    (domainAt : host.external.type scope.base token = some domain)
    (codeAt : RawTerm.code host (scope.underExternal domain) body = some code)
    (computed : RawTerm.readProductFormation host (scope.underExternal domain) body = none)
    (selectedAt : RawTerm.readCodeProductOperand host (scope.underExternal domain) code.name body = some selected) :
    RawTerm.readProductFormation host scope (.infinitaryProduct token body) = some
      (selectedProduct domain code selected (SignatureKaposiKovacsOrderedOperandReplay.selected_code selectedAt)) := by
  rw [RawTerm.readProductFormation_replays host scope domainAt codeAt, computed]
  have tail := Host.ProductTail.ofCheckedBody_replays (⟨domain.reindex scope.parameters, code⟩ : Product scope.total)
    (bodyScope := scope.underExternal domain) rfl
    (fun _ => RawTerm.readCodeProductOperand host (scope.underExternal domain) code.name body) selected selectedAt
      (SignatureKaposiKovacsOrderedOperandReplay.selected_code selectedAt)
  exact congrArg (fun value => some (⟨⟨domain.reindex scope.parameters, code⟩, value⟩ : Host.ProductReading scope.total)) tail

/-- An addressed formation yields precisely the ordinary native code
    used by the type checker for that same written external product. -/
theorem formation_code {host : Host.{u}} {token : Nat} {body : RawTerm} {position : Nat} {formed : Host.ProductReading scope.total}
    (found : readFormationAt host scope token body position = some formed) :
    RawTerm.code host scope (.infinitaryProduct token body) = some formed.product.form := by
  unfold readFormationAt at found
  obtain ⟨domain, domainAt, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨code, codeAt, found⟩ := Option.bind_eq_some_iff.mp found
  cases literal : RawTerm.readProductFormation host (scope.underExternal domain) body with
  | some entry => rw [literal] at found; cases found
  | none =>
    rw [literal] at found
    obtain ⟨entry, _, exactRead⟩ := Option.bind_eq_some_iff.mp found
    cases Option.some.inj exactRead
    exact code_iff_erase.mpr (Option.bind_eq_some_iff.mpr ⟨_,
      (RawTerm.infinitary_product_iff host scope token body _).mpr ⟨domain, domainAt, code, codeAt, rfl⟩, rfl⟩)

section Recheck

variable {old next : Scope.{u}} {source target : Host.{u}} {Admits : ∀ {next old : SignatureIdentityCompiler.Context.{u}},
    Map next old → Prop} (kernel : Kernel source target Admits) (codes : CodeReplay source target Admits)
  (move : ScopeChange old next) (admitted : Admits move.base)

include kernel codes admitted in
/-- Recheck a native computed formation using its recorded source operand.
    This supplies a paired tail for the same ordinary target code even
    when the independently ordered target lookup would select another. -/
theorem formation_rechecks {token : Nat} {body : RawTerm} {domain : Fibrant.{u+1,u} old.base}
    {code : Term (old.underExternal domain).total russellUniverse.{u}}
    {entry : Host.ComputedProductProvenance (old.underExternal domain)}
    (domainAt : source.external.type old.base token = some domain)
    (codeAt : RawTerm.code source (old.underExternal domain) body = some code)
    (literalMiss : RawTerm.readProductFormation source (old.underExternal domain) body = none)
    (operandAt : RawTerm.readCodeProductOperand source (old.underExternal domain) code.name body = some entry)
    (candidates : ∀ candidate ∈ operandSources body,
      Replays source target (move.underExternal domain) candidate (term move.rename.index candidate)) :
    let original := selectedProduct domain code entry (SignatureKaposiKovacsOrderedOperandReplay.selected_code operandAt)
    ∃ (position : Nat) (shifted : Host.ProductReading next.total)
        (chart : ProductAlong move.rename.change original.product shifted.product),
      readAt source (old.underExternal domain) code.name body position = some entry ∧
      readFormationAt target next token (term move.rename.index body) position = some shifted ∧
      TailChart chart original.tail shifted.tail := by
  let opened := move.underExternal domain
  obtain ⟨shiftedCode, shiftedAt, named⟩ := codes opened (kernel.underExternal admitted domainAt) body codeAt
  obtain ⟨position, selected, atSource, atTarget, heads, tails⟩ :=
    firstAddress_rechecks source target opened named candidates operandAt
  have noLiteral := no_new_literal (target := target) opened codeAt literalMiss
  let shifted := selectedProduct (move.nextExternal domain) shiftedCode selected (selected_code atTarget)
  have chart : ProductAlong move.rename.change (⟨domain.reindex old.parameters, code⟩ : Product old.total) shifted.product :=
    ⟨move.domain_eq domain, named⟩
  exact ⟨position, shifted, chart, atSource,
    readFormationAt_replays (kernel.domains admitted domainAt) shiftedAt noLiteral atTarget,
    .transported heads.historical heads.substitution heads.product tails⟩

end Recheck

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsAddressedProductFormation

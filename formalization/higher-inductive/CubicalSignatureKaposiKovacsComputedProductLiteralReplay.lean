import CubicalSignatureKaposiKovacsComputedProductReplay

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsComputedProductLiteralReplay

open SignatureExternalProducts (Product)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsExternalParameterReplay (ScopeChange)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsComputedProductReplay (ProductAlong)
open SignatureLexicalRecheckAssembly (ReadAgrees)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)

universe u

noncomputable section

private theorem literal_code_over (host : Host.{u}) (scope : Scope.{u}) (body : RawTerm) {token : Nat}
    {domain : Fibrant.{u+1,u} scope.base} (domainAt : host.external.type scope.base token = some domain) :
    RawTerm.code host scope (.infinitaryProduct token body) =
      (RawTerm.code host (scope.underExternal domain) body).map
        (fun code => (⟨domain.reindex scope.parameters, code⟩ : Product scope.total).form) := by
  change (RawTerm.elaborate host scope (.infinitaryProduct token body)).bind Host.asCode = _
  have formed : RawTerm.elaborate host scope (.infinitaryProduct token body) =
      (RawTerm.code host (scope.underExternal domain) body).map
        (fun code => .core (.code (⟨domain.reindex scope.parameters, code⟩ : Product scope.total).form)) := by
    rw [RawTerm.elaborate, domainAt]
    rfl
  rw [formed]
  cases RawTerm.code host (scope.underExternal domain) body <;> rfl

/-- The auxiliary product reader preserves the original full code
    read by the ordinary checker for the same written expression. -/
theorem formation_code {host : Host.{u}} {scope : Scope.{u}} {written : RawTerm}
    {formed : Host.ProductReading scope.total}
    (read : RawTerm.readProductFormation host scope written = some formed) :
    RawTerm.code host scope written = some formed.product.form := by
  cases written <;> rw [RawTerm.readProductFormation] at read <;> try cases read
  case infinitaryProduct token body =>
    obtain ⟨domain, domainAt, read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨codomain, codomainAt, rfl⟩ := Option.map_eq_some_iff.mp read
    rw [literal_code_over host scope body domainAt, show RawTerm.code host (scope.underExternal domain) body = some codomain from codomainAt]
    rfl

/-- A successful ordinary code read at a literal product always gives
    the designated auxiliary product with its original body and tail. -/
theorem literal_formation {host : Host.{u}} {scope : Scope.{u}} {token : Nat} {body : RawTerm}
    {code : Term scope.total russellUniverse.{u}}
    (read : RawTerm.code host scope (.infinitaryProduct token body) = some code) :
    ∃ formed, RawTerm.readProductFormation host scope (.infinitaryProduct token body) = some formed ∧
      formed.product.form = code := by
  cases domainAt : host.external.type scope.base token with
  | none =>
    unfold RawTerm.code at read
    rw [RawTerm.elaborate, domainAt] at read
    cases read
  | some domain =>
    rw [literal_code_over host scope body domainAt] at read
    obtain ⟨codomain, codomainAt, same⟩ := Option.map_eq_some_iff.mp read
    let product : Product scope.total := ⟨domain.reindex scope.parameters, codomain⟩
    let formed : Host.ProductReading scope.total := ⟨product, Host.ProductTail.ofCheckedBody product
      (bodyScope := scope.underExternal domain) rfl (RawTerm.readProductFormation host (scope.underExternal domain) body)
      (fun _ => RawTerm.readCodeProductOperand host (scope.underExternal domain) codomain.name body)⟩
    refine ⟨formed, ?_, same⟩
    rw [RawTerm.readProductFormation]
    exact Option.bind_eq_some_iff.mpr ⟨domain, domainAt, Option.map_eq_some_iff.mpr ⟨codomain, codomainAt, rfl⟩⟩

section Nested

variable {source target : Host.{u}} {old next : Scope.{u}}
variable {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
variable (kernel : Kernel source target Admits) (change : ScopeChange old next) (admitted : Admits change.base)

include kernel admitted in
/-- A nested written external product retains the child's actual native
    product as its literal tail, with no extra body-code test premise.
    The native head and the retained dependent body both recheck. -/
theorem nested_formation_rechecks {token child : Nat} {body movedBody : RawTerm}
    (children : ∀ {domain : Fibrant.{u+1,u} old.base}, source.external.type old.base token = some domain →
      ReadAgrees (fun first shifted : Host.ProductReading _ =>
        ProductAlong (change.underExternal domain).rename.change first.product shifted.product)
        (RawTerm.readProductFormation source (old.underExternal domain) (.infinitaryProduct child body))
        (RawTerm.readProductFormation target (next.underExternal (change.nextExternal domain)) (.infinitaryProduct child movedBody)))
    {first : Host.ProductReading old.total}
    (read : RawTerm.readProductFormation source old (.infinitaryProduct token (.infinitaryProduct child body)) = some first) :
    ∃ (selected : Host.ProductReading next.total)
        (compared : ProductAlong change.rename.change first.product selected.product)
        (oldBody : Product first.product.domain.family.total)
        (newBody : Product selected.product.domain.family.total)
        (oldForm : oldBody.form.name = first.product.body.name)
        (newForm : newBody.form.name = selected.product.body.name)
        (oldTail : Host.ProductTail oldBody) (newTail : Host.ProductTail newBody),
      RawTerm.readProductFormation target next (.infinitaryProduct token (.infinitaryProduct child movedBody)) = some selected ∧
      first.tail = .next oldBody oldForm oldTail ∧ selected.tail = .next newBody newForm newTail ∧
      ProductAlong compared.opening.value oldBody newBody := by
  rw [RawTerm.readProductFormation] at read
  obtain ⟨domain, domainAt, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨codomain, codomainAt, rfl⟩ := Option.map_eq_some_iff.mp read
  obtain ⟨prior, priorAt, exactPrior⟩ := literal_formation codomainAt
  obtain ⟨later, laterAt, bodyChart⟩ := children domainAt prior priorAt
  let original : Product old.total := ⟨domain.reindex old.parameters, codomain⟩
  let moved : Product next.total := ⟨(change.nextExternal domain).reindex next.parameters, later.product.form⟩
  have oldForm : prior.product.form.name = original.body.name := congrArg Term.name exactPrior
  have observed : ProductAlong change.rename.change original moved :=
    ⟨change.domain_eq domain, bodyChart.code.trans (congrArg (change.underExternal domain).rename.change.thenMap oldForm)⟩
  let selected : Host.ProductReading next.total := ⟨moved, .next later.product rfl later.tail⟩
  refine ⟨selected, observed, prior.product, later.product, oldForm, rfl, prior.tail, later.tail, ?_, ?_, rfl, bodyChart⟩
  · rw [RawTerm.readProductFormation]
    refine Option.bind_eq_some_iff.mpr ⟨change.nextExternal domain, kernel.domains admitted domainAt,
      Option.map_eq_some_iff.mpr ⟨later.product.form, formation_code laterAt, ?_⟩⟩
    change (⟨moved, Host.ProductTail.ofCheckedBody moved (bodyScope := next.underExternal (change.nextExternal domain)) rfl
      (RawTerm.readProductFormation target (next.underExternal (change.nextExternal domain)) (.infinitaryProduct child movedBody))
      (fun _ => RawTerm.readCodeProductOperand target (next.underExternal (change.nextExternal domain))
        later.product.form.name (.infinitaryProduct child movedBody))⟩ : Host.ProductReading next.total) = selected
    rw [laterAt]
    exact congrArg (fun tail => (⟨moved, tail⟩ : Host.ProductReading next.total))
      (Host.ProductTail.ofBody_replays moved later rfl)
  · change Host.ProductTail.ofCheckedBody original (bodyScope := old.underExternal domain) rfl
      (RawTerm.readProductFormation source (old.underExternal domain) (.infinitaryProduct child body))
      (fun _ => RawTerm.readCodeProductOperand source (old.underExternal domain) codomain.name (.infinitaryProduct child body)) = _
    rw [priorAt]
    exact Host.ProductTail.ofBody_replays original prior oldForm

end Nested

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsComputedProductLiteralReplay

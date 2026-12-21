import CubicalSignatureNativeRawSmallApplicationRead

namespace NatCubical.Glue.Sections.SignatureNativeSmallApplicationCodomain

open SignatureExternalProducts (Argument Product)
open SignatureKaposiKovacsDeclarativeApplications (MemberView)
open SignatureKaposiKovacsDeclarativeInfinitaryCuts (Cut)
open SignatureKaposiKovacsSyntax (ExternalTheory Host RawTerm Scope)
open SignatureLexicalTypeClosure (Value)
open SignatureNativeRawSmallApplicationRead (Selected)
open SignatureSurface (MemberAt)

universe u

variable {host : Host.{u}} {scope : Scope.{u}} {token : Nat}

private theorem cut_codomain {recovered : Option (Host.ComputedProductHead scope)}
    {function result : Value scope.total} (cut : Cut host scope recovered function token result) :
    ∃ (external : Fibrant.{u+1,u} scope.base) (argument : Argument external)
      (product : Product scope.total) (aligns : external.reindex scope.parameters = product.domain),
      host.external.term scope.base token = some ⟨external, argument⟩ ∧
        (∃ fn : MemberAt product.form.name, function.eraseCore = some (.member _ fn)) ∧
        ∃ (member : MemberAt ((aligns ▸ ExternalTheory.pullArgument scope.parameters argument :
            Argument product.domain).term.name.thenMap product.body.name)),
          result = .core (.member _ member) := by
  cases cut with
  | current checked =>
    cases checked with
    | @checked external argument tokenAt code member view head registered aligns =>
      refine ⟨external, argument, head.product, aligns, tokenAt, ?_, _, rfl⟩
      rw [head.formed]
      exact ⟨member, MemberView.exact.mp view⟩
  | bound _ checked =>
    cases checked with
    | @checked origin code change value over _ external argument tokenAt head registered aligns =>
      refine ⟨external, argument, head.product.reindex change, aligns, tokenAt, ?_, _, rfl⟩
      rw [head.product.form_reindex change, head.formed]
      exact ⟨_, rfl⟩
  | computed _ _ _ checked =>
    cases checked with
    | @checked code member _ external argument tokenAt formed aligns =>
      refine ⟨external, argument, _, aligns, tokenAt, ?_, _, rfl⟩
      rw [Product.form_reindex, formed]
      exact ⟨member, rfl⟩

/-- The selected result code specializes the codomain of the product
    used by the original checker at its original external argument. -/
theorem selected_codomain {function : RawTerm} (selected : Selected host scope function token) :
    ∃ (product : Product scope.total) (aligns : selected.external.reindex scope.parameters = product.domain),
      (∃ fn : MemberAt product.form.name, selected.functionValue.eraseCore = some (.member _ fn)) ∧
      selected.code =
        (aligns ▸ ExternalTheory.pullArgument scope.parameters selected.argument :
          Argument product.domain).term.name.thenMap product.body.name := by
  obtain ⟨external, argument, product, aligns, tokenAt, memberAt, member, result⟩ := cut_codomain selected.cut
  have same := Option.some.inj (selected.argumentAt.symm.trans tokenAt)
  cases same
  have named := (SignatureSurface.Synthesized.member.inj (Value.core.inj result)).1
  exact ⟨product, aligns, memberAt, named⟩

end NatCubical.Glue.Sections.SignatureNativeSmallApplicationCodomain

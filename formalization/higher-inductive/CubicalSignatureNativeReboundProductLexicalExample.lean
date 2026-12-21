import CubicalSignatureNativeReboundProductLexical
import CubicalSignatureNativeMovingProductCutExample

namespace NatCubical.Glue.Sections.SignatureNativeReboundProductLexicalExample

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (RawTerm)
open SignatureNativeExternalKernelExample (host)
open SignatureNativeMovingProductCutExample (base binder elimination functionSource resultFamily scope)
open SignatureKaposiKovacsDisplayedComputedPositiveCodeExample (singleton units)
open SignatureNativePrefixRawCodeElimination (jCode)
open SignatureNativeReboundProductLexical (Origin ofCodeJ ofCodeJ_domain)
open SignatureNativeRawSmallApplicationRead (Selected read)

noncomputable section

private abbrev domain := units base
private abbrev motive := scope.underMotive binder
private abbrev opening := motive.underExternal domain

private def shift {X Y : Context.{0}} (change : Map X Y) (code : Term Y russellUniverse.{0}) :
    Term X russellUniverse.{0} := ⟨change.thenMap code.name, .substitute code.expr (.named change)⟩

private def body : Term opening.total russellUniverse.{0} :=
  shift (domain.reindex motive.parameters).family.projection (shift binder.forget resultFamily)

abbrev code : Term scope.total russellUniverse.{0} := Term.named (jCode elimination)
abbrev rebound := scope.decoded code

/-- The retained formation is the literal Π of the original moving
    elimination, at its original checked external domain and body. -/
def origin : Origin host scope functionSource code := ofCodeJ elimination (domain := domain) (body := body) rfl rfl

theorem ordinary_declines : read host rebound (.variable 0) 4 = none := rfl

/-- The retained Π licenses the fresh variable's checked cut at the
    selected unit argument under the scoped registration. -/
theorem scoped_reads : ∃ (selected : Selected origin.scopedHost rebound (.variable 0) 4)
    (atCut : read origin.scopedHost rebound (.variable 0) 4 = some selected),
    origin.read 4 = some (.retained selected ordinary_declines atCut) ∧
    RawTerm.elaborate origin.scopedHost rebound (.infinitaryApply (.variable 0) 4) = some selected.value := by
  have aligns : domain.reindex rebound.parameters = origin.product.domain :=
    (ofCodeJ_domain elimination (domain := domain) (body := body) rfl rfl).symm
  obtain ⟨selected, atCut, _⟩ := origin.scopedCut (token := 4) (singleton base) rfl aligns
  exact ⟨selected, atCut, origin.read_retained ordinary_declines atCut, selected.checked⟩

end
end NatCubical.Glue.Sections.SignatureNativeReboundProductLexicalExample

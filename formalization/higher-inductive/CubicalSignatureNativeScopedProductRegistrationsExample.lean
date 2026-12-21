import CubicalSignatureNativeScopedProductRegistrations
import CubicalSignatureNativeReboundProductLexicalExample

namespace NatCubical.Glue.Sections.SignatureNativeScopedProductRegistrationsExample

open SignatureIdentityCompiler (Binder)
open SignatureKaposiKovacsSyntax (RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureNativeExternalKernelExample (host)
open SignatureNativeMovingProductCutExample (scope)
open SignatureNativeReboundProductLexical (ofCodeJ_domain)
open SignatureNativeReboundProductLexicalExample (origin rebound)
open SignatureNativeScopedProductRegistrations (Local Table Registration)
open SignatureNativeRawSmallApplicationRead (Selected read)
open SignatureKaposiKovacsDisplayedComputedPositiveCodeExample (units singleton units_reindex)

noncomputable section

private def entry := Local.fresh origin
private def binder := Binder.codes entry.registration.name
private def overMotive := rebound.underMotive binder
private def external := units overMotive.base
private abbrev nested := overMotive.underExternal external
private def afterMotive := entry.weaken (ScopeWeakening.motive rebound binder)
private def reached := afterMotive.weaken (ScopeWeakening.external overMotive external)
private def table := (((Table.empty scope).bindDecoded origin).underMotive binder).underExternal external

theorem reached_address : table.atAddress 2 = some reached := rfl

private theorem reached_domain : reached.registration.head.product.domain = (units nested.base).reindex nested.parameters := by
  have first : entry.registration.head.product.domain = (units rebound.base).reindex rebound.parameters := by
    change origin.product.domain = _
    unfold origin
    exact ofCodeJ_domain _ _ _
  have earlier := entry.motive_domain binder first
  exact (afterMotive.external_domain external earlier).trans
    (congrArg (fun family => family.reindex nested.parameters) (units_reindex external.family.projection))

private theorem reached_head : (table.scopedHost host).smallProduct nested.total reached.registration.name =
    some reached.registration.head := by
  rw [table.scopedHost_retained host rfl]
  change ([reached].findSome? (fun entry => entry.registration.lookup nested.total reached.registration.name)).orElse _ = _
  simp only [List.findSome?_cons, Registration.lookup_self, Option.orElse_some]

theorem ordinary_declines : read host nested (.variable 2) 4 = none := rfl

/-- After a motive and an external binder, the same checked product
    is read at its shifted address with the new base's actual argument. -/
theorem reads_nested : ∃ (selected : Selected (table.scopedHost host) nested (.variable 2) 4)
    (accepted : read (table.scopedHost host) nested (.variable 2) 4 = some selected),
    table.read host (.variable 2) 4 = some (.scoped selected ordinary_declines accepted) ∧
    RawTerm.elaborate (table.scopedHost host) nested (.infinitaryApply (.variable 2) 4) = some selected.value := by
  obtain ⟨selected, hit, _⟩ := reached.currentCut (table.scopedHost host) (token := 4) (singleton nested.base) rfl
    reached_head reached_domain.symm
  exact ⟨selected, hit, table.read_retained host (.variable 2) 4 ordinary_declines hit, selected.checked⟩

end
end NatCubical.Glue.Sections.SignatureNativeScopedProductRegistrationsExample

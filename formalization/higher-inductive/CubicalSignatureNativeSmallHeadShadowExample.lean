import CubicalSignatureKaposiKovacsSmallHeadCoherence
import CubicalSignatureKaposiKovacsDisplayedOpenedInfinitaryApplyExample

namespace NatCubical.Glue.Sections.SignatureNativeSmallHeadShadowExample

open SignatureIdentityCompiler (Context)
open SignatureSurface (MemberAt)
open SignatureExternalProducts (Argument ProductHead)
open SignatureKaposiKovacsSyntax (Host RawTerm)
open SignatureKaposiKovacsSyntax.ExternalTheory (pullArgument)
open SignatureKaposiKovacsNativeHistoricalSmallReplay (currentHead)
open SignatureKaposiKovacsSmallHeadCoherence (Cut OriginRead ShadowCoherence)
open SignatureKaposiKovacsDisplayedOpenedInfinitaryApplyExample (applicationSource)
open SignatureKaposiKovacsDisplayedOpenedInfinitaryApplyExample.NativeOrigin
open SignatureLexicalTypeClosure (Value)
open SignatureLexicalChartReindex (MemberChart)
open SignatureFormedValueReplay (ValueChart)

noncomputable section

/-- Register the literal pullback of the product actually recovered
    from the lexical function's original declaration. -/
def canonical : ProductHead function.ordinaryCode :=
  currentHead product lexicalChange (congrArg lexicalChange.thenMap originalHead.formed)

private abbrev Key := (X : Context.{0}) × Map X russellUniverse.{0}
private abbrev currentKey : Key := ⟨scope.total, function.ordinaryCode⟩

private def addedHead (site : Context.{0}) (code : Map site russellUniverse.{0}) : Option (ProductHead code) := by
  classical
  exact if keyMatch : currentKey = ⟨site, code⟩ then
    some (cast (congrArg (fun key : Key => ProductHead key.2) keyMatch) canonical)
  else none

/-- Extend the native current table. Every earlier successful key,
    including the original declaration, retains its checked value. -/
def targetHost : Host.{0} where
  external := exampleHost.external
  identity := exampleHost.identity
  smallProduct site code := (exampleHost.smallProduct site code).orElse fun _ => addedHead site code

theorem old_current_misses : exampleHost.smallApply scope function.lexical 4 = none :=
  current_branch_misses

theorem target_head : targetHost.smallProduct scope.total function.ordinaryCode = some canonical := by
  change (resolveHeads scope.total function.ordinaryCode).orElse _ = _
  rw [heads_after_opening, Option.orElse_none]
  unfold addedHead
  rw [dite_eq_left rfl]
  rfl

theorem retains_head {site : Context.{0}} {code : Map site russellUniverse.{0}} {found : ProductHead code}
    (original : exampleHost.smallProduct site code = some found) :
    targetHost.smallProduct site code = some found := by
  change (exampleHost.smallProduct site code).orElse _ = _
  rw [original, Option.orElse_some]

private theorem argument_read :
    ∃ (external : Fibrant.{1,0} scope.base) (argument : Argument external)
      (aligned : external.reindex scope.parameters = canonical.product.domain),
      targetHost.external.term scope.base 4 = some ⟨external, argument⟩ ∧
      selectedArgument = (aligned ▸ pullArgument scope.parameters argument : Argument canonical.product.domain) :=
  ⟨_, _, native_domain, rfl, rfl⟩

def targetMember : MemberAt inheritedCutCode :=
  canonical.product.apply (canonical.formed.symm ▸ function.ordinaryMember) selectedArgument

theorem current_gains :
    targetHost.smallApply scope function.lexical 4 = some (.core (.member inheritedCutCode targetMember)) := by
  obtain ⟨external, argument, aligned, tokenAt, same⟩ := argument_read
  apply (targetHost.smallApply_iff scope function.lexical 4 _).mpr
  refine ⟨external, argument, _, function.ordinaryMember, canonical, aligned, tokenAt, function.erases, target_head, ?_⟩
  exact congrArg (fun selected => Value.core (canonical.apply function.ordinaryMember selected)) same

theorem origin_still_reads :
    targetHost.smallApplyAtOrigin scope function.lexical 4 = some (.core (.member inheritedCutCode nativeResult)) := by
  obtain ⟨external, argument, aligned, tokenAt, same⟩ := argument_read
  rw [lexical_at_origin]
  apply (targetHost.smallApplyAtOrigin_iff scope originalTerm lexicalChange function.term function.atChange 4 _).mpr
  refine ⟨external, argument, originalHead, aligned, tokenAt, retains_head heads_at_origin, ?_⟩
  exact congrArg (fun selected => Value.core (.member (selected.term.name.thenMap canonical.product.body.name)
    (product.headAlong lexicalChange (congrArg lexicalChange.thenMap originalHead.formed)
      function.ordinaryMember selected))) same

theorem source_application :
    RawTerm.elaborate exampleHost scope applicationSource = some (.core (.member inheritedCutCode nativeResult)) :=
  opened_native_application

theorem target_application :
    RawTerm.elaborate targetHost scope applicationSource = some (.core (.member inheritedCutCode targetMember)) :=
  RawTerm.infinitary_apply_of_current targetHost scope function.checked current_gains

private theorem current_body (read : Cut targetHost scope function.lexical 4)
    (selected : targetHost.smallProduct scope.total read.code = some read.head) :
    HEq read.head.product.body.name canonical.product.body.name := by
  rcases read with ⟨code, member, native, external, argument, tokenAt, head, aligns⟩
  have names := (SignatureSurface.Synthesized.member.inj (Option.some.inj
    (native.symm.trans function.erases))).1
  subst code
  have chosen : head = canonical := Option.some.inj (selected.symm.trans target_head)
  subst head
  rfl

private theorem origin_body (read : OriginRead targetHost scope function.lexical 4) :
    HEq read.current.head.product.body.name canonical.product.body.name := by
  rcases read with ⟨site, code, change, native, over, actual, head, selected, external, argument, tokenAt, aligns⟩
  obtain ⟨sites, forms, maps⟩ := SignatureLexicalTypeClosure.TypeAt.mk.inj
    (Value.bound.inj (actual.symm.trans lexical_at_origin)).1
  subst site
  have names := SignatureLexicalTypeClosure.TypeForm.decoded.inj (eq_of_heq forms)
  subst code
  have changes := eq_of_heq maps
  subst change
  have chosen : head = originalHead := Option.some.inj (selected.symm.trans (retains_head heads_at_origin))
  subst head
  rfl

/-- The actual added key and historical registry select identical
    current body names for this bound operand. -/
theorem coherence : ShadowCoherence targetHost scope (.variable 3) function.lexical 4 where
  origin read selected historical := (current_body read selected).trans (origin_body historical).symm
  computed _ _ historical := by
    have impossible := lexical_at_origin.symm.trans historical.operand
    cases impossible


/-- The actual old origin cut and new higher-priority current cut
    agree in the full typed member observation. -/
theorem result_chart : MemberChart (Map.identityMap scope.total) nativeResult targetMember := by
  have compared : ValueChart (Map.identityMap scope.total)
      (.core (.member inheritedCutCode nativeResult)) (.core (.member inheritedCutCode targetMember)) :=
    coherence.gained_origin _ current_gains origin_still_reads (.core (.member ⟨rfl, rfl⟩))
  cases compared with
  | bound impossible => cases impossible
  | core checked =>
    cases checked with
    | member result => exact result

end
end NatCubical.Glue.Sections.SignatureNativeSmallHeadShadowExample

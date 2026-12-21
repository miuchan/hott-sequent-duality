import CubicalSignatureNativeExternalCodeRoofReplay

namespace NatCubical.Glue.Sections.SignatureNativeNestedExternalCodeRoofExample

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawSignature RawType RawTerm checkSignature)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExternalBindings (oldInput)
open SignatureNativeRawCodeFrontend (Read)
open SignatureNativeRawTapeCompiler (Head compile compile_after_head accepted)
open SignatureNativeRawRoofInitiality (Model sortStep)
open SignatureNativeRawMemberSlotIdentityCompiler (initial openTables ReadTables)
open SignatureNativeReachedRoofCompilation (ReachedPlan compiledModel)
open SignatureNativeAutomaticPointQueries (native)
open SignatureNativeExternalCodeRoofReplay (EmptyRead selects plan)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureMemberConversionReplay (ConversionReplay)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}}

private def weakenExternal {scope : Scope.{u}} {site : Site P.paths scope}
    (domain : Fibrant.{u+1,u} scope.base) (read : Read host site (.variable 0)) :
    Read host (site.externalBinder domain) (.variable 0) :=
  Read.retain 0 ⟨oldInput site.parameter domain, (domain.reindex scope.parameters).family.projection,
    site.external_chart_old domain⟩ (ScopeWeakening.external scope domain) rfl read

variable {A : Context.{u}} (site : Site P.paths (Scope.empty A))
  {Allowed : ∀ {target previous : Context.{u}}, Map target previous → Prop}
  (conversion : ConversionReplay host.identity host.identity) (external : Kernel host host Allowed)
  (applications : ApplicationReads host host Allowed) (identity : ∀ base : Context.{u}, Allowed (Map.identityMap base))

private abbrev universeHead : Head host site .typeUniverse := .universe
private abbrev bound := (universeHead (host := host) site).bound
private abbrev driver := native (B := B) conversion external applications identity
private abbrev after := (driver conversion external applications identity).advance (initial site) (universeHead site)
private abbrev fresh : Read host (bound (host := host) site) (.variable 0) := ⟨.fresh site, PUnit.unit⟩

variable {firstToken secondToken : Nat} {firstDomain : Fibrant.{u+1,u} A}
  {secondDomain : Fibrant.{u+1,u} ((Scope.empty A).bind .universeType |>.underExternal firstDomain).base}
  (firstLookup : host.external.type A firstToken = some firstDomain)
  (secondLookup : host.external.type ((Scope.empty A).bind .universeType |>.underExternal firstDomain).base secondToken = some secondDomain)
  (firstAllowed : Allowed firstDomain.family.projection) (secondAllowed : Allowed secondDomain.family.projection)
  (firstPointed : ∀ p : A.At 0, Nonempty (firstDomain.family.fibre p))
  (secondPointed : ∀ p : ((Scope.empty A).bind .universeType |>.underExternal firstDomain).base.At 0,
    Nonempty (secondDomain.family.fibre p))

private abbrev table := (after site conversion external applications identity).readTables
private abbrev opened := openTables conversion external applications
  (table site conversion external applications identity) firstAllowed

private abbrev reached (prior : Model P) := (sortStep site.input).apply prior

private def upper (prior : Model P) :
    EmptyRead conversion external applications (table site conversion external applications identity)
      (reached site prior).object (.variable 0) :=
  ⟨fresh site, rfl, _, rfl, fun point => point.2.elim⟩

private def twiceOpened (prior : Model P) :
    EmptyRead conversion external applications
      (openTables conversion external applications (opened site conversion external applications identity firstAllowed) secondAllowed)
      (reached site prior).object (.variable 0) :=
  ⟨weakenExternal secondDomain (weakenExternal firstDomain (fresh site)), rfl, _, rfl, by
    change (reached site prior).object.family.family.total.At 0 → False
    exact fun point => point.2.elim⟩

private def lower (prior : Model P) :
    EmptyRead conversion external applications (table site conversion external applications identity)
      (reached site prior).object (.infinitaryProduct firstToken (.infinitaryProduct secondToken (.variable 0))) :=
  EmptyRead.product conversion external applications firstLookup firstAllowed (fun _ => firstPointed _)
    (EmptyRead.product conversion external applications secondLookup secondAllowed (fun _ => secondPointed _)
      (twiceOpened site conversion external applications identity firstAllowed secondAllowed prior))

def written (first second : Nat) : RawSignature :=
  [.typeUniverse, .codeIdentity (.infinitaryProduct first (.infinitaryProduct second (.variable 0))) (.variable 0)]

include firstLookup secondLookup firstAllowed secondAllowed firstPointed secondPointed in
/-- An actual accepted two-binder example. The second external domain is
    parameterized by the first, and no points in positive cube degrees
    are assumed. The selected named code line retains both signed reads. -/
theorem compile_initial (prior : Model P) :
    ∃ result, compile (driver conversion external applications identity) site (initial site)
      (written firstToken secondToken) = some result ∧
      checkSignature host (Scope.empty A) (written firstToken secondToken) = some result.finalScope ∧
      Nonempty (Model result.finalPrefix) := by
  let Driver := driver (B := B) conversion external applications identity
  let lo := lower site conversion external applications identity firstLookup secondLookup
    firstAllowed secondAllowed firstPointed secondPointed prior
  let hi := upper site conversion external applications identity prior
  have atLine := selects conversion external applications identity lo hi
  have reaches : (compile Driver site (initial site) (written firstToken secondToken)).isSome := by
    unfold written
    rw [compile_after_head Driver (initial site) (head := universeHead site) rfl [_],
      compile_after_head Driver _ atLine []]
    rfl
  obtain ⟨result, success⟩ := Option.isSome_iff_exists.mp reaches
  let tail := plan conversion external applications identity lo hi (.finish _ _)
  let semantics : ReachedPlan Driver (initial site) prior (written firstToken secondToken) :=
    ReachedPlan.selected Driver (universeHead site) rfl (reached site prior) tail
  exact ⟨result, success, accepted Driver result, ⟨compiledModel Driver success semantics⟩⟩

end
end NatCubical.Glue.Sections.SignatureNativeNestedExternalCodeRoofExample

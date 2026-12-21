import CubicalSignatureKaposiKovacsNativeHistoricalSmallReplay

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsSmallHeadCoherence

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureExternalProducts (Argument Product ProductHead)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsSyntax.ExternalTheory (pullArgument)
open SignatureKaposiKovacsExternalParameterReplay (ScopeChange)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsNativeSmallReplay (CurrentHeads currentApply_recheck)
open SignatureKaposiKovacsNativeHistoricalSmallReplay
  (SameProduct OriginHeads ComputedHeads ComputedRead currentHead historical_cut_observes originApply_recheck computedApply_recheck)
open SignatureLexicalTypeClosure (Value TypeForm)
open SignatureLargeApplication (Over)
open SignatureFormedValueReplay (ValueChart)
open SignatureLexicalChartReindex (MemberChart observeMember)
open SignatureLexicalRecheckAssembly (ReadAgrees)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} {selected : Value scope.total} {token : Nat}

/-- A presentation of the pending cut over the actual current scope.
    Both the erased function and the external token must have their
    recorded native reads. -/
structure Cut (host : Host.{u}) (scope : Scope.{u}) (selected : Value scope.total) (token : Nat) where
  code : Map scope.total russellUniverse.{u}
  member : MemberAt code
  functionAt : selected.eraseCore = some (.member code member)
  external : Fibrant.{u+1,u} scope.base
  argument : Argument external
  tokenAt : host.external.term scope.base token = some ⟨external, argument⟩
  head : ProductHead code
  domain : external.reindex scope.parameters = head.product.domain

namespace Cut

variable (cut : Cut host scope selected token)

abbrev argumentAt : Argument cut.head.product.domain :=
  cut.domain ▸ pullArgument scope.parameters cut.argument

abbrev value : Value scope.total := .core (cut.head.apply cut.member cut.argumentAt)

private theorem products_apply_eq {Γ : Context.{u}} {original target : Product Γ}
    (same : SameProduct original target) {code : Map Γ russellUniverse.{u}}
    (firstName : original.form.name = code) (nextName : target.form.name = code) (member : MemberAt code)
    {external : Fibrant.{u+1,u} Γ} (argument : Argument external)
    (firstAligns : external = original.domain) (nextAligns : external = target.domain) :
    (⟨original, firstName⟩ : ProductHead code).apply member (firstAligns ▸ argument) =
      (⟨target, nextName⟩ : ProductHead code).apply member (nextAligns ▸ argument) := by
  rcases original with ⟨firstDomain, ⟨firstBody, firstExpr⟩⟩
  rcases target with ⟨nextDomain, ⟨nextBody, nextExpr⟩⟩
  have domains : firstDomain = nextDomain := same.domain
  subst nextDomain
  have bodies : firstBody = nextBody := eq_of_heq same.body
  subst nextBody
  rfl

/-- Determinism identifies both actual inputs. Once the two formed
    product charts agree, their native current cuts give the same value. -/
theorem value_eq (other : Cut host scope selected token)
    (bodies : HEq cut.head.product.body.name other.head.product.body.name) : cut.value = other.value := by
  rcases cut with ⟨code, member, functionAt, external, argument, tokenAt, ⟨first, firstName⟩, aligned⟩
  rcases other with ⟨otherCode, otherMember, otherAt, alternative, otherArgument, otherToken,
    ⟨second, secondName⟩, otherAligned⟩
  have erased : SignatureSurface.Synthesized.member code member = .member otherCode otherMember :=
    Option.some.inj (functionAt.symm.trans otherAt)
  cases erased
  have tokenName : (⟨external, argument⟩ : (D : Fibrant.{u+1,u} scope.base) × Argument D) =
      ⟨alternative, otherArgument⟩ := Option.some.inj (tokenAt.symm.trans otherToken)
  cases tokenName
  exact congrArg Value.core (products_apply_eq ⟨aligned.symm.trans otherAligned, bodies⟩ firstName secondName member
    (pullArgument scope.parameters argument) aligned otherAligned)

/-- A successful current lookup contributes exactly the product entry
    returned by the current host option. -/
theorem of_current {result : Value scope.total} (accepted : host.smallApply scope selected token = some result) :
    ∃ actual : Cut host scope selected token,
      host.smallProduct scope.total actual.code = some actual.head ∧ result = actual.value := by
  obtain ⟨D, argument, code, member, head, aligned, tokenAt, functionAt, headAt, same⟩ :=
    (host.smallApply_iff scope selected token result).mp accepted
  exact ⟨⟨code, member, functionAt, D, argument, tokenAt, head, aligned⟩, headAt, same⟩

end Cut

/-- The original decoded binding that supplied the accepted origin
    lookup, together with the exact token and historical head. -/
structure OriginRead (host : Host.{u}) (scope : Scope.{u}) (selected : Value scope.total) (token : Nat) where
  origin : Context.{u}
  code : Term origin russellUniverse.{u}
  prior : Map scope.total origin
  value : Term scope.total (Russell.decodeFibrant code.name).family.total
  over : Over (Russell.decodeFibrant code.name).family.projection prior value
  function : selected = .bound ⟨origin, .decoded code, prior⟩ value over
  head : ProductHead code.name
  headAt : host.smallProduct origin code.name = some head
  external : Fibrant.{u+1,u} scope.base
  argument : Argument external
  tokenAt : host.external.term scope.base token = some ⟨external, argument⟩
  domain : external.reindex scope.parameters = head.product.domain.reindex prior

namespace OriginRead

variable (found : OriginRead host scope selected token)

abbrev member := SignatureLexical.member found.prior found.code.name found.value.name found.over
abbrev formed := congrArg found.prior.thenMap found.head.formed

def current : Cut host scope selected token :=
  ⟨found.prior.thenMap found.code.name, found.member, congrArg Value.eraseCore found.function, found.external, found.argument,
    found.tokenAt, currentHead found.head.product found.prior found.formed, found.domain⟩

abbrev outputMember : MemberAt (found.current.argumentAt.term.name.thenMap found.current.head.product.body.name) :=
  found.head.product.headAlong found.prior found.formed found.member found.current.argumentAt

abbrev output : Value scope.total := .core (.member _ found.outputMember)

theorem observes :
    observeMember found.outputMember =
      observeMember (found.current.head.product.apply (found.current.head.formed.symm ▸ found.member) found.current.argumentAt) :=
  historical_cut_observes found.head.product found.prior found.formed found.member found.current.argumentAt

theorem of_cut {result : Value scope.total} (accepted : host.smallApplyAtOrigin scope selected token = some result) :
    ∃ original : OriginRead host scope selected token, result = original.output := by
  cases selected with
  | core entry =>
    rw [host.smallApplyAtOrigin_core] at accepted
    cases accepted
  | bound type term over =>
    rcases type with ⟨origin, checked, prior⟩
    cases checked with
    | decoded code =>
      obtain ⟨external, argument, head, domain, tokenAt, headAt, same⟩ :=
        (host.smallApplyAtOrigin_iff scope code prior term over token result).mp accepted
      exact ⟨⟨origin, code, prior, term, over, rfl, head, headAt, external, argument, tokenAt, domain⟩, same⟩
    | universeType | codeIdentity | inductiveProduct | externalProduct =>
      unfold Host.smallApplyAtOrigin at accepted
      obtain ⟨⟨_, _⟩, _, impossible⟩ := Option.bind_eq_some_iff.mp accepted
      cases impossible

end OriginRead

namespace Computed

variable {function : RawTerm} (found : ComputedRead host scope function selected token)

def current : Cut host scope selected token :=
  ⟨found.code, found.member, congrArg Value.eraseCore found.operand, found.external, found.argument, found.tokenAt,
    currentHead found.head.product found.head.substitution found.exactCode, found.domain⟩

abbrev outputMember : MemberAt ((current found).argumentAt.term.name.thenMap (current found).head.product.body.name) :=
  found.head.product.headAlong found.head.substitution found.exactCode found.member found.pulled

theorem observes :
    observeMember (outputMember found) =
      observeMember ((current found).head.product.apply
        ((current found).head.formed.symm ▸ found.member) (current found).argumentAt) :=
  historical_cut_observes found.head.product found.head.substitution found.exactCode found.member found.pulled

end Computed

section Shadows

/-- An earlier current lookup may succeed after reindexing. It can
    preempt either historical cut whenever their normalized body names
    agree. The argument domain is already fixed by the actual token. -/
structure ShadowCoherence (host : Host.{u}) (scope : Scope.{u}) (function : RawTerm)
    (selected : Value scope.total) (token : Nat) : Prop where
  origin : ∀ (current : Cut host scope selected token),
    host.smallProduct scope.total current.code = some current.head →
    ∀ historical : OriginRead host scope selected token,
      HEq current.head.product.body.name historical.current.head.product.body.name
  computed : ∀ (current : Cut host scope selected token),
    host.smallProduct scope.total current.code = some current.head →
    ∀ historical : ComputedRead host scope function selected token,
      HEq current.head.product.body.name (Computed.current historical).head.product.body.name

private theorem retarget_member {Γ Δ : Context.{u}} {change : Map Δ Γ} {first : Value Γ}
    {code : Map Δ russellUniverse.{u}} {previous later : MemberAt code}
    (observed : observeMember later = observeMember previous)
    (chart : ValueChart change first (.core (.member code previous))) :
    ValueChart change first (.core (.member code later)) := by
  cases chart with
  | bound impossible => cases impossible
  | core value =>
    cases value with
    | member previous => exact .core (.member ⟨previous.code_exact, observed.trans previous.observed⟩)

variable {function : RawTerm}

theorem ShadowCoherence.gained_origin {Γ : Context.{u}} (change : Map scope.total Γ) {first : Value Γ}
    (coherent : ShadowCoherence host scope function selected token)
    {earlier fallback : Value scope.total}
    (current : host.smallApply scope selected token = some earlier)
    (origin : host.smallApplyAtOrigin scope selected token = some fallback)
    (chart : ValueChart change first fallback) : ValueChart change first earlier := by
  obtain ⟨currentRead, chosen, rfl⟩ := Cut.of_current current
  obtain ⟨historical, rfl⟩ := OriginRead.of_cut origin
  rw [currentRead.value_eq historical.current (coherent.origin currentRead chosen historical)]
  exact retarget_member historical.observes.symm chart

theorem ShadowCoherence.gained_computed {Γ : Context.{u}} (change : Map scope.total Γ) {first : Value Γ}
    (coherent : ShadowCoherence host scope function selected token)
    {earlier fallback : Value scope.total}
    (current : host.smallApply scope selected token = some earlier)
    (computed : host.smallApplyComputed scope selected token
      (fun _ => RawTerm.readComputedProduct host scope function) = some fallback)
    (chart : ValueChart change first fallback) : ValueChart change first earlier := by
  obtain ⟨currentRead, chosen, rfl⟩ := Cut.of_current current
  obtain ⟨historical, rfl⟩ := ComputedRead.exists_of_cut computed
  rw [currentRead.value_eq (Computed.current historical) (coherent.computed currentRead chosen historical)]
  exact retarget_member (Computed.observes historical).symm chart

end Shadows


/-- The current and historical tables can share a deterministic body
    catalogue keyed by the exact Russell code and chosen domain. -/
abbrev BodyCatalogue (scope : Scope.{u}) :=
  Map scope.total russellUniverse.{u} → (domain : Fibrant.{u+1,u} scope.total) →
    Option (Map domain.family.total russellUniverse.{u})

namespace Cut

def Registered (current : Cut host scope selected token) (catalogue : BodyCatalogue scope) : Prop :=
  catalogue current.code current.head.product.domain = some current.head.product.body.name

private theorem catalogued_body (catalogue : BodyCatalogue scope)
    {first next : Map scope.total russellUniverse.{u}}
    {one two : Fibrant.{u+1,u} scope.total} {body : Map one.family.total russellUniverse.{u}}
    {another : Map two.family.total russellUniverse.{u}}
    (name : first = next) (domain : one = two)
    (found : catalogue first one = some body) (later : catalogue next two = some another) :
    HEq body another := by
  cases name
  cases domain
  exact heq_of_eq (Option.some.inj (found.symm.trans later))

theorem Registered.same_body {first next : Cut host scope selected token} {catalogue : BodyCatalogue scope}
    (found : first.Registered catalogue) (later : next.Registered catalogue) :
    HEq first.head.product.body.name next.head.product.body.name := by
  have native : SignatureSurface.Synthesized.member first.code first.member = .member next.code next.member :=
    Option.some.inj (first.functionAt.symm.trans next.functionAt)
  have codes := (SignatureSurface.Synthesized.member.inj native).1
  have checked : (⟨first.external, first.argument⟩ : (D : Fibrant.{u+1,u} scope.base) × Argument D) =
      ⟨next.external, next.argument⟩ := Option.some.inj (first.tokenAt.symm.trans next.tokenAt)
  have domains := first.domain.symm.trans
    ((congrArg (fun entry => entry.1.reindex scope.parameters) checked).trans next.domain)
  exact catalogued_body catalogue codes domains found later

end Cut

namespace ShadowCoherence

variable {function : RawTerm}

/-- Separate registries may answer different queries or disagree about
    availability. On simultaneous hits, a common deterministic body
    catalogue supplies the only comparison needed by the ordered cut. -/
theorem ofCatalogue (catalogue : BodyCatalogue scope)
    (current : ∀ read : Cut host scope selected token, host.smallProduct scope.total read.code = some read.head →
      read.Registered catalogue)
    (origin : ∀ read : OriginRead host scope selected token, read.current.Registered catalogue)
    (computed : ∀ read : ComputedRead host scope function selected token, (Computed.current read).Registered catalogue) :
    ShadowCoherence host scope function selected token where
  origin cut found historical := (current cut found).same_body (origin historical)
  computed cut found historical := (current cut found).same_body (computed historical)

end ShadowCoherence

section Replay

variable {source target : Host.{u}} {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (kernel : Kernel source target Admits)
  {old next : Scope.{u}} (change : ScopeChange old next) (admitted : Admits change.base)

abbrev smallCut (host : Host.{u}) (scope : Scope.{u}) (function : RawTerm)
    (selected : Value scope.total) (token : Nat) : Option (Value scope.total) :=
  (host.smallApplyWithOrigin scope selected token).orElse fun _ =>
    host.smallApplyComputed scope selected token fun _ => RawTerm.readComputedProduct host scope function

include kernel admitted in
/-- Recheck the actual ordered native cut. A newly accepted current
    cut can win, with its comparison proved from the checked heads. -/
theorem smallCut_rechecks_coherent {function movedFunction : RawTerm} {token : Nat}
    (current : CurrentHeads source target change) (origin : OriginHeads source target change)
    (computed : ComputedHeads source target change function movedFunction)
    {first : Value old.total} {shifted : Value next.total}
    (coherent : ShadowCoherence target next movedFunction shifted token)
    (chart : ValueChart change.rename.change first shifted) :
    ReadAgrees (ValueChart change.rename.change) (smallCut source old function first token)
      (smallCut target next movedFunction shifted token) := by
  intro result cut
  unfold smallCut at cut ⊢
  cases previous : source.smallApplyWithOrigin old first token with
  | none =>
    rw [previous, Option.orElse_none] at cut
    obtain ⟨fallback, found, compared⟩ := computedApply_recheck kernel change admitted computed chart cut
    cases chosen : target.smallApply next shifted token with
    | none =>
      obtain ⟨actual, _⟩ := ComputedRead.exists_of_cut found
      have noOrigin := (congrArg (fun value => target.smallApplyAtOrigin next value token) actual.operand).trans
        (target.smallApplyAtOrigin_core next _ token)
      have miss := (target.smallApplyWithOrigin_eq_none_iff next shifted token).mpr ⟨chosen, noOrigin⟩
      exact ⟨fallback, by rw [miss, Option.orElse_none]; exact found, compared⟩
    | some earlier =>
      exact ⟨earlier, by rw [(target.smallApplyWithOrigin_iff next shifted token earlier).mpr (.inl chosen)]; rfl,
        coherent.gained_computed change.rename.change chosen found compared⟩
  | some previousResult =>
    rw [previous, Option.orElse_some] at cut
    have same := Option.some.inj cut
    subst previousResult
    rcases (source.smallApplyWithOrigin_iff old first token result).mp previous with atCurrent | ⟨_, atOrigin⟩
    · obtain ⟨moved, movedAt, compared⟩ := currentApply_recheck kernel change admitted current chart token result atCurrent
      exact ⟨moved, by rw [(target.smallApplyWithOrigin_iff next shifted token moved).mpr (.inl movedAt)]; rfl, compared⟩
    · obtain ⟨fallback, found, compared⟩ := originApply_recheck kernel change admitted origin chart atOrigin
      cases chosen : target.smallApply next shifted token with
      | none =>
        exact ⟨fallback, by rw [(target.smallApplyWithOrigin_iff next shifted token fallback).mpr (.inr ⟨chosen, found⟩)]; rfl,
          compared⟩
      | some earlier =>
        exact ⟨earlier, by rw [(target.smallApplyWithOrigin_iff next shifted token earlier).mpr (.inl chosen)]; rfl,
          coherent.gained_origin change.rename.change chosen found compared⟩

end Replay

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsSmallHeadCoherence

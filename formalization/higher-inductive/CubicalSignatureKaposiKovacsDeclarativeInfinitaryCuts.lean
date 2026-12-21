import CubicalSignatureKaposiKovacsDeclarativeApplications

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDeclarativeInfinitaryCuts

open SignatureIdentityCompiler (Context)
open SignatureSurface (MemberAt Term)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureKaposiKovacsSyntax (ExternalTheory Host RawTerm Scope)
open SignatureKaposiKovacsDeclarativeApplications (MemberView)
open SignatureExternalProducts (Argument Product ProductHead)
open SignatureLargeApplication (Over)

universe u

noncomputable section

/-- Evaluate through the actual original product and argument without changing
    its registered or recovered universe code. -/
def inheritedResult {Γ Ξ : Context.{u}} {code : Map Γ russellUniverse.{u}}
    (product : Product Ξ) (change : Map Γ Ξ)
    (formed : change.thenMap product.form.name = code) (member : MemberAt code)
    (argument : Argument (product.domain.reindex change)) : Value Γ :=
  .core (.member (argument.term.name.thenMap (product.reindex change).body.name)
    (product.headAlong change formed member argument))

/-- Rule (7) with the current-domain registration selected by the native reader. -/
inductive Current (host : Host.{u}) (scope : Scope.{u}) : Value scope.total → Nat → Value scope.total → Prop where
  | checked {function : Value scope.total} {token : Nat}
      {external : Fibrant.{u+1,u} scope.base} {argument : Argument external}
      (read : host.external.term scope.base token = some ⟨external, argument⟩)
      {code : Map scope.total russellUniverse.{u}} {member : MemberAt code}
      (view : MemberView function code member) {head : ProductHead code}
      (registered : host.smallProduct scope.total code = some head)
      (aligns : external.reindex scope.parameters = head.product.domain) :
      Current host scope function token
        (.core (head.apply member (aligns ▸ ExternalTheory.pullArgument scope.parameters argument)))

/-- The earlier lexical binding supplies its exact original head and chart. -/
inductive BoundOrigin (host : Host.{u}) (scope : Scope.{u}) : Value scope.total → Nat → Value scope.total → Prop where
  | checked {origin : Context.{u}} {code : Term origin russellUniverse.{u}} {change : Map scope.total origin}
      {value : Term scope.total (Russell.decodeFibrant code.name).family.total}
      {over : Over (Russell.decodeFibrant code.name).family.projection change value} {token : Nat}
      {external : Fibrant.{u+1,u} scope.base} {argument : Argument external}
      (read : host.external.term scope.base token = some ⟨external, argument⟩)
      {head : ProductHead code.name} (registered : host.smallProduct origin code.name = some head)
      (aligns : external.reindex scope.parameters = head.product.domain.reindex change) :
      BoundOrigin host scope (.bound ⟨origin, .decoded code, change⟩ value over) token
        (inheritedResult head.product change (congrArg change.thenMap head.formed)
          (SignatureLexical.member change code.name value.name over)
          (aligns ▸ ExternalTheory.pullArgument scope.parameters argument))

/-- A computed ordinary member is applied only when both its actual
    code and the external domain agree with the original recovered product. -/
inductive Computed (host : Host.{u}) (scope : Scope.{u}) (head : Host.ComputedProductHead scope) :
    Value scope.total → Nat → Value scope.total → Prop where
  | checked {code : Map scope.total russellUniverse.{u}} (member : MemberAt code) {token : Nat}
      {external : Fibrant.{u+1,u} scope.base} {argument : Argument external}
      (read : host.external.term scope.base token = some ⟨external, argument⟩)
      (formed : head.substitution.thenMap head.product.form.name = code)
      (aligns : external.reindex scope.parameters = head.product.domain.reindex head.substitution) :
      Computed host scope head (.core (.member code member)) token
        (inheritedResult head.product head.substitution formed member
          (aligns ▸ ExternalTheory.pullArgument scope.parameters argument))

theorem Current.exact {host : Host.{u}} {scope : Scope.{u}} {function result : Value scope.total} {token : Nat} :
    Current host scope function token result ↔ host.smallApply scope function token = some result := by
  rw [host.smallApply_iff]
  constructor
  · intro cut
    cases cut with
    | checked read view registered aligns => exact ⟨_, _, _, _, _, aligns, read, MemberView.exact.mp view, registered, rfl⟩
  · rintro ⟨type, argument, code, member, head, aligns, read, view, registered, rfl⟩
    exact .checked read (MemberView.exact.mpr view) registered aligns

theorem BoundOrigin.exact {host : Host.{u}} {scope : Scope.{u}} {function result : Value scope.total} {token : Nat} :
    BoundOrigin host scope function token result ↔ host.smallApplyAtOrigin scope function token = some result := by
  constructor
  · intro cut
    cases cut with
    | checked read registered aligns =>
      exact (host.smallApplyAtOrigin_iff scope _ _ _ _ token _).mpr ⟨_, _, _, aligns, read, registered, rfl⟩
  · intro accepted
    cases function with
    | core entry =>
      rw [host.smallApplyAtOrigin_core] at accepted
      cases accepted
    | bound type term over =>
      obtain ⟨origin, formation, change⟩ := type
      cases formation with
      | decoded code =>
        obtain ⟨external, argument, head, aligns, read, registered, rfl⟩ :=
          (host.smallApplyAtOrigin_iff scope code change term over token result).mp accepted
        exact .checked (over := over) read registered aligns
      | universeType | codeIdentity _ _ | inductiveProduct _ _ | externalProduct _ _ =>
        obtain ⟨selected, _, impossible⟩ := Option.bind_eq_some_iff.mp accepted
        cases selected
        cases impossible

theorem Computed.exact {host : Host.{u}} {scope : Scope.{u}} {function result : Value scope.total} {token : Nat}
    (recovered : Option (Host.ComputedProductHead scope)) :
    (∃ head, recovered = some head ∧ Computed host scope head function token result) ↔
      host.smallApplyComputed scope function token (fun _ => recovered) = some result := by
  classical
  constructor
  · rintro ⟨head, found, cut⟩
    cases cut with
    | checked member read formed aligns =>
      exact host.smallApplyComputed_replays scope member (fun _ => recovered) head found formed _ read aligns
  · intro accepted
    obtain ⟨⟨external, argument⟩, read, tail⟩ := Option.bind_eq_some_iff.mp accepted
    cases function with
    | bound _ _ _ => cases tail
    | core entry =>
      cases entry with
      | code _ | codePath _ _ => cases tail
      | member code member =>
        obtain ⟨head, found, checks⟩ := Option.bind_eq_some_iff.mp tail
        change (if formed : head.substitution.thenMap head.product.form.name = code then
          if aligns : external.reindex scope.parameters = head.product.domain.reindex head.substitution then
            some (inheritedResult head.product head.substitution formed member
              (aligns ▸ ExternalTheory.pullArgument scope.parameters argument))
          else none else none) = some result at checks
        by_cases formed : head.substitution.thenMap head.product.form.name = code
        · rw [dite_eq_left formed] at checks
          by_cases aligns : external.reindex scope.parameters = head.product.domain.reindex head.substitution
          · rw [dite_eq_left aligns] at checks
            cases checks
            exact ⟨head, found, .checked member read formed aligns⟩
          · rw [dite_eq_right aligns] at checks
            cases checks
        · rw [dite_eq_right formed] at checks
          cases checks

theorem option_none_iff_no_result {A : Type _} (selected : Option A) (gives : A → Prop)
    (exact : ∀ value, gives value ↔ selected = some value) :
    selected = none ↔ ∀ value, ¬ gives value := by
  constructor
  · intro absent value found
    have impossible := (exact value).mp found
    rw [absent] at impossible
    cases impossible
  · intro absent
    cases selected with
    | none => rfl
    | some value => exact (absent value ((exact value).mpr rfl)).elim

theorem Current.none_iff {host : Host.{u}} {scope : Scope.{u}} {function : Value scope.total} {token : Nat} :
    host.smallApply scope function token = none ↔ ∀ result, ¬ Current host scope function token result :=
  option_none_iff_no_result _ _ (fun _ => Current.exact)

theorem BoundOrigin.none_iff {host : Host.{u}} {scope : Scope.{u}} {function : Value scope.total} {token : Nat} :
    host.smallApplyAtOrigin scope function token = none ↔ ∀ result, ¬ BoundOrigin host scope function token result :=
  option_none_iff_no_result _ _ (fun _ => BoundOrigin.exact)

/-- The rules reflect native priority: a bound head may be used only after
    the current cut fails, and a computed head after both earlier cuts fail. -/
inductive Cut (host : Host.{u}) (scope : Scope.{u}) (recovered : Option (Host.ComputedProductHead scope))
    (function : Value scope.total) (token : Nat) : Value scope.total → Prop where
  | current {result : Value scope.total} : Current host scope function token result → Cut host scope recovered function token result
  | bound {result : Value scope.total} :
      (∀ previous, ¬ Current host scope function token previous) → BoundOrigin host scope function token result →
      Cut host scope recovered function token result
  | computed {head : Host.ComputedProductHead scope} {result : Value scope.total} :
      (∀ previous, ¬ Current host scope function token previous) → (∀ previous, ¬ BoundOrigin host scope function token previous) →
      recovered = some head → Computed host scope head function token result →
      Cut host scope recovered function token result

theorem Cut.exact {host : Host.{u}} {scope : Scope.{u}} {function result : Value scope.total} {token : Nat}
    {recovered : Option (Host.ComputedProductHead scope)} :
    Cut host scope recovered function token result ↔
      ((host.smallApplyWithOrigin scope function token).orElse
        (fun _ => host.smallApplyComputed scope function token (fun _ => recovered))) = some result := by
  constructor
  · intro cut
    cases cut with
    | current checked =>
      have found := (host.smallApplyWithOrigin_iff scope function token result).mpr (Or.inl (Current.exact.mp checked))
      rw [found]
      rfl
    | bound noCurrent checked =>
      have found := (host.smallApplyWithOrigin_iff scope function token result).mpr
        (Or.inr ⟨Current.none_iff.mpr noCurrent, BoundOrigin.exact.mp checked⟩)
      rw [found]
      rfl
    | computed noCurrent noBound found checked =>
      have old := (host.smallApplyWithOrigin_eq_none_iff scope function token).mpr
        ⟨Current.none_iff.mpr noCurrent, BoundOrigin.none_iff.mpr noBound⟩
      rw [old]
      exact (Computed.exact recovered).mp ⟨_, found, checked⟩
  · intro accepted
    cases old : host.smallApplyWithOrigin scope function token with
    | some value =>
      rw [old] at accepted
      have same : value = result := Option.some.inj accepted
      subst value
      rcases (host.smallApplyWithOrigin_iff scope function token result).mp old with checked | ⟨absent, checked⟩
      · exact .current (Current.exact.mpr checked)
      · exact .bound (Current.none_iff.mp absent) (BoundOrigin.exact.mpr checked)
    | none =>
      rw [old] at accepted
      obtain ⟨noCurrent, noBound⟩ := (host.smallApplyWithOrigin_eq_none_iff scope function token).mp old
      obtain ⟨head, found, checked⟩ := (Computed.exact recovered).mpr accepted
      exact .computed (Current.none_iff.mp noCurrent) (BoundOrigin.none_iff.mp noBound) found checked

theorem infinitaryApply_exact (host : Host.{u}) (scope : Scope.{u}) (source : RawTerm) (token : Nat)
    (result : Value scope.total) :
    RawTerm.elaborate host scope (.infinitaryApply source token) = some result ↔
      ∃ function, RawTerm.elaborate host scope source = some function ∧
        Cut host scope (RawTerm.readComputedProduct host scope source) function token result := by
  rw [RawTerm.elaborate]
  constructor
  · intro accepted
    obtain ⟨function, found, cut⟩ := Option.bind_eq_some_iff.mp accepted
    exact ⟨function, found, Cut.exact.mpr cut⟩
  · rintro ⟨function, found, cut⟩
    exact Option.bind_eq_some_iff.mpr ⟨function, found, Cut.exact.mp cut⟩

end

end NatCubical.Glue.Sections.SignatureKaposiKovacsDeclarativeInfinitaryCuts

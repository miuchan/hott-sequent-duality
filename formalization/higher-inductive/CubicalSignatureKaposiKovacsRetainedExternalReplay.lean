import CubicalSignatureKaposiKovacsGuardScopeCharts
import CubicalSignatureKaposiKovacsExternalKernelReplay
import CubicalSignatureKaposiKovacsRawRenaming

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsRetainedExternalReplay

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureLargeFormations (Formed)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsSyntax.ExternalTheory (pullArgument)
open SignatureExternalProducts (Argument)
open SignatureLargeApplication (Over externalArgument externalArgument_at weakenTerm)
open SignatureFormedValueReplay (ValueChart CoreChart)
open SignatureLexicalRecheckAssembly (ReadAgrees)
open SignatureKaposiKovacsGuardScopeCharts (formationIdentity core_weakens restrictChange)
open SignatureKaposiKovacsExternalParameterReplay (ScopeChange)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRawRenaming (term term_id)
open SignatureNativePrefixResolutionDescent (Guard)
open SignatureNativePrefixSignedCornerCharts (restrictScope lexicalMap)
open SignatureNativeGuardedCellFilling (inclusion)

universe u

noncomputable section

/-- Native weakening retains the historical declaration and both names.
    A later cut may use a different expression for the same named value. -/
inductive Retained {Γ Δ : Context.{u}} (change : Map Δ Γ) : Value Γ → Value Δ → Prop where
  | core {first shifted} : CoreChart change first shifted → Retained change (.core first) (.core shifted)
  | bound {X : Context.{u}} {form : TypeForm X} {prior : Map Γ X} {later : Map Δ X}
      {first : Term Γ form.formed.total} {shifted : Term Δ form.formed.total}
      {firstAt : Over form.formed.projection prior first} {shiftedAt : Over form.formed.projection later shifted}
      (parameter : later = change.thenMap prior) (name : shifted.name = change.thenMap first.name) :
      Retained change (.bound ⟨X, form, prior⟩ first firstAt) (.bound ⟨X, form, later⟩ shifted shiftedAt)

namespace Retained

variable {Γ Δ : Context.{u}} {change : Map Δ Γ}

theorem weaken (change : Map Δ Γ) (value : Value Γ) : Retained change value (value.weaken change) := by
  cases value with
  | core entry => exact .core (core_weakens change entry)
  | bound type entry over =>
    cases type
    exact .bound (firstAt := over) (shiftedAt := fun point => over (change.apply point)) rfl rfl

theorem chart {first : Value Γ} {shifted : Value Δ} (related : Retained change first shifted) :
    ValueChart change first shifted := by
  cases related with
  | core relation => exact .core relation
  | @bound X form prior later first shifted firstAt shiftedAt parameter name =>
    let identity := formationIdentity form
    exact .bound (.along identity.val parameter
      ((congrArg shifted.name.thenMap identity.property).trans name))

end Retained

section Argument

variable {old next : Scope.{u}} (move : ScopeChange old next)
  {X : Context.{u}} (domain : Fibrant.{u+1,u} X) (prior : Map old.total X)
  (native : Fibrant.{u+1,u} old.base) (same : native.reindex old.parameters = domain.reindex prior)

private abbrev movedPrior := move.rename.change.thenMap prior

include same in
theorem argument_domain : (move.nextExternal native).reindex next.parameters = domain.reindex (movedPrior move prior) :=
  (move.domain_eq native).symm.trans
    ((congrArg (fun (family : Fibrant.{u+1,u} old.total) => family.reindex move.rename.change) same).trans
      (domain.reindex_compose prior move.rename.change))

private theorem cast_fibre {A : Context.{u}} {D E : Fibrant.{u+1,u} A} (eq : D = E)
    (arg : Argument D) {d : Nat} (point : A.At d) :
    HEq ((show Argument E from eq ▸ arg).term.name.apply point).2 (arg.term.name.apply point).2 := by
  cases eq
  rfl

private abbrev oldArg (arg : Argument native) : Argument (domain.reindex prior) :=
  same ▸ pullArgument old.parameters arg

private abbrev movedArg (arg : Argument native) : Argument (domain.reindex (movedPrior move prior)) :=
  argument_domain move domain prior native same ▸ pullArgument next.parameters (move.externalArgument native arg)

/-- The actual chosen argument in the unchanged historical domain has
    precisely the old whole name precomposed with the lexical map. -/
theorem argument_name (arg : Argument native) :
    (externalArgument (movedPrior move prior) domain (movedArg move domain prior native same arg)).name =
      move.rename.change.thenMap (externalArgument prior domain (oldArg domain prior native same arg)).name := by
  apply Map.equal_of_apply_eq
  intro d point
  have first := (externalArgument_at (movedPrior move prior) domain
    (movedArg move domain prior native same arg) point).trans
      (externalArgument_at prior domain (oldArg domain prior native same arg) (move.rename.change.apply point)).symm
  have movedFibre := cast_fibre (argument_domain move domain prior native same)
    (pullArgument next.parameters (move.externalArgument native arg)) point
  have oldFibre := cast_fibre same (pullArgument old.parameters arg) (move.rename.change.apply point)
  have actual := congrArg (fun map => map.apply point) (move.external_argument_named native arg)
  have middle := ((native.reindex old.parameters).family.realizedMap_value move.rename.change
    (congrArg Fibrant.family (move.domain_eq native))
    ((pullArgument next.parameters (move.externalArgument native arg)).term.name.apply point)).symm.trans
      (Sigma.ext_iff.mp actual).2
  exact Sigma.ext first (movedFibre.trans (middle.trans oldFibre.symm))

end Argument

private theorem apply_names {Γ Δ X : Context.{u}} {domain : Fibrant.{u+1,u} X} (change : Map Δ Γ)
    (body : Formed domain.family.total) {prior : Map Γ X} {later : Map Δ X}
    {first : Term Γ (Formed.product domain body).total} {shifted : Term Δ (Formed.product domain body).total}
    (firstAt : Over (Formed.product domain body).projection prior first)
    (shiftedAt : Over (Formed.product domain body).projection later shifted)
    {oldArgument : Term Γ domain.family.total} {newArgument : Term Δ domain.family.total}
    (oldAt : Over domain.family.projection prior oldArgument) (newAt : Over domain.family.projection later newArgument)
    (fn : shifted.name = change.thenMap first.name) (arg : newArgument.name = change.thenMap oldArgument.name) :
    (SignatureLargeApplication.apply later body shifted shiftedAt newArgument newAt).name =
      change.thenMap (SignatureLargeApplication.apply prior body first firstAt oldArgument oldAt).name := by
  cases body <;> apply Map.equal_of_apply_eq <;> intro d point <;>
    exact DependentProduct.evaluate_eq (congrArg (fun map => map.apply point) fn)
      (congrArg (fun map => map.apply point) arg)
      ((newAt point).trans (shiftedAt point).symm)
      ((oldAt (change.apply point)).trans (firstAt (change.apply point)).symm)

section Application

variable {source target : Host.{u}} {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (kernel : Kernel source target Admits)
  {old next : Scope.{u}} (move : ScopeChange old next) (admitted : Admits move.base)

include kernel admitted in
/-- A retained historical product rechecks under the external token
    kernel alone. The resulting historical body is retained again. -/
theorem largeApply_rechecks {first : Value old.total} {shifted : Value next.total}
    (related : Retained move.rename.change first shifted) (token : Nat) :
    ReadAgrees (Retained move.rename.change) (source.largeApply old first token)
      (target.largeApply next shifted token) := by
  intro result accepted
  cases related with
  | core charts =>
    unfold Host.largeApply at accepted
    obtain ⟨⟨_, _⟩, _, impossible⟩ := Option.bind_eq_some_iff.mp accepted
    cases impossible
  | @bound X form prior later first shifted firstAt shiftedAt parameter name =>
    subst later
    cases form with
    | externalProduct domain body =>
      obtain ⟨native, argument, same, atToken, rfl⟩ :=
        (Host.largeApply_iff source old prior domain body first firstAt token result).mp accepted
      let oldArgument := externalArgument prior domain (oldArg domain prior native same argument)
      let newArgument := externalArgument (movedPrior move prior) domain (movedArg move domain prior native same argument)
      have newAt : Over domain.family.projection (movedPrior move prior) newArgument :=
        externalArgument_at (movedPrior move prior) domain (movedArg move domain prior native same argument)
      have oldAt : Over domain.family.projection prior oldArgument :=
        externalArgument_at prior domain (oldArg domain prior native same argument)
      let moved := Value.applyAt (movedPrior move prior) body shifted shiftedAt newArgument newAt
      have named := argument_name move domain prior native same argument
      refine ⟨moved, (Host.largeApply_iff target next (movedPrior move prior) domain body shifted shiftedAt token _).mpr
        ⟨move.nextExternal native, move.externalArgument native argument, argument_domain move domain prior native same,
          kernel.arguments admitted atToken, rfl⟩,
        .bound (firstAt := SignatureLargeApplication.apply_at prior body.formed first firstAt oldArgument oldAt)
          (shiftedAt := SignatureLargeApplication.apply_at (movedPrior move prior) body.formed shifted shiftedAt newArgument newAt)
          named ?_⟩
      exact apply_names move.rename.change body.formed firstAt shiftedAt oldAt newAt name named
    | universeType | decoded | codeIdentity | inductiveProduct =>
      unfold Host.largeApply at accepted
      obtain ⟨⟨_, _⟩, _, impossible⟩ := Option.bind_eq_some_iff.mp accepted
      cases impossible

/-- A native external-application spine can start from any retained
    lexical slot; no product-head or domain-comparison policy is needed. -/
inductive Spine : RawTerm → Prop where
  | slot (index : Nat) : Spine (.variable index)
  | apply {function : RawTerm} (inside : Spine function) (token : Nat) : Spine (.externalApply function token)

include kernel admitted in
theorem spine_rechecks {written : RawTerm} (spine : Spine written)
    (slots : ∀ {slot : Nat} {first : Value old.total}, old.locals[slot]? = some first →
      ∃ shifted, next.locals[move.rename.index slot]? = some shifted ∧ Retained move.rename.change first shifted) :
    ReadAgrees (Retained move.rename.change) (RawTerm.elaborate source old written)
      (RawTerm.elaborate target next (term move.rename.index written)) := by
  induction spine with
  | slot index =>
    intro first accepted
    exact slots accepted
  | @apply function inside token ih =>
    intro result accepted
    change ∃ moved, RawTerm.elaborate target next (.externalApply (term move.rename.index function) token) = some moved ∧ _
    rw [RawTerm.elaborate] at accepted ⊢
    obtain ⟨first, atFirst, cut⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨shifted, atShifted, related⟩ := ih first atFirst
    obtain ⟨moved, atMoved, retained⟩ := largeApply_rechecks kernel move admitted related token result cut
    exact ⟨moved, Option.bind_eq_some_iff.mpr ⟨shifted, atShifted, atMoved⟩, retained⟩

end Application

variable {host : Host.{u}} {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (kernel : Kernel host host Admits) {scope : Scope.{u}} (face : Guard scope.base)

include kernel in
/-- On the original face every retained-slot witness is generated by the
    actual face restriction. This rechecks every successive external cut. -/
theorem spine_on_face (admitted : Admits (inclusion face)) {written : RawTerm} (spine : Spine written) :
    ReadAgrees (Retained (lexicalMap scope face)) (RawTerm.elaborate host scope written)
      (RawTerm.elaborate host (restrictScope scope face) written) := by
  have replay := spine_rechecks kernel (restrictChange scope face) admitted spine (fun found =>
    ⟨_, List.getElem?_map.trans (congrArg (Option.map (Value.weaken (lexicalMap scope face))) found),
      Retained.weaken (lexicalMap scope face) _⟩)
  change ReadAgrees (Retained (lexicalMap scope face)) (RawTerm.elaborate host scope written)
    (RawTerm.elaborate host (restrictScope scope face) (term id written)) at replay
  simpa only [term_id] using replay

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsRetainedExternalReplay

import CubicalSignatureKaposiKovacsComputedProductReplay

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsComputedProductTailReplay

open SignatureIdentityCompiler (Context)
open SignatureExternalProducts (Product Argument)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsSyntax.ExternalTheory (pullArgument)
open SignatureKaposiKovacsExternalParameterReplay (ScopeChange)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsNativeHistoricalSmallReplay (moved_domain_exact)
open SignatureKaposiKovacsComputedProductReplay
open SignatureKaposiKovacsRecursiveBasedReplay (ValueReplay)
open SignatureSurface (MemberAt)
open SignatureLexicalTypeClosure (Value)
open SignatureFormedValueReplay (ValueChart)
open SignatureLexicalChartReindex (MemberChart)
open SignatureLexicalRecheckAssembly (ReadAgrees)

universe u

noncomputable section

variable {old next : Scope.{u}} (change : ScopeChange old next)

private theorem cast_argument_fibre {C : Context.{u}} {first second : Fibrant.{u+1,u} C}
    (same : first = second) (value : Argument first) {d : Nat} (point : C.At d) :
    HEq ((show Argument second from same ▸ value).term.name.apply point).2 (value.term.name.apply point).2 := by
  cases same
  rfl

section Body

variable {first : Host.ComputedProductHead old} {shifted : Host.ComputedProductHead next}
    (heads : HeadAlong change.rename.change first shifted)
    (external : Fibrant.{u+1,u} old.base) (argument : Argument external)
    (matchesOld : external.reindex old.parameters = first.product.domain.reindex first.substitution)

include heads matchesOld in
/-- The actual external argument also passes the new historical
    product's native domain test. -/
theorem domain_exact :
    (change.nextExternal external).reindex next.parameters = shifted.product.domain.reindex shifted.substitution :=
  moved_domain_exact change first.product shifted.product first.substitution shifted.substitution heads.normalized external matchesOld

abbrev oldArgument : Argument (first.product.domain.reindex first.substitution) :=
  matchesOld ▸ pullArgument old.parameters argument

abbrev nextArgument : Argument (shifted.product.domain.reindex shifted.substitution) :=
  domain_exact change heads external matchesOld ▸ pullArgument next.parameters (change.externalArgument external argument)

private theorem argument_along :
    (nextArgument change heads external argument matchesOld).term.name.thenMap
      (currentOpening heads.product first.substitution shifted.substitution change.rename.change heads.substitution).value =
      change.rename.change.thenMap (oldArgument (first := first) external argument matchesOld).term.name := by
  let current := currentOpening heads.product first.substitution shifted.substitution change.rename.change heads.substitution
  apply Map.equal_of_apply_eq
  intro d point
  let moved := nextArgument change heads external argument matchesOld
  let before := oldArgument (first := first) external argument matchesOld
  let pulled := pullArgument next.parameters (change.externalArgument external argument)
  have lhs := (current.over (moved.term.name.apply point)).trans (congrArg change.rename.change.apply (moved.over point))
  have rhs := before.over (change.rename.change.apply point)
  have read := congrArg (fun map => map.apply point) (change.external_argument_named external argument)
  have middle := ((external.reindex old.parameters).family.realizedMap_value change.rename.change
    (congrArg Fibrant.family (change.domain_eq external)) (pulled.term.name.apply point)).symm.trans (Sigma.ext_iff.mp read).2
  refine Sigma.ext (lhs.trans rhs.symm) ?_
  exact ((first.product.domain.reindex first.substitution).family.realizedMap_value change.rename.change
    (congrArg Fibrant.family (current_domain heads.product first.substitution shifted.substitution
      change.rename.change heads.substitution)) (moved.term.name.apply point)).trans
    ((cast_argument_fibre (domain_exact change heads external matchesOld) pulled point).trans
      (middle.trans (cast_argument_fibre matchesOld (pullArgument old.parameters argument)
        (change.rename.change.apply point)).symm))

/-- The dependent argument of the surviving body is the actual
    old argument after the canonical domain comparison. -/
theorem bodySubstitution_along :
    (shifted.bodySubstitution (nextArgument change heads external argument matchesOld)).thenMap heads.product.opening.value =
      change.rename.change.thenMap (first.bodySubstitution (oldArgument (first := first) external argument matchesOld)) := by
  change (nextArgument change heads external argument matchesOld).term.name.thenMap
    ((shifted.product.domain.family.reindexFamilyMap shifted.substitution).value.thenMap heads.product.opening.value) = _
  rw [current_opening_square heads.product first.substitution shifted.substitution change.rename.change heads.substitution]
  exact congrArg (fun map => map.thenMap (first.product.domain.family.reindexFamilyMap first.substitution).value)
    (argument_along change heads external argument matchesOld)

end Body

section Advance

variable {source target : Host.{u}} {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
variable (kernel : Kernel source target Admits) (admitted : Admits change.base)
variable {first : Host.ComputedProductHead old} {shifted : Host.ComputedProductHead next}
  (heads : HeadAlong change.rename.change first shifted)
variable (body : Product first.product.domain.family.total) (newBody : Product shifted.product.domain.family.total)
  (formation : ProductAlong heads.product.opening.value body newBody)
variable (named : body.form.name = first.product.body.name) (newNamed : newBody.form.name = shifted.product.body.name)
variable (tail : Host.ProductTail body) (newTail : Host.ProductTail newBody)

include kernel admitted formation in
/-- Advance the actual retained literal body after the original ordered
    small cut. The ordinary result chart determines the new tested code. -/
theorem advance_next_rechecks {actual : Value old.total} {moved : Value next.total}
    (values : ValueChart change.rename.change actual moved) {token : Nat} {result : Host.ComputedProductProvenance old}
    (accepted : source.advanceProduct old ⟨first, .next body named tail⟩ token actual = some result) :
    ∃ (originalMap : Map old.total first.product.domain.family.total)
        (movedMap : Map next.total shifted.product.domain.family.total),
      result = ⟨⟨_, body, originalMap⟩, tail⟩ ∧
      target.advanceProduct next ⟨shifted, .next newBody newNamed newTail⟩ token moved = some ⟨⟨_, newBody, movedMap⟩, newTail⟩ ∧
      movedMap.thenMap heads.product.opening.value = change.rename.change.thenMap originalMap := by
  classical
  cases values with
  | core values =>
    cases values with
    | @member oldCode newCode oldValue newValue charts =>
      unfold Host.advanceProduct at accepted
      obtain ⟨⟨external, argument⟩, chosen, rest⟩ := Option.bind_eq_some_iff.mp accepted
      dsimp only at rest
      by_cases aligns : external.reindex old.parameters = first.product.domain.reindex first.substitution
      · rw [dite_eq_left aligns] at rest
        let oldSub := first.bodySubstitution (oldArgument (first := first) external argument aligns)
        let newSub := shifted.bodySubstitution (nextArgument change heads external argument aligns)
        have substitutes : newSub.thenMap heads.product.opening.value = change.rename.change.thenMap oldSub :=
          bodySubstitution_along change heads external argument aligns
        by_cases exactCode : oldSub.thenMap body.form.name = oldCode
        · rw [ite_eq_left exactCode] at rest
          cases Option.some.inj rest
          have newCodeAt : newSub.thenMap newBody.form.name = newCode := by
            rw [formation.code]
            change (newSub.thenMap heads.product.opening.value).thenMap body.form.name = _
            rw [substitutes]
            exact (congrArg change.rename.change.thenMap exactCode).trans charts.code_exact.symm
          have checked := Host.advanceProduct_replays target next shifted newBody newNamed newTail
            (change.externalArgument external argument) (kernel.arguments admitted chosen)
            (domain_exact change heads external aligns) newValue newCodeAt
          exact ⟨oldSub, newSub, rfl, checked, substitutes⟩
        · rw [ite_eq_right exactCode] at rest
          cases rest
      · rw [dite_eq_right aligns] at rest
        cases rest
    | code | line => cases accepted
  | bound charts => cases charts; cases accepted

end Advance

section Written

variable {source target : Host.{u}} {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
variable (kernel : Kernel source target Admits) (admitted : Admits change.base)
variable {first : Host.ComputedProductHead old} {shifted : Host.ComputedProductHead next}
  (heads : HeadAlong change.rename.change first shifted)
variable (body : Product first.product.domain.family.total) (newBody : Product shifted.product.domain.family.total)
  (formation : ProductAlong heads.product.opening.value body newBody)
variable (named : body.form.name = first.product.body.name) (newNamed : newBody.form.name = shifted.product.body.name)
variable (tail : Host.ProductTail body) (newTail : Host.ProductTail newBody)

include kernel admitted formation in
/-- On an actual written small application, advance the product chosen
    by the checker, following its original ordered cut. Any target cut
    that rechecks the result with its actual chart can supply the new
    product, including an earlier target head. -/
theorem infinitaryApply_next_rechecks {function movedFunction : RawTerm} {token : Nat}
    (read : RawTerm.readComputedProductProvenance source old function = some ⟨first, .next body named tail⟩)
    (movedRead : RawTerm.readComputedProductProvenance target next movedFunction = some ⟨shifted, .next newBody newNamed newTail⟩)
    (functions : ValueReplay source target change function movedFunction)
    (cuts : ValueReplay source target change (.infinitaryApply function token) (.infinitaryApply movedFunction token))
    {result : Host.ComputedProductProvenance old}
    (accepted : RawTerm.readComputedProductProvenance source old (.infinitaryApply function token) = some result) :
    ∃ (oldSub : Map old.total first.product.domain.family.total)
        (newSub : Map next.total shifted.product.domain.family.total),
      result = ⟨⟨_, body, oldSub⟩, tail⟩ ∧
      RawTerm.readComputedProductProvenance target next (.infinitaryApply movedFunction token) =
        some ⟨⟨_, newBody, newSub⟩, newTail⟩ ∧
      newSub.thenMap heads.product.opening.value = change.rename.change.thenMap oldSub := by
  rw [RawTerm.readComputedProductProvenance] at accepted
  obtain ⟨firstValue, firstAt, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  simp only [read, Option.bind_eq_bind, Option.bind_some] at accepted
  obtain ⟨actual, actualAt, advanced⟩ := Option.bind_eq_some_iff.mp accepted
  have oldCut : RawTerm.elaborate source old (.infinitaryApply function token) = some actual := by
    rw [RawTerm.elaborate, firstAt]
    simp only [read, Option.map_some, Option.bind_eq_bind, Option.bind_some]
    exact actualAt
  obtain ⟨nextValue, nextAt, _⟩ := functions firstValue firstAt
  obtain ⟨moved, movedAt, chart⟩ := cuts actual oldCut
  rw [RawTerm.elaborate, nextAt] at movedAt
  simp only [movedRead, Option.map_some, Option.bind_eq_bind, Option.bind_some] at movedAt
  obtain ⟨oldSub, nextSub, original, found, square⟩ := advance_next_rechecks change kernel admitted
    heads body newBody formation named newNamed tail newTail chart advanced
  refine ⟨oldSub, nextSub, original, ?_, square⟩
  rw [RawTerm.readComputedProductProvenance]
  simp only [nextAt, movedRead, Option.bind_eq_bind, Option.bind_some]
  exact Option.bind_eq_some_iff.mpr ⟨moved, movedAt, found⟩

end Written

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsComputedProductTailReplay

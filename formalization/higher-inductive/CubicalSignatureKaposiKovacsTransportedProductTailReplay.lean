import CubicalSignatureKaposiKovacsComputedProductTailReplay

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsTransportedProductTailReplay

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsExternalParameterReplay (ScopeChange)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsComputedProductReplay (HeadAlong ProductAlong)
open SignatureKaposiKovacsComputedProductTailReplay (domain_exact oldArgument nextArgument bodySubstitution_along)
open SignatureKaposiKovacsRecursiveBasedReplay (ValueReplay)
open SignatureExternalProducts (Product)
open SignatureLexicalTypeClosure (Value)
open SignatureFormedValueReplay (ValueChart)

universe u

noncomputable section

variable {source target : Host.{u}} {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (kernel : Kernel source target Admits) {old next : Scope.{u}} (change : ScopeChange old next) (admitted : Admits change.base)
variable {first : Host.ComputedProductHead old} {shifted : Host.ComputedProductHead next}
  (heads : HeadAlong change.rename.change first shifted)
variable {X Y : Context.{u}} {historic : Map Y X} {body : Product X} {newBody : Product Y}
  (formation : ProductAlong historic body newBody)
  (originalBinding : Map first.product.domain.family.total X) (movedBinding : Map shifted.product.domain.family.total Y)
  (bindingSquare : movedBinding.thenMap historic = heads.product.opening.value.thenMap originalBinding)
  (named : originalBinding.thenMap body.form.name = first.product.body.name)
  (newNamed : movedBinding.thenMap newBody.form.name = shifted.product.body.name)
  (tail : Host.ProductTail body) (newTail : Host.ProductTail newBody)

include kernel admitted formation bindingSquare in
/-- The dependent substitution obtained by the actual ordered cut can
    be followed by the original historical transport. The native next
    code test is derived from the mapped result, not given separately. -/
theorem advance_transported_rechecks {actual : Value old.total} {moved : Value next.total}
    (values : ValueChart change.rename.change actual moved) {token : Nat} {result : Host.ComputedProductProvenance old}
    (accepted : source.advanceProduct old ⟨first, .transported body originalBinding named tail⟩ token actual = some result) :
    ∃ (originalMap : Map old.total X) (movedMap : Map next.total Y),
      result = ⟨⟨X, body, originalMap⟩, tail⟩ ∧
      target.advanceProduct next ⟨shifted, .transported newBody movedBinding newNamed newTail⟩ token moved =
        some ⟨⟨Y, newBody, movedMap⟩, newTail⟩ ∧
      movedMap.thenMap historic = change.rename.change.thenMap originalMap := by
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
        let oldName := oldSub.thenMap originalBinding
        let newName := newSub.thenMap movedBinding
        have substitutes : newSub.thenMap heads.product.opening.value = change.rename.change.thenMap oldSub :=
          bodySubstitution_along change heads external argument aligns
        have transports : newName.thenMap historic = change.rename.change.thenMap oldName :=
          (congrArg newSub.thenMap bindingSquare).trans (congrArg (fun map => map.thenMap originalBinding) substitutes)
        by_cases exactCode : oldName.thenMap body.form.name = oldCode
        · rw [ite_eq_left exactCode] at rest
          cases Option.some.inj rest
          have newCodeAt : newName.thenMap newBody.form.name = newCode := by
            rw [formation.code]
            change (newName.thenMap historic).thenMap body.form.name = _
            rw [transports]
            exact (congrArg change.rename.change.thenMap exactCode).trans charts.code_exact.symm
          have checked := Host.advanceProduct_transported_replays target next shifted newBody movedBinding newNamed newTail
            (change.externalArgument external argument) (kernel.arguments admitted chosen)
            (domain_exact change heads external aligns) newValue newCodeAt
          exact ⟨oldName, newName, rfl, checked, transports⟩
        · rw [ite_eq_right exactCode] at rest
          cases rest
      · rw [dite_eq_right aligns] at rest
        cases rest
    | code | line => cases accepted
  | bound charts => cases charts; cases accepted

include kernel admitted formation bindingSquare in
/-- The actual native source reader can advance a transported tail of
    a written application using the checked ordered cut on each side. -/
theorem infinitaryApply_transported_rechecks {function movedFunction : RawTerm} {token : Nat}
    (read : RawTerm.readComputedProductProvenance source old function = some ⟨first, .transported body originalBinding named tail⟩)
    (movedRead : RawTerm.readComputedProductProvenance target next movedFunction =
      some ⟨shifted, .transported newBody movedBinding newNamed newTail⟩)
    (functions : ValueReplay source target change function movedFunction)
    (cuts : ValueReplay source target change (.infinitaryApply function token) (.infinitaryApply movedFunction token))
    {result : Host.ComputedProductProvenance old}
    (accepted : RawTerm.readComputedProductProvenance source old (.infinitaryApply function token) = some result) :
    ∃ moved, RawTerm.readComputedProductProvenance target next (.infinitaryApply movedFunction token) = some moved ∧
      Nonempty (HeadAlong change.rename.change result.head moved.head) := by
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
  obtain ⟨_, nextSub, rfl, found, square⟩ := advance_transported_rechecks kernel change admitted heads formation
    originalBinding movedBinding bindingSquare named newNamed tail newTail chart advanced
  refine ⟨⟨⟨Y, newBody, nextSub⟩, newTail⟩, ?_, ⟨⟨historic, formation, square⟩⟩⟩
  rw [RawTerm.readComputedProductProvenance]
  simp only [nextAt, movedRead, Option.bind_eq_bind, Option.bind_some]
  exact Option.bind_eq_some_iff.mpr ⟨moved, movedAt, found⟩

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsTransportedProductTailReplay

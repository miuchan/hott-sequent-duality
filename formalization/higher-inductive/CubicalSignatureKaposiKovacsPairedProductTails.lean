import CubicalSignatureKaposiKovacsTransportedProductTailReplay
import CubicalSignatureKaposiKovacsRecursiveTermReplay

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsPairedProductTails

open SignatureIdentityCompiler (Context)
open SignatureExternalProducts (Product)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsExternalParameterReplay (ScopeChange)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsComputedProductReplay (ProductAlong HeadAlong ProvenanceReplay)
open SignatureKaposiKovacsNativeHistoricalSmallReplay (ComputedHeads)
open SignatureKaposiKovacsComputedProductTailReplay (advance_next_rechecks)
open SignatureKaposiKovacsTransportedProductTailReplay (advance_transported_rechecks)
open SignatureKaposiKovacsRecursiveBasedReplay (ValueReplay)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads rechecks)
open SignatureKaposiKovacsRawRenaming (term)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureLexicalTypeClosure (Value)
open SignatureFormedValueReplay (ValueChart)
open SignatureLexicalRecheckAssembly (ReadAgrees)

universe u

noncomputable section

/-- Compare the entire retained native product tail. A transported step
    keeps its own historical origin and the square to the argument domain. -/
inductive TailChart : ∀ {Γ Δ : Context.{u}} {change : Map Δ Γ} {first : Product Γ} {shifted : Product Δ},
    ProductAlong change first shifted → Host.ProductTail first → Host.ProductTail shifted → Prop where
  | last {Γ Δ : Context.{u}} {change : Map Δ Γ} {first : Product Γ} {shifted : Product Δ}
      (head : ProductAlong change first shifted) : TailChart head .last .last
  | stopped {Γ Δ : Context.{u}} {change : Map Δ Γ} {first : Product Γ} {shifted : Product Δ}
      (head : ProductAlong change first shifted) (tail : Host.ProductTail shifted) : TailChart head .last tail
  | next {Γ Δ : Context.{u}} {change : Map Δ Γ} {first : Product Γ} {shifted : Product Δ}
      {head : ProductAlong change first shifted}
      {body : Product first.domain.family.total} {newBody : Product shifted.domain.family.total}
      {named : body.form.name = first.body.name} {newNamed : newBody.form.name = shifted.body.name}
      {tail : Host.ProductTail body} {newTail : Host.ProductTail newBody}
      (bodyChart : ProductAlong head.opening.value body newBody) (following : TailChart bodyChart tail newTail) :
      TailChart head (.next body named tail) (.next newBody newNamed newTail)
  | transported {Γ Δ : Context.{u}} {change : Map Δ Γ} {first : Product Γ} {shifted : Product Δ}
      {head : ProductAlong change first shifted} {X Y : Context.{u}} (historic : Map Y X)
      {body : Product X} {newBody : Product Y}
      {firstBinding : Map first.domain.family.total X} {newBinding : Map shifted.domain.family.total Y}
      {named : firstBinding.thenMap body.form.name = first.body.name}
      {newNamed : newBinding.thenMap newBody.form.name = shifted.body.name}
      {tail : Host.ProductTail body} {newTail : Host.ProductTail newBody}
      (bindingSquare : newBinding.thenMap historic = head.opening.value.thenMap firstBinding)
      (bodyChart : ProductAlong historic body newBody) (following : TailChart bodyChart tail newTail) :
      TailChart head (.transported body firstBinding named tail) (.transported newBody newBinding newNamed newTail)

variable {old next : Scope.{u}}

abbrev Related (change : Map next.total old.total) (first : Host.ComputedProductProvenance old)
    (shifted : Host.ComputedProductProvenance next) : Prop :=
  ∃ head : HeadAlong change first.head shifted.head, TailChart head.product first.tail shifted.tail

variable {source target : Host.{u}} {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (kernel : Kernel source target Admits) (change : ScopeChange old next) (admitted : Admits change.base)

include kernel admitted in
/-- Advance either represented tail through the actual ordered cut. The
    result compares the entire surviving tail, so the theorem can iterate. -/
theorem advance_rechecks {before : Host.ComputedProductProvenance old} {after : Host.ComputedProductProvenance next}
    (related : Related change.rename.change before after) {actual : Value old.total} {moved : Value next.total}
    (values : ValueChart change.rename.change actual moved) {token : Nat} {result : Host.ComputedProductProvenance old}
    (accepted : source.advanceProduct old before token actual = some result) :
    ∃ final, target.advanceProduct next after token moved = some final ∧ Related change.rename.change result final := by
  obtain ⟨⟨oldOrigin, oldProduct, oldSub⟩, oldTail⟩ := before
  obtain ⟨⟨newOrigin, newProduct, newSub⟩, newTail⟩ := after
  obtain ⟨⟨historical, chart, substitution⟩, tails⟩ := related
  let heads : HeadAlong change.rename.change ⟨oldOrigin, oldProduct, oldSub⟩ ⟨newOrigin, newProduct, newSub⟩ :=
    ⟨historical, chart, substitution⟩
  cases oldTail with
  | last => cases accepted
  | next body named tail =>
    cases newTail with
    | last | transported => cases tails
    | next newBody newNamed newTail =>
      cases tails with
      | next formation following =>
        obtain ⟨_, _, rfl, movedAt, square⟩ := advance_next_rechecks change kernel admitted heads body newBody
          formation named newNamed tail newTail values accepted
        exact ⟨_, movedAt, ⟨⟨heads.product.opening.value, formation, square⟩, following⟩⟩
  | transported body originalBinding named tail =>
    cases newTail with
    | last | next => cases tails
    | transported newBody movedBinding newNamed newTail =>
      cases tails with
      | transported historic bindingSquare formation following =>
        obtain ⟨_, _, rfl, movedAt, square⟩ := advance_transported_rechecks kernel change admitted heads formation
          originalBinding movedBinding bindingSquare named newNamed tail newTail values accepted
        exact ⟨_, movedAt, ⟨⟨historic, formation, square⟩, following⟩⟩

abbrev Replays (source target : Host.{u}) (change : ScopeChange old next) (written moved : RawTerm) : Prop :=
  ReadAgrees (Related change.rename.change) (RawTerm.readComputedProductProvenance source old written)
    (RawTerm.readComputedProductProvenance target next moved)

theorem Replays.provenance {written moved : RawTerm} (replay : Replays source target change written moved) :
    ProvenanceReplay source target change written moved := by
  intro first accepted
  obtain ⟨after, movedAt, heads, _⟩ := replay first accepted
  exact ⟨after, movedAt, ⟨heads⟩⟩

include kernel admitted in
/-- The native raw reader inherits the whole tail comparison across a
    written small application, from ordinary rechecking of that same cut. -/
theorem application_rechecks {function movedFunction : RawTerm} {token : Nat}
    (functions : ValueReplay source target change function movedFunction)
    (cuts : ValueReplay source target change (.infinitaryApply function token) (.infinitaryApply movedFunction token))
    (provenance : Replays source target change function movedFunction) :
    Replays source target change (.infinitaryApply function token) (.infinitaryApply movedFunction token) := by
  intro result accepted
  rw [RawTerm.readComputedProductProvenance] at accepted
  obtain ⟨firstValue, firstAt, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨prior, priorAt, accepted⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨actual, actualAt, advanced⟩ := Option.bind_eq_some_iff.mp accepted
  have oldCut : RawTerm.elaborate source old (.infinitaryApply function token) = some actual := by
    rw [RawTerm.elaborate, firstAt]
    simp only [priorAt, Option.map_some, Option.bind_eq_bind, Option.bind_some]
    exact actualAt
  obtain ⟨nextValue, nextAt, _⟩ := functions firstValue firstAt
  obtain ⟨newPrior, newPriorAt, related⟩ := provenance prior priorAt
  obtain ⟨moved, movedAt, chart⟩ := cuts actual oldCut
  rw [RawTerm.elaborate, nextAt] at movedAt
  simp only [newPriorAt, Option.map_some, Option.bind_eq_bind, Option.bind_some] at movedAt
  obtain ⟨final, found, compared⟩ := advance_rechecks kernel change admitted related chart advanced
  refine ⟨final, ?_, compared⟩
  rw [RawTerm.readComputedProductProvenance]
  exact Option.bind_eq_some_iff.mpr ⟨nextValue, nextAt,
    Option.bind_eq_some_iff.mpr ⟨newPrior, newPriorAt, Option.bind_eq_some_iff.mpr ⟨moved, movedAt, found⟩⟩⟩

/-- Each successive argument is applied to the actual expression emitted
    by the preceding cut, with the old token order unchanged. -/
abbrev applyTokens (function : RawTerm) (tokens : List Nat) : RawTerm := tokens.foldl RawTerm.infinitaryApply function

include kernel admitted in
/-- Starting from one compared source head and retained tail, recheck
    native provenance after any finite sequence of successful small cuts. -/
theorem spine_rechecks (converts : ConversionReplay source.identity target.identity)
    (applications : ApplicationReads source target Admits) (tokens : List Nat) (function : RawTerm)
    (seed : Replays source target change function (term change.rename.index function)) :
    Replays source target change (applyTokens function tokens) (term change.rename.index (applyTokens function tokens)) := by
  induction tokens generalizing function with
  | nil => exact seed
  | cons token later ih =>
    have left := rechecks converts kernel applications function change admitted
    have right := rechecks converts kernel applications (.infinitaryApply function token) change admitted
    exact ih (.infinitaryApply function token) (application_rechecks kernel change admitted left right seed)

include kernel admitted in
/-- The small application branch of the recursive checker can consume
    this derived head law for the actual extended source function. -/
theorem spine_heads (converts : ConversionReplay source.identity target.identity)
    (applications : ApplicationReads source target Admits) (tokens : List Nat) (function : RawTerm)
    (seed : Replays source target change function (term change.rename.index function)) :
    ComputedHeads source target change (applyTokens function tokens) (term change.rename.index (applyTokens function tokens)) :=
  (spine_rechecks kernel change admitted converts applications tokens function seed).provenance.computedHeads

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsPairedProductTails

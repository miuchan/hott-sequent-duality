import CubicalSignatureKaposiKovacsSyntax

namespace NatCubical.Glue.Sections.SignatureExternalProductLookupReindex

open SignatureIdentityCompiler (Context)
open SignatureSurface (MemberAt)
open SignatureExternalProducts (Argument Host Product ProductHead)

universe a b u

variable {Γ Δ : Context.{u}}

/-- Keep the original position and the exact checked conversion of
    an entry. The code used for lookup can be an original formation
    or the pullback of one. -/
structure Selected {A : Type a} (host : SignatureSurface.Host.{u})
    (key : A → Map Γ russellUniverse.{u}) (code : Map Γ russellUniverse.{u}) where
  index : Nat
  entry : A
  converts : host.converts (key entry) code

def scan {A : Type a} (host : SignatureSurface.Host.{u})
    (key : A → Map Γ russellUniverse.{u}) (code : Map Γ russellUniverse.{u}) :
    List A → Option (Selected host key code)
  | [] => none
  | first :: rest =>
    match host.decide (key first) code with
    | .isTrue checked => some ⟨0, first, checked⟩
    | .isFalse _ => (scan host key code rest).map (fun found => { found with index := found.index + 1 })

section Mapping

variable {A : Type a} {B : Type b}
  (sourceHost targetHost : SignatureSurface.Host.{u})
  (sourceKey : A → Map Γ russellUniverse.{u}) (targetKey : B → Map Δ russellUniverse.{u})
  (sourceCode : Map Γ russellUniverse.{u}) (targetCode : Map Δ russellUniverse.{u})
  (move : A → B)

/-- Per-entry preservation and reflection replay the actual ordered
    search, including rejection and the first accepted position. -/
theorem scan_map_exact (catalogue : List A)
    (reflects : ∀ entry ∈ catalogue,
      sourceHost.converts (sourceKey entry) sourceCode ↔ targetHost.converts (targetKey (move entry)) targetCode) :
    (scan targetHost targetKey targetCode (catalogue.map move)).map (fun found => (found.index, found.entry)) =
      (scan sourceHost sourceKey sourceCode catalogue).map (fun found => (found.index, move found.entry)) := by
  induction catalogue with
  | nil => rfl
  | cons first rest ih =>
    have entry := reflects first List.mem_cons_self
    have tail := ih (fun item hit => reflects item (List.mem_cons_of_mem _ hit))
    cases firstRead : sourceHost.decide (sourceKey first) sourceCode with
    | isTrue found =>
      cases nextRead : targetHost.decide (targetKey (move first)) targetCode with
      | isTrue => simp [scan, firstRead, nextRead]
      | isFalse reject => exact (reject (entry.mp found)).elim
    | isFalse reject =>
      cases nextRead : targetHost.decide (targetKey (move first)) targetCode with
      | isTrue found => exact (reject (entry.mpr found)).elim
      | isFalse =>
        have bumped := congrArg (Option.map (fun found : Nat × B => (found.1 + 1, found.2))) tail
        simpa only [List.map_cons, scan, firstRead, nextRead, Option.map_map, Function.comp_def] using bumped

end Mapping

variable (sourceHost targetHost : SignatureSurface.Host.{u})
  (code : Map Γ russellUniverse.{u}) (change : Map Δ Γ)
  (catalogue : List (Product Γ))

/-- Form a native head using the actual formation name selected by
    the finite ordered catalogue. -/
def productLookup (host : SignatureSurface.Host.{u}) (query : Map Γ russellUniverse.{u})
    (entries : List (Product Γ)) : Option (ProductHead query) :=
  (scan host (fun product => product.form.name) query entries).map
    (fun checked => ⟨checked.entry, host.sound checked.converts⟩)

def withProductCatalogue (host : Host.{u}) (entries : ∀ context : Context.{u}, List (Product context)) : Host.{u} :=
  { host with product := fun context query => productLookup host.core.identity query (entries context) }

variable (move : Product Γ → Product Δ)
  (presented : ∀ product ∈ catalogue, (move product).form.name = change.thenMap product.form.name)
  (reflects : ∀ product ∈ catalogue, sourceHost.converts product.form.name code ↔
    targetHost.converts (change.thenMap product.form.name) (change.thenMap code))

include presented reflects in
/-- The direct native product reader keeps the first selected product
    when the target list gives literal presentations of the changed
    formation names. The decision comes from the actual host test. -/
theorem productLookup_map_exact :
    (productLookup targetHost (change.thenMap code) (catalogue.map move)).map ProductHead.product =
      (productLookup sourceHost code catalogue).map (fun head => move head.product) := by
  have aligned := scan_map_exact sourceHost targetHost (fun product : Product Γ => product.form.name)
    (fun product : Product Δ => product.form.name) code (change.thenMap code) move catalogue
    (fun product listed => by
      rw [presented product listed]
      exact reflects product listed)
  have projected := congrArg (Option.map (fun selected : Nat × Product Δ => selected.2)) aligned
  simpa only [productLookup, Option.map_map, Function.comp_def] using projected

include presented reflects in
theorem productLookup_replays {head : ProductHead code}
    (found : productLookup sourceHost code catalogue = some head) :
    ∃ target : ProductHead (change.thenMap code),
      productLookup targetHost (change.thenMap code) (catalogue.map move) = some target ∧
      target.product = move head.product := by
  have replayed := productLookup_map_exact sourceHost targetHost code change catalogue move presented reflects
  rw [found, Option.map_some] at replayed
  exact Option.map_eq_some_iff.mp replayed

include presented reflects in
theorem productLookup_none_iff :
    productLookup sourceHost code catalogue = none ↔
      productLookup targetHost (change.thenMap code) (catalogue.map move) = none := by
  calc
    _ ↔ (productLookup sourceHost code catalogue).map (fun head => move head.product) = none :=
      Option.map_eq_none_iff.symm
    _ ↔ (productLookup targetHost (change.thenMap code) (catalogue.map move)).map ProductHead.product = none := by
      rw [productLookup_map_exact sourceHost targetHost code change catalogue move presented reflects]
    _ ↔ _ := Option.map_eq_none_iff

/-- The recognizer serves as the native host field. A checked query
    requires precisely the corresponding actual catalogue at each end. -/
theorem configuredProduct_replays
    (source target : Host.{u}) (original next : ∀ context : Context.{u}, List (Product context))
    (entries : next Δ = (original Γ).map move)
    (presentations : ∀ product ∈ original Γ, (move product).form.name = change.thenMap product.form.name)
    (tests : ∀ product ∈ original Γ, source.core.identity.converts product.form.name code ↔
      target.core.identity.converts (change.thenMap product.form.name) (change.thenMap code))
    {head : ProductHead code} (found : (withProductCatalogue source original).product Γ code = some head) :
    ∃ moved : ProductHead (change.thenMap code),
      (withProductCatalogue target next).product Δ (change.thenMap code) = some moved ∧
      moved.product = move head.product := by
  change ∃ moved, productLookup target.core.identity (change.thenMap code) (next Δ) = some moved ∧ _
  rw [entries]
  exact productLookup_replays source.core.identity target.core.identity code change
    (original Γ) move presentations tests found

/-- In the exact equality policy a pointwise-surjective context map
    reflects the tested code equality by evaluation on its preimages. -/
theorem code_eq_iff_of_surjective
    (onto : ∀ {degree}, Function.Surjective (change.apply (d := degree)))
    (left right : Map Γ russellUniverse.{u}) :
    change.thenMap left = change.thenMap right ↔ left = right := by
  constructor
  · intro agreed
    apply Map.equal_of_apply_eq
    intro degree point
    obtain ⟨prior, back⟩ := onto point
    rw [← back]
    exact congrArg (fun key : Map Δ russellUniverse.{u} => key.apply prior) agreed
  · intro same
    rw [same]

/-- A library can retain the native original product when only its
    Cartesian comparison into the current context is available. -/
abbrev originLookup (host : SignatureSurface.Host.{u}) (over : Map Δ Γ)
    (query : Map Δ russellUniverse.{u}) (entries : List (Product Γ)) :=
  scan host (fun product => over.thenMap product.form.name) query entries

/-- The exact origin selected by the native ordered lookup is retained
    when tests on inherited code names are reflected. -/
theorem originLookup_map_exact
    (stable : ∀ product ∈ catalogue, sourceHost.converts product.form.name code ↔
      targetHost.converts (change.thenMap product.form.name) (change.thenMap code)) :
    (originLookup targetHost change (change.thenMap code) catalogue).map (fun found => (found.index, found.entry)) =
      (scan sourceHost (fun product : Product Γ => product.form.name) code catalogue).map
        (fun found => (found.index, found.entry)) := by
  have replayed := scan_map_exact sourceHost targetHost (fun product : Product Γ => product.form.name)
    (fun product : Product Γ => change.thenMap product.form.name) code (change.thenMap code)
    id catalogue stable
  simpa only [List.map_id, id_eq] using replayed

def applyOrigin {host : SignatureSurface.Host.{u}} {over : Map Δ Γ} {query : Map Δ russellUniverse.{u}}
    (found : Selected host (fun product : Product Γ => over.thenMap product.form.name) query)
    (fn : MemberAt query) (argument : Argument (found.entry.domain.reindex over)) :
    MemberAt (argument.term.name.thenMap (found.entry.reindex over).body.name) :=
  found.entry.headAlong over (host.sound found.converts) fn argument

section Collision

variable (first second : Product Γ)

/-- A new conversion to the earlier origin shadows the formerly
    selected origin, even though the old selected conversion survives. -/
theorem earlier_origin_shadows
    (reject : ¬ sourceHost.converts first.form.name code)
    (accept : sourceHost.converts second.form.name code)
    (firstAfter : targetHost.converts (change.thenMap first.form.name) (change.thenMap code)) :
    (scan sourceHost (fun product : Product Γ => product.form.name) code [first, second]).map
        (fun found => (found.index, found.entry)) = some (1, second) ∧
      (originLookup targetHost change (change.thenMap code) [first, second]).map
        (fun found => (found.index, found.entry)) = some (0, first) := by
  constructor
  · cases firstRead : sourceHost.decide first.form.name code with
    | isTrue wrong => exact (reject wrong).elim
    | isFalse =>
      cases nextRead : sourceHost.decide second.form.name code with
      | isTrue => simp [scan, firstRead, nextRead]
      | isFalse wrong => exact (wrong accept).elim
  · cases firstRead : targetHost.decide (change.thenMap first.form.name) (change.thenMap code) with
    | isTrue => simp [originLookup, scan, firstRead]
    | isFalse wrong => exact (wrong firstAfter).elim

end Collision

end NatCubical.Glue.Sections.SignatureExternalProductLookupReindex

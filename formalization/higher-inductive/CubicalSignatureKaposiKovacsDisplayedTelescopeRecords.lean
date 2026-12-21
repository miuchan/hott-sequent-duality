import CubicalSignatureKaposiKovacsDisplayedTelescope

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedTelescope

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax
open SignatureKaposiKovacsBinding (Fields)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureLargeFormations (Formed)

universe u

variable {host : Host.{u}} {scope : Scope.{u}} {Δ Γ : Context.{u}}
  {written : RawSignature} {fields : Fields host scope written} {over : Map Δ scope.total}

/-- The total-space formulation of a displayed algebra over a fixed
    underlying record and a fixed starting displayed prefix. -/
structure SectionOf (display : DisplayedFields fields over) (prior : Map Γ Δ)
    (base : Map Γ fields.finish.total) where
  name : Map Γ display.total.context
  previous : name.thenMap display.total.previous = prior
  underlying : name.thenMap display.total.erase = base

theorem SectionOf.equal {display : DisplayedFields fields over} {prior : Map Γ Δ} {base : Map Γ fields.finish.total}
    {first next : SectionOf display prior base} (same : first.name = next.name) : first = next := by
  cases first
  cases next
  cases same
  rfl

/-- The field-by-field formulation chooses a genuine witness of each
    displayed field over the older witness and the actual base coordinate.
    The remaining fields are evaluated at that chosen witness. -/
inductive Record (Γ : Context.{u}) : ∀ {scope : Scope.{u}} {written : RawSignature}
    {fields : Fields host scope written} {Δ : Context.{u}} {over : Map Δ scope.total},
    DisplayedFields fields over → Map Γ Δ → Map Γ fields.finish.total → Type (u+2) where
  | empty {scope : Scope.{u}} {Δ : Context.{u}} {over : Map Δ scope.total}
      {prior : Map Γ Δ} {base : Map Γ scope.total} (agree : prior.thenMap over = base) :
      Record Γ (.empty over) prior base
  | extend {scope : Scope.{u}} {written : RawType} {rest : RawSignature}
      {formation : TypeForm scope.total} {read : RawType.Derives host scope written formation}
      {tail : Fields host (scope.bind formation) rest} {Δ : Context.{u}} {over : Map Δ scope.total}
      {family : Formed (FieldContext formation over)} {display : DisplayedFields tail (fieldErase family)}
      {prior : Map Γ Δ} {base : Map Γ tail.finish.total}
      (selected : Map Γ family.total)
      (previous : selected.thenMap (fieldPrefix family) = prior)
      (underlying : selected.thenMap (fieldErase family) = base.thenMap (basePrefix tail))
      (remaining : Record Γ display selected base) :
    Record Γ (DisplayedFields.extend (written := written) (checked := read) family display) prior base

namespace Record

variable {display : DisplayedFields fields over} {prior : Map Γ Δ} {base : Map Γ fields.finish.total}

noncomputable def toSection (record : Record Γ display prior base) : SectionOf display prior base := by
  induction record with
  | empty agree => exact ⟨_, rfl, agree⟩
  | @extend _ _ _ _ _ _ _ _ family _ _ _ selected previous _ _ ih =>
    exact ⟨ih.name, (congrArg (fun witness => witness.thenMap (fieldPrefix family)) ih.previous).trans previous,
      ih.underlying⟩

noncomputable def ofSection (witness : SectionOf display prior base) : Record Γ display prior base := by
  induction display with
  | @empty _ Δ over =>
    have current : witness.name = prior := witness.previous
    exact .empty ((congrArg (fun name : Map Γ Δ => name.thenMap over) current).symm.trans witness.underlying)
  | @extend _ _ _ _ _ baseTail _ _ family tail ih =>
    let head := witness.name.thenMap tail.total.previous
    have readsBase : head.thenMap (fieldErase family) = base.thenMap (basePrefix baseTail) :=
      (congrArg (fun step => witness.name.thenMap step) tail.prefix_commutes).trans
        (congrArg (fun name => name.thenMap (basePrefix baseTail)) witness.underlying)
    exact .extend head witness.previous readsBase (ih ⟨witness.name, rfl, witness.underlying⟩)

theorem section_iff : Nonempty (Record Γ display prior base) ↔ Nonempty (SectionOf display prior base) :=
  ⟨fun ⟨record⟩ => ⟨record.toSection⟩, fun ⟨witness⟩ => ⟨ofSection witness⟩⟩

theorem section_recovered (witness : SectionOf display prior base) :
    (ofSection witness).toSection = witness := by
  apply SectionOf.equal
  induction display with
  | empty =>
    change prior = witness.name
    exact witness.previous.symm
  | extend family tail ih => exact ih ⟨witness.name, rfl, witness.underlying⟩

theorem determined (first next : Record Γ display prior base) (same : first.toSection.name = next.toSection.name) :
    first = next := by
  revert first next same
  induction display with
  | empty =>
    intro first next _
    cases first
    cases next
    rfl
  | extend family tail ih =>
    intro first next same
    cases first with
    | extend firstName firstPrevious firstUnderlying firstRest =>
      cases next with
      | extend nextName nextPrevious nextUnderlying nextRest =>
        change firstRest.toSection.name = nextRest.toSection.name at same
        have readHead := congrArg (fun name => name.thenMap tail.total.previous) same
        have sameHead := firstRest.toSection.previous.symm.trans (readHead.trans nextRest.toSection.previous)
        subst nextName
        have exactRest := ih firstRest nextRest same
        cases exactRest
        rfl

theorem record_recovered (record : Record Γ display prior base) : ofSection record.toSection = record :=
  determined _ _ (congrArg SectionOf.name (section_recovered record.toSection))

end Record

section FixedBase

variable {display : DisplayedFields fields over} {prior : Map Γ Δ} (base : Map Γ fields.finish.total)

noncomputable abbrev Fibre := display.total.erase.pullback base

/-- The displayed algebra lives in the genuine pullback over the
    chosen underlying algebra, with its starting prefix still fixed. -/
structure FibreSection where
  name : Map Γ (Fibre (display := display) base)
  over : name.thenMap (display.total.erase.pullbackProjection base) = Map.identityMap Γ
  previous : (name.thenMap (display.total.erase.pullbackForget base)).thenMap display.total.previous = prior

theorem FibreSection.equal {first next : FibreSection (display := display) (prior := prior) base}
    (same : first.name = next.name) : first = next := by
  cases first
  cases next
  cases same
  rfl

namespace SectionOf

variable {base}

noncomputable def toFibre (witness : SectionOf display prior base) : FibreSection (display := display) (prior := prior) base where
  name :=
    { apply := fun point => ⟨(point, witness.name.apply point),
        congrArg (fun name => name.apply point) witness.underlying⟩
      natural := fun point restrict => Subtype.ext (Prod.ext rfl (witness.name.natural point restrict)) }
  over := rfl
  previous := witness.previous

end SectionOf

namespace FibreSection

variable {base} (witness : FibreSection (display := display) (prior := prior) base)

noncomputable def toSection : SectionOf display prior base where
  name := witness.name.thenMap (display.total.erase.pullbackForget base)
  previous := witness.previous
  underlying := by
    apply Map.equal_of_apply_eq
    intro d point
    exact (witness.name.apply point).property.trans (congrArg base.apply
      (congrArg (fun name => name.apply point) witness.over))

theorem section_roundtrip (original : SectionOf display prior base) : original.toFibre.toSection = original :=
  SectionOf.equal rfl

theorem fibre_roundtrip : witness.toSection.toFibre = witness := by
  apply FibreSection.equal
  apply Map.equal_of_apply_eq
  intro d point
  exact Subtype.ext (Prod.ext (congrArg (fun name => name.apply point) witness.over).symm rfl)

end FibreSection

theorem records_iff_fibre : Nonempty (Record Γ display prior base) ↔ Nonempty (FibreSection (display := display) (prior := prior) base) :=
  ⟨fun ⟨record⟩ => ⟨record.toSection.toFibre⟩, fun ⟨witness⟩ => ⟨Record.ofSection witness.toSection⟩⟩

end FixedBase

namespace SectionOf

variable {display : DisplayedFields fields over} {prior : Map Γ Δ} {base : Map Γ fields.finish.total}
  (witness : SectionOf display prior base) {Θ : Context.{u}} (change : Map Θ Γ)

/-- Transport the full displayed witness over arbitrary substitution
    of the parameter context, with the same checked field coordinates. -/
noncomputable def substitute : SectionOf display (change.thenMap prior) (change.thenMap base) :=
  ⟨change.thenMap witness.name, congrArg change.thenMap witness.previous, congrArg change.thenMap witness.underlying⟩

end SectionOf

namespace Record

variable {display : DisplayedFields fields over} {prior : Map Γ Δ} {base : Map Γ fields.finish.total}
  (record : Record Γ display prior base) {Θ : Context.{u}} (change : Map Θ Γ)

noncomputable def substitute : Record Θ display (change.thenMap prior) (change.thenMap base) := by
  induction record with
  | empty agrees => exact .empty (congrArg change.thenMap agrees)
  | extend selected previous underlying _ ih =>
    exact .extend (change.thenMap selected) (congrArg change.thenMap previous) (congrArg change.thenMap underlying) ih

theorem substitution_exact : (record.substitute change).toSection = record.toSection.substitute change := by
  induction record with
  | empty => rfl
  | extend _ _ _ remaining ih =>
    apply SectionOf.equal
    change (remaining.substitute change).toSection.name = (remaining.toSection.substitute change).name
    exact congrArg SectionOf.name ih

theorem recover_substitution (witness : SectionOf display prior base) :
    ofSection (witness.substitute change) = (ofSection witness).substitute change := by
  apply determined
  rw [section_recovered, substitution_exact, section_recovered]

end Record

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedTelescope

import CubicalSignatureKaposiKovacsBinding

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedTelescope

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax
open SignatureKaposiKovacsBinding (Fields)
open SignatureLexicalTypeClosure (TypeForm TypeAt)
open SignatureLargeFormations (Formed)

universe u

variable {host : Host.{u}} {scope : Scope.{u}} {Δ Γ : Context.{u}}

/-- The projection of the actual type selected by the KK checker. -/
noncomputable abbrev baseProjection (formation : TypeForm scope.total) : Map (scope.bind formation).total scope.total :=
  (SignatureCompleteSignature.bind scope.locals formation).formation.projection

/-- All underlying coordinates in a finished record project to the
    declared initial scope in the original checking order. -/
noncomputable def basePrefix : ∀ {scope : Scope.{u}} {written : RawSignature} (fields : Fields host scope written),
    Map fields.finish.total scope.total
  | scope, _, .empty _ => Map.identityMap scope.total
  | _, _, .extend formation _ tail => (basePrefix tail).thenMap (baseProjection formation)

/-- Before a new displayed field is formed, pair the previous displayed
    record with the actual underlying field over its checked prefix. -/
noncomputable abbrev FieldContext (formation : TypeForm scope.total) (over : Map Δ scope.total) : Context.{u} :=
  (baseProjection formation).pullback over

variable {formation : TypeForm scope.total} {over : Map Δ scope.total}

noncomputable abbrev fieldErase (family : Formed (FieldContext formation over)) : Map family.total (scope.bind formation).total :=
  family.projection.thenMap ((baseProjection formation).pullbackForget over)

noncomputable abbrev fieldPrefix (family : Formed (FieldContext formation over)) : Map family.total Δ :=
  family.projection.thenMap ((baseProjection formation).pullbackProjection over)

theorem field_commutes (family : Formed (FieldContext formation over)) :
    (fieldPrefix family).thenMap over = (fieldErase family).thenMap (baseProjection formation) := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (family.projection.apply point).property.symm

/-- An elementary displayed family on the actual underlying field can
    be used at every previously displayed prefix by this pullback. -/
noncomputable def pullField : Formed (scope.bind formation).total → Formed (FieldContext formation over)
  | .small family => .small (family.reindex ((baseProjection formation).pullbackForget over))
  | .large family => .large (family.reindex ((baseProjection formation).pullbackForget over))

/-- A vertical field retains the chosen small or large fibrant display
    while its tail is generated over precisely the new total. -/
inductive DisplayedFields : ∀ {scope : Scope.{u}} {written : RawSignature},
    Fields host scope written → {Δ : Context.{u}} → Map Δ scope.total → Type (u+2) where
  | empty {scope : Scope.{u}} {Δ : Context.{u}} (over : Map Δ scope.total) : DisplayedFields (.empty scope) over
  | extend {scope : Scope.{u}} {written : RawType} {rest : RawSignature}
      {formation : TypeForm scope.total} {checked : RawType.Derives host scope written formation}
      {tail : Fields host (scope.bind formation) rest} {Δ : Context.{u}} {over : Map Δ scope.total}
      (family : Formed (FieldContext formation over)) (display : DisplayedFields tail (fieldErase family)) :
      DisplayedFields (.extend formation checked tail) over

/-- An elementary rule forms one witness family from its actual checked
    declaration and displayed prefix. -/
abbrev Rule (host : Host.{u}) := ∀ (scope : Scope.{u}) (written : RawType) (formation : TypeForm scope.total),
  RawType.Derives host scope written formation → ∀ {Δ : Context.{u}} (over : Map Δ scope.total),
  Option (Formed (FieldContext formation over))

noncomputable def generate (rule : Rule host) : ∀ {scope : Scope.{u}} {written : RawSignature}
    (fields : Fields host scope written) {Δ : Context.{u}} (over : Map Δ scope.total), Option (DisplayedFields fields over)
  | _, _, .empty _, _, over => some (.empty over)
  | scope, written :: _, .extend formation checked tail, _, over =>
    match rule scope written formation checked over with
    | none => none
    | some family => (generate rule tail (fieldErase family)).map (.extend family)

namespace DisplayedFields

structure Total {scope : Scope.{u}} {written : RawSignature} (fields : Fields host scope written) (Δ : Context.{u}) where
  context : Context.{u}
  erase : Map context fields.finish.total
  previous : Map context Δ

noncomputable def total : ∀ {scope : Scope.{u}} {written : RawSignature} {fields : Fields host scope written}
    {Δ : Context.{u}} {over : Map Δ scope.total}, DisplayedFields fields over → Total fields Δ
  | _, _, _, Δ, _, .empty over => ⟨Δ, over, Map.identityMap Δ⟩
  | _, _, _, _, _, .extend family tail =>
    let result := total tail
    ⟨result.context, result.erase, result.previous.thenMap (fieldPrefix family)⟩

variable {written : RawSignature} {fields : Fields host scope written} (display : DisplayedFields fields over)

theorem prefix_commutes : display.total.previous.thenMap over = display.total.erase.thenMap (basePrefix fields) := by
  induction display with
  | empty => rfl
  | extend family tail ih =>
    change tail.total.previous.thenMap ((fieldPrefix family).thenMap _) = _
    rw [field_commutes]
    exact congrArg (fun intermediate => intermediate.thenMap (baseProjection _)) ih

end DisplayedFields

/-- One independent reading per declaration, in its actual earlier
    displayed context, suffices for the generator to replay. -/
inductive Reads (rule : Rule host) : ∀ {scope : Scope.{u}} {written : RawSignature} {fields : Fields host scope written}
    {Δ : Context.{u}} {over : Map Δ scope.total}, DisplayedFields fields over → Prop where
  | empty {scope : Scope.{u}} {Δ : Context.{u}} (over : Map Δ scope.total) : Reads rule (.empty over)
  | extend {scope : Scope.{u}} {written : RawType} {rest : RawSignature}
      {formation : TypeForm scope.total} {checked : RawType.Derives host scope written formation}
      {tail : Fields host (scope.bind formation) rest} {Δ : Context.{u}} {over : Map Δ scope.total}
      {family : Formed (FieldContext formation over)} {display : DisplayedFields tail (fieldErase family)}
      (first : rule scope written formation checked over = some family) (remaining : Reads rule display) :
      Reads rule (DisplayedFields.extend (written := written) (checked := checked) family display)

theorem generate_replay (rule : Rule host) {written : RawSignature} {fields : Fields host scope written}
    {display : DisplayedFields fields over} (proof : Reads rule display) :
    generate rule fields over = some display := by
  induction proof with
  | empty => rfl
  | extend first _ ih => simp only [generate, first, ih, Option.map_some]

theorem generate_exact (rule : Rule host) {written : RawSignature} (fields : Fields host scope written)
    (over : Map Δ scope.total) (display : DisplayedFields fields over) :
    generate rule fields over = some display ↔ Reads rule display := by
  refine ⟨?_, generate_replay rule⟩
  revert display over Δ
  induction fields with
  | empty =>
    intro Δ over display found
    have same := Option.some.inj found
    cases same
    exact .empty over
  | extend formation checked tail ih =>
    intro Δ over display found
    rw [generate] at found
    cases reading : rule _ _ formation checked over with
    | none => simp [reading] at found
    | some family =>
      rw [reading] at found
      obtain ⟨after, remaining, rfl⟩ := Option.map_eq_some_iff.mp found
      exact .extend reading (ih _ _ remaining)

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedTelescope

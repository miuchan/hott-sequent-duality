import CubicalSignatureKaposiKovacsDisplayedTelescopeRecords

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedTelescope

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax
open SignatureKaposiKovacsBinding (Fields)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureLargeFormations (Formed)

universe u

variable {host : Host.{u}} {scope : Scope.{u}} {Δ Θ : Context.{u}}
  {written : RawSignature} {fields : Fields host scope written} {over : Map Δ scope.total}

/-- Pull back the old displayed prefix and carry the same underlying
    field. The map never reselects a KK argument or its type. -/
noncomputable def changeFieldContext (formation : TypeForm scope.total) (change : Map Θ Δ) :
    Map (FieldContext formation (change.thenMap over)) (FieldContext formation over) where
  apply paired := ⟨(change.apply paired.val.1, paired.val.2), paired.property⟩
  natural paired sub := Subtype.ext (Prod.ext (change.natural paired.val.1 sub) rfl)

private def pullFormed {A B : Context.{u}} (change : Map B A) : Formed A → Formed B
  | .small family => .small (family.reindex change)
  | .large family => .large (family.reindex change)

private def liftFormed {A B : Context.{u}} (change : Map B A) : (family : Formed A) →
    Map (pullFormed change family).total family.total
  | .small family => (family.family.reindexFamilyMap change).value
  | .large family => (family.family.reindexFamilyMap change).value

private theorem retained_base {formation : TypeForm scope.total} (change : Map Θ Δ)
    (family : Formed (FieldContext formation over)) :
    (liftFormed (changeFieldContext (over := over) formation change) family).thenMap (fieldErase family) =
    fieldErase (pullFormed (changeFieldContext (over := over) formation change) family) := by
  cases family <;> rfl

private theorem transported_prefix {formation : TypeForm scope.total} (change : Map Θ Δ)
    (family : Formed (FieldContext formation over)) :
    (liftFormed (changeFieldContext (over := over) formation change) family).thenMap (fieldPrefix family) =
    (fieldPrefix (pullFormed (changeFieldContext (over := over) formation change) family)).thenMap change := by
  cases family <;> rfl

namespace DisplayedFields

/-- Every field is pulled back at its actual combined context. The
    comparison maps commute with both the preceding displayed prefix
    and the underlying KK record. -/
structure Reindexed (display : DisplayedFields fields over) (change : Map Θ Δ) where
  after : DisplayedFields fields (change.thenMap over)
  lift : Map after.total.context display.total.context
  erases : lift.thenMap display.total.erase = after.total.erase
  previous : lift.thenMap display.total.previous = after.total.previous.thenMap change

private def retag {first next : Map Δ scope.total} (same : first = next) (display : DisplayedFields fields first) :
    DisplayedFields fields next := same ▸ display

private theorem retag_total {first next : Map Δ scope.total} (same : first = next) (display : DisplayedFields fields first) :
    (retag same display).total = display.total := by
  subst next
  rfl

private def moveMap {first next : Total fields Δ} (same : first = next) {A : Context.{u}} (original : Map first.context A) :
    Map next.context A := same ▸ original

private theorem move_erase {first next : Total fields Δ} (same : first = next) {A : Context.{u}}
    (original : Map first.context A) (out : Map A fields.finish.total) (commutes : original.thenMap out = first.erase) :
    (moveMap same original).thenMap out = next.erase := by
  subst next
  exact commutes

private theorem move_previous {first next : Total fields Δ} (same : first = next) {A B : Context.{u}}
    (original : Map first.context A) (projection : Map A B) (change : Map Δ B)
    (commutes : original.thenMap projection = first.previous.thenMap change) :
    (moveMap same original).thenMap projection = next.previous.thenMap change := by
  subst next
  exact commutes

noncomputable def reindex (display : DisplayedFields fields over) (change : Map Θ Δ) : Reindexed display change := by
  induction display generalizing Θ with
  | empty original => exact ⟨.empty (change.thenMap original), change, rfl, rfl⟩
  | @extend _ _ _ formation _ _ _ over family tail ih =>
    let joint := changeFieldContext (over := over) formation change
    let named := pullFormed joint family
    let fieldLift := liftFormed joint family
    let suffix := ih fieldLift
    have baseEq : fieldLift.thenMap (fieldErase family) = fieldErase named := retained_base change family
    have prefixEq : fieldLift.thenMap (fieldPrefix family) = (fieldPrefix named).thenMap change := transported_prefix change family
    let moved := retag baseEq suffix.after
    have fixed : suffix.after.total = moved.total := (retag_total baseEq suffix.after).symm
    let lift := moveMap fixed suffix.lift
    have erased : lift.thenMap tail.total.erase = moved.total.erase := move_erase fixed suffix.lift _ suffix.erases
    have earlier : lift.thenMap tail.total.previous = moved.total.previous.thenMap fieldLift :=
      move_previous fixed suffix.lift _ _ suffix.previous
    refine ⟨.extend named moved, lift, erased, ?_⟩
    exact (congrArg (fun incoming => incoming.thenMap (fieldPrefix family)) earlier).trans
      (congrArg (fun outgoing => moved.total.previous.thenMap outgoing) prefixEq)

namespace Reindexed

variable {display : DisplayedFields fields over} {change : Map Θ Δ} (changed : Reindexed display change)
  {A : Context.{u}} {prior : Map A Θ} {base : Map A fields.finish.total}

/-- Carry a witness into the original displayed telescope over the
    transported initial prefix and the same underlying KK algebra. -/
noncomputable def carrySection (witness : SectionOf changed.after prior base) :
    SectionOf display (prior.thenMap change) base where
  name := witness.name.thenMap changed.lift
  previous := (congrArg witness.name.thenMap changed.previous).trans
    (congrArg (fun entry => entry.thenMap change) witness.previous)
  underlying := (congrArg witness.name.thenMap changed.erases).trans witness.underlying

noncomputable def carryRecord (record : Record A changed.after prior base) : Record A display (prior.thenMap change) base :=
  Record.ofSection (changed.carrySection record.toSection)

theorem carry_exact (record : Record A changed.after prior base) :
    (changed.carryRecord record).toSection = changed.carrySection record.toSection :=
  Record.section_recovered _

end Reindexed

end DisplayedFields

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedTelescope

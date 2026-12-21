import CubicalSignatureKaposiKovacsDisplayedProofMotiveDriver
import CubicalSignatureKaposiKovacsDisplayedNativeOpeningChange
import CubicalSignatureKaposiKovacsDisplayedCodeWeakening
import CubicalSignatureKaposiKovacsDisplayedUniversalWitness

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedMotiveHistory

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedSmallIdentity (LiftedMember)
open SignatureKaposiKovacsDisplayedOlderPositive (PredicateAt)
open SignatureKaposiKovacsDisplayedDerivedJ (displayedPointed)
open SignatureKaposiKovacsDisplayedVaryingJ (promoteWitness promoted_recheck)
open SignatureKaposiKovacsDisplayedCodeWeakening (shift recheck recheck_iff recheck_name)
open SignatureKaposiKovacsDisplayedProofMotive
  (opened eraseOpening motiveSource reflexiveSource originalRead nativePointedChange
   displayedOpeningChange displayedPointedChange pulled_point_read opened_change_commutes)

universe u

noncomputable section

/-- A compound method declaration records the checked motive before
adding its own binder. The recorded source fixes the method's native
reflexive application. -/
structure Entry (host : Host.{u}) {scope : Scope.{u}} {P : Context.{u}}
    (before : Map P scope.total) (written : RawType) where
  typeSource : RawTerm
  pointSource : RawTerm
  annotation : CheckedCode host before typeSource
  point : LiftedMember before annotation.code annotation.witness host pointSource
  slot : Nat
  body : CheckedCode host (scope := opened annotation point) (eraseOpening annotation point) (motiveSource slot)
  source_exact : written = .decode (reflexiveSource slot typeSource pointSource)

/-- Shifting the earlier function leaves the newly bound endpoint and
proof at their own two lexical positions. -/
theorem shift_motive_source (amount slot : Nat) :
    shift amount 2 (motiveSource slot) = motiveSource (slot + amount) := by
  unfold motiveSource SignatureKaposiKovacsDisplayedProofMotive.firstApplication
  simp only [shift, ite_eq_right (by decide : ¬ 2 ≤ 1), ite_eq_right (by decide : ¬ 2 ≤ 0),
    ite_eq_left (Nat.le_add_left 2 slot), Nat.add_right_comm slot 2 amount]

namespace Entry

def ofBody {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {before : Map P scope.total}
    {typeSource pointSource : RawTerm} {slot : Nat} (annotation : CheckedCode host before typeSource)
    (point : LiftedMember before annotation.code annotation.witness host pointSource)
    (body : CheckedCode host (scope := opened annotation point) (eraseOpening annotation point) (motiveSource slot)) :
    Entry host before (.decode (reflexiveSource slot typeSource pointSource)) :=
  ⟨typeSource, pointSource, annotation, point, slot, body, rfl⟩

variable {host : Host.{u}} {scope next : Scope.{u}} {P Q : Context.{u}}
  {before : Map P scope.total} {after : Map Q next.total} {written : RawType}
  (entry : Entry host before written) {typeSource pointSource : RawTerm}
  (annotation : CheckedCode host after typeSource)
  (point : LiftedMember after annotation.code annotation.witness host pointSource)
  (native : Map next.total scope.total) (shown : Map Q P)

/-- Compare the old and current points in their actual native and
displayed families. The underlying code and chosen predicate must
agree with the checked prefix projections. -/
structure Compatible : Prop where
  code : native.thenMap entry.annotation.code.name = annotation.code.name
  predicate : PredicateAt.ofWitness entry.annotation.witness shown =
    PredicateAt.ofWitness annotation.witness (Map.identityMap Q)
  nativePoint : point.member.term.name.thenMap (originalRead annotation.code.name) =
    (native.thenMap entry.point.member.term.name).thenMap (originalRead entry.annotation.code.name)
  payload : ∀ {d : Nat} (value : Q.At d),
    HEq (point.lift.apply value).2 (entry.point.lift.apply (shown.apply value)).2

/-- The retained method can only be used at its shifted raw operands
and at the earlier function's shifted position. -/
structure AtShift (amount slot : Nat) : Prop where
  type_eq : typeSource = shift amount 0 entry.typeSource
  point_eq : pointSource = shift amount 0 entry.pointSource
  slot_eq : slot = entry.slot + amount

variable (square : shown.thenMap before = after.thenMap native)
  (same : entry.Compatible annotation point native shown)

def nativeOpening :=
  (nativePointedChange entry.annotation annotation entry.point point native same.code same.nativePoint).basedMap

include square same in
private theorem ambient_names :
    shown.thenMap (before.thenMap entry.annotation.code.name) = after.thenMap annotation.code.name :=
  (congrArg (fun map => map.thenMap entry.annotation.code.name) square).trans
    (congrArg after.thenMap same.code)

def displayedOpening :=
  displayedOpeningChange entry.annotation annotation entry.point point shown
    (ambient_names entry annotation point native shown square same) same.predicate
    (pulled_point_read entry.annotation annotation entry.point point native same.nativePoint shown square)
    same.payload

theorem opened_square :
    (entry.displayedOpening annotation point native shown square same).thenMap (eraseOpening entry.annotation entry.point) =
      (eraseOpening annotation point).thenMap (entry.nativeOpening annotation point native shown same) :=
  opened_change_commutes entry.annotation annotation entry.point point native same.code same.nativePoint shown square
    (ambient_names entry annotation point native shown square same) same.predicate same.payload

abbrev OpenedResult (slot : Nat) :=
  CheckedCode host (scope := opened annotation point) (eraseOpening annotation point) (motiveSource slot)

/-- Read the old motive in the current opened scope. Rechecking the
raw body preserves the actual old witness under the based projection. -/
def recheckOpened (slot : Nat) : Option (OpenedResult annotation point slot) :=
  recheck (old := opened entry.annotation entry.point) (new := opened annotation point)
    (over := eraseOpening entry.annotation entry.point) (newOver := eraseOpening annotation point)
    (entry.nativeOpening annotation point native shown same)
    (entry.displayedOpening annotation point native shown square same)
    (entry.opened_square annotation point native shown square same)
    entry.body (motiveSource slot)

/-- Success is exactly preservation of the native body name, checked
in the genuinely opened current scope. -/
theorem recheckOpened_iff (slot : Nat) :
    (entry.recheckOpened annotation point native shown square same slot).isSome ↔
      ∃ evaluated : Term (opened annotation point).total russellUniverse.{u},
        RawTerm.code host (opened annotation point) (motiveSource slot) = some evaluated ∧
          evaluated.name = (entry.nativeOpening annotation point native shown same).thenMap entry.body.code.name :=
  recheck_iff (old := opened entry.annotation entry.point) (new := opened annotation point)
    (over := eraseOpening entry.annotation entry.point) (newOver := eraseOpening annotation point)
    (entry.nativeOpening annotation point native shown same)
    (entry.displayedOpening annotation point native shown square same)
    (entry.opened_square annotation point native shown square same)
    entry.body (motiveSource slot)

/-- The accepted body retains both its native code and the chosen
displayed witness along the same based square. -/
theorem recheckOpened_preserves {slot : Nat} {result : OpenedResult annotation point slot}
    (found : entry.recheckOpened annotation point native shown square same slot = some result) :
    result.code.name = (entry.nativeOpening annotation point native shown same).thenMap entry.body.code.name ∧
      promoteWitness result.witness = (entry.displayedOpening annotation point native shown square same).thenMap
        (promoteWitness entry.body.witness) :=
  ⟨recheck_name (old := opened entry.annotation entry.point) (new := opened annotation point)
      (over := eraseOpening entry.annotation entry.point) (newOver := eraseOpening annotation point)
      (entry.nativeOpening annotation point native shown same)
      (entry.displayedOpening annotation point native shown square same)
      (entry.opened_square annotation point native shown square same) entry.body (motiveSource slot) found,
    promoted_recheck (scope := opened entry.annotation entry.point) (next := opened annotation point)
      (before := eraseOpening entry.annotation entry.point) (after := eraseOpening annotation point)
      (entry.nativeOpening annotation point native shown same)
      (entry.displayedOpening annotation point native shown square same)
      (entry.opened_square annotation point native shown square same) entry.body result found⟩

theorem reflexivity_commutes :
    (displayedPointed annotation point).reflexivity.thenMap
      (entry.displayedOpening annotation point native shown square same) =
    shown.thenMap (displayedPointed entry.annotation entry.point).reflexivity := by
  let based := displayedPointedChange entry.annotation annotation entry.point point shown
    (ambient_names entry annotation point native shown square same) same.predicate
    (pulled_point_read entry.annotation annotation entry.point point native same.nativePoint shown square) same.payload
  exact Map.equal_of_apply_eq fun value => based.refl value

/-- The specialized method predicate is obtained by following the
same checked projection and the actual displayed reflexivity term. -/
theorem recheckOpened_at_reflexivity {slot : Nat} {result : OpenedResult annotation point slot}
    (found : entry.recheckOpened annotation point native shown square same slot = some result) :
    (displayedPointed annotation point).reflexivity.thenMap (promoteWitness result.witness) =
      shown.thenMap ((displayedPointed entry.annotation entry.point).reflexivity.thenMap
        (promoteWitness entry.body.witness)) :=
  (congrArg (displayedPointed annotation point).reflexivity.thenMap
    (entry.recheckOpened_preserves annotation point native shown square same found).2).trans
    (congrArg (fun map => map.thenMap (promoteWitness entry.body.witness))
      (entry.reflexivity_commutes annotation point native shown square same))

def recheckShifted (amount slot : Nat) : Option (OpenedResult annotation point slot) := by
  classical
  exact if entry.AtShift (typeSource := typeSource) (pointSource := pointSource) amount slot then
    if same : entry.Compatible annotation point native shown then
      entry.recheckOpened annotation point native shown square same slot
    else none
  else none

theorem recheckShifted_replays (amount slot : Nat)
    (shifted : entry.AtShift (typeSource := typeSource) (pointSource := pointSource) amount slot) :
    entry.recheckShifted annotation point native shown square amount slot =
      entry.recheckOpened annotation point native shown square same slot := by
  unfold recheckShifted
  rw [ite_eq_left shifted, dite_eq_left same]

end Entry
end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedMotiveHistory

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCompilationTrace.FieldSuffix

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedSmallIdentity (LiftedMember)
open SignatureKaposiKovacsDisplayedLocalCompiler (OtherCodes CodeIdentities)
open SignatureKaposiKovacsDisplayedMotiveHistory (Entry)
open SignatureKaposiKovacsDisplayedTelescope (baseProjection fieldPrefix fieldErase field_commutes)

universe u

noncomputable section

variable {host : Host.{u}} {other : OtherCodes host} {identities : CodeIdentities host}
  {last : Scope.{u}} {P : Context.{u}} {erase : Map P last.total}
  (reference : FieldSuffix other identities last P erase)

/-- Move from the final scope to the prefix before the chosen method.
The selected field itself contributes the final projection here. -/
def motiveNativePrefix : Map last.total reference.field.scope.total :=
  reference.nativeProjection.thenMap (baseProjection reference.field.type)

def motiveDisplayedPrefix : Map P reference.field.context :=
  reference.displayedProjection.thenMap (fieldPrefix reference.field.generated.family)

theorem motive_prefix_commutes :
    reference.motiveDisplayedPrefix.thenMap reference.field.over = erase.thenMap reference.motiveNativePrefix :=
  (congrArg reference.displayedProjection.thenMap (field_commutes reference.field.generated.family)).trans
    (congrArg (fun map => map.thenMap (baseProjection reference.field.type)) reference.projection_commutes)

variable (entry : Entry host reference.field.over reference.field.written)
  {typeSource pointSource : RawTerm} (annotation : CheckedCode host erase typeSource)
  (point : LiftedMember erase annotation.code annotation.witness host pointSource)

/-- Look up the recorded motive at the selected field and recheck the
shifted body through its actual suffix and its own declaration. -/
def recheckMotive (slot : Nat) : Option (Entry.OpenedResult annotation point slot) :=
  entry.recheckShifted annotation point reference.motiveNativePrefix reference.motiveDisplayedPrefix
    reference.motive_prefix_commutes (reference.rest.length + 1) slot

theorem recheckMotive_replays (slot : Nat)
    (shifted : entry.AtShift (typeSource := typeSource) (pointSource := pointSource) (reference.rest.length + 1) slot)
    (same : entry.Compatible annotation point reference.motiveNativePrefix reference.motiveDisplayedPrefix) :
    reference.recheckMotive entry annotation point slot =
      entry.recheckOpened annotation point reference.motiveNativePrefix reference.motiveDisplayedPrefix
        reference.motive_prefix_commutes same slot :=
  entry.recheckShifted_replays annotation point reference.motiveNativePrefix reference.motiveDisplayedPrefix
    reference.motive_prefix_commutes same (reference.rest.length + 1) slot shifted

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCompilationTrace.FieldSuffix

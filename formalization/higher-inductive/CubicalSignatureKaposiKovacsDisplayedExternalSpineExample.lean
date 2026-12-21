import CubicalSignatureKaposiKovacsDisplayedExternalSpine
import CubicalSignatureKaposiKovacsDisplayedProgressive
import CubicalPresheafNatElimination

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedExternalSpine.Example

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsSyntax (Scope Host RawType RawTerm)
open SignatureExternalProducts (Argument)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedLocalCompiler
open SignatureKaposiKovacsDisplayedTelescope (DisplayedFields fieldErase)
open SignatureKaposiKovacsDisplayedLocalCodes (Locals CheckedCode)
open SignatureKaposiKovacsDisplayedCompilationTrace (Trace State)
open SignatureKaposiKovacsDisplayedNestedDerivedApplication (Input)
open SignatureKaposiKovacsDisplayedExternal (sourceDomain)

noncomputable section

private def base : Context.{0} where
  At _ := ULift Unit
  restrict cube _ := cube
  identity _ := rfl
  compose _ _ _ := rfl
  congruent := by intros; rfl

private def natFamily (X : Context.{0}) : Fibrant.{1,0} X :=
  PresheafNat.fibrantNat.reindex ⟨fun _ => (), fun _ _ => rfl⟩

private theorem nat_pull {X Y : Context.{0}} (map : Map Y X) :
    (natFamily X).reindex map = natFamily Y :=
  PresheafNat.fibrantNat.reindex_compose _ _

private def numeral (X : Context.{0}) (n : Nat) : Argument (natFamily X) :=
  ⟨Term.named ⟨fun point => ⟨point, n⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def host : Host.{0} where
  external := {
    type := fun X _ => some (natFamily X)
    term := fun X token => if token ≤ 9 then some ⟨natFamily X, numeral X token⟩ else none }
  identity := {
    lookup := fun _ _ => none
    names := fun _ _ _ => False
    lookup_exact := by simp
    converts := Eq
    decide := fun _ _ => Classical.propDecidable _
    sound := id }
  smallProduct := fun _ _ => none

private def writtenType : Nat → RawType
  | 0 => .typeUniverse
  | n + 1 => .externalProduct 2 (writtenType n)

private def formed : (scope : Scope.{0}) → Nat → TypeForm scope.total
  | _, 0 => .universeType
  | scope, n + 1 => .externalProduct (sourceDomain scope (natFamily scope.base))
    (formed (scope.underExternal (natFamily scope.base)) n)

private def shape (scope : Scope.{0}) : (n : Nat) → Shape host scope (writtenType n) (formed scope n)
  | 0 => .done scope
  | n + 1 => .external (domain := natFamily scope.base) rfl (shape (scope.underExternal (natFamily scope.base)) n)

private abbrev initial : Scope.{0} := Scope.empty base
private abbrev startMap : Map base initial.total := Map.identityMap base
private abbrev firstType := formed initial 3
private abbrev afterFirst := initial.bind firstType

private def fieldStep : Step (host := host) firstType startMap :=
  let family := generated (over := startMap) (shape initial 3)
  ⟨family, (Locals.empty (host := host) (over := startMap)).bind family none⟩

private def middleStep : Step (host := host) (.universeType (Γ := afterFirst.total)) (fieldErase fieldStep.family) :=
  ⟨SignatureKaposiKovacsDisplayedUniverse.universeDisplay afterFirst (fieldErase fieldStep.family),
    fieldStep.locals.bindUniverse⟩

private def tail : Fields host afterFirst [.typeUniverse] := .extend .universeType (.typeUniverse _) (.empty _)

private def suffix : DisplayedFields tail (fieldErase fieldStep.family) := .extend middleStep.family (.empty _)

private def fields : Fields host initial [writtenType 3, .typeUniverse] :=
  .extend firstType (shape initial 3).recipe.derives tail

private def record : Compiled fields startMap :=
  ⟨.extend fieldStep.family suffix, middleStep.locals⟩

private def trace : Trace noOtherCodes noCodeIdentities (Locals.empty (host := host)) record :=
  .extend fieldStep ((shape initial 3).recipe.ofDerives_replay _ ▸ rfl)
    (.extend middleStep (show compileField noOtherCodes noCodeIdentities fieldStep.locals
      (SignatureKaposiKovacsDisplayedProductRecursion.Recipe.ofDerives (.typeUniverse afterFirst)) = some middleStep from
      ((SignatureKaposiKovacsDisplayedProductRecursion.Recipe.universeType (host := host) afterFirst).ofDerives_replay _ ▸ rfl))
      (.empty middleStep.locals))

private def readArgument (scope current : Scope.{0}) (change : Map current.total scope.total) (n : Nat)
    (available : n ≤ 9) : Input (host := host) current ((sourceDomain scope (natFamily scope.base)).reindex change) n where
  external := natFamily current.base
  term := numeral current.base n
  read := by
    change (if n ≤ 9 then _ else none) = _
    exact ite_eq_left available
  compares := (nat_pull current.parameters).trans
    (((congrArg (fun family => family.reindex change) (nat_pull scope.parameters)).trans (nat_pull change))).symm

private def first := rootCursor (shape initial 3) tail suffix
private def nextScope (scope : Scope.{0}) := scope.underExternal (natFamily scope.base)

private def second := first.step (readArgument initial tail.finish first.change 4 (by decide))
private def third := second.step (readArgument (nextScope initial) tail.finish second.change 7 (by decide))
private def complete := third.step (readArgument (nextScope (nextScope initial)) tail.finish third.change 9 (by decide))

def source : RawTerm := .externalApply (.externalApply (.externalApply (.variable 1) 4) 7) 9

theorem parses_three : parse source = some (1, [4, 7, 9]) := rfl

theorem written_application_checks :
    RawTerm.code host fields.finish source = some complete.finish.code :=
  complete.finish.checked

private def selected := trace.locate ⟨0, by decide⟩

/-- Three arguments are replayed from the one earlier checked field
after an intervening declaration. The same finite-spine rule is used
at all three positions. -/
theorem tracked_three_arguments :
    ∃ code : CheckedCode host record.display.total.erase source,
      selected.applyExternalSpine [4, 7, 9] = some code := by
  have exact := selected.applyExternalSpine_iff_source (shape initial 3) [4, 7, 9]
  have parses : (RawTerm.code host fields.finish (apply (.variable selected.rest.length) [4, 7, 9])).isSome := by
    change (RawTerm.code host fields.finish source).isSome
    rw [written_application_checks]
    rfl
  exact Option.isSome_iff_exists.mp (exact.mpr parses)

/-- Fewer arguments still leave a product, so the code reader rejects
the partial external application. -/
theorem partial_spine_rejected :
    (selected.applyExternalSpine [4, 7]).isSome = false := by
  cases found : (selected.applyExternalSpine [4, 7]).isSome with
  | false => rfl
  | true =>
    have native := (selected.applyExternalSpine_iff_source (shape initial 3) [4, 7]).mp found
    change ((RawTerm.elaborate host tail.finish
      (.externalApply (.externalApply (.variable [RawType.typeUniverse].length) 4) 7)).bind Host.asCode).isSome = true at native
    rw [third.sourceRead] at native
    cases native

private def starting : State (Locals.empty : Locals host startMap) := State.empty _

private theorem accept_first :
    compileField (starting.reader noOtherCodes) (starting.identities noOtherCodes)
      starting.compiled.locals (SignatureKaposiKovacsDisplayedProductRecursion.Recipe.ofDerives
        (shape initial 3).recipe.derives) = some fieldStep := by
  rw (config := { transparency := .default }) [(shape initial 3).recipe.ofDerives_replay]
  rfl

private def afterFirstState := starting.install noOtherCodes (shape initial 3).recipe.derives accept_first

private theorem accept_middle :
    compileField (afterFirstState.reader noOtherCodes) (afterFirstState.identities noOtherCodes)
      afterFirstState.compiled.locals (SignatureKaposiKovacsDisplayedProductRecursion.Recipe.ofDerives
        (.typeUniverse (host := host) afterFirst)) = some middleStep := by
  rw (config := { transparency := .default }) [
    (SignatureKaposiKovacsDisplayedProductRecursion.Recipe.universeType (host := host) afterFirst).ofDerives_replay]
  rfl

private def afterMiddle := afterFirstState.install noOtherCodes (.typeUniverse afterFirst) accept_middle

private theorem last_field :
    (afterMiddle.advance noOtherCodes (.decode source)).isSome := by
  have native : (RawTerm.code host fields.finish source).isSome := Option.isSome_of_eq_some written_application_checks
  have inRange : 1 < afterMiddle.written.length := by decide
  have selectedShape : let selected := (afterMiddle.accepted.locate (Trace.slotIndex 1 inRange)).2.2.field
      Shape host selected.scope selected.written selected.type := by
    change Shape host initial (writtenType 3) (formed initial 3)
    exact shape initial 3
  have runs := (afterMiddle.accepted.externalSpineCode_iff_source 1 [4, 7, 9] inRange selectedShape).mpr native
  obtain ⟨code, checked⟩ := Option.isSome_iff_exists.mp runs
  exact afterMiddle.advance_decoded noOtherCodes
    (afterMiddle.accepted.reader_external_spine noOtherCodes 1 4 7 9 [] checked)

/-- The same stateful compiler reads three arguments from one
external function declaration and uses the computed code on the
next field, without an application-specific callback. -/
theorem progressive_spine_compiles :
    (State.run noOtherCodes starting [writtenType 3, .typeUniverse, .decode source]).isSome := by
  rw [State.run, starting.advance_replay noOtherCodes (shape initial 3).recipe.derives accept_first, Option.bind_some]
  change (State.run noOtherCodes afterFirstState [.typeUniverse, .decode source]).isSome = true
  rw [State.run, afterFirstState.advance_replay noOtherCodes (.typeUniverse afterFirst) accept_middle, Option.bind_some]
  change (State.run noOtherCodes afterMiddle [.decode source]).isSome = true
  rw [State.run]
  obtain ⟨final, accepted⟩ := Option.isSome_iff_exists.mp last_field
  rw [accepted]
  rfl

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedExternalSpine.Example

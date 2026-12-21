import CubicalSignatureKaposiKovacsDisplayedNestedDerivedApplicationTrace
import CubicalSignatureKaposiKovacsDisplayedProgressive
import CubicalPresheafNatElimination

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedNestedDerivedApplication.Example

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsSyntax (Scope Host RawType RawTerm)
open SignatureExternalProducts (Argument)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsDisplayedTelescope (DisplayedFields fieldErase)
open SignatureKaposiKovacsDisplayedLocalCompiler
open SignatureKaposiKovacsDisplayedLocalCodes (Locals CheckedCode)
open SignatureKaposiKovacsDisplayedCompilationTrace (Trace State)
open SignatureKaposiKovacsDisplayedExternal (sourceDomain)

noncomputable section

private def base : Context.{0} where
  At _ := ULift Unit
  restrict cube _ := cube
  identity _ := rfl
  compose _ _ _ := rfl
  congruent := by intros; rfl

private def varying : Fibrant.{0,0} PresheafNat.naturals :=
  PresheafNat.discreteMotive (fun number => if number = 7 then Nat else PEmpty)

private def alwaysSeven (X : Context.{0}) : Map X PresheafNat.naturals :=
  ⟨fun _ => 7, fun _ _ => rfl⟩

private def natFamily (X : Context.{0}) : Fibrant.{1,0} X := varying.reindex (alwaysSeven X)

private def numeral (X : Context.{0}) (n : Nat) : Argument (natFamily X) :=
  ⟨Term.named ⟨fun point => ⟨point, n⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private abbrev initial : Scope.{0} := Scope.empty base
private abbrev first := natFamily initial.base
private abbrev externalBase := (initial.underExternal first).base

private def firstIndex : Map externalBase PresheafNat.naturals :=
  ⟨fun point => point.2, fun _ _ => rfl⟩

private def second : Fibrant.{1,0} externalBase := varying.reindex firstIndex

private def host : Host.{0} := by
  classical
  exact {
  external := {
    type := fun X token => if token = 2 then some (natFamily X) else
      if token = 3 then
        if atBinder : externalBase = X then some (atBinder ▸ second) else none
      else none
    term := fun X token => if token = 7 ∨ token = 9 then some ⟨natFamily X, numeral X token⟩ else none }
  identity := {
    lookup := fun _ _ => none
    names := fun _ _ _ => False
    lookup_exact := by simp
    converts := Eq
    decide := fun _ _ => Classical.propDecidable _
    sound := id }
  smallProduct := fun _ _ => none }

private theorem second_type_read : host.external.type externalBase 3 = some second := by
  classical
  change (if atBinder : externalBase = externalBase then some (atBinder ▸ second) else none) = _
  exact dite_eq_left (rfl : externalBase = externalBase)

private abbrev startMap : Map base initial.total := Map.identityMap base
private abbrev functionType := outer initial first second
private abbrev afterFirst := Bound initial first second

private def firstRecipe : Recipe host initial (writtenType 2 3) functionType :=
  recipe initial first second rfl second_type_read

private def firstStep : Step (host := host) functionType startMap :=
  let field := generated initial first second startMap
  ⟨field, (Locals.empty (host := host) (over := startMap)).bind field none⟩

private def middleRecipe : Recipe host afterFirst .typeUniverse .universeType := .universeType _

private def middleStep : Step (host := host) (.universeType (Γ := afterFirst.total)) (fieldErase firstStep.family) :=
  ⟨SignatureKaposiKovacsDisplayedUniverse.universeDisplay afterFirst (fieldErase firstStep.family),
    firstStep.locals.bindUniverse⟩

private def intervening : Fields host afterFirst [.typeUniverse] :=
  .extend .universeType middleRecipe.derives (.empty _)

private def prefixFields : Fields host initial [writtenType 2 3, .typeUniverse] :=
  .extend functionType firstRecipe.derives intervening

private def record : Compiled prefixFields startMap :=
  ⟨.extend firstStep.family (.extend middleStep.family (.empty _)), middleStep.locals⟩

private def trace : Trace noOtherCodes noCodeIdentities (Locals.empty (host := host)) record :=
  .extend firstStep (firstRecipe.ofDerives_replay firstRecipe.derives ▸ rfl)
    (.extend middleStep (middleRecipe.ofDerives_replay middleRecipe.derives ▸ rfl) (.empty middleStep.locals))

private theorem first_match :
    (natFamily intervening.finish.base).reindex intervening.finish.parameters =
      (sourceDomain initial first).reindex (outerChange initial first second intervening) :=
  by
    have atOrigin : sourceDomain initial first = varying.reindex (alwaysSeven initial.total) :=
      varying.reindex_compose (alwaysSeven initial.base) initial.parameters
    have pulled : (sourceDomain initial first).reindex (outerChange initial first second intervening) =
        varying.reindex (alwaysSeven intervening.finish.total) :=
      (congrArg (fun family => family.reindex (outerChange initial first second intervening)) atOrigin).trans
        (varying.reindex_compose (alwaysSeven initial.total) (outerChange initial first second intervening))
    exact (varying.reindex_compose (alwaysSeven intervening.finish.base) intervening.finish.parameters).trans pulled.symm

private theorem has_seven :
    host.external.term intervening.finish.base 7 = some ⟨natFamily intervening.finish.base, numeral intervening.finish.base 7⟩ := by
  change (if 7 = 7 ∨ 7 = 9 then _ else none) = _
  exact ite_eq_left (Or.inl (rfl : 7 = 7))

private def firstInput : Input (host := host) intervening.finish
    ((sourceDomain initial first).reindex (outerChange initial first second intervening)) 7 :=
  ⟨natFamily intervening.finish.base, numeral intervening.finish.base 7, has_seven, first_match⟩

private theorem cast_argument_fibre {X : Context.{0}} {A B : Fibrant.{1,0} X}
    (same : A = B) (argument : Argument A) {d : Nat} (point : X.At d) :
    HEq ((((same ▸ argument) : Argument B).term.name.apply point).2) ((argument.term.name.apply point).2) := by
  cases same
  rfl

private theorem first_numeral {d : Nat} (point : intervening.finish.total.At d) :
    ((firstNativeArgument initial first second intervening firstInput).name.apply point).2 = (7 : Nat) := by
  exact eq_of_heq (cast_argument_fibre first_match
    (SignatureKaposiKovacsSyntax.ExternalTheory.pullArgument intervening.finish.parameters
      (numeral intervening.finish.base 7)) point)

/-- The second external domain is a family in the external context of
the first binder. In particular its fibres at 7 and 5 are Nat and the
empty type. -/
theorem second_domain_reads_first {d : Nat} (point : externalBase.At d) :
    second.family.fibre point = (if (firstIndex.apply point) = (7 : Nat) then Nat else PEmpty) :=
  rfl

private theorem inner_index :
    ((innerChange initial first second intervening firstInput).thenMap (initial.underExternal first).parameters).thenMap
      firstIndex = alwaysSeven intervening.finish.total :=
  Map.equal_of_apply_eq fun point => first_numeral point

private theorem second_match :
    (natFamily intervening.finish.base).reindex intervening.finish.parameters =
      (sourceDomain (initial.underExternal first) second).reindex (innerChange initial first second intervening firstInput) := by
  have folds :=
    (second.reindex_compose (initial.underExternal first).parameters (innerChange initial first second intervening firstInput)).trans
      (varying.reindex_compose firstIndex
        ((innerChange initial first second intervening firstInput).thenMap (initial.underExternal first).parameters))
  exact (varying.reindex_compose (alwaysSeven intervening.finish.base) intervening.finish.parameters).trans
    (folds.trans (congrArg varying.reindex inner_index)).symm

private theorem has_nine :
    host.external.term intervening.finish.base 9 = some ⟨natFamily intervening.finish.base, numeral intervening.finish.base 9⟩ := by
  change (if 9 = 7 ∨ 9 = 9 then _ else none) = _
  exact ite_eq_left (Or.inr (rfl : 9 = 9))

private def secondInput : Input (host := host) intervening.finish
    ((sourceDomain (initial.underExternal first) second).reindex (innerChange initial first second intervening firstInput)) 9 :=
  ⟨natFamily intervening.finish.base, numeral intervening.finish.base 9, has_nine, second_match⟩

def source : RawTerm := .externalApply (.externalApply (.variable 1) 7) 9

theorem native_source_accepted :
    RawTerm.code host prefixFields.finish source =
      some (finalCode initial first second intervening firstInput secondInput) :=
  source_checked initial first second intervening firstInput secondInput

theorem prefix_compiles :
    compileFields noOtherCodes noCodeIdentities prefixFields (over := startMap) Locals.empty = some record :=
  trace.replays

/-- Select the exact older slot, use both external reads, and pass the
derived predicate directly to the following written decoding rule. -/
theorem tracked_nested_code_compiles :
    ∃ code : CheckedCode host record.display.total.erase source,
      trace.nestedExternalCode 1 7 9 = some code ∧
      ∃ step, compileField trace.nestedCodeReader noCodeIdentities record.locals (.decoded code.checked) = some step ∧
        step.family = SignatureKaposiKovacsDisplayedLocalCodes.decodedField record.display.total.erase code.code code.witness := by
  have checked : (RawTerm.elaborate host prefixFields.finish source).isSome := by
    have code := native_source_accepted
    change (RawTerm.elaborate host prefixFields.finish source).bind Host.asCode = _ at code
    obtain ⟨entry, read, _⟩ := Option.bind_eq_some_iff.mp code
    rw [read]
    rfl
  have displayed := (trace.nested_external_code_iff_source 1 7 9 (by decide) (firstType := 2) (secondType := 3) rfl).mpr checked
  obtain ⟨code, produced⟩ := Option.isSome_iff_exists.mp displayed
  exact ⟨code, produced, trace.next_nested_decoded_field 1 7 9 noCodeIdentities produced⟩

private def starting : State (Locals.empty : Locals host startMap) := State.empty _

private theorem install_first :
    compileField (starting.reader noOtherCodes) (starting.identities noOtherCodes)
      starting.compiled.locals (Recipe.ofDerives firstRecipe.derives) = some firstStep := by
  rw (config := { transparency := .default }) [firstRecipe.ofDerives_replay]
  rfl

private def afterInitial := starting.install noOtherCodes firstRecipe.derives install_first

private theorem install_middle :
    compileField (afterInitial.reader noOtherCodes) (afterInitial.identities noOtherCodes)
      afterInitial.compiled.locals (Recipe.ofDerives middleRecipe.derives) = some middleStep := by
  rw (config := { transparency := .default }) [middleRecipe.ofDerives_replay]
  rfl

private def afterIntervening := afterInitial.install noOtherCodes middleRecipe.derives install_middle

private theorem last_field :
    (afterIntervening.advance noOtherCodes (.decode source)).isSome := by
  have checked : (RawTerm.elaborate host prefixFields.finish source).isSome := by
    have code := native_source_accepted
    change (RawTerm.elaborate host prefixFields.finish source).bind Host.asCode = _ at code
    obtain ⟨entry, read, _⟩ := Option.bind_eq_some_iff.mp code
    exact Option.isSome_of_eq_some read
  have present := (afterIntervening.accepted.nestedExternalCode_iff_source
    1 7 9 (by decide) (firstDomain := 2) (nextDomain := 3) rfl).mpr checked
  obtain ⟨code, actual⟩ := Option.isSome_iff_exists.mp present
  exact afterIntervening.advance_decoded noOtherCodes
    (afterIntervening.accepted.reader_nested_external noOtherCodes 1 7 9 actual)

/-- One run compiles the curried external function, an intervening
universe field, and the type decoded from its two applications.
The second application uses the domain selected at the first argument. -/
theorem progressive_nested_compiles :
    (State.run noOtherCodes starting [writtenType 2 3, .typeUniverse, .decode source]).isSome := by
  rw [State.run, starting.advance_replay noOtherCodes firstRecipe.derives install_first, Option.bind_some]
  change (State.run noOtherCodes afterInitial [.typeUniverse, .decode source]).isSome = true
  rw [State.run, afterInitial.advance_replay noOtherCodes middleRecipe.derives install_middle, Option.bind_some]
  change (State.run noOtherCodes afterIntervening [.decode source]).isSome = true
  rw [State.run]
  obtain ⟨compiled, accepted⟩ := Option.isSome_iff_exists.mp last_field
  rw [accepted]
  rfl

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedNestedDerivedApplication.Example

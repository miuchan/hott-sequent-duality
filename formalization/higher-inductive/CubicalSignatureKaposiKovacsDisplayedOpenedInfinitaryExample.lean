import CubicalSignatureKaposiKovacsDisplayedScopedEvaluation

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedScopedEvaluation.OpenedInfinitaryExample

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode Locals ScopeWeakening)
open SignatureKaposiKovacsDisplayedUniverse (universeDisplay)
open SignatureKaposiKovacsDisplayedTelescope (fieldErase)
open SignatureKaposiKovacsDisplayedGeneralCodeMotive (openedScope openedErase)
open SignatureKaposiKovacsDisplayedCodeMotiveScope (boundEndpointCode)
open SignatureKaposiKovacsDisplayedExternal (arguments retain)
open SignatureKaposiKovacsDisplayedInfinitaryCodes (compile)

noncomputable section

private def natFamily (X : Context.{0}) : Fibrant.{1,0} X :=
  PresheafNat.fibrantNat.reindex ⟨fun _ => (), fun _ _ => rfl⟩

private def host : Host.{0} where
  external := {
    type := fun X token => if token = 7 then some (natFamily X) else none
    term := fun _ _ => none }
  identity := {
    lookup := fun _ _ => none
    names := fun _ _ _ => False
    lookup_exact := by simp
    converts := Eq
    decide := fun _ _ => Classical.propDecidable _
    sound := id }
  smallProduct := fun _ _ => none

private def base : Context.{0} where
  At _ := ULift Unit
  restrict entry _ := entry
  identity _ := rfl
  compose _ _ _ := rfl
  congruent := by intros; rfl

private abbrev initial : Scope.{0} := Scope.empty base
private abbrev start : Map initial.total initial.total := Map.identityMap _
private abbrev current := initial.bind .universeType
private abbrev erase := fieldErase (universeDisplay initial start)

private def domain : CheckedCode host (scope := current) erase (.variable 0) := CheckedCode.ofUniverse start

private def reader : Reader host (scope := current) erase :=
  { environment := ⟨(Locals.empty (host := host) (over := start)).bindUniverse, fun _ => none⟩
    roots := fun _ => none
    members := fun _ => none
    paths := fun _ => none }

private abbrev opened := reader.openCode domain
private abbrev external := natFamily (openedScope domain).base
private abbrev pulled := opened.openExternal external
private abbrev pulledErase := (retain (openedScope domain) external (openedErase domain)).value
private abbrev weakens := ScopeWeakening.external (openedScope domain) external
private abbrev projection := (arguments (openedScope domain) external (openedErase domain)).family.projection

private theorem square : projection.thenMap (openedErase domain) = pulledErase.thenMap weakens.map :=
  Map.equal_of_apply_eq fun entry => ((retain (openedScope domain) external (openedErase domain)).over entry).symm

private def body : CheckedCode host (scope := (openedScope domain).underExternal external) pulledErase (.variable 1) :=
  (boundEndpointCode domain).weaken weakens projection square

private theorem body_lookup : pulled.codes (.variable 1) = some body := by
  have inherited := opened.environment.locals.weaken_lookup weakens projection square 1
  have currentRead : opened.environment.locals 1 = some (boundEndpointCode domain) := rfl
  rw [currentRead] at inherited
  have lookup : pulled.environment.locals 1 = some body := inherited
  simp only [Reader.codes, lookup, Option.orElse_some]

private theorem external_checked : host.external.type (openedScope domain).base 7 = some external := rfl

abbrev source : RawTerm := .infinitaryProduct 7 (.variable 1)

/-- An external product inside a universe motive has the actual bound universe endpoint as its body. -/
theorem opened_product_reads : readCode 1 opened source = some (compile (openedErase domain) external_checked body) :=
  readCode_infinitaryProduct_succ opened 0 external_checked (readCode_variable pulled 0 1 body_lookup)

/-- The formation is produced by the scoped external rule in this example. -/
theorem opened_product_needs_opening : readCode 0 opened source = none := rfl

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedScopedEvaluation.OpenedInfinitaryExample

import CubicalSignatureKaposiKovacsDisplayedDerivedJ
import CubicalSignatureKaposiKovacsDisplayedCompilationTrace

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedDerivedJ.Example

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedTelescope (DisplayedFields fieldErase)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode Locals)
open SignatureKaposiKovacsDisplayedLocalCompiler
open SignatureKaposiKovacsDisplayedCompilationTrace (Trace source_replays)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsDisplayedUniverse (universeDisplay)
open SignatureKaposiKovacsDisplayedDerivedMember (Derived formation fieldScope canonicalStep compileField_expected fromAccepted)

noncomputable section

private def parameters : Context.{0} where
  At _ := ULift Unit
  restrict cube _ := cube
  identity _ := rfl
  compose _ _ _ := rfl
  congruent := by intros; rfl

private def host : Host.{0} where
  external := ⟨fun _ _ => none, fun _ _ => none⟩
  identity := {
    lookup := fun _ _ => none
    names := fun _ _ _ => False
    lookup_exact := by simp
    converts := Eq
    decide := fun _ _ => Classical.propDecidable _
    sound := id }
  smallProduct := fun _ _ => none

private abbrev initial := Scope.empty parameters
private abbrev original : Map parameters initial.total := Map.identityMap parameters
private abbrev locals : Locals host original := Locals.empty

private def codeField : Step (host := host) .universeType original :=
  ⟨universeDisplay initial original, locals.bindUniverse⟩

private theorem code_accepted :
    compileField noOtherCodes noCodeIdentities locals (Recipe.ofDerives (.typeUniverse initial)) = some codeField := by
  have source : Recipe.ofDerives (host := host) (.typeUniverse initial) = Recipe.universeType initial :=
    eq_of_heq ((Recipe.ofDerives (host := host) (.typeUniverse initial)).source_unique (Recipe.universeType initial))
  rw [source]
  rfl

private def annotation : CheckedCode host (fieldErase codeField.family) (.variable 0) :=
  CheckedCode.ofUniverse original

private def pointField := canonicalStep annotation codeField.locals

private theorem point_accepted :
    compileField noOtherCodes noCodeIdentities codeField.locals (Recipe.ofDerives (.decode annotation.checked)) =
      some pointField :=
  compileField_expected annotation noOtherCodes noCodeIdentities codeField.locals rfl

def signature : RawSignature := [.typeUniverse, .decode (.variable 0)]

private def fields : Fields host initial signature :=
  .extend .universeType (.typeUniverse initial)
    (.extend (formation annotation) (.decode annotation.checked) (.empty _))

private def compilerResult : Compiled fields original :=
  ⟨.extend codeField.family (.extend pointField.family (.empty _)), pointField.locals⟩

private def trace : Trace noOtherCodes noCodeIdentities locals compilerResult :=
  .extend codeField code_accepted (.extend pointField point_accepted (.empty _))

theorem signature_compiles :
    compile noOtherCodes noCodeIdentities locals signature = some ⟨fields, compilerResult⟩ := by
  unfold compile
  rw [source_replays fields]
  change (compileFields noOtherCodes noCodeIdentities fields locals).map _ = _
  rw [trace.replays]
  rfl

private def bound : Derived annotation pointField :=
  fromAccepted annotation noOtherCodes noCodeIdentities codeField.locals rfl point_accepted (fun _ => rfl)

def writtenBeta : RawTerm := .memberBeta (.variable 1) (.variable 0) (.variable 3) (.variable 0)

theorem written_beta_checks :
    let reading := (boundReading bound).reading
    RawTerm.elaborate host (fieldScope annotation) writtenBeta =
      some (.core (SignatureSurface.Binding.beta reading.data reading.body reading.converted)) :=
  boundBeta_reads bound

theorem written_beta_reads_whole_cube {d : Nat} (entry : pointField.family.total.At d) :
    let reading := boundReading bound
    let value := ((boundBeta bound).apply entry).2.value
    (relativeMotiveMap bound.weakened bound.member bound.weakened bound.member reading).values.value.apply
      ((eraseMotive bound.weakened bound.member bound.weakened bound.member reading).values.value.apply value) =
      reading.reading.data.betaLineValue (reading.reading.data.computation.apply
        ((fieldErase pointField.family).apply entry)) :=
  boundBeta_projects bound entry

end

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedDerivedJ.Example

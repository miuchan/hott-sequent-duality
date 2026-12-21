import CubicalSignatureNativeExternalFieldTraces
import CubicalSignatureNativeAlgebraExample
import CubicalSignatureKaposiKovacsDisplayedDerivedApplication

namespace NatCubical.Glue.Sections.SignatureNativeExternalFieldExample

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host RawType RawTerm)
open SignatureExternalProducts (Argument)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsTerminalSpines (Section Cursor ExternalInput)
open SignatureKaposiKovacsDisplayedDerivedApplication (formation boundScope recipe argument_type)
open SignatureKaposiKovacsDisplayedExternal (sourceDomain)
open SignatureNativeAlgebraExample (start)
open SignatureNativeFieldAnchors (Environment)
open SignatureNativeCoherentExternalProduct
open SignatureNativeExternalFieldTraces (Products)
open SignatureNativeCoherentProduct (probe)

noncomputable section

private def naturals (base : Context.{0}) : Fibrant.{1,0} base :=
  PresheafNat.fibrantNat.reindex ⟨fun _ => (), fun _ _ => rfl⟩

private def seven (base : Context.{0}) : Argument (naturals base) :=
  ⟨Term.named ⟨fun point => ⟨point, (7 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

def host : Host.{0} :=
  { SignatureNativeAlgebraExample.host with external :=
    ⟨fun base token => if token = 2 then some (naturals base) else none,
      fun base token => if token = 7 then some ⟨naturals base, seven base⟩ else none⟩ }

private abbrev domain := naturals start.base
private abbrev binder := sourceDomain start domain
private abbrev openedScope := start.underExternal domain
private abbrev finish := boundScope start domain
private abbrev formationAt := formation start domain

def declaration : RawType := .externalProduct 2 .typeUniverse

theorem derives : RawType.Derives host start declaration formationAt :=
  (recipe start domain (domainToken := 2) rfl).derives

def fields : Fields host start [declaration] := .extend formationAt derives (.empty finish)

theorem checked_signature : SignatureKaposiKovacsSyntax.checkSignature host start [declaration] = some finish :=
  fields.checks

def cursor : Cursor host finish formationAt (.variable 0) := ⟨Section.fresh formationAt, rfl⟩

def input : ExternalInput cursor 7 := ⟨domain, seven start.base, rfl, argument_type start domain⟩

private def surface := originalGraph cursor
private def entries : Environment cursor.sectionValue.parameter cursor.sectionValue.parameter (Map.identityMap finish.total) 0 :=
  fun _ => none

/-- A genuine checked large codomain, at a token read from the external zone. -/
def comparison : SignatureNativeExternalFieldStep.Step (sourceHost := host) (targetHost := host) entries 2 .typeUniverse
    surface surface where
  sourceDomainRead := rfl
  targetDomainRead := rfl
  sourceBodyRead := .typeUniverse openedScope
  targetBodyRead := .typeUniverse openedScope
  arguments := identityDomain binder cursor.sectionValue.parameter 0
  bodyMap := identityBody binder .universeType cursor.sectionValue.parameter 0
  preserves := preserves_identity surface

def combined : Products host host entries declaration surface surface := .external comparison

theorem combined_reads : RawType.elaborate host start declaration = some formationAt := combined.checks.1

theorem selected_argument : host.external.term finish.base 7 = some ⟨input.external, input.argument⟩ :=
  (externalCut_exact input).1

theorem lexical_application : RawTerm.elaborate host finish (.externalApply (.variable 0) 7) = some input.result.value :=
  (externalCut_exact input).2.1

theorem selected_result (clock : Map finish.total (representable 0)) :
    let value := input.checked.term.name.thenMap (opened surface)
    (probe value clock).thenMap comparison.bodyMap.value = value ∧
      value.thenMap (resultForget binder .universeType cursor.sectionValue.parameter) = input.result.term.name := by
  have named : transportedArgument comparison.arguments input.checked.term.name clock = input.checked.term.name := rfl
  have paired := externalPair_preserves input comparison.arguments comparison.bodyMap input clock comparison.preserves named
  exact ⟨paired.1, paired.2.1⟩

end
end NatCubical.Glue.Sections.SignatureNativeExternalFieldExample

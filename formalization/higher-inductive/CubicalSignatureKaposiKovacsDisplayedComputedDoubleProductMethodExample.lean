import CubicalSignatureKaposiKovacsDisplayedComputedDoubleProductDisplaySections

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureKaposiKovacsSyntax (Scope Host RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (CodeWitness)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading CoreRead)
open SignatureKaposiKovacsDisplayedInfinitaryCodes (abstractWitness abstractWitness_apply)
open SignatureKaposiKovacsDisplayedDerivedJ (realizedMember_universal)
open SignatureKaposiKovacsDisplayedRecursiveArgument (predicate_agreement)

noncomputable section

variable {X : Context.{0}} (code : Map X russellUniverse.{0}) (label : Map X russellUniverse.{0})

def labelWitness : CodeWitness code :=
  abstractWitness code ((Russell.decodeFibrant code).family.projection.thenMap label)

abbrev labelDomain (member : MemberAt code) :=
  Reading.coreDomain (current := Scope.empty X) (erase := Map.identityMap X) (Term.named code) (labelWitness code label) member

theorem label_native (member : MemberAt code) :
    (labelDomain code label member).universal = member.term.name.thenMap (Russell.decoded.reindexFamilyMap code).value := by
  show (member.term.name.thenMap (SignatureLexical.decodedMap (Map.identityMap X) code).value).thenMap
      (Russell.decoded.reindexFamilyMap code).value = _
  exact congrArg member.term.name.thenMap (realizedMember_universal (Map.identityMap X) code)

theorem label_witness_at (member : MemberAt code) : (labelDomain code label member).codeAt = label := by
  let core := labelDomain code label member
  let projection := (Russell.decodeFibrant code).family.projection
  let value := member.term.name.thenMap (Russell.decoded.reindexFamilyMap code).value
  have parameter : member.term.name.thenMap projection = Map.identityMap X :=
    Map.equal_of_apply_eq member.atParameter
  have seen := predicate_agreement (labelWitness code label) (labelWitness code label) (Map.identityMap X) (Map.identityMap X)
    core.universal value rfl (label_native code label member) core.universal_over
    (congrArg (fun map => map.thenMap code) parameter)
  have chosen := abstractWitness_apply code (projection.thenMap label)
    (Map.identityMap X) member.term.name parameter
  exact seen.trans (chosen.trans (congrArg (fun map => map.thenMap label) parameter))

section Method

variable {host : Host.{0}} {scope : Scope.{0}} {source : RawTerm}
  (native : CoreRead host scope source) (displayLabel : Map scope.total russellUniverse.{0})
  (selected : MemberAt displayLabel)

private def selectedDisplay : MemberAt (labelDomain native.code displayLabel native.member).codeAt :=
  (label_witness_at native.code displayLabel native.member).symm ▸ selected

private theorem display_projects :
    (selectedDisplay native displayLabel selected).term.name.thenMap
      (labelDomain native.code displayLabel native.member).family.projection = Map.identityMap scope.total :=
  Map.equal_of_apply_eq (selectedDisplay native displayLabel selected).atParameter

/-- Package a semantic core member with an actual displayed section
    of its selected predicate at the same parameters. -/
def readMethod : Reading host (Map.identityMap scope.total) source :=
  native.withDisplay (erase := Map.identityMap scope.total) (labelWitness native.code displayLabel)
    (selectedDisplay native displayLabel selected).term.name (display_projects native displayLabel selected)

theorem read_method_label : (readMethod native displayLabel selected).displayedCode = displayLabel :=
  (congrArg (fun here => here.thenMap (labelDomain native.code displayLabel native.member).codeAt)
    (display_projects native displayLabel selected)).trans (label_witness_at native.code displayLabel native.member)

theorem read_method_native :
    (readMethod native displayLabel selected).universal =
      native.member.term.name.thenMap (Russell.decoded.reindexFamilyMap native.code).value :=
  (congrArg (fun map => map.thenMap (labelDomain native.code displayLabel native.member).universal)
    (display_projects native displayLabel selected)).trans (label_native native.code displayLabel native.member)

end Method

open SignatureKaposiKovacsDisplayedInfinitaryCodes (FunctionContext)
open SignatureKaposiKovacsDisplayedVaryingJ (displayedPointed)

def actualOpened : MemberAt original.form.name := original_code.symm ▸ openedMember

def shownNativeFunction : Map shown (FunctionContext (scope := shownScope) shownErase external checkedLeaf.code) :=
  (SignatureLexical.member shownErase original.form.name (shownErase.thenMap actualOpened.term.name)
    (fun point => actualOpened.atParameter (shownErase.apply point))).term.name

abbrev reflexiveDisplay := (displayedPointed startCode).reflexivity

def methodSite : Map base (FunctionContext (scope := shownScope) shownErase external checkedLeaf.code) :=
  reflexiveDisplay.thenMap shownNativeFunction

def methodDisplayLabel : Map base russellUniverse.{0} := methodSite.thenMap displayLabel

set_option maxHeartbeats 500000 in
def selectedDisplayMethod : MemberAt methodDisplayLabel :=
  SignatureLexical.member methodSite displayLabel (methodSite.thenMap fullDisplayMember.term.name)
    (fun point => fullDisplayMember.atParameter (methodSite.apply point))

def rawMethodReading : CoreRead host scope (.variable 0) := ⟨methodType, method, rfl⟩

def displayedMethod : Reading host (current := scope) erase (.variable 0) :=
  readMethod rawMethodReading methodDisplayLabel selectedDisplayMethod

theorem displayed_method_label : displayedMethod.displayedCode = methodDisplayLabel :=
  read_method_label rawMethodReading methodDisplayLabel selectedDisplayMethod

theorem displayed_method_native :
    displayedMethod.universal = method.term.name.thenMap (Russell.decoded.reindexFamilyMap methodType).value :=
  read_method_native rawMethodReading methodDisplayLabel selectedDisplayMethod
end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample

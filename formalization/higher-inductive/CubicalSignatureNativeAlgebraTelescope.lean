import CubicalSignatureNativeTelescopeTransport
import CubicalSignatureKaposiKovacsDecodedFields
import CubicalSignatureNativeAlgebraMaps
import CubicalSignatureNativeIdentityTranslation

namespace NatCubical.Glue.Sections.SignatureNativeAlgebraTelescope

open SignatureIdentityCompiler (Context MemberIdentity)
open SignatureSurface (Term MemberAt)
open BoundSides (CubeSub)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType RawSignature)
open SignatureKaposiKovacsTerminalFields (genericUniverse)
open SignatureKaposiKovacsTerminalHistory (InstalledField installUniverse)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsScopedConstructorNames (lexicalSlot)
open SignatureNativeAlgebraMaps (UniverseField IdentityField)
open SignatureNativeTelescopeTransport (Transport Arguments ArgumentOver leafContext leafForm)
open SignatureKaposiKovacsLargeGuardedFields (Graph universeName codeIdentityLine)
open SignatureKaposiKovacsDecodedFields (Field FibreMap FibreLine)
open SignatureNativeIdentityTranslation (codeView codeView_erased)

universe u

noncomputable section

variable {A B X Y : Context.{u}}

def originalUniverse (scope : Scope.{u}) : UniverseField.{u} :=
  ⟨(scope.bind .universeType).total, (genericUniverse scope).name⟩

/-- A later code read refers to the chosen earlier universe through
the actual map of parameters of its occurrence. -/
structure UniverseReference (host : Host.{u}) (scope : Scope.{u}) (written : RawTerm)
    (origin : UniverseField.{u}) (parameter : Map scope.total origin.base) where
  code : Term scope.total russellUniverse.{u}
  read : RawTerm.code host scope written = some code
  coordinates : code.name = parameter.thenMap origin.code

theorem installed_reference {host : Host.{u}} {before scope : Scope.{u}} {index : Nat}
    (field : InstalledField before .universeType scope index) :
    Nonempty (UniverseReference host scope (.variable index) (originalUniverse before) field.projection) := by
  obtain ⟨code, erased, name, _⟩ := field.universe (host := host)
  refine ⟨⟨code, ?_, name⟩⟩
  change (RawTerm.elaborate host scope (.variable index)).bind Host.asCode = some code
  rw [← codeView_erased, erased]
  rfl

def ofInstalled {host : Host.{u}} {before scope : Scope.{u}} {index : Nat}
    (field : InstalledField before .universeType scope index) :
    UniverseReference host scope (.variable index) (originalUniverse before) field.projection :=
  Classical.choice (installed_reference field)

/-- Select an earlier universe by its original checked declaration
ordinal. Every later native field is included in the suffix projection. -/
def referenceAt {host : Host.{u}} {scope : Scope.{u}} {written : RawSignature}
    (fields : Fields host scope written) (position : Fin written.length)
    (source : written[position.val] = .typeUniverse) :
    UniverseReference host fields.finish (.variable (lexicalSlot position))
      (originalUniverse (fields.locate position).scope) (installUniverse fields position source).projection :=
  ofInstalled (installUniverse fields position source)

section DecodedProjection

variable {origin source : UniverseField.{u}} {code : Map A russellUniverse.{u}}
  (parameter : Map A origin.base) (named : code = parameter.thenMap origin.code)

private def decodedProjection : UniverseField.MapOver (⟨A, code⟩ : UniverseField.{u}) origin parameter := by
  subst code
  exact origin.projection parameter

variable (change : Map source.base A) (fibres : UniverseField.MapOver source origin (change.thenMap parameter))

private def intoNamed : UniverseField.MapOver source (⟨A, code⟩ : UniverseField.{u}) change := by
  subst code
  exact UniverseField.factor parameter change fibres

private theorem intoNamed_projects :
    (intoNamed parameter named change fibres).thenFamily (decodedProjection parameter named) = fibres := by
  subst code
  exact UniverseField.factor_projection parameter change fibres

private theorem retag_fibre_value {first next : Map A B} (same : first = next)
    {p : Map X A} {q : Map Y B} (fibre : FamilyMap p q first) :
    (show FamilyMap p q next from same ▸ fibre).value = fibre.value := by
  cases same
  rfl

private def decodedProjectionLift :
    (decodedProjection (A := A) parameter named).Lift := by
  subst code
  exact SignatureLexical.decodedLift parameter origin.code

end DecodedProjection

namespace UniverseReference

variable {firstHost nextHost : Host.{u}} {firstScope nextScope : Scope.{u}}
  {firstWritten nextWritten : RawTerm} {original shifted : UniverseField.{u}}
  {firstParameter : Map firstScope.total original.base} {nextParameter : Map nextScope.total shifted.base}

def projection (reading : UniverseReference firstHost firstScope firstWritten original firstParameter) :
    FamilyMap (SignatureKaposiKovacsDecodedFields.Decoded reading.code).projection original.over firstParameter :=
  decodedProjection firstParameter reading.coordinates

variable (first : UniverseReference firstHost firstScope firstWritten original firstParameter)
  (next : UniverseReference nextHost nextScope nextWritten shifted nextParameter)
  (move : UniverseField.Hom original shifted)
  (change : Map firstScope.total nextScope.total)
  (square : firstParameter.thenMap move.base = change.thenMap nextParameter)

private def sameBase : FamilyMap (SignatureKaposiKovacsDecodedFields.Decoded first.code).projection shifted.over
    (change.thenMap nextParameter) :=
  square ▸ first.projection.thenFamily move.fibres

/-- The fibre map of the earlier universe induces a map of the two
actual later decoded families at their own checked code expressions. -/
def fibres : FibreMap first.code next.code change :=
  intoNamed (source := ⟨firstScope.total, first.code.name⟩) nextParameter next.coordinates change
    (sameBase first move change square)

theorem fibres_project :
    (fibres first next move change square).thenFamily next.projection = sameBase first move change square :=
  intoNamed_projects (source := ⟨firstScope.total, first.code.name⟩) nextParameter next.coordinates change _

theorem fibres_value :
    (fibres first next move change square).value.thenMap next.projection.value =
      first.projection.value.thenMap move.fibres.value := by
  have composed := congrArg FamilyMap.value (fibres_project first next move change square)
  exact composed.trans (retag_fibre_value square (first.projection.thenFamily move.fibres))

def projectionLift : first.projection.Lift :=
  decodedProjectionLift firstParameter first.coordinates

section Composition

variable {lastHost : Host.{u}} {lastScope : Scope.{u}} {lastWritten : RawTerm}
  {destination : UniverseField.{u}} {lastParameter : Map lastScope.total destination.base}
  (last : UniverseReference lastHost lastScope lastWritten destination lastParameter)
  (after : UniverseField.Hom shifted destination) (afterScope : Map nextScope.total lastScope.total)
  (afterSquare : nextParameter.thenMap after.base = afterScope.thenMap lastParameter)

include square afterSquare in
theorem square_then :
    firstParameter.thenMap (UniverseField.thenMap move after).base = (change.thenMap afterScope).thenMap lastParameter := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (congrArg after.base.apply (congrArg (fun map => map.apply point) square)).trans
    (congrArg (fun map => map.apply (change.apply point)) afterSquare)

theorem fibres_then :
    (fibres first next move change square).thenFamily (fibres next last after afterScope afterSquare) =
      fibres first last (UniverseField.thenMap move after) (change.thenMap afterScope) (square_then move change square after afterScope afterSquare) := by
  let before := fibres first next move change square
  let later := fibres next last after afterScope afterSquare
  let direct := fibres first last (UniverseField.thenMap move after) (change.thenMap afterScope)
    (square_then move change square after afterScope afterSquare)
  apply FamilyMap.equal_of_value_eq
  intro d point
  apply (projectionLift last).ext
  · exact ((before.thenFamily later).over point).trans (direct.over point).symm
  · have firstValue := congrArg (fun map => map.apply point) (fibres_value first next move change square)
    have nextValue := congrArg (fun map => map.apply (before.value.apply point)) (fibres_value next last after afterScope afterSquare)
    have exactValue := congrArg (fun map => map.apply point)
      (fibres_value first last (UniverseField.thenMap move after) (change.thenMap afterScope)
        (square_then move change square after afterScope afterSquare))
    exact nextValue.trans ((congrArg after.fibres.value.apply firstValue).trans exactValue.symm)

end Composition

end UniverseReference

section TerminalValues

def graphOfNamed {form : TypeForm A} {parameter : Map X A}
    (chosen : ArgumentOver form.formed.projection parameter) : Graph form parameter :=
  ⟨chosen.term.name, Map.equal_of_apply_eq chosen.over⟩

variable {form : TypeForm A} {parameter : Map X A}
  (args : Arguments X form parameter)
  (chosen : ArgumentOver form.formed.projection parameter)

def evaluatedGraph : Graph (leafForm form) args.finalParameter :=
  graphOfNamed (args.evaluate chosen)

def evaluatedUniverse (same : leafForm form = .universeType) : UniverseField.{u} :=
  ⟨X, universeName (same ▸ evaluatedGraph args chosen)⟩

def evaluatedPoint {code : Term (leafContext form) russellUniverse.{u}} (same : leafForm form = .decoded code) :
    Field code args.finalParameter :=
  cast (congrArg (fun selected => Graph selected args.finalParameter) same) (evaluatedGraph args chosen)

theorem evaluatedPoint_name {code : Term (leafContext form) russellUniverse.{u}} (same : leafForm form = .decoded code) :
    HEq (evaluatedPoint args chosen same).value (args.evaluate chosen).term.name := by
  unfold evaluatedPoint evaluatedGraph graphOfNamed
  have resulting_name {context : Context.{u}} {A B : TypeForm context} {p : Map X context}
      (same : A = B) (graph : Graph A p) :
      HEq (cast (congrArg (fun selected => Graph selected p) same) graph).value graph.value := by cases same; rfl
  exact resulting_name same _

def evaluatedCodeIdentity {first next : Term (leafContext form) russellUniverse.{u}}
    (same : leafForm form = .codeIdentity first next) : IdentityField.{u} :=
  let recognized : Graph (.codeIdentity first next) args.finalParameter :=
    cast (congrArg (fun selected => Graph selected args.finalParameter) same) (evaluatedGraph args chosen)
  ⟨X, (codeIdentityLine first next recognized).line⟩

theorem evaluatedCodeIdentity_endpoint {first next : Term (leafContext form) russellUniverse.{u}}
    (same : leafForm form = .codeIdentity first next) (side : Bool) :
    (evaluatedCodeIdentity args chosen same).line.endpoint side =
      args.finalParameter.thenMap (if side then next.name else first.name) := by
  cases side <;> rfl

end TerminalValues

section AtArguments

open SignatureKaposiKovacsDecodedFields (pullFibre pullFibre_reads)

variable {first : TypeForm A} {next : TypeForm B} {parameter : Map X A} {change : Map A B}
  {firstCode : Term (leafContext first) russellUniverse.{u}} {nextCode : Term (leafContext next) russellUniverse.{u}}
  (transport : Transport first next change) (args : Arguments X first parameter)
  (fibre : FibreMap firstCode nextCode transport.leafMap)

set_option hygiene false in
local notation "TargetArgs" => Arguments.push transport args

private theorem sampled_square :
    args.finalParameter.thenMap transport.leafMap = (Map.identityMap X).thenMap (TargetArgs).finalParameter :=
  (Arguments.final_push transport args).symm

/-- Pull the leaf fibre map to the exact parameters of the original
arguments and their image under all dependent binders. -/
def fibreAtArguments :
    UniverseField.MapOver
      ⟨X, args.finalParameter.thenMap firstCode.name⟩
      ⟨X, (TargetArgs).finalParameter.thenMap nextCode.name⟩ (Map.identityMap X) :=
  pullFibre args.finalParameter (TargetArgs).finalParameter fibre (Map.identityMap X) (sampled_square transport args)

theorem fibreAtArguments_projects :
    (fibreAtArguments transport args fibre).value.thenMap
      (SignatureLexical.decodedMap (TargetArgs).finalParameter nextCode.name).value =
    (SignatureLexical.decodedMap args.finalParameter firstCode.name).value.thenMap fibre.value :=
  pullFibre_reads args.finalParameter (TargetArgs).finalParameter fibre (Map.identityMap X) (sampled_square transport args)

def pointImage (point : Field firstCode args.finalParameter) : Field nextCode (TargetArgs).finalParameter :=
  ⟨point.value.thenMap fibre.value, (point.push fibre).over.trans (Arguments.final_push transport args).symm⟩

theorem pointImage_name (point : Field firstCode args.finalParameter) :
    (pointImage transport args fibre point).value = point.value.thenMap fibre.value := rfl

def lineImage (line : FibreLine firstCode args.finalParameter) : FibreLine nextCode (TargetArgs).finalParameter :=
  ⟨(line.push fibre).line, fun point =>
    ((line.push fibre).over point).trans
      (congrArg (fun map => (leafContext next).restrict (map.apply point) CubeSub.weaken) (Arguments.final_push transport args).symm)⟩

theorem lineImage_endpoint (line : FibreLine firstCode args.finalParameter) (side : Bool) :
    ((lineImage transport args fibre line).endpoint side).value = ((line.endpoint side).value.thenMap fibre.value) := rfl

end AtArguments

section MemberIdentity

variable {host : Host.{u}} {scope : Scope.{u}} {annotation first next : RawTerm}
  {code : Term scope.total russellUniverse.{u}}

/-- The annotation and two members selected when native elaboration
forms a written small identity code. -/
structure CheckedMemberIdentity (host : Host.{u}) (scope : Scope.{u})
    (annotation first next : RawTerm) (code : Term scope.total russellUniverse.{u}) where
  domain : Term scope.total russellUniverse.{u}
  annotationRead : RawTerm.code host scope annotation = some domain
  lower : MemberAt domain.name
  upper : MemberAt domain.name
  lowerRead : (RawTerm.elaborate host scope first).bind (host.atMember domain) = some lower
  upperRead : (RawTerm.elaborate host scope next).bind (host.atMember domain) = some upper
  code_exact : code = .named (SignatureSurface.Binding.memberMeaning lower upper).code

namespace CheckedMemberIdentity

theorem exists_of_read
    (checked : RawTerm.code host scope (.memberIdentity annotation first next) = some code) :
    Nonempty (CheckedMemberIdentity host scope annotation first next code) := by
  obtain ⟨value, read, returned⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨domain, selected, lower, upper, lowerAt, upperAt, rfl⟩ :=
    (RawTerm.member_identity_iff host scope annotation first next value).mp read
  exact ⟨⟨domain, selected, lower, upper, lowerAt, upperAt, (Option.some.inj returned).symm⟩⟩

def ofRead (checked : RawTerm.code host scope (.memberIdentity annotation first next) = some code) :
    CheckedMemberIdentity host scope annotation first next code :=
  Classical.choice (exists_of_read checked)

variable (checked : CheckedMemberIdentity host scope annotation first next code)

abbrev meaning : MemberIdentity scope.total :=
  SignatureSurface.Binding.memberMeaning checked.lower checked.upper

theorem domain_exact {origin : UniverseField.{u}} {parameter : Map scope.total origin.base}
    (earlier : UniverseReference host scope annotation origin parameter) : checked.domain = earlier.code :=
  Option.some.inj (checked.annotationRead.symm.trans earlier.read)

variable {sample : Map X scope.total} (field : Field code sample)

/-- Read the chosen native proof in the strictly substituted formed
identity family, preserving the original section name. -/
def proofAt : MemberAt (checked.meaning.substitute sample).code :=
  cast (congrArg MemberAt
    ((congrArg (fun term => sample.thenMap term.name) checked.code_exact).trans
      (checked.meaning.substitute_code sample).symm)) field.member

/-- Decode the original native section as a full line in its declared
ambient decoded family, carrying both actual checked endpoints. -/
def lineAt : FibreLine checked.domain sample :=
  (FibreLine.ofProof (checked.meaning.substitute sample) (checked.proofAt field)).push
    (SignatureLexical.decodedMap sample checked.domain.name)

theorem lineAt_cube {d : Nat} (point : X.At d) :
    (checked.lineAt field).line.value point =
      (SignatureLexical.decodedMap sample checked.domain.name).value.apply
        ((checked.meaning.substitute sample).proofDecode.apply ((checked.proofAt field).term.name.apply point)).2.value := rfl

theorem lineAt_endpoint (side : Bool) :
    ((checked.lineAt field).endpoint side).value = sample.thenMap (if side then checked.upper.term.name else checked.lower.term.name) := by
  cases side
  · apply Map.equal_of_apply_eq
    intro d point
    exact SignatureLexical.member_reads sample checked.domain.name (sample.thenMap checked.lower.term.name)
      (fun point => checked.lower.atParameter (sample.apply point)) point
  · apply Map.equal_of_apply_eq
    intro d point
    exact SignatureLexical.member_reads sample checked.domain.name (sample.thenMap checked.upper.term.name)
      (fun point => checked.upper.atParameter (sample.apply point)) point

/-- At a field whose annotation is the earlier universe read, use
that literal decoded family for the complete sampled native path. -/
def earlierLine {origin : UniverseField.{u}} {parameter : Map scope.total origin.base}
    (earlier : UniverseReference host scope annotation origin parameter) : FibreLine earlier.code sample :=
  checked.domain_exact earlier ▸ checked.lineAt field

/-- Interpret the complete native identity in the image of its
selected earlier universe family. -/
def earlierLineImage {origin target : UniverseField.{u}}
    {parameter : Map scope.total origin.base} (earlier : UniverseReference host scope annotation origin parameter)
    {otherHost : Host.{u}} {targetScope : Scope.{u}} {targetWritten : RawTerm}
    {targetParameter : Map targetScope.total target.base}
    (reference : UniverseReference otherHost targetScope targetWritten target targetParameter)
    (move : UniverseField.Hom origin target) (change : Map scope.total targetScope.total)
    (square : parameter.thenMap move.base = change.thenMap targetParameter) :
    FibreLine reference.code (sample.thenMap change) :=
  (checked.earlierLine field earlier).push (UniverseReference.fibres earlier reference move change square)

end CheckedMemberIdentity

end MemberIdentity

end
end NatCubical.Glue.Sections.SignatureNativeAlgebraTelescope

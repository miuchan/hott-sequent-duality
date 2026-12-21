import CubicalSignatureKaposiKovacsDisplayedComputedPositiveCodeDisplayedOpening
import CubicalSignatureKaposiKovacsDisplayedComputedPositiveCodeActualOperand

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedPositiveCodeExample

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode ScopeWeakening)
open SignatureKaposiKovacsDisplayedInfinitaryCodes (abstractWitness)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading CoreRead)
open SignatureKaposiKovacsDisplayedOlderPositive (PredicateAt)
open SignatureKaposiKovacsDisplayedRecursiveArgument (predicate_agreement)
open SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample (base A naturals plainWitness plain_witness_values)
open SignatureKaposiKovacsDisplayedProofMotive (opening_square parameter proofReading inherited_variable)
open SignatureKaposiKovacsDisplayedExternal (retain)
open SignatureKaposiKovacsDisplayedScopedEvaluation (Reader)

noncomputable section

private abbrev motiveBinding := ScopeWeakening.motive scope outerBinder
private abbrev motiveProjection := parameter outerDomain outerPoint
private theorem motive_square : motiveProjection.thenMap outerErase = outerShownErase.thenMap motiveBinding.map :=
  opening_square outerDomain outerPoint

private abbrev externalBinding := ScopeWeakening.external outerShownScope outerExternal
private abbrev externalProjection := outerShownArguments.family.projection
private theorem external_square : externalProjection.thenMap outerShownErase = bodyShownErase.thenMap externalBinding.map :=
  (Map.equal_of_apply_eq (retain outerShownScope outerExternal outerShownErase).over).symm

def baseOperandCode : CheckedCode host outerErase (.variable 3) :=
  ⟨A, rfl, plainWitness A.name⟩

def motiveOperandCode : CheckedCode host (scope := outerShownScope) outerShownErase (.variable 5) :=
  baseOperandCode.weaken motiveBinding motiveProjection motive_square

def bodyOperandCode : CheckedCode host (scope := actualBody chosenMethod) bodyShownErase (.variable 5) :=
  motiveOperandCode.weaken externalBinding externalProjection external_square

section Weakening

variable {H : Host.{0}} {old next : Scope.{0}} {P Q : Context.{0}}
  {oldOver : Map P old.total} {nextOver : Map Q next.total} {slot : Nat}
  (code : CheckedCode H oldOver (.variable slot))
  (binding : ScopeWeakening old next) (projection : Map Q P)
  (square : projection.thenMap oldOver = nextOver.thenMap binding.map)

private theorem inherited_nat_predicate
    (flat : ∀ {Z : Context.{0}} (parameter : Map Z P) (value : Map Z Russell.decoded.{0}.total)
      (fits : value.thenMap Russell.decoded.projection = parameter.thenMap (oldOver.thenMap code.code.name)),
        code.witness.apply parameter value fits = (naturals Z).classify)
    {Z : Context.{0}} (parameter : Map Z Q) (value : Map Z Russell.decoded.{0}.total)
    (fits : value.thenMap Russell.decoded.projection =
      parameter.thenMap (nextOver.thenMap (code.weaken binding projection square).code.name)) :
    (code.weaken binding projection square).witness.apply parameter value fits = (naturals Z).classify := by
  let opened := code.weaken binding projection square
  have codeNames : nextOver.thenMap opened.code.name = projection.thenMap (oldOver.thenMap code.code.name) :=
    opened.witness.over.symm.trans (congrArg projection.thenMap code.witness.over)
  have originallyFits : value.thenMap Russell.decoded.projection =
      (parameter.thenMap projection).thenMap (oldOver.thenMap code.code.name) :=
    fits.trans (congrArg parameter.thenMap codeNames)
  have same : PredicateAt.ofWitness opened.witness parameter = PredicateAt.ofWitness code.witness (parameter.thenMap projection) := rfl
  exact (predicate_agreement opened.witness code.witness parameter (parameter.thenMap projection) value value
    same rfl fits originallyFits).trans (flat (parameter.thenMap projection) value originallyFits)

end Weakening

private theorem body_operand_code_flat {Q : Context.{0}} (parameter : Map Q bodyShown)
    (value : Map Q Russell.decoded.{0}.total)
    (fits : value.thenMap Russell.decoded.projection = parameter.thenMap (bodyShownErase.thenMap bodyOperandCode.code.name)) :
    bodyOperandCode.witness.apply parameter value fits = (naturals Q).classify :=
  inherited_nat_predicate motiveOperandCode externalBinding externalProjection external_square
    (fun parameter value fits => inherited_nat_predicate baseOperandCode motiveBinding motiveProjection motive_square
      (plain_witness_values A.name) parameter value fits) parameter value fits

/-- Use exactly the inherited code that will be selected by the actual
outer motive and its external opening. -/
def bodyOperandGeometry : OperandDisplayContext chosenMethod :=
  OperandDisplayContext.ofSelected (outerMethod := chosenMethod) (over := bodyShownErase) bodyOperandCode body_operand_code_flat

theorem body_operand_geometry_code : bodyOperandGeometry.operandStart = bodyOperandCode :=
  OperandDisplayContext.ofSelected_start (outerMethod := chosenMethod) (over := bodyShownErase) bodyOperandCode body_operand_code_flat

private abbrev baseMethodCode := sectionBody.thenMap operandMethodCode

private def baseMethodValue : MemberAt baseMethodCode :=
  SignatureLexical.member sectionBody operandMethodCode (sectionBody.thenMap operandMethod.term.name)
    (fun point => operandMethod.atParameter (sectionBody.apply point))

private def baseMethodCore : CoreRead host scope (.variable 4) :=
  ⟨baseMethodCode, baseMethodValue, rfl⟩

private abbrev bodyMethodLabel : Map bodyShown russellUniverse.{0} := bodyOperandGeometry.operandDisplayedMethod.displayedCode
private abbrev baseMethodLabel : Map base russellUniverse.{0} := bodyShownReflection.thenMap bodyMethodLabel

private def baseMethodDisplay : MemberAt baseMethodLabel :=
  let method := bodyOperandGeometry.operandDisplayedMethod.displayedMember
  SignatureLexical.member bodyShownReflection bodyMethodLabel (bodyShownReflection.thenMap method.term.name)
    (fun point => method.atParameter (bodyShownReflection.apply point))

/-- The method declared in the real earlier slot carries the actual
displayed method section pulled back through the unit reflection. -/
def baseOperandMethod : Reading host outerErase (.variable 4) :=
  readMethodAt baseMethodCore outerErase baseMethodLabel baseMethodDisplay

def motiveOperandMethod : Reading host (current := outerShownScope) outerShownErase (.variable 6) :=
  baseOperandMethod.weakenVariable motiveBinding motiveProjection motive_square

def bodyOperandMethod : Reading host (current := actualBody chosenMethod) bodyShownErase (.variable 6) :=
  motiveOperandMethod.weakenVariable externalBinding externalProjection external_square

private theorem weakened_displayed_code {H : Host.{0}} {old next : Scope.{0}} {P Q : Context.{0}}
    {over : Map P old.total} {nextOver : Map Q next.total} {slot : Nat}
    (method : Reading H over (.variable slot)) (binding : ScopeWeakening old next) (change : Map Q P)
    (square : change.thenMap over = nextOver.thenMap binding.map) :
    (method.weakenVariable binding change square).displayedCode = change.thenMap method.displayedCode := rfl

private theorem label_through_opening {P Q R : Context.{0}}
    (first : Map Q P) (second : Map R Q) (reflection : Map P R)
    (label : Map R russellUniverse.{0}) (original : Map P russellUniverse.{0})
    (middle : Map Q russellUniverse.{0}) (last : Map R russellUniverse.{0})
    (roundtrip : (second.thenMap first).thenMap reflection = Map.identityMap R)
    (read : original = reflection.thenMap label)
    (moved : middle = first.thenMap original) (opened : last = second.thenMap middle) :
    last = label := by
  calc
    last = second.thenMap middle := opened
    _ = second.thenMap (first.thenMap original) := congrArg second.thenMap moved
    _ = second.thenMap (first.thenMap (reflection.thenMap label)) :=
      congrArg (fun name => second.thenMap (first.thenMap name)) read
    _ = ((second.thenMap first).thenMap reflection).thenMap label := rfl
    _ = label := (congrArg (fun opening => opening.thenMap label) roundtrip).trans
      (Map.equal_of_apply_eq fun _ => rfl)

/-- The two unit-opening projections recover the earlier method's
selected displayed code. -/
theorem body_operand_method_selected :
    bodyOperandMethod.displayedCode = bodyMethodLabel :=
  label_through_opening motiveProjection externalProjection bodyShownReflection bodyMethodLabel
    baseOperandMethod.displayedCode motiveOperandMethod.displayedCode bodyOperandMethod.displayedCode
    body_shown_reflection_right
    (read_method_at_label baseMethodCore outerErase baseMethodLabel baseMethodDisplay)
    (weakened_displayed_code baseOperandMethod motiveBinding motiveProjection motive_square)
    (weakened_displayed_code motiveOperandMethod externalBinding externalProjection external_square)

section Reader

variable (reader : Reader host outerErase)

abbrev operandMotiveReader := reader.openMember outerDomain outerPoint
abbrev operandBodyReader := (operandMotiveReader reader).openExternal outerExternal

theorem actual_motive_operand_local (located : reader.environment.locals 3 = some baseOperandCode) :
    (operandMotiveReader reader).environment.locals 5 = some motiveOperandCode := by
  have moved := reader.environment.locals.weaken_lookup motiveBinding motiveProjection motive_square 3
  rw [located] at moved
  exact moved

theorem actual_body_operand_local (located : reader.environment.locals 3 = some baseOperandCode) :
    (operandBodyReader reader).environment.locals 5 = some bodyOperandGeometry.operandStart := by
  have moved := (operandMotiveReader reader).environment.locals.weaken_lookup
    externalBinding externalProjection external_square 5
  rw [actual_motive_operand_local reader located] at moved
  exact moved.trans (congrArg some body_operand_geometry_code.symm)

theorem actual_motive_operand_method (located : reader.members (.variable 4) = some baseOperandMethod) :
    (operandMotiveReader reader).members (.variable 6) = some motiveOperandMethod :=
  inherited_variable outerDomain outerPoint reader.members located

theorem actual_body_operand_method (located : reader.members (.variable 4) = some baseOperandMethod) :
    (operandBodyReader reader).members (.variable 6) = some bodyOperandMethod := by
  change (((operandMotiveReader reader).members (.variable 6)).bind fun reading =>
    reading.recheck externalBinding.map externalProjection external_square (.variable 6)) = _
  rw [actual_motive_operand_method reader located, Option.bind_some]
  exact motiveOperandMethod.recheck_of_exact _ _ _ (motiveOperandMethod.weakened_variable_checks externalBinding)

theorem actual_body_operand_method_no_code :
    (operandBodyReader reader).codes (.variable 6) = none := by
  cases query : (operandBodyReader reader).codes (.variable 6) with
  | none => rfl
  | some code =>
    have impossible : RawTerm.code host (actualBody chosenMethod) (.variable 6) = none := by
      change ((RawTerm.elaborate host (actualBody chosenMethod) (.variable 6)).bind Host.asCode) = none
      rw [(OperandDisplayContext.operandMethodCore chosenMethod).checked]
      rfl
    cases code.checked.symm.trans impossible

end Reader
end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedPositiveCodeExample

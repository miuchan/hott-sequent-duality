import CubicalSignatureKaposiKovacsDisplayedDerivedPositive
import CubicalSignatureKaposiKovacsDisplayedInfinitaryCodes
import CubicalPresheafNatElimination

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedDerivedPositive.Example

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt SectionAt)
open SignatureKaposiKovacsSyntax
open SignatureKaposiKovacsBinding (Fields readback)
open SignatureKaposiKovacsDisplayedDerivedPositive
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe Rules fieldValue)
open SignatureKaposiKovacsDisplayedTelescope (fieldErase fieldPrefix field_commutes)
open SignatureKaposiKovacsDisplayedInfinitaryCodes (abstractWitness abstractWitness_apply)
open SignatureKaposiKovacsDisplayedLocalCodes (CodeWitness CheckedCode Locals)
open SignatureKaposiKovacsDisplayedLocalCompiler (OtherCodes Step compileField evaluatedCode noOtherCodes noCodeIdentities)
open SignatureLexicalTypeClosure (TypeForm Value)
open SignatureLargeFormations (Formed)

noncomputable section

private def parameters : Context.{0} where
  At _ := ULift Unit
  restrict point _ := point
  identity _ := rfl
  compose _ _ _ := rfl
  congruent := by intros; rfl

private def nat : Fibrant.{1,0} parameters :=
  PresheafNat.fibrantNat.reindex ⟨fun _ => (), fun _ _ => rfl⟩

private def natCode : Term parameters russellUniverse.{0} := Term.named nat.classify

private def numeral (value : Nat) : MemberAt natCode.name :=
  cast (congrArg SectionAt (Russell.decodeFibrant_classify nat).symm)
    ⟨Term.named ⟨fun parameter => ⟨parameter, value⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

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

/-- The initial ordinary scope supplies Nat and the previously read
    element seven. The displayed Nat predicate also has small Nat fibres. -/
private def initial : Scope.{0} :=
  ⟨parameters, parameters, Map.identityMap parameters,
    [.core (.member natCode.name (numeral 7)), .core (.code natCode)]⟩

private abbrev startMap : Map parameters initial.total := Map.identityMap parameters
private abbrev code : Term initial.total russellUniverse.{0} := natCode
private def displayOfNat : Map (Russell.decodeFibrant code.name).family.total russellUniverse.{0} :=
  (Russell.decodeFibrant code.name).family.projection.thenMap code.name
private def domainWitness : CodeWitness (startMap.thenMap code.name) :=
  abstractWitness code.name displayOfNat

private def oldLocals : Locals host startMap
  | 1 => some ⟨code, rfl, domainWitness⟩
  | _ => none

private theorem domainRead : RawTerm.code host initial (.variable 1) = some code := rfl
private theorem predicateRead : evaluatedCode noOtherCodes oldLocals domainRead = some domainWitness := rfl

private def first : Step (host := host) (formation code) startMap :=
  ⟨generated startMap code domainWitness, oldLocals.bind (generated startMap code domainWitness) none⟩

theorem first_compiles : compileField noOtherCodes noCodeIdentities oldLocals (recipe code domainRead) = some first := by
  rw [compile_field_exact, predicateRead]
  rfl

private def selectedMember : MemberAt ((sourceProjection code).thenMap code.name) :=
  SignatureLexical.member (sourceProjection code) code.name
    ((sourceProjection code).thenMap (numeral 7).term.name) (fun _ => (numeral 7).atParameter _)

private def ordinaryArg : CheckedArgument host code (.variable 1) where
  lexical := .core (.member ((sourceProjection code).thenMap code.name) selectedMember)
  checked := rfl
  member := selectedMember
  converted := by
    change (host.identity.member selectedMember : Option (MemberAt ((sourceProjection code).thenMap code.name))) = some selectedMember
    exact (host.identity.member_eq_some selectedMember selectedMember).mpr ⟨rfl, rfl⟩

theorem original_argument_checks : checkArgument code host (.variable 1) = some ordinaryArg := argument_replay code ordinaryArg

private theorem argument_code (argument : CheckedArgument host code (.variable 1)) :
    argumentDisplayCode startMap code domainWitness argument = (fieldPrefix first.family).thenMap code.name := by
  rw [argument_display_reads]
  let actual := (erase startMap code domainWitness).thenMap (sourceArgument code argument).name
  have original : (sourceArgument code argument).name.thenMap (Russell.decodeFibrant code.name).family.projection = sourceProjection code :=
    Map.equal_of_apply_eq (fun point => source_argument_at code argument point)
  have atPrefix : actual.thenMap (Russell.decodeFibrant code.name).family.projection = fieldPrefix first.family :=
    (congrArg (erase startMap code domainWitness).thenMap original).trans
      (field_commutes first.family).symm
  exact (abstractWitness_apply code.name displayOfNat (fieldPrefix first.family) actual atPrefix).trans
    (congrArg (fun name => name.thenMap code.name) atPrefix)

private theorem retag_arg {selected : CodeWitness (startMap.thenMap code.name)} (same : selected = domainWitness)
    (comparison : first.family = generated startMap code selected) (argument : CheckedArgument host code (.variable 1)) :
    cast (congrArg (fun (family : Formed (Origin startMap code)) => Map family.total russellUniverse.{0}) comparison.symm)
      (argumentDisplayCode startMap code selected argument) = argumentDisplayCode startMap code domainWitness argument := by
  subst selected
  rfl

private theorem compiled_argument_code (argument : CheckedArgument host code (.variable 1)) :
    compiledArgumentCode startMap code noOtherCodes noCodeIdentities oldLocals domainRead first_compiles argument =
      (fieldPrefix first.family).thenMap code.name := by
  have atom := Option.some.inj ((selected_domain_exact startMap code noOtherCodes noCodeIdentities oldLocals
    domainRead first_compiles).symm.trans predicateRead)
  exact (retag_arg atom (compiled_exact startMap code noOtherCodes noCodeIdentities oldLocals domainRead first_compiles) argument).trans
    (argument_code argument)

/-- Choose the genuine displayed member nine at the argument seven.
    Its membership is established against the inferred predicate. -/
private def witnessNine (argument : CheckedArgument host code (.variable 1)) :
    MemberAt (compiledArgumentCode startMap code noOtherCodes noCodeIdentities oldLocals domainRead first_compiles argument) :=
  (compiled_argument_code argument).symm ▸ SignatureLexical.member (fieldPrefix first.family) code.name
    ((fieldPrefix first.family).thenMap (numeral 9).term.name) (fun _ => (numeral 9).atParameter _)

def derived : CheckedCode host (fieldErase first.family) (application (.variable 1)) :=
  ofCompiled startMap code noOtherCodes noCodeIdentities oldLocals domainRead first_compiles ordinaryArg (witnessNine ordinaryArg)

theorem application_runs : runCompiled startMap code noOtherCodes noCodeIdentities oldLocals domainRead first_compiles
    (fun selected => some (witnessNine selected)) = some derived :=
  run_compiled_replay startMap code noOtherCodes noCodeIdentities oldLocals domainRead first_compiles ordinaryArg _ _ rfl

def secondSource : RawType := .decode (application (.variable 1))

theorem actual_second_type : RawType.elaborate host (boundScope code) secondSource = some (.decoded derived.code) :=
  (RawType.elaborate_iff host).mpr (.decode derived.checked)

private structure Query where
  scope : Scope.{0}
  record : Context.{0}
  over : Map record scope.total
  term : RawTerm

private def selectedQuery : Query := ⟨boundScope code, first.family.total, fieldErase first.family, application (.variable 1)⟩
private def CodeAt (query : Query) := CheckedCode host query.over query.term

private def nextCodes : OtherCodes host := by
  classical
  exact fun {scope record over} _ term =>
    if same : selectedQuery = ⟨scope, record, over, term⟩ then some (cast (congrArg CodeAt same) derived) else none

private theorem next_read : nextCodes first.locals (application (.variable 1)) = some derived := by
  classical
  change (if same : selectedQuery = selectedQuery then some (cast (congrArg CodeAt same) derived) else none) = _
  rw [dite_eq_left rfl]
  rfl

/-- The following declaration compiles from the generated application
    predicate rather than from a supplied comparison between type codes. -/
theorem second_compiles : (compileField nextCodes noCodeIdentities first.locals
    (Recipe.decoded derived.checked)).isSome := by
  change ((SignatureKaposiKovacsDisplayedLocalCompiler.decoded nextCodes first.locals derived.checked
    (fieldValue (.decoded derived.code) (fieldErase first.family))).map
      (fun family => (⟨family, first.locals.bind family none⟩ : Step (host := host) (.decoded derived.code) (fieldErase first.family)))).isSome = true
  simp only [SignatureKaposiKovacsDisplayedLocalCompiler.decoded_isSome, Option.isSome_map]
  change (nextCodes first.locals (application (.variable 1))).isSome = true
  rw [next_read]
  rfl

def program : RawSignature := [.positiveProduct (.variable 1) .typeUniverse, secondSource]

private def checkedFields : Fields host initial program :=
  .extend (formation code) (recipe code domainRead).derives
    (.extend (.decoded derived.code) (.decode derived.checked) (.empty _))

private theorem source_readback {scope : Scope.{0}} {written : RawSignature} (fields : Fields host scope written) :
    readback host scope written = some fields := by
  induction fields with
  | empty => rfl
  | extend formation checked tail ih =>
    rw [readback]
    split
    · rename_i rejected
      rw [(RawType.elaborate_iff host).mpr checked] at rejected
      contradiction
    · rename_i selected found
      have same := Option.some.inj (found.symm.trans ((RawType.elaborate_iff host).mpr checked))
      subst selected
      rw [ih]
      rfl

set_option backward.isDefEq.respectTransparency false in
/-- Run both the native checker and the displayed compiler on the two
    original declarations, using the application result for the second. -/
theorem program_compiles :
    ∃ compiled, SignatureKaposiKovacsDisplayedLocalCompiler.compile nextCodes noCodeIdentities oldLocals program = some compiled ∧
      checkSignature host initial program = some compiled.1.finish := by
  let following := compileField nextCodes noCodeIdentities first.locals (Recipe.decoded derived.checked)
  have ran : following = some (following.get second_compiles) := (Option.some_get second_compiles).symm
  have firstExact : compileField nextCodes noCodeIdentities oldLocals (recipe code domainRead) = some first := by
    rw [compile_field_exact]
    rfl
  have display : ∃ output, SignatureKaposiKovacsDisplayedLocalCompiler.compileFields nextCodes noCodeIdentities checkedFields oldLocals =
      some output := by
    simp only [checkedFields, program, SignatureKaposiKovacsDisplayedLocalCompiler.compileFields,
      Recipe.ofDerives_replay (recipe code domainRead), firstExact,
      Recipe.ofDerives_replay (Recipe.decoded derived.checked), Option.bind_eq_bind, Option.bind_some]
    rw [show compileField nextCodes noCodeIdentities first.locals (Recipe.decoded derived.checked) = following from rfl, ran]
    exact ⟨_, rfl⟩
  obtain ⟨output, accepted⟩ := display
  refine ⟨⟨checkedFields, output⟩, ?_, checkedFields.checks⟩
  unfold SignatureKaposiKovacsDisplayedLocalCompiler.compile
  rw [source_readback checkedFields]
  change (SignatureKaposiKovacsDisplayedLocalCompiler.compileFields nextCodes noCodeIdentities checkedFields oldLocals).map _ = _
  rw [accepted]
  rfl

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedDerivedPositive.Example

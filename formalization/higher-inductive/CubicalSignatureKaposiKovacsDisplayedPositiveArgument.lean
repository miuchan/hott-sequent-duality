import CubicalSignatureKaposiKovacsDisplayedDerivedMember
import CubicalSignatureKaposiKovacsDisplayedDerivedPositive

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPositiveArgument

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureKaposiKovacsSyntax
open SignatureKaposiKovacsDisplayedTelescope
open SignatureKaposiKovacsDisplayedLocalCodes
open SignatureKaposiKovacsDisplayedLocalCompiler (OtherCodes CodeIdentities Step evaluatedCode compileField)
open SignatureKaposiKovacsDisplayedUniverse (readPredicateArgument readPredicateArgument_injective)
open SignatureKaposiKovacsDisplayedRules (predicateCodeFor)
open SignatureLargeApplication (Over weakenTerm)
open SignatureLargeFormations (Formed)
open SignatureLexicalTypeClosure (TypeAt TypeForm Value)


universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
  {index : Nat} (domain : CheckedCode host over (.variable index))

abbrev pointType := SignatureKaposiKovacsDisplayedDerivedMember.formation domain
abbrev pointNative := SignatureKaposiKovacsDisplayedDerivedMember.fieldScope domain
abbrev pointDisplay := SignatureKaposiKovacsDisplayedDerivedMember.fieldFamily domain
abbrev pointErase := SignatureKaposiKovacsDisplayedDerivedMember.fieldOver domain
abbrev fieldDomain := SignatureKaposiKovacsDisplayedDerivedMember.weakenedDomain domain
abbrev functionType := SignatureKaposiKovacsDisplayedDerivedPositive.formation (fieldDomain domain).code
abbrev functionNative := SignatureKaposiKovacsDisplayedDerivedPositive.boundScope (fieldDomain domain).code
abbrev functionDisplay := SignatureKaposiKovacsDisplayedDerivedPositive.generated (pointErase domain) (fieldDomain domain).code (fieldDomain domain).witness
abbrev functionErase := fieldErase (functionDisplay domain)
abbrev functionProjection := SignatureKaposiKovacsDisplayedDerivedPositive.sourceProjection (fieldDomain domain).code

private abbrev projection :=
  (functionProjection domain).thenMap (baseProjection (pointType domain))

private abbrev pointTerm := Value.boundTerm (TypeAt.here (pointType domain))

private abbrev readTerm := weakenTerm (functionProjection domain) (pointTerm domain)

private theorem read_over :
    Over (Russell.decodeFibrant domain.code.name).family.projection (projection domain) (readTerm domain) :=
  fun point => Value.boundTerm_over (TypeAt.here (pointType domain)) ((functionProjection domain).apply point)

private def originalMember : MemberAt ((projection domain).thenMap domain.code.name) :=
  SignatureLexical.member (projection domain) domain.code.name (readTerm domain).name (read_over domain)

private theorem code_alignment :
    (projection domain).thenMap domain.code.name =
      (functionProjection domain).thenMap (fieldDomain domain).code.name :=
  congrArg (functionProjection domain).thenMap (SignatureKaposiKovacsDisplayedDerivedMember.weakenedDomain_name domain).symm

private def actualMember : MemberAt ((functionProjection domain).thenMap (fieldDomain domain).code.name) :=
  (code_alignment domain) ▸ originalMember domain

variable (reflexive : ∀ code : Map (functionNative domain).total russellUniverse.{u}, host.identity.converts code code)

private def lexicalPoint : Value (functionNative domain).total :=
  Value.weaken (functionProjection domain) (Value.boundVariable (TypeAt.here (pointType domain)))

private theorem lexical_point_reads :
    RawTerm.elaborate host (functionNative domain) (.variable 1) = some (lexicalPoint domain) := rfl

/-- The actual earlier member is read from the native scope at index 1.
The only conversion needed is reflexivity at its weakened declared code. -/
def argument : SignatureKaposiKovacsDisplayedDerivedPositive.CheckedArgument host (fieldDomain domain).code (.variable 1) where
  lexical := lexicalPoint domain
  checked := lexical_point_reads domain
  member := actualMember domain
  converted := by
    change host.identity.member (originalMember domain) = some (actualMember domain)
    exact (host.identity.member_eq_some _ _).mpr
      ⟨(code_alignment domain) ▸ reflexive _, rfl⟩

theorem argument_checks :
    SignatureKaposiKovacsDisplayedDerivedPositive.checkArgument (fieldDomain domain).code host (.variable 1) = some (argument domain reflexive) :=
  SignatureKaposiKovacsDisplayedDerivedPositive.argument_replay _ _

private theorem decodedMap_universal {Γ Δ : Context.{u}} (change : Map Δ Γ) (code : Map Γ russellUniverse.{u}) :
    (SignatureLexical.decodedMap change code).value.thenMap (Russell.decoded.reindexFamilyMap code).value =
      (Russell.decoded.reindexFamilyMap (change.thenMap code)).value := by
  apply Map.equal_of_apply_eq
  intro d member
  have agree : (Russell.decodeFibrant code).family.reindex change =
      (Russell.decodeFibrant (change.thenMap code)).family :=
    congrArg Fibrant.family ((⟨Russell.decoded, Russell.decodedKan⟩ : Fibrant.{u+1,u} russellUniverse.{u}).reindex_compose code change)
  exact Sigma.ext (congrArg code.apply ((SignatureLexical.decodedMap change code).over member))
    ((Russell.decodeFibrant code).family.realizedMap_value change agree member)

private theorem castMember_universal {Γ : Context.{u}} {first next : Map Γ russellUniverse.{u}}
    (same : first = next) (member : MemberAt first) :
    (show MemberAt next from same ▸ member).term.name.thenMap (Russell.decoded.reindexFamilyMap next).value =
      member.term.name.thenMap (Russell.decoded.reindexFamilyMap first).value := by
  cases same
  rfl

private theorem lexical_universal_read :
    (SignatureKaposiKovacsDisplayedDerivedPositive.sourceArgument (fieldDomain domain).code (argument domain reflexive)).name.thenMap
      (Russell.decoded.reindexFamilyMap (fieldDomain domain).code.name).value =
    (functionProjection domain).thenMap
      ((pointTerm domain).name.thenMap (Russell.decoded.reindexFamilyMap domain.code.name).value) := by
  have first := congrArg (actualMember domain).term.name.thenMap
    (decodedMap_universal (functionProjection domain) (fieldDomain domain).code.name)
  have middle := castMember_universal (code_alignment domain) (originalMember domain)
  have last := congrArg (originalMember domain).term.name.thenMap (decodedMap_universal (projection domain) domain.code.name)
  have reads : (originalMember domain).term.name.thenMap (SignatureLexical.decodedMap (projection domain) domain.code.name).value =
      (readTerm domain).name :=
    Map.equal_of_apply_eq fun point => SignatureLexical.member_reads (projection domain) domain.code.name
      (readTerm domain).name (read_over domain) point
  exact first.trans (middle.trans (last.symm.trans
    (congrArg (fun value => value.thenMap (Russell.decoded.reindexFamilyMap domain.code.name).value) reads)))

private theorem point_display_read :
    (pointErase domain).thenMap ((pointTerm domain).name.thenMap (Russell.decoded.reindexFamilyMap domain.code.name).value) =
      (pointDisplay domain).projection.thenMap (memberValue over domain.code) := rfl

private theorem displayed_universal_read :
    (((functionErase domain).thenMap (SignatureKaposiKovacsDisplayedDerivedPositive.sourceArgument (fieldDomain domain).code (argument domain reflexive)).name).thenMap
      (Russell.decoded.reindexFamilyMap (fieldDomain domain).code.name).value) =
    ((fieldPrefix (functionDisplay domain)).thenMap (pointDisplay domain).projection).thenMap (memberValue over domain.code) := by
  exact (congrArg (functionErase domain).thenMap (lexical_universal_read domain reflexive)).trans
    ((congrArg (fun value => value.thenMap ((pointTerm domain).name.thenMap (Russell.decoded.reindexFamilyMap domain.code.name).value))
      (field_commutes (functionDisplay domain)).symm).trans
      (congrArg (fieldPrefix (functionDisplay domain)).thenMap (point_display_read domain)))

/-- The desired predicate of the positive application is the pulled
back code of the actual earlier displayed member. This follows by
comparing the decoded member and the chosen universe predicate. -/
theorem argument_display_code :
    SignatureKaposiKovacsDisplayedDerivedPositive.argumentDisplayCode (pointErase domain) (fieldDomain domain).code (fieldDomain domain).witness (argument domain reflexive) =
      ((fieldPrefix (functionDisplay domain)).thenMap (pointDisplay domain).projection).thenMap
        (SignatureKaposiKovacsDisplayedDerivedMember.originalFieldCode domain) := by
  rw [SignatureKaposiKovacsDisplayedDerivedPositive.argument_display_reads]
  apply Map.equal_of_apply_eq
  intro d point
  let old := domain.witness
  let new := (fieldDomain domain).witness
  apply congrArg (predicateCodeFor old.code).apply
  apply readPredicateArgument_injective old.code
  · rfl
  · exact (congrArg (fun map => map.apply point) (new.argument_reads _ _ _)).trans
      ((congrArg (fun map => map.apply point) (displayed_universal_read domain reflexive)).trans
        (congrArg (fun map => map.apply (((fieldPrefix (functionDisplay domain)).thenMap (pointDisplay domain).projection).apply point))
          (old.argument_reads (memberParameter over domain.code) (memberValue over domain.code)
            (memberValue_over over domain.code))).symm)

def member : MemberAt
    (SignatureKaposiKovacsDisplayedDerivedPositive.argumentDisplayCode (pointErase domain) (fieldDomain domain).code (fieldDomain domain).witness (argument domain reflexive)) :=
  (argument_display_code domain reflexive).symm ▸
    SignatureLexical.member ((fieldPrefix (functionDisplay domain)).thenMap (pointDisplay domain).projection)
      (SignatureKaposiKovacsDisplayedDerivedMember.originalFieldCode domain)
      (fieldPrefix (functionDisplay domain)) (fun _ => rfl)

section Compiled

variable (other : OtherCodes host) (identities : CodeIdentities host) (locals : Locals host over)
  (selected : locals index = some domain)

abbrev pointStep := SignatureKaposiKovacsDisplayedDerivedMember.canonicalStep domain locals

abbrev functionRecipe := SignatureKaposiKovacsDisplayedDerivedPositive.recipe
  (fieldDomain domain).code (fieldDomain domain).checked

abbrev functionStep : Step (host := host) (functionType domain) (pointErase domain) :=
  ⟨functionDisplay domain, (pointStep domain locals).locals.bind (functionDisplay domain) none⟩

theorem selected_predicate (selected : locals index = some domain) :
    evaluatedCode other (pointStep domain locals).locals (fieldDomain domain).checked = some (fieldDomain domain).witness := by
  unfold evaluatedCode
  rw [SignatureKaposiKovacsDisplayedLocalCompiler.select_variable,
    SignatureKaposiKovacsDisplayedDerivedMember.weakenedDomain_lookup domain locals selected]
  rfl

theorem function_compiles (selected : locals index = some domain) :
    compileField other identities (pointStep domain locals).locals (functionRecipe domain) = some (functionStep domain locals) := by
  rw [functionRecipe, SignatureKaposiKovacsDisplayedDerivedPositive.compile_field_exact,
    selected_predicate domain other locals selected]
  rfl

private theorem argument_retag {chosen : CodeWitness ((pointErase domain).thenMap (fieldDomain domain).code.name)}
    (same : chosen = (fieldDomain domain).witness)
    (comparison : functionDisplay domain = SignatureKaposiKovacsDisplayedDerivedPositive.generated
      (pointErase domain) (fieldDomain domain).code chosen) :
    cast (congrArg
      (fun (family : Formed (SignatureKaposiKovacsDisplayedDerivedPositive.Origin (pointErase domain) (fieldDomain domain).code)) =>
        Map family.total russellUniverse.{u}) comparison.symm)
      (SignatureKaposiKovacsDisplayedDerivedPositive.argumentDisplayCode
        (pointErase domain) (fieldDomain domain).code chosen (argument domain reflexive)) =
      SignatureKaposiKovacsDisplayedDerivedPositive.argumentDisplayCode
        (pointErase domain) (fieldDomain domain).code (fieldDomain domain).witness (argument domain reflexive) := by
  subst chosen
  rfl

theorem compiled_argument_code :
    SignatureKaposiKovacsDisplayedDerivedPositive.compiledArgumentCode (pointErase domain) (fieldDomain domain).code
      other identities (pointStep domain locals).locals (fieldDomain domain).checked
      (function_compiles domain other identities locals selected) (argument domain reflexive) =
    ((fieldPrefix (functionDisplay domain)).thenMap (pointDisplay domain).projection).thenMap
      (SignatureKaposiKovacsDisplayedDerivedMember.originalFieldCode domain) := by
  let accepted := function_compiles domain other identities locals selected
  have exactRead := SignatureKaposiKovacsDisplayedDerivedPositive.selected_domain_exact
    (pointErase domain) (fieldDomain domain).code other identities (pointStep domain locals).locals
    (fieldDomain domain).checked accepted
  have same := Option.some.inj (exactRead.symm.trans (selected_predicate domain other locals selected))
  exact (argument_retag domain reflexive same
    (SignatureKaposiKovacsDisplayedDerivedPositive.compiled_exact (pointErase domain) (fieldDomain domain).code
      other identities (pointStep domain locals).locals (fieldDomain domain).checked accepted)).trans
      (argument_display_code domain reflexive)

/-- Construct the displayed argument directly from the previous field
in the context and predicate selected by actual compilation. -/
def compiledMember :
    MemberAt (SignatureKaposiKovacsDisplayedDerivedPositive.compiledArgumentCode
      (pointErase domain) (fieldDomain domain).code other identities (pointStep domain locals).locals
      (fieldDomain domain).checked (function_compiles domain other identities locals selected) (argument domain reflexive)) :=
  (compiled_argument_code domain reflexive other identities locals selected).symm ▸
    SignatureLexical.member ((fieldPrefix (functionDisplay domain)).thenMap (pointDisplay domain).projection)
      (SignatureKaposiKovacsDisplayedDerivedMember.originalFieldCode domain)
      (fieldPrefix (functionDisplay domain)) (fun _ => rfl)

/-- Use the actual preceding member and function declarations to
compute a code suitable for decoding in the next declaration. -/
def result :
    CheckedCode host (functionErase domain) (.positiveApply (.variable 0) (.variable 1)) :=
  SignatureKaposiKovacsDisplayedDerivedPositive.ofCompiled (pointErase domain) (fieldDomain domain).code
    other identities (pointStep domain locals).locals (fieldDomain domain).checked
    (function_compiles domain other identities locals selected) (argument domain reflexive)
    (compiledMember domain reflexive other identities locals selected)

theorem afterPoint (selected : locals index = some domain) {actualPoint : Step (host := host) (pointType domain) over}
    (acceptedPoint : compileField other identities locals
      (SignatureKaposiKovacsDisplayedProductRecursion.Recipe.ofDerives (.decode domain.checked)) = some actualPoint) :
    actualPoint = pointStep domain locals :=
  Option.some.inj (acceptedPoint.symm.trans
    (SignatureKaposiKovacsDisplayedDerivedMember.compileField_expected domain other identities locals selected))

/-- The native constructor and application results live in the record
returned by the two actual compiler successes, even if their step
records were selected independently. -/
def ofAccepted {actualPoint : Step (host := host) (pointType domain) over}
    (acceptedPoint : compileField other identities locals
      (SignatureKaposiKovacsDisplayedProductRecursion.Recipe.ofDerives (.decode domain.checked)) = some actualPoint)
    {actualFunction : Step (host := host) (functionType domain) (fieldErase actualPoint.family)}
    (acceptedFunction : compileField other identities actualPoint.locals (functionRecipe domain) = some actualFunction) :
    CheckedCode host (fieldErase actualFunction.family) (.positiveApply (.variable 0) (.variable 1)) := by
  cases afterPoint domain other identities locals selected acceptedPoint
  have exactFunction := Option.some.inj (acceptedFunction.symm.trans (function_compiles domain other identities locals selected))
  subst actualFunction
  exact result domain reflexive other identities locals selected

end Compiled

end

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPositiveArgument

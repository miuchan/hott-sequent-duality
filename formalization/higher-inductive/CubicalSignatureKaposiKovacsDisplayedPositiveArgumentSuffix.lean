import CubicalSignatureKaposiKovacsDisplayedPositiveArgument
import CubicalSignatureKaposiKovacsDisplayedOlderApplication

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPositiveArgument

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureKaposiKovacsSyntax
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedTelescope
open SignatureKaposiKovacsDisplayedLocalCodes
open SignatureKaposiKovacsDisplayedLocalCompiler (OtherCodes CodeIdentities Step evaluatedCode compileField)
open SignatureKaposiKovacsDisplayedUniverse (readPredicateArgument readPredicateArgument_injective)
open SignatureKaposiKovacsDisplayedRules (predicateCodeFor)
open SignatureKaposiKovacsDisplayedOlderApplication (carryTerm carry_term_name carries_bound)
open SignatureLargeApplication (Over)
open SignatureLargeFormations (Formed)
open SignatureLexicalTypeClosure (TypeAt TypeForm Value)

universe u

noncomputable section

namespace Suffix

variable {host : Host.{u}}

private theorem carry_code {scope : Scope.{u}} {rest : RawSignature} (fields : Fields host scope rest)
    {index : Nat} {code : Term scope.total russellUniverse.{u}}
    (found : RawTerm.code host scope (.variable index) = some code) :
    ∃ selected, RawTerm.code host fields.finish (.variable (index + rest.length)) = some selected ∧
      selected.name = (basePrefix fields).thenMap code.name := by
  induction fields generalizing index with
  | empty => exact ⟨code, found, rfl⟩
  | @extend scope raw rest formation checked fields ih =>
    obtain ⟨next, nextRead, nextName⟩ := (ScopeWeakening.bind scope formation).variable_code found
    obtain ⟨selected, selectedRead, selectedName⟩ := ih nextRead
    have shifted : index + 1 + rest.length = index + (raw :: rest).length := by
      simp only [List.length_cons, Nat.add_assoc, Nat.add_comm 1 rest.length]
    change RawTerm.code host fields.finish (.variable (index + 1 + rest.length)) = some selected at selectedRead
    rw [shifted] at selectedRead
    exact ⟨selected, selectedRead, selectedName.trans (congrArg (basePrefix fields).thenMap nextName)⟩

variable {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
  {index : Nat} (domain : CheckedCode host over (.variable index))
  {rest : RawSignature} {fields : Fields host (pointNative domain) rest}
  (display : DisplayedFields fields (pointErase domain))

/-- Weaken the code of the earlier point through the actual suffix.
The source reader checks its shifted slot and the predicate retains
the chosen original universe witness. -/
def domainAtEnd : CheckedCode host display.total.erase (.variable (index+1+rest.length)) :=
  let selected := carry_code fields (fieldDomain domain).checked
  let code := Classical.choose selected
  let codeRead := (Classical.choose_spec selected).1
  let codeName := (Classical.choose_spec selected).2
  let old := (fieldDomain domain).witness.reindex display.total.previous
  ⟨code, codeRead, ⟨old.context, old.code, old.predicate, old.over.trans
    ((congrArg (fun map => map.thenMap (fieldDomain domain).code.name) display.prefix_commutes).trans
      (congrArg display.total.erase.thenMap codeName).symm)⟩⟩

theorem domain_name :
    (domainAtEnd domain display).code.name =
      (basePrefix fields).thenMap ((baseProjection (pointType domain)).thenMap domain.code.name) :=
  (Classical.choose_spec (carry_code fields (fieldDomain domain).checked)).2.trans
    (congrArg (basePrefix fields).thenMap (SignatureKaposiKovacsDisplayedDerivedMember.weakenedDomain_name domain))

abbrev nativeFn := SignatureKaposiKovacsDisplayedDerivedPositive.boundScope (domainAtEnd domain display).code
abbrev displayFn := SignatureKaposiKovacsDisplayedDerivedPositive.generated display.total.erase
  (domainAtEnd domain display).code (domainAtEnd domain display).witness
abbrev eraseFn := fieldErase (displayFn domain display)
abbrev projectFn := SignatureKaposiKovacsDisplayedDerivedPositive.sourceProjection (domainAtEnd domain display).code

private def fnField : Fields host fields.finish
    [.positiveProduct (.variable (index+1+rest.length)) .typeUniverse] :=
  .extend _ (SignatureKaposiKovacsDisplayedDerivedPositive.recipe (domainAtEnd domain display).code
    (domainAtEnd domain display).checked).derives (.empty _)

private abbrev projection :=
  ((projectFn domain display).thenMap (basePrefix fields)).thenMap (baseProjection (pointType domain))

private abbrev earlierTerm := Value.boundTerm (TypeAt.here (pointType domain))

private def readTerm : Term (nativeFn domain display).total (Russell.decodeFibrant domain.code.name).family.total :=
  carryTerm (fnField domain display) (carryTerm fields (earlierTerm domain))

private theorem read_name :
    (readTerm domain display).name =
      ((projectFn domain display).thenMap (basePrefix fields)).thenMap (earlierTerm domain).name :=
  (carry_term_name (fnField domain display) _).trans
    (congrArg (projectFn domain display).thenMap (carry_term_name fields _))

private theorem read_over :
    Over (Russell.decodeFibrant domain.code.name).family.projection (projection domain display) (readTerm domain display) :=
  by
    intro d point
    show (Russell.decodeFibrant domain.code.name).family.projection.apply ((readTerm domain display).name.apply point) =
      (projection domain display).apply point
    rw [read_name]
    exact Value.boundTerm_over (TypeAt.here (pointType domain))
      ((basePrefix fields).apply ((projectFn domain display).apply point))

private def lexicalPoint : Value (nativeFn domain display).total :=
  .bound ⟨scope.total, pointType domain, projection domain display⟩ (readTerm domain display) (read_over domain display)

private theorem lexical_point_reads :
    RawTerm.elaborate host (nativeFn domain display) (.variable (rest.length+1)) = some (lexicalPoint domain display) := by
  have selected := carries_bound fields (pointType domain) (baseProjection (pointType domain))
    (earlierTerm domain) (Value.boundTerm_over (TypeAt.here (pointType domain))) (index := 0) rfl
  simp only [Nat.zero_add] at selected
  exact carries_bound (fnField domain display) (pointType domain)
    ((basePrefix fields).thenMap (baseProjection (pointType domain))) (carryTerm fields (earlierTerm domain))
    (SignatureKaposiKovacsDisplayedOlderApplication.carry_over fields (Value.boundTerm_over (TypeAt.here (pointType domain)))) selected

private def originalMember : MemberAt ((projection domain display).thenMap domain.code.name) :=
  SignatureLexical.member (projection domain display) domain.code.name (readTerm domain display).name (read_over domain display)

private theorem code_alignment :
    (projection domain display).thenMap domain.code.name =
      (projectFn domain display).thenMap (domainAtEnd domain display).code.name :=
  congrArg (projectFn domain display).thenMap (domain_name domain display).symm

private def actualMember : MemberAt ((projectFn domain display).thenMap (domainAtEnd domain display).code.name) :=
  (code_alignment domain display) ▸ originalMember domain display

variable (reflexive : ∀ code : Map (nativeFn domain display).total russellUniverse.{u}, host.identity.converts code code)

/-- The argument selected after the suffix is read by the original
checker at its computed de Bruijn index, with reflexive conversion. -/
def argument :
    SignatureKaposiKovacsDisplayedDerivedPositive.CheckedArgument host (domainAtEnd domain display).code
      (.variable (rest.length+1)) where
  lexical := lexicalPoint domain display
  checked := lexical_point_reads domain display
  member := actualMember domain display
  converted := by
    change host.identity.member (originalMember domain display) = some (actualMember domain display)
    exact (host.identity.member_eq_some _ _).mpr
      ⟨(code_alignment domain display) ▸ reflexive _, rfl⟩

theorem argument_checks :
    SignatureKaposiKovacsDisplayedDerivedPositive.checkArgument (domainAtEnd domain display).code host (.variable (rest.length+1)) =
      some (argument domain display reflexive) :=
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
    (SignatureKaposiKovacsDisplayedDerivedPositive.sourceArgument (domainAtEnd domain display).code
      (argument domain display reflexive)).name.thenMap
      (Russell.decoded.reindexFamilyMap (domainAtEnd domain display).code.name).value =
    ((projectFn domain display).thenMap (basePrefix fields)).thenMap
      ((earlierTerm domain).name.thenMap (Russell.decoded.reindexFamilyMap domain.code.name).value) := by
  have first := congrArg (actualMember domain display).term.name.thenMap
    (decodedMap_universal (projectFn domain display) (domainAtEnd domain display).code.name)
  have middle := castMember_universal (code_alignment domain display) (originalMember domain display)
  have last := congrArg (originalMember domain display).term.name.thenMap
    (decodedMap_universal (projection domain display) domain.code.name)
  have reads : (originalMember domain display).term.name.thenMap
      (SignatureLexical.decodedMap (projection domain display) domain.code.name).value =
      (readTerm domain display).name :=
    Map.equal_of_apply_eq fun point => SignatureLexical.member_reads (projection domain display) domain.code.name
      (readTerm domain display).name (read_over domain display) point
  exact first.trans (middle.trans (last.symm.trans
    (congrArg (fun value => value.thenMap (Russell.decoded.reindexFamilyMap domain.code.name).value)
      (reads.trans (read_name domain display)))))

abbrev toPoint := (fieldPrefix (displayFn domain display)).thenMap display.total.previous

private theorem point_display_read :
    (pointErase domain).thenMap ((earlierTerm domain).name.thenMap (Russell.decoded.reindexFamilyMap domain.code.name).value) =
      (pointDisplay domain).projection.thenMap (memberValue over domain.code) := rfl

private theorem displayed_universal_read :
    (((eraseFn domain display).thenMap
      (SignatureKaposiKovacsDisplayedDerivedPositive.sourceArgument (domainAtEnd domain display).code
      (argument domain display reflexive)).name).thenMap
      (Russell.decoded.reindexFamilyMap (domainAtEnd domain display).code.name).value) =
    ((toPoint domain display).thenMap (pointDisplay domain).projection).thenMap (memberValue over domain.code) := by
  let original := (earlierTerm domain).name.thenMap (Russell.decoded.reindexFamilyMap domain.code.name).value
  exact (congrArg (eraseFn domain display).thenMap (lexical_universal_read domain display reflexive)).trans
    ((congrArg (fun map => (map.thenMap (basePrefix fields)).thenMap original)
      (field_commutes (displayFn domain display)).symm).trans
      ((congrArg (fun map => ((fieldPrefix (displayFn domain display)).thenMap map).thenMap original)
        display.prefix_commutes.symm).trans
        (congrArg (toPoint domain display).thenMap (point_display_read domain))))

/-- Intervening checked declarations contribute only their actual
projection: the inferred predicate is still the code of the earlier
point field, pulled to the application site. -/
theorem argument_display_code :
    SignatureKaposiKovacsDisplayedDerivedPositive.argumentDisplayCode display.total.erase
      (domainAtEnd domain display).code (domainAtEnd domain display).witness (argument domain display reflexive) =
    ((toPoint domain display).thenMap (pointDisplay domain).projection).thenMap
      (SignatureKaposiKovacsDisplayedDerivedMember.originalFieldCode domain) := by
  rw [SignatureKaposiKovacsDisplayedDerivedPositive.argument_display_reads]
  apply Map.equal_of_apply_eq
  intro d point
  let old := domain.witness
  let new := (domainAtEnd domain display).witness
  apply congrArg (predicateCodeFor old.code).apply
  apply readPredicateArgument_injective old.code
  · rfl
  · exact (congrArg (fun map => map.apply point) (new.argument_reads _ _ _)).trans
      ((congrArg (fun map => map.apply point) (displayed_universal_read domain display reflexive)).trans
        (congrArg (fun map => map.apply (((toPoint domain display).thenMap (pointDisplay domain).projection).apply point))
          (old.argument_reads (memberParameter over domain.code) (memberValue over domain.code)
            (memberValue_over over domain.code))).symm)

def member :
    MemberAt (SignatureKaposiKovacsDisplayedDerivedPositive.argumentDisplayCode display.total.erase
      (domainAtEnd domain display).code (domainAtEnd domain display).witness (argument domain display reflexive)) :=
  (argument_display_code domain display reflexive).symm ▸
    SignatureLexical.member ((toPoint domain display).thenMap (pointDisplay domain).projection)
      (SignatureKaposiKovacsDisplayedDerivedMember.originalFieldCode domain)
      (toPoint domain display) (fun _ => rfl)

/-- The displayed code of the written application using the shifted
argument is computed from the retained declaration, in the actual
new positive field context. -/
def result :
    CheckedCode host (eraseFn domain display) (.positiveApply (.variable 0) (.variable (rest.length+1))) :=
  SignatureKaposiKovacsDisplayedDerivedPositive.checkedCode display.total.erase
    (domainAtEnd domain display).code (domainAtEnd domain display).witness (argument domain display reflexive)
    (member domain display reflexive)

end Suffix
end

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedPositiveArgument

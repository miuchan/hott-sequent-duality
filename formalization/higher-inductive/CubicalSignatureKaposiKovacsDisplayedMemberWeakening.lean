import CubicalSignatureKaposiKovacsDisplayedRecursiveIdentity
import CubicalSignatureKaposiKovacsDisplayedCodeWeakening

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedDecodedSpine

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureLexicalTypeClosure (Value)

universe u

noncomputable section

private theorem decoded_value {A B : Context.{u}} (change : Map B A) (code : Map A russellUniverse.{u})
    {d : Nat} (element : (Russell.decodeFibrant (change.thenMap code)).family.total.At d) :
    HEq (((SignatureLexical.decodedMap change code).value.apply element).2) element.2 :=
  let same := congrArg Fibrant.family ((⟨Russell.decoded, Russell.decodedKan⟩ : Fibrant.{u+1,u} _).reindex_compose code change)
  (Russell.decodeFibrant code).family.realizedMap_value change same element

private theorem decoded_compose {A B C : Context.{u}} (change : Map B A) (next : Map C B)
    (code : Map A russellUniverse.{u}) :
    (SignatureLexical.decodedMap (next.thenMap change) code).value =
      (SignatureLexical.decodedMap next (change.thenMap code)).value.thenMap (SignatureLexical.decodedMap change code).value := by
  apply Map.equal_of_apply_eq
  intro d element
  let first := SignatureLexical.decodedMap (next.thenMap change) code
  let second := SignatureLexical.decodedMap next (change.thenMap code)
  let third := SignatureLexical.decodedMap change code
  exact Sigma.ext ((first.over element).trans
    (((third.over (second.value.apply element)).trans (congrArg change.apply (second.over element))).symm))
    ((decoded_value (next.thenMap change) code element).trans
      (((decoded_value change code (second.value.apply element)).trans (decoded_value next (change.thenMap code) element)).symm))

namespace Reading

variable {host : Host.{u}} {current next : Scope.{u}} {P Q : Context.{u}} {erase : Map P current.total}
  {nextErase : Map Q next.total} {source written : RawTerm}
  (reading : Reading host erase source) (nativeChange : Map next.total current.total)
  (displayedChange : Map Q P) (square : displayedChange.thenMap erase = nextErase.thenMap nativeChange)

/-- Keep the selected displayed member under the actual two scope
projections. The source is rechecked in the new native context. -/
def weaken (checked : RawTerm.elaborate host next written = some (Value.weaken nativeChange reading.lexical)) :
    Reading host nextErase written where
  origin := reading.origin
  code := reading.code
  change := nativeChange.thenMap reading.change
  term := SignatureLargeApplication.weakenTerm nativeChange reading.term
  atChange := fun entry => reading.atChange (nativeChange.apply entry)
  native := by
    cases representation : reading.native with
    | bound old =>
      refine .bound ?_
      simp only [Reading.lexical, representation, Native.lexical, Value.weaken,
        SignatureLexicalTypeClosure.TypeAt.weaken] at checked
      exact checked
    | core member old same =>
      let weakened := SignatureLexical.member nativeChange reading.ordinaryCode (nativeChange.thenMap member.term.name)
        (fun q => member.atParameter (nativeChange.apply q))
      refine .core weakened ?_ ?_
      · change RawTerm.elaborate host next written = some (.core (.member (nativeChange.thenMap reading.ordinaryCode) weakened))
        simpa only [Reading.lexical, representation, Native.lexical, Value.weaken, SignatureLexical.weaken, weakened] using checked
      · have nativeRead : weakened.term.name.thenMap (SignatureLexical.decodedMap nativeChange reading.ordinaryCode).value =
            nativeChange.thenMap member.term.name :=
          Map.equal_of_apply_eq fun q => SignatureLexical.member_reads nativeChange reading.ordinaryCode _
            (fun entry => member.atParameter (nativeChange.apply entry)) q
        exact (congrArg weakened.term.name.thenMap (decoded_compose reading.change nativeChange reading.code.name)).trans
          ((congrArg (fun name => name.thenMap (SignatureLexical.decodedMap reading.change reading.code.name).value) nativeRead).trans
            (congrArg nativeChange.thenMap same))
  parameters := reading.parameters
  main := reading.main
  site := reading.site
  domain := reading.domain
  displayed := displayedChange.thenMap reading.displayed
  reads := (congrArg displayedChange.thenMap reading.reads).trans
    (congrArg (fun name => name.thenMap reading.term.name) square)

theorem weaken_predicate
    (checked : RawTerm.elaborate host next written = some (Value.weaken nativeChange reading.lexical)) :
    (reading.weaken nativeChange displayedChange square checked).predicateAt =
      SignatureKaposiKovacsDisplayedOlderPositive.PredicateAt.ofWitness reading.domain.witness
        (displayedChange.thenMap (reading.parameter.thenMap reading.domain.parameters)) := rfl

theorem weaken_universal
    (checked : RawTerm.elaborate host next written = some (Value.weaken nativeChange reading.lexical)) :
    (reading.weaken nativeChange displayedChange square checked).universal = displayedChange.thenMap reading.universal := rfl

def recheck (written : RawTerm) : Option (Reading host nextErase written) := by
  classical
  exact if checked : RawTerm.elaborate host next written = some (Value.weaken nativeChange reading.lexical) then
    some (reading.weaken nativeChange displayedChange square checked) else none

theorem recheck_of_exact (checked : RawTerm.elaborate host next written = some (Value.weaken nativeChange reading.lexical)) :
    reading.recheck nativeChange displayedChange square written = some (reading.weaken nativeChange displayedChange square checked) := by
  unfold recheck
  rw [dite_eq_left checked]

end Reading

namespace Reading

variable {host : Host.{u}} {current next : Scope.{u}} {P Q : Context.{u}} {erase : Map P current.total}
  {nextErase : Map Q next.total} {slot : Nat} (reading : Reading host erase (.variable slot))
  (binding : ScopeWeakening current next) (displayedChange : Map Q P)
  (square : displayedChange.thenMap erase = nextErase.thenMap binding.map)

theorem weakened_variable_checks :
    RawTerm.elaborate host next (.variable (slot + binding.offset)) = some (Value.weaken binding.map reading.lexical) := by
  change next.locals[slot+binding.offset]? = _
  have before : current.locals[slot]? = some reading.lexical := reading.checked
  rw [binding.locals, before]
  rfl

def weakenVariable : Reading host nextErase (.variable (slot + binding.offset)) :=
  reading.weaken binding.map displayedChange square (reading.weakened_variable_checks binding)

theorem weakened_displayed_payload {d : Nat} (entry : Q.At d) :
    HEq ((reading.weakenVariable binding displayedChange square).displayed.apply entry).2
      (reading.displayed.apply (displayedChange.apply entry)).2 := HEq.rfl

end Reading

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedDecodedSpine

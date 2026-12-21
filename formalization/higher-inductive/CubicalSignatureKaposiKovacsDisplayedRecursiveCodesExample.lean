import CubicalSignatureKaposiKovacsDisplayedRecursiveCodes
import CubicalSignatureKaposiKovacsDisplayedCompilationTrace

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedRecursiveCodes

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedTelescope (fieldErase)
open SignatureKaposiKovacsDisplayedUniverse (universeDisplay)
open SignatureKaposiKovacsDisplayedLocalCodes (Locals CheckedCode)
open SignatureKaposiKovacsDisplayedLocalCompiler (noOtherCodes compileField compileFields decoded_isSome selectCode)
open SignatureKaposiKovacsDisplayedCodeIdentityCompiler (fromCodes)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe Rules)
open SignatureKaposiKovacsDisplayedCompilationTrace (source_replays)

universe u

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}

def nestedCode (outer inner : Nat) : RawTerm := .infinitaryProduct outer (.infinitaryProduct inner (.variable 0))
def nestedSignature (outer inner : Nat) : RawSignature := [.typeUniverse, .decode (nestedCode outer inner)]

private noncomputable abbrev localReader (host : Host.{u}) :
    SignatureKaposiKovacsDisplayedLocalCompiler.OtherCodes host := read noOtherCodes

private noncomputable abbrev table :=
  (Locals.empty : Locals host over).bindUniverse

variable {outer inner : Nat} {domain : Fibrant.{u+1,u} scope.base}
  {second : Fibrant.{u+1,u} domain.family.total}
  (firstRead : host.external.type scope.base outer = some domain)
  (secondRead : host.external.type domain.family.total inner = some second)

include firstRead secondRead in
theorem nested_code_reads :
    (read noOtherCodes (table (host := host) (over := over)) (nestedCode outer inner)).isSome := by
  unfold nestedCode
  have outerRead : host.external.type (scope.bind .universeType).base outer = some domain := firstRead
  rw [product_exact noOtherCodes _ outerRead, Option.isSome_map]
  have innerRead : host.external.type ((scope.bind .universeType).underExternal domain).base inner = some second := secondRead
  rw (config := { transparency := .default }) [product_exact noOtherCodes _ innerRead, Option.isSome_map]
  change (enter (scope := (scope.bind .universeType).underExternal domain) second
    (enter (scope := scope.bind .universeType) domain (table (host := host) (over := over))) 0).isSome = true
  rw (config := { transparency := .default }) [enter_lookup, enter_lookup]
  rfl

include firstRead secondRead in
/-- The full written signature contains two nested infinitary codes.
It is checked and displayed using only the independently resolved
external domains and the predicate introduced by its first field. -/
theorem nested_decoding_compiles :
    (SignatureKaposiKovacsDisplayedLocalCompiler.compile (localReader host) (fromCodes (localReader host))
      (Locals.empty : Locals host over) (nestedSignature outer inner)).isSome := by
  let locals := table (host := host) (over := over)
  obtain ⟨chosen, reads⟩ := Option.isSome_iff_exists.mp
    (nested_code_reads (over := over) firstRead secondRead)
  let initialRecipe : Recipe host scope .typeUniverse .universeType := .universeType scope
  let finalRecipe := Recipe.decoded chosen.checked
  let fields : Fields host scope (nestedSignature outer inner) :=
    .extend .universeType (.typeUniverse scope) (.extend (.decoded chosen.code) (.decode chosen.checked) (.empty _))
  have finalSource : Recipe.ofDerives (.decode chosen.checked) = finalRecipe :=
    eq_of_heq (Recipe.source_unique _ _)
  have initialSource : Recipe.ofDerives (.typeUniverse (host := host) scope) = initialRecipe :=
    eq_of_heq (Recipe.source_unique _ _)
  have innerField : (compileField (localReader host) (fromCodes (localReader host)) locals finalRecipe).isSome := by
    simp only [finalRecipe, compileField, Rules.display, Option.isSome_map]
    change (SignatureKaposiKovacsDisplayedLocalCompiler.decoded (localReader host) locals chosen.checked _).isSome = true
    rw [decoded_isSome]
    change (read noOtherCodes locals (nestedCode outer inner)).isSome = true
    exact Option.isSome_of_eq_some reads
  obtain ⟨last, result⟩ := Option.isSome_iff_exists.mp innerField
  unfold SignatureKaposiKovacsDisplayedLocalCompiler.compile
  rw [source_replays fields, Option.bind_eq_bind, Option.bind_some, Option.isSome_map]
  change (compileFields (localReader host) (fromCodes (localReader host))
    (.extend .universeType (.typeUniverse scope) (.extend (.decoded chosen.code) (.decode chosen.checked) (.empty _)))
    (Locals.empty : Locals host over)).isSome = true
  rw [compileFields, initialSource]
  change (Option.map _ (compileFields (localReader host) (fromCodes (localReader host))
    (.extend (.decoded chosen.code) (.decode chosen.checked) (.empty _)) locals)).isSome = true
  rw [Option.isSome_map, compileFields, finalSource, Option.bind_eq_bind, result]
  rfl

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedRecursiveCodes

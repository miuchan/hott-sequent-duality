import CubicalSignatureKaposiKovacsExternalEqualityReduction
import CubicalSignatureLexicalChartReindex

namespace NatCubical.Glue.Sections.SignatureNativePrefixOccurrenceScopeObstruction

open SignatureIdentityCompiler (Binder)
open SignatureSurface (Term MemberAt SectionAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsExternalEqualityReduction (base domain)
open SignatureLexical (member member_reads decodedMap)

noncomputable section

abbrev family : Fibrant.{1,0} base := domain (fun _ => false)
abbrev code := family.classify

private theorem decode_exact : Russell.decodeFibrant code = family :=
  Russell.decodeFibrant_classify family

private def stored (side : Bool) : SectionAt family :=
  ⟨Term.named ⟨fun point => ⟨point, side⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

/-- Two real points of the same decoded displayed type. -/
def start (side : Bool) : MemberAt code :=
  cast (congrArg SectionAt decode_exact.symm) (stored side)

def opened (side : Bool) : Binder base :=
  .members code (start side).term.name (start side).atParameter

/-- This is the actual endpoint local installed by the member motive binder. -/
def boundEndpoint (side : Bool) : MemberAt ((opened side).forget.thenMap code) :=
  member (opened side).forget code (opened side).endpoint (opened side).endpoint_over

/-- The exact same written de Bruijn variable checks in the two genuine
    opened motives, under the same raw host. -/
theorem variable_reads (host : Host.{0}) (side : Bool) :
    RawTerm.elaborate host ((Scope.empty base).underMotive (opened side)) (.variable 1) =
      some (.core (.member ((opened side).forget.thenMap code) (boundEndpoint side))) :=
  rfl

/-- The original common small code, specialized at either reflexive corner. -/
theorem code_at_reflexivity (side : Bool) :
    (opened side).refl.thenMap ((opened side).forget.thenMap code) = code :=
  rfl

/-- Specialize the actual accepted local at its reflexive argument
    and read its whole original value in the common displayed family. -/
def observed (side : Bool) : Map base (Russell.decodeFibrant code).family.total :=
  ((opened side).refl.thenMap (boundEndpoint side).term.name).thenMap
    (decodedMap (opened side).forget code).value

theorem observed_reads (side : Bool) : observed side = (start side).term.name :=
  Map.equal_of_apply_eq fun point =>
    (member_reads (opened side).forget code (opened side).endpoint (opened side).endpoint_over
      ((opened side).refl.apply point)).trans ((opened side).refl_endpoint point)

private theorem cast_section {A D : Fibrant.{1,0} base} (same : A = D)
    (sectionValue : SectionAt D) {d : Nat} (parameter : base.At d) :
    cast (congrArg (fun family => family.family.total.At d) same)
      ((cast (congrArg SectionAt same.symm) sectionValue).term.name.apply parameter) =
      sectionValue.term.name.apply parameter := by
  cases same
  rfl

private def readBit (point : (Russell.decodeFibrant code).family.total.At 0) : Bool :=
  (cast (congrArg (fun (displayed : Fibrant.{1,0} base) => displayed.family.total.At 0) decode_exact) point).2

private theorem observed_bit (side : Bool) : readBit ((observed side).apply (d := 0) ⟨0⟩) = side := by
  rw [observed_reads]
  exact congrArg Sigma.snd (cast_section decode_exact (stored side) (d := 0) ⟨0⟩)

theorem observed_distinct : observed false ≠ observed true := by
  intro equality
  have bits := congrArg (fun (name : Map base (Russell.decodeFibrant code).family.total) =>
    readBit (name.apply (d := 0) ⟨0⟩)) equality
  exact Bool.noConfusion ((observed_bit false).symm.trans (bits.trans (observed_bit true)))

/-- Any representative key that remembers only the written subterm
    would identify two different checked decoded observations. -/
theorem no_raw_key (lookup : RawTerm → Map base (Russell.decodeFibrant code).family.total)
    (reuse : ∀ side, lookup (.variable 1) = observed side) : False :=
  observed_distinct ((reuse false).symm.trans (reuse true))

end
end NatCubical.Glue.Sections.SignatureNativePrefixOccurrenceScopeObstruction

import CubicalSignatureNativeCheckedTorusProofNames
import CubicalSignatureNativeCheckedTorusFifthLocal
import CubicalSignatureNativeCheckedTorusFifthModels

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusFifthWitnesses

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureSurface (Term)
open SignatureNativeTorusCompositeSource (PrefixRead Reflexive squareCode)
open SignatureNativeTorusActualMotive (CheckedComposition checked_composition)
open SignatureNativeTorusCheckedFillers (data)
open SignatureNativeTorusCells (BasedSquare)
open SignatureNativeTorusSquareDecode (identity WitnessCode decodeCube cubeValue_natural code_reads)
open SignatureNativeCheckedTorusMappingSpaces (globular nameRelation readRelation read_nameRelation readRelation_natural)
open SignatureNativeCheckedTorusProofNames (observe nameCube nameCube_base nameCube_observes cube_ext)
open SignatureNativeTorusSquareCubeChart (name_read)
open SignatureNativeCheckedTorusFifthLocal (localScope prefixAt)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} (reader : PrefixRead host scope) {converts : Reflexive host}
  (lower : CheckedComposition reader converts false) (upper : CheckedComposition reader converts true)

abbrev Proofs := WitnessCode reader lower.output upper.output
abbrev Witnesses := (globular reader).Witnesses

private abbrev relation {d : Nat} (witness : (Witnesses reader).At d) := readRelation reader lower upper witness
private abbrev proofSquare {d : Nat} (cube : (Proofs reader lower upper).At d) :=
  decodeCube reader lower.output upper.output cube (parameter := cube.1) rfl
private abbrev readCube {d : Nat} (cube : (Proofs reader lower upper).At d) :=
  nameRelation reader lower upper (proofSquare reader lower upper cube)
private abbrev nameWitness {d : Nat} (cube : (Witnesses reader).At d) :=
  nameCube reader lower.output upper.output (relation reader lower upper cube)

private theorem relation_ext {d : Nat} {first next : (Witnesses reader).At d}
    (base : first.val.1 = next.val.1) :
    (relation reader lower upper first).value = (relation reader lower upper next).value → first = next := by
  intro equal
  apply Subtype.ext
  exact Prod.ext base ((name_read (data reader).total first.val.2).symm.trans
    ((congrArg (SignatureNativeTorusSquareCubeChart.name (data reader).total) equal).trans
      (name_read (data reader).total next.val.2)))

private theorem readCube_value {d : Nat} (cube : (Proofs reader lower upper).At d) :
    (relation reader lower upper (readCube reader lower upper cube)).value = observe reader lower.output upper.output cube :=
  congrArg BasedSquare.value (read_nameRelation reader lower upper (proofSquare reader lower upper cube))

def readProof : Map (Proofs reader lower upper) (Witnesses reader) where
  apply := readCube reader lower upper
  natural cube sub := relation_ext reader lower upper rfl
    ((readRelation_natural reader lower upper (readCube reader lower upper cube) sub).symm.trans
      ((congrArg (fun value => (data reader).total.restrict value sub.lift.lift)
        (readCube_value reader lower upper cube)).trans
        ((cubeValue_natural reader lower.output upper.output cube sub).trans
          (readCube_value reader lower upper ((Proofs reader lower upper).restrict cube sub)).symm)))

def writeProof : Map (Witnesses reader) (Proofs reader lower upper) where
  apply := nameWitness reader lower upper
  natural cube sub := cube_ext reader lower.output upper.output
    ((congrArg (fun value => scope.total.restrict value sub)
      (nameCube_base reader lower.output upper.output (relation reader lower upper cube))).trans
      (nameCube_base reader lower.output upper.output (relation reader lower upper ((Witnesses reader).restrict cube sub))).symm)
    ((cubeValue_natural reader lower.output upper.output (nameWitness reader lower upper cube) sub).symm.trans
      ((congrArg (fun value => (data reader).total.restrict value sub.lift.lift)
        (nameCube_observes reader lower.output upper.output (relation reader lower upper cube))).trans
        ((readRelation_natural reader lower upper cube sub).trans
          (nameCube_observes reader lower.output upper.output (relation reader lower upper ((Witnesses reader).restrict cube sub))).symm)))

/-- The output code classifies the full presheaf of globular witnesses,
    including every exterior dimension and signed substitution. -/
def iso : Iso (Proofs reader lower upper) (Witnesses reader) where
  forward := readProof reader lower upper
  backward := writeProof reader lower upper
  backward_forward cube := cube_ext reader lower.output upper.output
    (nameCube_base reader lower.output upper.output (relation reader lower upper (readCube reader lower upper cube)))
    ((nameCube_observes reader lower.output upper.output (relation reader lower upper (readCube reader lower upper cube))).trans
      (readCube_value reader lower upper cube))
  forward_backward cube := relation_ext reader lower upper
    (nameCube_base reader lower.output upper.output (relation reader lower upper cube))
    ((readCube_value reader lower upper (nameWitness reader lower upper cube)).trans
      (nameCube_observes reader lower.output upper.output (relation reader lower upper cube)))

def witnessParameter : Map (Witnesses reader) scope.total := ⟨fun point => point.val.1, fun _ _ => rfl⟩

theorem over_parameter : (iso reader lower upper).forward.thenMap (witnessParameter reader) =
    (Russell.decodeFibrant (identity reader lower.output upper.output).code).family.projection := rfl

theorem write_over_parameter : (iso reader lower upper).backward.thenMap
    (Russell.decodeFibrant (identity reader lower.output upper.output).code).family.projection = witnessParameter reader :=
  Map.equal_of_apply_eq fun cube => nameCube_base reader lower.output upper.output (relation reader lower upper cube)

variable {A : Context.{u}} (chart : Map A scope.total)

private abbrev proofParameter := (Russell.decodeFibrant (identity reader lower.output upper.output).code).family.projection

/-- The same strict inverse maps over an arbitrary evaluated chart. -/
def along : Iso ((proofParameter reader lower upper).pullback chart) ((witnessParameter reader).pullback chart) where
  forward := ⟨fun p => ⟨(p.val.1, (iso reader lower upper).forward.apply p.val.2), p.property⟩,
    fun p sub => Subtype.ext (Prod.ext rfl ((iso reader lower upper).forward.natural p.val.2 sub))⟩
  backward := ⟨fun p => ⟨(p.val.1, (iso reader lower upper).backward.apply p.val.2),
    (congrArg (fun map => map.apply p.val.2) (write_over_parameter reader lower upper)).trans p.property⟩,
    fun p sub => Subtype.ext (Prod.ext rfl ((iso reader lower upper).backward.natural p.val.2 sub))⟩
  backward_forward p := Subtype.ext (Prod.ext rfl ((iso reader lower upper).backward_forward p.val.2))
  forward_backward p := Subtype.ext (Prod.ext rfl ((iso reader lower upper).forward_backward p.val.2))

private abbrev selectedLower (converts : Reflexive host) := Classical.choice (checked_composition reader false converts)
private abbrev selectedUpper (converts : Reflexive host) := Classical.choice (checked_composition reader true converts)

private theorem codeName (converts : Reflexive host) {code : Term scope.total russellUniverse.{u}}
    (checked : RawTerm.code host scope squareCode = some code) :
    (identity reader (selectedLower reader converts).output (selectedUpper reader converts).output).code = code.name :=
  congrArg Term.name (Option.some.inj
    ((code_reads reader converts (selectedLower reader converts) (selectedUpper reader converts)).symm.trans checked))

def fromCode (converts : Reflexive host) {code : Term scope.total russellUniverse.{u}}
    (checked : RawTerm.code host scope squareCode = some code) :
    Iso (Russell.decodeFibrant code.name).family.total (Witnesses reader) :=
  codeName reader converts checked ▸ iso reader (selectedLower reader converts) (selectedUpper reader converts)

theorem fromCode_over (converts : Reflexive host) {code : Term scope.total russellUniverse.{u}}
    (checked : RawTerm.code host scope squareCode = some code) :
    (fromCode reader converts checked).forward.thenMap (witnessParameter reader) =
      (Russell.decodeFibrant code.name).family.projection := by
  let lower := selectedLower reader converts
  let upper := selectedUpper reader converts
  have transports (name : Map scope.total russellUniverse.{u})
      (same : (identity reader lower.output upper.output).code = name) :
      ((same ▸ iso reader lower upper : Iso (Russell.decodeFibrant name).family.total (Witnesses reader)).forward).thenMap
        (witnessParameter reader) = (Russell.decodeFibrant name).family.projection := by
    cases same
    exact over_parameter reader lower upper
  exact transports code.name (codeName reader converts checked)

theorem fromCode_backward_over (converts : Reflexive host) {code : Term scope.total russellUniverse.{u}}
    (checked : RawTerm.code host scope squareCode = some code) :
    (fromCode reader converts checked).backward.thenMap (Russell.decodeFibrant code.name).family.projection =
      witnessParameter reader := by
  let comparison := fromCode reader converts checked
  apply Map.equal_of_apply_eq
  intro d point
  exact (congrArg (fun map => map.apply (comparison.backward.apply point)) (fromCode_over reader converts checked)).symm.trans
    (congrArg (witnessParameter reader).apply (comparison.forward_backward point))

/-- Select the result of the fifth code check before choosing any proof. -/
def checkedCode (converts : Reflexive host) : Term A russellUniverse.{u} :=
  Classical.choose ((prefixAt chart reader).after.square_reads converts)

theorem checkedCode_reads (converts : Reflexive host) :
    RawTerm.code host (localScope chart) squareCode = some (checkedCode reader chart converts) :=
  Classical.choose_spec ((prefixAt chart reader).after.square_reads converts)

theorem checkedCode_reindexes (converts : Reflexive host) {original : Term scope.total russellUniverse.{u}}
    (checked : RawTerm.code host scope squareCode = some original) :
    (checkedCode reader chart converts).name = chart.thenMap original.name := by
  obtain ⟨next, found, code⟩ := SignatureNativeCheckedTorusFifthLocal.code_rechecks chart reader converts checked
  exact (congrArg Term.name (Option.some.inj ((checkedCode_reads reader chart converts).symm.trans found))).trans code

/-- Use the actual independent fifth lexical recheck at the reached
    scope, and the two compositions returned by that same checker. -/
def localWitnesses (converts : Reflexive host) :
    Iso (Russell.decodeFibrant (checkedCode reader chart converts).name).family.total
      (Witnesses (prefixAt chart reader).after) :=
  fromCode (prefixAt chart reader).after converts (checkedCode_reads reader chart converts)

theorem localWitnesses_over (converts : Reflexive host) :
    (localWitnesses reader chart converts).forward.thenMap (witnessParameter (prefixAt chart reader).after) =
      (Russell.decodeFibrant (checkedCode reader chart converts).name).family.projection :=
  fromCode_over (prefixAt chart reader).after converts (checkedCode_reads reader chart converts)

namespace Native

open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusFifthModels (actualChart checkedReader)

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host) (X : (installed site host converts).models.Obj)

abbrev code := checkedCode (checkedReader site host converts) (actualChart site host converts X) converts

/-- Compute the fifth proof family on any actual four-declaration
    model, including those on which no fifth member has been supplied. -/
def witnessIso := localWitnesses (checkedReader site host converts) (actualChart site host converts X) converts

end Native

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusFifthWitnesses

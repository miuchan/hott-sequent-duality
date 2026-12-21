import CubicalSignatureNativeCheckedTorusFifthWitnesses

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusFifthComparison

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureSurface (Term)
open SignatureNativeTorusCompositeSource (PrefixRead Reflexive squareCode)
open SignatureNativeTorusCheckedFillers (data ambient)
open SignatureNativeCheckedTorusMappingSpaces (original adjacent globular collapse rotate)
open SignatureNativeTorusCells.SquareBoundaryChart (face)
open SignatureNativeGuardedCellCorners (corner)
open SignatureNativeGuardedCellCornerKan (kan)
open SignatureNativeCheckedTorusFifthLocal (prefixAt)
open SignatureNativeCheckedTorusFifthWitnesses (fromCode fromCode_backward_over checkedCode checkedCode_reads)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers ContractedFibres)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} (reader : PrefixRead host scope) (converts : Reflexive host)
  {code : Term scope.total russellUniverse.{u}} (checked : RawTerm.code host scope squareCode = some code)

private abbrev atAdjacent := (collapse reader).finish
private abbrev fromAdjacent := (rotate reader).start

/-- A pair of complete signed boundary sweeps with exactly the same
    adjacent-edge witness at their shared end. -/
abbrev Comparison := (atAdjacent reader).pullback (fromAdjacent reader)

abbrev raw := ((atAdjacent reader).pullbackForget (fromAdjacent reader)).thenMap (collapse reader).start

private abbrev onGlobular := ((atAdjacent reader).pullbackProjection (fromAdjacent reader)).thenMap (rotate reader).finish

abbrev proof := (onGlobular reader).thenMap (fromCode reader converts checked).backward

private abbrev cornerKan := kan face (data reader).over (ambient reader)

private abbrev collapseUniform (side : Bool) :=
  SignatureNativePathLiftSpans.uniform (corner face (data reader).over) (collapse reader).requestLine (cornerKan reader) side

private abbrev rotateUniform (side : Bool) :=
  SignatureNativePathLiftSpans.uniform (corner face (data reader).over) (rotate reader).requestLine (cornerKan reader) side

private def swap (reader : PrefixRead host scope) : Map (Comparison reader)
    ((fromAdjacent reader).pullback (atAdjacent reader)) where
  apply point := ⟨(point.val.2, point.val.1), point.property.symm⟩
  natural _ _ := rfl

/-- The entire common comparison maps to the original four-face
    witness by a uniform original-face lifting map. -/
def rawUniform : UniformFillers (over := raw reader) Cofibrations.original :=
  let following : UniformFillers (over := (atAdjacent reader).pullbackForget (fromAdjacent reader)) Cofibrations.original :=
    UniformFillers.retract (larger := (fromAdjacent reader).pullbackProjection (atAdjacent reader))
      { intoDomain := swap reader
        backDomain := ⟨fun point => ⟨(point.val.2, point.val.1), point.property.symm⟩, fun _ _ => rfl⟩
        intoBase := Map.identityMap _
        backBase := Map.identityMap _
        intoSquare _ := rfl
        backSquare _ := rfl
        domainCancel _ := rfl
        baseCancel _ := rfl }
      ((rotateUniform reader false).pullback (atAdjacent reader))
  following.compose (collapseUniform reader false)

/-- The other leg lands in the full independently checked fifth code,
    at the same parameter and in every exterior dimension. -/
def proofUniform : UniformFillers (over := proof reader converts checked) Cofibrations.original :=
  let read := fromCode reader converts checked
  let names : UniformFillers (over := read.backward) Cofibrations.original :=
    UniformFillers.retract (larger := Map.identityMap _) {
      intoDomain := read.backward
      backDomain := read.forward
      intoBase := Map.identityMap _
      backBase := Map.identityMap _
      intoSquare _ := rfl
      backSquare := read.backward_forward
      domainCancel := read.forward_backward
      baseCancel _ := rfl }
      (UniformFillers.identity _ Cofibrations.original)
  (((collapseUniform reader true).pullback (fromAdjacent reader)).compose (rotateUniform reader true)).compose names

def parameter : Map (Comparison reader) scope.total := ⟨fun point => point.val.1.val.1, fun _ _ => rfl⟩

def rawParameter : Map (original reader).Witnesses scope.total := ⟨fun point => point.val.1, fun _ _ => rfl⟩

theorem raw_over : (raw reader).thenMap (rawParameter reader) = parameter reader :=
  Map.equal_of_apply_eq fun point => congrArg (fun witness => witness.val.1) point.property

theorem proof_over : (proof reader converts checked).thenMap (Russell.decodeFibrant code.name).family.projection =
    parameter reader :=
  congrArg (onGlobular reader).thenMap (fromCode_backward_over reader converts checked)

theorem contracted : Nonempty (ContractedFibres (raw reader)) ∧ Nonempty (ContractedFibres (proof reader converts checked)) :=
  ⟨⟨(rawUniform reader).contractedFibres⟩, ⟨(proofUniform reader converts checked).contractedFibres⟩⟩

namespace Native

open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusFifthModels (actualChart checkedReader)

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host) (X : (installed site host converts).models.Obj)

private abbrev chart := actualChart site host converts X
private abbrev prior := checkedReader site host converts
private abbrev reached := (prefixAt (chart site host converts X) (prior site host converts)).after
private abbrev codeCheck := checkedCode_reads (prior site host converts) (chart site host converts X) converts

abbrev witnesses := Comparison (reached site host converts X)
abbrev rawLeg := raw (reached site host converts X)
abbrev proofLeg := proof (reached site host converts X) converts (codeCheck site host converts X)

def rawLifts := rawUniform (reached site host converts X)
def proofLifts := proofUniform (reached site host converts X) converts (codeCheck site host converts X)

end Native

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusFifthComparison

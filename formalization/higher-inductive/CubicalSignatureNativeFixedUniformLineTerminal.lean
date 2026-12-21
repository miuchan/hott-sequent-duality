import CubicalSignatureNativeFixedLineHammockEntrance
import CubicalSignatureNativePrefixCodeLineCanonicalRoofs
import CubicalSignatureNativeCodeLineFixedFibre
import SyntacticCwFHammockMarkedTerminalContraction
import CubicalSignatureRoofPostSelectedPullbacks

namespace NatCubical.Glue.Sections.SignatureNativeFixedUniformLineTerminal

open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model)
open SignatureNativeFixedCodeLineTransport (Line Move category)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (external)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativeCodeLineFixedFibre (install read installMove readMove installMove_marked_iff)
open SignatureNativePrefixCodeLineCanonicalTables (model)
open SignatureNativePrefixCodeLineCanonicalArrows (into into_ext)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open RoofLocalization (Transformation Inverse)
open OperationalHypercovers (Cocycle)
open GuardedCarrierReflection
open RoofNerves
open SignatureCocycleNerveInitiality (constant)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SyntacticCwF.Hammock

universe u
noncomputable section

variable {A : Context.{u}} (ends : Bool → Model A)
  (fills : ∀ side, UniformFillers (over := (ends side).family.projection) Cofibrations.original)

private abbrev old := Prefix.native A
private abbrev star := (old (A := A)).terminal.obj
private abbrev arity := external (old (A := A)).paths A

private def fixed (side : Bool) : Endpoint (arity (A := A)) where
  family _ := ends side
  change _ := FamilyMap.identityFamily (ends side).family.projection
  map_id _ := rfl
  map_comp _ _ := rfl

private abbrev table := model (selected := fixed ends) (star (A := A)) fills

/-- The canonical two signed tables are terminal among actual fixed
    lines when the original signed endpoint families are uniform. -/
def terminal : Line ends := read (fixed ends) (table ends fills)

private abbrev nativeInto (X : Line ends) :=
  into (install (fixed ends) (star (A := A)) X) ((old (A := A)).models.id (star (A := A))) fills

def arrow (X : Line ends) : Move ends X (terminal ends fills) :=
  readMove (ends := fixed ends) (old := star (A := A)) (first := X) (next := terminal ends fills)
    ⟨nativeInto ends fills X, rfl⟩

theorem unique {X : Line ends} (f : Move ends X (terminal ends fills)) :
    f = arrow ends fills X := by
  apply Move.ext ends
  have reads : (installMove (ends := fixed ends) (old := star (A := A)) f).val = nativeInto ends fills X :=
    into_ext (P := old (A := A)) (S := arity (A := A)) (ends := fixed ends)
      (source := install (fixed ends) (star (A := A)) X) (Y := star (A := A)) (fills := fills) rfl
  exact FamilyMap.equal_of_value_eq fun point =>
    congrArg (fun map => map.native.value.value.apply point) reads

set_option maxHeartbeats 1200000 in
theorem arrow_marked (X : Line ends) :
    (SignatureNativeFixedLineHammockEntrance.originalMarks ends).weak (arrow ends fills X) := by
  apply (installMove_marked_iff (ends := fixed ends) (old := star (A := A)) (arrow ends fills X)).mp
  exact SignatureNativePrefixCodeLineCanonicalRoofs.collapse_marked
    (P := old (A := A)) (S := arity (A := A)) (ends := fixed ends) (fun _ => fills)
    (install (fixed ends) (star (A := A)) X)

private def terminalUnit :
    Transformation (Nerve.identity (category ends)) (constant (category ends) (category ends) (terminal ends fills)) where
  component := arrow ends fills
  natural _ := (unique ends fills _).trans ((category ends).then_id _).symm

/-- The original, unsaturated reduced hammock is contractible for
    fixed signed lines whose endpoint families are uniform. -/
def pointInverse (X Y : Line ends) :
    Inverse (nativeRealization.functor.map
      (Simplicial.point (mappingSpace (SignatureNativeFixedLineHammockEntrance.originalMarks ends) X Y))) :=
  MarkedTerminalContraction.pointInverse (SignatureNativeFixedLineHammockEntrance.originalMarks ends)
    (terminal ends fills) nativeRealization (terminalUnit ends fills) (arrow_marked ends fills) X Y

def saturatedPointInverse (X Y : Line ends) :
    Inverse (nativeRealization.functor.map
      (Simplicial.point (mappingSpace (SaturatedRoofs.marking (SignatureNativeFixedLineHammockEntrance.originalMarks ends)) X Y))) :=
  MarkedTerminalContraction.pointInverse (SaturatedRoofs.marking (SignatureNativeFixedLineHammockEntrance.originalMarks ends))
    (terminal ends fills) nativeRealization (terminalUnit ends fills)
    (fun X => SaturatedRoofs.includesOriginal _ _ (arrow_marked ends fills X)) X Y

private abbrev marks := SignatureNativeFixedLineHammockEntrance.originalMarks ends
private abbrev Sat := SaturatedRoofs.marking (marks ends)
private abbrev roofs (X Y : Line ends) := Cocycle.category (marks ends).weak X Y
private abbrev K := SignatureSimplicialKanHomotopyCategory.category

private def terminalRoofs (X : Line ends) : SignatureCocycleNerveInitiality.Contraction (roofs ends X (terminal ends fills)) where
  center := ⟨X, (category ends).id X, arrow ends fills X, (marks ends).identity X⟩
  homotopy := .step (Nerve.transformationHomotopy {
    component roof := ⟨roof.left, (category ends).then_id _,
      (unique ends fills _).trans (unique ends fills roof.right).symm⟩
    natural move := Cocycle.Refinement.ext (marks ends).weak (move.left.trans ((category ends).id_then _).symm) })

/-- Original full roof nerves contract by the actual map to the
    canonical marked terminal line. -/
def roofPointInverse (X Y : Line ends) :
    Inverse (nativeRealization.functor.map (Simplicial.point (Simplicial.nerve (roofs ends X Y)))) :=
  let choose := fun (roof : (roofs ends X (terminal ends fills)).Obj) =>
    (SignatureNativeFixedCodeLineHypercovers.hypercovers ends).baseChange roof.right (arrow ends fills Y) (arrow_marked ends fills Y)
  nativeRealization.composed (SignatureRoofPostSelectedPullbacks.realizedInverse (marks ends) X (arrow ends fills Y) choose)
    (nativeRealization.nervePoint (terminalRoofs ends fills X))

/-- The full canonical fixed-line entrance is an equivalence when
    both signed endpoint families have original uniform fillers. -/
def entranceInverse (X Y : Line ends) :
    Inverse (nativeRealization.functor.map (SignatureNativeFixedLineHammockEntrance.entrance ends X Y)) :=
  let eval := nativeRealization.functor
  let f := SignatureNativeFixedLineHammockEntrance.entrance ends X Y
  let point := Simplicial.point (mappingSpace (Sat ends) X Y)
  let roof := Simplicial.point (Simplicial.nerve (roofs ends X Y))
  InvertibleSquare.top ((eval.map_comp f point).symm.trans (K.id_then (eval.map roof)).symm)
    ⟨_, K.id_then _, K.id_then _⟩ (saturatedPointInverse ends fills X Y) (roofPointInverse ends fills X Y)

/-- Under these same endpoint laws the actual enlargement of the
    original marking is already an equivalence on reduced hammocks. -/
def saturationInclusionInverse (X Y : Line ends) :
    Inverse (nativeRealization.functor.map (mapMappingSpace (Sat ends) (Nerve.identity (category ends))
      (fun f mark => SaturatedRoofs.includesOriginal (marks ends) f mark) X Y)) :=
  let eval := nativeRealization.functor
  let move := mapMappingSpace (Sat ends) (Nerve.identity (category ends))
    (fun f mark => SaturatedRoofs.includesOriginal (marks ends) f mark) X Y
  let point := Simplicial.point (mappingSpace (Sat ends) X Y)
  let old := Simplicial.point (mappingSpace (marks ends) X Y)
  InvertibleSquare.top ((eval.map_comp move point).symm.trans (K.id_then (eval.map old)).symm)
    ⟨_, K.id_then _, K.id_then _⟩ (saturatedPointInverse ends fills X Y) (pointInverse ends fills X Y)

/-- Fixed transport compares the full saturated reduced hammocks
    under the actual original endpoint uniformity condition. -/
def hammockTransportInverse (X Y : Line ends) :
    Inverse (nativeRealization.functor.map (SignatureNativeFixedLineHammockEntrance.hammockTransport ends X Y)) :=
  let eval := nativeRealization.functor
  let f := SignatureNativeFixedLineHammockEntrance.entrance ends X Y
  let g := SignatureNativeFixedLineHammockEntrance.hammockTransport ends X Y
  InvertibleSquare.bottom ((K.then_id (eval.map (f.thenMap g))).trans (eval.map_comp f g))
    (entranceInverse ends fills X Y) ⟨_, K.id_then _, K.id_then _⟩
    (SignatureNativeFixedLineHammockEntrance.compositeInverse ends X Y)

end
end NatCubical.Glue.Sections.SignatureNativeFixedUniformLineTerminal

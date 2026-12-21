import CubicalSignatureNativeDiscreteLineClockCollapse
import CubicalSignatureNativeDiscreteSpanHammocks

namespace NatCubical.Glue.Sections.SignatureNativeDiscreteLineHammocks

open SignatureIdentityCompiler (Context)
open SignatureNativeCheckedTwoPointsFree (labels)
open SignatureNativeDiscreteTransportComponent (ends transportBit graphCompatible_iff permutation permutationInverse)
open SignatureNativeUniverseRoofs (Arrow Marked)
open SignatureNativeFixedCodeLineTransport (Line Move transportSpan)
open SignatureNativeFixedCodeLineTransportMarks (transportMove_marked)
open SignatureNativeFixedCodeLineRealization
  (realize wholeChart wholeChart_over wholeChart_reads_lower wholeChart_reads_upper sectionArrow section_reads)
open SignatureNativeCodeLinePullbacks (Cylinder)
open SignatureNativeCodeLineClockSpan (intervalDrop)
open SignatureNativeDiscreteLineClockCollapse (Lower collapse collapseUniform collapse_lower collapse_upper collapse_natural)
open SignatureNativeDiscreteSpanProfiles
  (Profile profiles profile profileMarks toProfile profile_keeps read readInverse read_legs profile_is profileHammockInverse)
open SignatureNativeDiscreteSpanHammocks (discretePoint)
open SignatureNativeReedyEndpointSpans (transport)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation Inverse)
open RoofNerves
open GuardedCarrierReflection
open SyntacticCwF.Hammock
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialFibrantReduction (nativeRealization)

universe u

noncomputable section

variable {A : Context.{u}}

private abbrev lines := SignatureNativeFixedCodeLineTransport.category (ends A)
private abbrev native := SignatureNativeUniverseRoofs.category (Cylinder A)
private abbrev labelCat := SignatureNativeUniverseRoofs.category A
private abbrev spanOf := transportSpan (ends A)
private abbrev castTo (P : Profile A) := Classical.choice P.property
private abbrev forget := ((labels A).family.reindexFamilyMap (intervalDrop A)).value

def originalMarks (A : Context.{u}) : Marking (lines (A := A)) where
  weak := SignatureNativeFixedCodeLineHypercovers.marks
  identity := (SignatureNativeFixedCodeLineHypercovers.hypercovers _).identities
  compose := (SignatureNativeFixedCodeLineHypercovers.hypercovers _).composition

def profileLine (P : Profile A) := realize (ends A) P.val (castTo P)

private def chart (P : Profile A) : Arrow (Lower A) (profileLine P).whole :=
  ⟨(wholeChart (ends A) P.val (castTo P)).forward,
    fun q => congrArg (fun m => m.apply q) (wholeChart_over (ends A) P.val (castTo P))⟩

private def decode (P : Profile A) : Arrow (profileLine P).whole (Lower A) :=
  ⟨(wholeChart (ends A) P.val (castTo P)).backward, fun q =>
    ((chart P).over ((wholeChart (ends A) P.val (castTo P)).backward.apply q)).symm.trans
      (congrArg Sigma.fst ((wholeChart (ends A) P.val (castTo P)).forward_backward q))⟩

private def chartInverse (P : Profile A) : Inverse (E := native (A := A)) (chart P) :=
  ⟨decode P, FamilyMap.equal_of_value_eq (wholeChart (ends A) P.val (castTo P)).backward_forward,
    FamilyMap.equal_of_value_eq (wholeChart (ends A) P.val (castTo P)).forward_backward⟩

private theorem decode_upper (P : Profile A) {d : Nat} (q : (labels A).family.total.At d) :
    (forget (A := A)).apply ((decode P).value.apply (((profileLine P).include true).value.apply q)) =
      (castTo P).inv.value.apply q := by
  let lower := (castTo P).inv.value.apply q
  have sectionAt : P.val.value.apply lower = q :=
    congrArg (fun map : (labelCat (A := A)).Hom _ _ => map.value.apply q) (castTo P).inv_forward
  exact (congrArg (fun p => (forget (A := A)).apply ((decode P).value.apply (((profileLine P).include true).value.apply p)))
    sectionAt.symm).trans (wholeChart_reads_upper (ends A) P.val (castTo P) lower)

private abbrev lineProfile (X : Line (ends A)) := profile (spanOf (A := A) X)

private theorem named_inv (X : Line (ends A)) :
    (castTo (lineProfile X)).inv = read (spanOf (A := A) X) true :=
  Inverse.unique (castTo (lineProfile X)) (readInverse (spanOf (A := A) X))

private theorem collapse_signed (X : Line (ends A)) (side : Bool) {d : Nat} (q : (labels A).family.total.At d) :
    (collapse X).value.apply ((X.include side).value.apply q) =
      (decode (lineProfile X)).value.apply (((profileLine (lineProfile X)).include side).value.apply q) := by
  let P := lineProfile X
  apply ((labels A).family.reindexLift (intervalDrop A)).ext
  · exact ((collapse X).over _).trans
      (((X.include side).over q).trans
        ((((profileLine P).include side).over q).symm.trans ((decode P).over _).symm))
  · cases side with
    | false =>
      exact (collapse_lower X q).trans (wholeChart_reads_lower (ends A) P.val (castTo P) q).symm
    | true =>
      exact (collapse_upper X q).trans
        (((congrArg (fun map => map.value.apply q) (named_inv X)).symm).trans (decode_upper P q).symm)

/-- A genuine uniform comparison between the whole original signed
line and its canonical transport line. Both specified signs commute
strictly. -/
def collapseLine (X : Line (ends A)) : Move (ends A) X (profileLine (lineProfile X)) where
  whole := (collapse X).thenFamily (chart (lineProfile X))
  signed side := Map.equal_of_apply_eq fun q =>
    (congrArg (chart (lineProfile X)).value.apply (collapse_signed X side q)).trans
      ((wholeChart (ends A) (lineProfile X).val (castTo (lineProfile X))).forward_backward _)

theorem collapseLine_marked (X : Line (ends A)) : (originalMarks A).weak (collapseLine X) :=
  Marked.thenMap ⟨collapseUniform X⟩ (Marked.ofInverse (chartInverse (lineProfile X)))

theorem line_profile (P : Profile A) : lineProfile (profileLine P) = P := by
  let S := spanOf (A := A) (profileLine P)
  apply Subtype.ext
  apply FamilyMap.equal_of_value_eq
  intro d p
  let name := sectionArrow (ends A) P.val (castTo P)
  let q := name.value.apply p
  have lower : (S.leg false).value.apply q = p :=
    congrArg (fun f => f.value.apply p) (section_reads (ends A) P.val (castTo P) false)
  have upper : (S.leg true).value.apply q = P.val.value.apply p :=
    congrArg (fun f => f.value.apply p) (section_reads (ends A) P.val (castTo P) true)
  have output : (read S false).value.apply ((S.leg false).value.apply q) = (S.leg true).value.apply q :=
    congrArg (fun f => f.value.apply q) (read_legs S false)
  exact (congrArg (read S false).value.apply lower).symm.trans (output.trans upper)

def measureLine : Functor (lines (A := A)) (profiles A) := (transport (ends A)).comp toProfile

private def profileMap {P Q : Profile A} (same : P = Q) :
    Move (ends A) (profileLine P) (profileLine Q) :=
  same ▸ (lines (A := A)).id (profileLine P)

def realizeLine : Functor (profiles A) (lines (A := A)) where
  obj := profileLine
  map f := profileMap f.down.down
  map_id _ := rfl
  map_comp {_ _ _} f g := by
    obtain ⟨⟨rfl⟩⟩ := f
    obtain ⟨⟨rfl⟩⟩ := g
    exact ((lines (A := A)).id_then _).symm

theorem measureKeeps {X Y : Line (ends A)} (f : Move (ends A) X Y) (_ : (originalMarks A).weak f) :
    (profileMarks A).weak (measureLine.map f) := trivial

theorem realizeKeeps {P Q : Profile A} (f : (profiles A).Hom P Q) (_ : (profileMarks A).weak f) :
    (originalMarks A).weak (realizeLine.map f) := by
  obtain ⟨⟨rfl⟩⟩ := f
  exact (originalMarks A).identity (profileLine P)

private theorem profileMap_chart {P Q : Profile A} (same : P = Q) :
    (chart P).thenFamily (profileMap same).whole = chart Q := by
  cases same
  exact (native (A := A)).then_id _

def lineUnit : Transformation (Nerve.identity (lines (A := A))) (measureLine.comp realizeLine) where
  component := collapseLine
  natural {X Y} f := Move.ext (ends A) (by
    apply FamilyMap.equal_of_value_eq
    intro d p
    have lower := congrArg (fun map => map.value.apply p) (collapse_natural f)
    have whole := congrArg (fun map => map.value.apply ((collapse X).value.apply p))
      (profileMap_chart (measureLine.map f).down.down)
    exact (congrArg (chart (lineProfile Y)).value.apply lower).trans whole.symm)

def profileUnit : Transformation (Nerve.identity (profiles A)) (realizeLine.comp measureLine) where
  component P := ⟨⟨(line_profile P).symm⟩⟩
  natural _ := Subsingleton.elim _ _

private def lineHammockInverseOfMarks (M : Marking (lines (A := A)))
    (includes : ∀ {X Y : Line (ends A)} (f : Move (ends A) X Y), (originalMarks A).weak f → M.weak f)
    (X Y : Line (ends A)) :
    Inverse (nativeRealization.functor.map (mapMappingSpace (M := M) (profileMarks A) measureLine (fun _ _ => trivial) X Y)) :=
  RelativeRoundTrip.inverseOfUnits nativeRealization M (profileMarks A)
    measureLine realizeLine (fun _ _ => trivial) (fun f mark => includes _ (realizeKeeps f mark))
    lineUnit (fun X => includes _ (collapseLine_marked X)) profileUnit (fun _ => trivial) X Y

/-- The full reduced marked hammock of the original signed lines
agrees with the discrete strict transport, using an actual uniform
comparison on the whole original line. -/
def lineHammockInverse (X Y : Line (ends A)) :
    Inverse (nativeRealization.functor.map (mapMappingSpace (profileMarks A) measureLine measureKeeps X Y)) :=
  lineHammockInverseOfMarks (originalMarks A) (fun _ mark => mark) X Y

private abbrev saturated := SaturatedRoofs.marking (originalMarks A)
private abbrev eval := nativeRealization.functor
private abbrev K := SignatureSimplicialKanHomotopyCategory.category

abbrev intoSaturation (X Y : Line (ends A)) :=
  mapMappingSpace (saturated (A := A)) (Nerve.identity (lines (A := A)))
    (SaturatedRoofs.includesOriginal (originalMarks A)) X Y

/-- The actual inclusion of fixed signed-line hammocks into their
saturated marking is a realized equivalence at Boolean endpoints. -/
def saturationInverse (X Y : Line (ends A)) : Inverse (eval.map (intoSaturation X Y)) := by
  let after := mapMappingSpace (M := saturated (A := A)) (profileMarks A) measureLine (fun _ _ => trivial) X Y
  let both := mapMappingSpace (profileMarks A) measureLine measureKeeps X Y
  have equality : (intoSaturation X Y).thenMap after = both :=
    mapMappingSpace_comp (saturated (A := A)) (Nerve.identity (lines (A := A)))
      (SaturatedRoofs.includesOriginal (originalMarks A)) (profileMarks A) measureLine (fun _ _ => trivial) X Y
  have square := (eval.map_comp (intoSaturation X Y) after).symm.trans (congrArg eval.map equality)
  exact InvertibleSquare.top (square.trans (K.id_then (eval.map both)).symm) ⟨_, K.id_then _, K.id_then _⟩
    (lineHammockInverseOfMarks (saturated (A := A)) (SaturatedRoofs.includesOriginal (originalMarks A)) X Y)
    (lineHammockInverse X Y)

private abbrev spanMarks := SignatureNativeFixedSpanHammockEntrance.originalMarks (ends A)

private theorem transportKeeps {X Y : Line (ends A)} (f : Move (ends A) X Y) (mark : (originalMarks A).weak f) :
    (spanMarks (A := A)).weak ((transport (ends A)).map f) :=
  transportMove_marked f mark

abbrev originalTransport (X Y : Line (ends A)) :=
  mapMappingSpace (spanMarks (A := A)) (transport (ends A)) transportKeeps X Y

/-- The actual fixed signed transport preserves the original full
reduced hammock, prior to enlarging either marking. -/
def originalTransportInverse (X Y : Line (ends A)) : Inverse (eval.map (originalTransport X Y)) := by
  let R := transport (ends A)
  let after := mapMappingSpace (profileMarks A) toProfile profile_keeps (R.obj X) (R.obj Y)
  let both := mapMappingSpace (profileMarks A) measureLine measureKeeps X Y
  have equality : (originalTransport X Y).thenMap after = both :=
    mapMappingSpace_comp (spanMarks (A := A)) (transport (ends A)) transportKeeps
      (profileMarks A) toProfile profile_keeps X Y
  have square := (eval.map_comp (originalTransport X Y) after).symm.trans (congrArg eval.map equality)
  exact InvertibleSquare.top (square.trans (K.id_then (eval.map both)).symm) ⟨_, K.id_then _, K.id_then _⟩
    (profileHammockInverse (R.obj X) (R.obj Y)) (lineHammockInverse X Y)

/-- Equal strict transport gives a contractible actual full reduced
hammock for the original signed marks. -/
def originalPoint (X Y : Line (ends A)) (same : lineProfile X = lineProfile Y) :
    Inverse (eval.map (Simplicial.point (mappingSpace (originalMarks A) X Y))) := by
  let actual := mapMappingSpace (profileMarks A) measureLine measureKeeps X Y
  have target : Inverse (eval.map
      (Simplicial.point (mappingSpace (profileMarks A) (lineProfile X) (lineProfile Y)))) :=
    same ▸ mapInverse eval (discretePoint (lineProfile X))
  have reads : actual.thenMap (Simplicial.point _) = Simplicial.point _ := rfl
  exact reads ▸ nativeRealization.composed (lineHammockInverse X Y) target

private def fixed (twist : Bool) : Profile A := ⟨permutation A twist, ⟨permutationInverse A twist⟩⟩

/-- A common detected Boolean component suffices for contraction of
the original full signed hammock. -/
def detectedPoint (twist : Bool) (X Y : Line (ends A))
    (first : ∀ point, transportBit (spanOf (A := A) X) point = twist)
    (next : ∀ point, transportBit (spanOf (A := A) Y) point = twist) :
    Inverse (eval.map (Simplicial.point (mappingSpace (originalMarks A) X Y))) :=
  originalPoint X Y
    ((profile_is _ (fixed twist) ((graphCompatible_iff twist _).mpr first)).trans
      (profile_is _ (fixed twist) ((graphCompatible_iff twist _).mpr next)).symm)

/-- Different strict profiles have no original signed hammock
simplex in any degree. -/
theorem detected_of_simplex {n : Nat} (X Y : Line (ends A)) (simplex : Grade (originalMarks A) n X Y) :
    lineProfile X = lineProfile Y :=
  SignatureNativeDiscreteSpanHammocks.profile_of_simplex _ _ ((originalTransport X Y).apply simplex)

end
end NatCubical.Glue.Sections.SignatureNativeDiscreteLineHammocks

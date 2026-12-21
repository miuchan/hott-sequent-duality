import CubicalSignatureNativeBooleanProfileLines
import CubicalSignatureNativeMarkedTransportRowReduction
import CubicalSignatureNativeVaryingMarkedTransportRows
import CubicalSignatureMarkedDiagramRows
import SyntacticCwFHammockRelativeRoundTrip

namespace NatCubical.Glue.Sections.SignatureNativeBooleanProfileRows

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Model Arrow)
open SignatureNativeVaryingReedySpans (JointSpan transport)
open SignatureNativeBooleanProfileModels (BooleanEndpoints evaluated fromSpans intoSpans spanUnit spanUnit_marked span_round)
open SignatureNativeBooleanProfileLines (fromLines intoLines lineUnit lineUnit_marked line_round throughSpans)
open SignatureNativeVaryingBooleanProfiles (actionMatchingUniform)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation Inverse)
open GuardedCarrierReflection
open RoofNerves
open SignatureSimplicialFibrantReduction (nativeRealization)
open SyntacticCwF.Hammock (Marking)
open SyntacticCwF.Hammock (mapMappingSpace mapMappingSpace_comp)
open SyntacticCwF.Hammock.RelativeRoundTrip (inverseOfUnits)
open BrownDenominators (UniformFillers)

universe u j

noncomputable section

private def identify {C : SortCategory} {F : Functor C C} (same : F = Nerve.identity C) :
    Transformation (Nerve.identity C) F := by
  cases same
  exact ⟨C.id, fun f => (C.then_id f).trans (C.id_then f).symm⟩

private theorem identify_marked {C : SortCategory} (M : Marking C) {F : Functor C C}
    (same : F = Nerve.identity C) (X : C.Obj) : M.weak ((identify same).component X) := by
  cases same
  exact M.identity X

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} (E : BooleanEndpoints S)

private abbrev ends := evaluated E
private abbrev lines := SignatureNativePrefixCodeLineModels.category (ends E)
private abbrev spans := SignatureNativeVaryingReedySpans.category (ends E)
private abbrev profile := SignatureNativeBooleanProfileModels.marks E

section Read

variable (J : SortCategory.{j,j})
  (W : Marking (lines E)) (V : Marking (spans E))
  (keep : ∀ {X Y : Model (ends E)} (f : Arrow X Y), W.weak f → V.weak ((transport (ends E)).map f))
  (lineForward : ∀ {X Y : Model (ends E)} (f : Arrow X Y), W.weak f → (profile E).weak ((fromLines E).map f))
  (lineBackward : ∀ {X Y : SignatureNativeBooleanProfileModels.Object S} (f : SignatureNativeBooleanProfileModels.Move E X Y),
    (profile E).weak f → W.weak ((intoLines E).map f))
  (lineMarked : ∀ X, W.weak ((lineUnit E).component X))
  (spanForward : ∀ {X Y : JointSpan (ends E)} (f : (spans E).Hom X Y), V.weak f → (profile E).weak ((fromSpans E).map f))
  (spanBackward : ∀ {X Y : SignatureNativeBooleanProfileModels.Object S} (f : SignatureNativeBooleanProfileModels.Move E X Y),
    (profile E).weak f → V.weak ((intoSpans E).map f))
  (spanMarked : ∀ X, V.weak ((spanUnit E).component X))

private abbrev row := SignatureMarkedDiagramRows.map J W V (transport (ends E)) keep
private abbrev lineRead := SignatureMarkedDiagramRows.map J W (profile E) (fromLines E) lineForward
private abbrev spanRead := SignatureMarkedDiagramRows.map J V (profile E) (fromSpans E) spanForward

private def lineInverse : Inverse (nativeRealization.nerveFunctor.map (lineRead E J W lineForward)) :=
  SignatureMarkedDiagramRows.realizedInverse J W (profile E) lineForward lineBackward
    (lineUnit E) lineMarked (identify (line_round E)) (identify_marked (profile E) (line_round E))

private def spanInverse : Inverse (nativeRealization.nerveFunctor.map (spanRead E J V spanForward)) :=
  SignatureMarkedDiagramRows.realizedInverse J V (profile E) spanForward spanBackward
    (spanUnit E) spanMarked (identify (span_round E)) (identify_marked (profile E) (span_round E))

private theorem sameMap {C D : SortCategory.{u+1,u+1}} {M : Marking C} {N : Marking D}
    {F G : Functor C D} (same : F = G)
    (a : ∀ {X Y} (f : C.Hom X Y), M.weak f → N.weak (F.map f))
    (b : ∀ {X Y} (f : C.Hom X Y), M.weak f → N.weak (G.map f)) :
    SignatureMarkedDiagramRows.map J M N F a = SignatureMarkedDiagramRows.map J M N G b := by
  cases same
  rfl

private theorem compareRows :
    (row E J W V keep).comp (spanRead E J V spanForward) = lineRead E J W lineForward :=
  sameMap J (throughSpans E) (fun f mark => spanForward _ (keep f mark)) lineForward

private def rowInverse : Inverse (nativeRealization.nerveFunctor.map (row E J W V keep)) := by
  let eval := nativeRealization.nerveFunctor
  let K := SignatureSimplicialKanHomotopyCategory.category
  have square := (eval.map_comp (row E J W V keep) (spanRead E J V spanForward)).symm.trans
    (congrArg eval.map (compareRows E J W V keep lineForward spanForward))
  exact InvertibleSquare.top (square.trans (K.id_then _).symm) ⟨_, K.id_then _, K.id_then _⟩
    (spanInverse E J V spanForward spanBackward spanMarked) (lineInverse E J W lineForward lineBackward lineMarked)

end Read

private abbrev L := SignatureNativeMarkedTransportRowLifts.lineMarks (ends E)
private abbrev SMark := SignatureNativeMarkedTransportRowLifts.spanMarks (ends E)

/-- The actual coarse classification rows compare in all vertical
degrees, for any horizontal diagram and arbitrary earlier maps. No
endpoint map along those horizontal arrows need be uniform. -/
def coarseRowInverse (J : SortCategory.{j,j}) :
    Inverse (nativeRealization.nerveFunctor.map (SignatureNativeMarkedTransportRowReduction.onRows (ends E) J)) :=
  rowInverse E J (SignatureNativeVaryingMarkedTransportRows.lineMarks (ends E))
    (SignatureNativeVaryingMarkedTransportRows.spanMarks (ends E)) (fun _ mark => mark)
    (fun _ mark => mark) (fun _ mark => mark) (fun X => (lineUnit_marked E X).1)
    (fun _ mark => mark) (fun _ mark => mark) (fun X => (spanUnit_marked E X).1)

/-- Uniform relative matching lifts of the lower endpoint are
needed only along original earlier marks for the original-mark
comparison. The upper action imposes no additional filler premise. -/
abbrev LowerFills :=
  ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f →
    UniformFillers (over := SignatureNativeCodeLineTableMatching.matching (E.change false f)) Cofibrations.original

variable (fills : LowerFills E)

include fills in
private theorem keepsLine {X Y : SignatureNativeBooleanProfileModels.Object S}
    (f : SignatureNativeBooleanProfileModels.Move E X Y) (mark : (profile E).weak f) :
    (L E).weak ((intoLines E).map f) :=
  ⟨mark, ⟨actionMatchingUniform (S.change f.old) (E.change false f.old) X.profile Y.profile (fills f.old mark)⟩⟩

include fills in
private theorem keepsSpan {X Y : SignatureNativeBooleanProfileModels.Object S}
    (f : SignatureNativeBooleanProfileModels.Move E X Y) (mark : (profile E).weak f) :
    (SMark E).weak ((intoSpans E).map f) :=
  ⟨mark, ⟨fills f.old mark⟩⟩

/-- The actual original-mark classification comparison, over any
horizontal diagram, is an equivalence after realization. Both
original marked substitutions are used without replacing their
marking by the coarse one. -/
def originalRowInverse (J : SortCategory.{j,j}) :
    Inverse (nativeRealization.nerveFunctor.map
      (SignatureMarkedDiagramRows.map J (L E) (SMark E) (transport (ends E))
        (SignatureNativeVaryingSignedSpanCategory.transport_marked (ends E)))) :=
  rowInverse E J (L E) (SMark E) (SignatureNativeVaryingSignedSpanCategory.transport_marked (ends E))
    (fun _ mark => mark.1) (keepsLine E fills) (lineUnit_marked E)
    (fun _ mark => mark.1) (keepsSpan E fills) (spanUnit_marked E)

section Hammocks

private def retagInversion {C D : SortCategory.{u+1,u+1}} {M : Marking C} {N : Marking D}
    {F G : Functor C D} (same : F = G)
    (first : ∀ {X Y} (f : C.Hom X Y), M.weak f → N.weak (F.map f))
    (second : ∀ {X Y} (f : C.Hom X Y), M.weak f → N.weak (G.map f))
    (X Y : C.Obj) (known : Inverse (nativeRealization.functor.map (mapMappingSpace N G second X Y))) :
    Inverse (nativeRealization.functor.map (mapMappingSpace N F first X Y)) := by
  cases same
  exact known

private def hammockInverse
    (W : Marking (lines E)) (V : Marking (spans E))
    (keep : ∀ {X Y : Model (ends E)} (f : Arrow X Y), W.weak f → V.weak ((transport (ends E)).map f))
    (lineForward : ∀ {X Y : Model (ends E)} (f : Arrow X Y), W.weak f → (profile E).weak ((fromLines E).map f))
    (lineBackward : ∀ {X Y : SignatureNativeBooleanProfileModels.Object S} (f : SignatureNativeBooleanProfileModels.Move E X Y),
      (profile E).weak f → W.weak ((intoLines E).map f))
    (lineMarked : ∀ X, W.weak ((lineUnit E).component X))
    (spanForward : ∀ {X Y : JointSpan (ends E)} (f : (spans E).Hom X Y), V.weak f → (profile E).weak ((fromSpans E).map f))
    (spanBackward : ∀ {X Y : SignatureNativeBooleanProfileModels.Object S} (f : SignatureNativeBooleanProfileModels.Move E X Y),
      (profile E).weak f → V.weak ((intoSpans E).map f))
    (spanMarked : ∀ X, V.weak ((spanUnit E).component X))
    (X Y : Model (ends E)) :
    Inverse (nativeRealization.functor.map (mapMappingSpace V (transport (ends E)) keep X Y)) := by
  let eval := nativeRealization
  let F := transport (ends E)
  let G := fromSpans E
  let first := mapMappingSpace V F keep X Y
  let next := mapMappingSpace (profile E) G spanForward (F.obj X) (F.obj Y)
  let comp := mapMappingSpace (profile E) (F.comp G) (fun f mark => spanForward _ (keep f mark)) X Y
  have line : Inverse (eval.functor.map (mapMappingSpace (profile E) (fromLines E) lineForward X Y)) :=
    inverseOfUnits eval W (profile E) (fromLines E) (intoLines E) lineForward lineBackward (lineUnit E)
      lineMarked (identify (line_round E)) (identify_marked (profile E) (line_round E)) X Y
  have middle : Inverse (eval.functor.map comp) :=
    retagInversion (throughSpans E) (fun f mark => spanForward _ (keep f mark)) lineForward X Y line
  have right : Inverse (eval.functor.map next) :=
    inverseOfUnits eval V (profile E) G (intoSpans E) spanForward spanBackward (spanUnit E)
      spanMarked (identify (span_round E)) (identify_marked (profile E) (span_round E)) (F.obj X) (F.obj Y)
  have reads := (eval.functor.map_comp first next).symm.trans
    (congrArg eval.functor.map (mapMappingSpace_comp V F keep (profile E) G spanForward X Y))
  let K := SignatureSimplicialKanHomotopyCategory.category
  exact InvertibleSquare.top (reads.trans (K.id_then _).symm) ⟨_, K.id_then _, K.id_then _⟩ right middle

/-- Varying transport with the literal coarse marks induces an
equivalence on full reduced hammocks at any two actual line models. -/
def coarseHammockInverse (X Y : Model (ends E)) :
    Inverse (nativeRealization.functor.map (mapMappingSpace (SignatureNativeVaryingMarkedTransportRows.spanMarks (ends E))
      (transport (ends E)) (SignatureNativeVaryingMarkedTransportRows.transport_earlier_marked (ends E)) X Y)) :=
  hammockInverse E (SignatureNativeVaryingMarkedTransportRows.lineMarks (ends E))
    (SignatureNativeVaryingMarkedTransportRows.spanMarks (ends E)) (fun _ mark => mark)
    (fun _ mark => mark) (fun _ mark => mark) (fun X => (lineUnit_marked E X).1)
    (fun _ mark => mark) (fun _ mark => mark) (fun X => (spanUnit_marked E X).1) X Y

/-- Varying transport preserves the actual original unsaturated
reduced hammocks. Only the lower relative matching fillers on
earlier marked arrows enter the inverse. -/
def originalHammockInverse (X Y : Model (ends E)) :
    Inverse (nativeRealization.functor.map
      (mapMappingSpace (M := L E) (SMark E) (transport (ends E))
        (SignatureNativeVaryingSignedSpanCategory.transport_marked (ends E)) X Y)) :=
  hammockInverse E (L E) (SMark E) (SignatureNativeVaryingSignedSpanCategory.transport_marked (ends E))
    (fun _ mark => mark.1) (keepsLine E fills) (lineUnit_marked E)
    (fun _ mark => mark.1) (keepsSpan E fills) (spanUnit_marked E) X Y

/-- A marking comparison is inverted when both diagrams have the
    same realized readback into the original profile hammock. -/
private def widenThroughProfiles {C D : SortCategory.{u+1,u+1}}
    (small wide : Marking C) (profiles : Marking D) (read : Functor C D)
    (widen : ∀ {X Y} (f : C.Hom X Y), small.weak f → wide.weak f)
    (keep : ∀ {X Y} (f : C.Hom X Y), wide.weak f → profiles.weak (read.map f))
    (X Y : C.Obj)
    (left : Inverse (nativeRealization.functor.map (mapMappingSpace (M := small) profiles read
      (fun f h => keep f (widen f h)) X Y)))
    (right : Inverse (nativeRealization.functor.map (mapMappingSpace (M := wide) profiles read keep X Y))) :
    Inverse (nativeRealization.functor.map (mapMappingSpace wide (Nerve.identity C) widen X Y)) := by
  let R := nativeRealization.functor
  let K := SignatureSimplicialKanHomotopyCategory.category
  have reads := (R.map_comp _ _).symm.trans (congrArg R.map
    (mapMappingSpace_comp wide (Nerve.identity C) widen profiles read keep X Y))
  exact InvertibleSquare.top (reads.trans (K.id_then _).symm)
    ⟨_, K.id_then _, K.id_then _⟩ right left

/-- For actual moving Boolean lines, widening to earlier marks acts
    invertibly on the original unsaturated hammock spaces. -/
def lineMarkChangeInverse (X Y : Model (ends E)) :
    Inverse (nativeRealization.functor.map (mapMappingSpace (M := L E)
      (SignatureNativeVaryingMarkedTransportRows.lineMarks (ends E)) (Nerve.identity (lines E))
      (fun _ h => h.1) X Y)) :=
  let P := profile E
  let small := L E
  let wide := SignatureNativeVaryingMarkedTransportRows.lineMarks (ends E)
  let f := fromLines E
  let back := intoLines E
  let unit := identify (line_round E)
  widenThroughProfiles small wide P f (fun _ h => h.1) (fun _ h => h) X Y
    (inverseOfUnits nativeRealization small P f back (fun _ h => h.1) (keepsLine E fills)
      (lineUnit E) (lineUnit_marked E) unit (identify_marked P (line_round E)) X Y)
    (inverseOfUnits nativeRealization wide P f back (fun _ h => h) (fun _ h => h)
      (lineUnit E) (fun Z => (lineUnit_marked E Z).1) unit (identify_marked P (line_round E)) X Y)

/-- The same original marking comparison on the actual varying
    span hammocks with Boolean endpoint displays. -/
def spanMarkChangeInverse (X Y : JointSpan (ends E)) :
    Inverse (nativeRealization.functor.map (mapMappingSpace (M := SMark E)
      (SignatureNativeVaryingMarkedTransportRows.spanMarks (ends E)) (Nerve.identity (spans E))
      (fun _ h => h.1) X Y)) :=
  let P := profile E
  let small := SMark E
  let wide := SignatureNativeVaryingMarkedTransportRows.spanMarks (ends E)
  let f := fromSpans E
  let back := intoSpans E
  let unit := identify (span_round E)
  widenThroughProfiles small wide P f (fun _ h => h.1) (fun _ h => h) X Y
    (inverseOfUnits nativeRealization small P f back (fun _ h => h.1) (keepsSpan E fills)
      (spanUnit E) (spanUnit_marked E) unit (identify_marked P (span_round E)) X Y)
    (inverseOfUnits nativeRealization wide P f back (fun _ h => h) (fun _ h => h)
      (spanUnit E) (fun Z => (spanUnit_marked E Z).1) unit (identify_marked P (span_round E)) X Y)

end Hammocks

end
end NatCubical.Glue.Sections.SignatureNativeBooleanProfileRows

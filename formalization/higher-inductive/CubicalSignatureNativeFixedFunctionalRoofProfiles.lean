import CubicalSignatureNativeFixedFunctionalRoofReplacement
import CubicalSignatureNativeFixedSpanProfileChart
import CubicalSignatureNativeProfilePairMaps
import CubicalSignatureNativeFixedSpanClassificationSaturation

namespace NatCubical.Glue.Sections.SignatureNativeFixedFunctionalRoofProfiles

open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model Arrow Marked)
open SignatureNativeEndpointSpanReedyFunctor (ReedySpan category)
open SignatureNativeEndpointSpanReedyReplacement (joint joint_coordinate)
open SignatureNativeFixedSpanRelativeEquivalence (profile family read read_id read_comp readUniform)
open SignatureNativeFixedSpanMappingPaths (Functional joined joined_left joined_right pair_ext)
open SignatureNativeFixedSpanHammockEntrance (originalMarks)
open SignatureNativeFixedSpanProfileChart (install installedCover installedCover_marked installedCover_reads
  readInstalled nameInstalled read_name_installed name_read_installed write read_write read_injective write_marked)
open SignatureNativeFixedFunctionalRoofReplacement (WeakRoof)
open SignatureNativeProfilePairMaps (firstKan)
open SignatureNativeMappingPathUniformReflection (fixedProfileUniform)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation Inverse)
open RoofNerves
open OperationalHypercovers (Cocycle)
open BrownDenominators (UniformFillers)
open CubicalMaps (Iso)
open SyntacticCwF.Hammock.FunctionalReplacementComma (full)
open SyntacticCwF.Hammock (Marking)
open SignatureSimplicialFibrantReduction (nativeRealization)

universe u
noncomputable section

variable {A : Context.{u}} {ends : Bool → Model A} (X Y : ReedySpan ends)

abbrev FunctionalRoof := {roof : WeakRoof X Y // (originalMarks ends).weak roof.left ∧ Functional roof.left roof.right}

abbrev roofs := full (C := Cocycle.category.{u+1,u+1} (D := category ends)
    (SignatureNativeFixedSpanMappingPaths.allWeak ends).weak X Y)
  (fun roof => (originalMarks ends).weak roof.left ∧ Functional roof.left roof.right)

def profileEnds : Bool → Model (profile ends)
  | false => family Y
  | true => family X

abbrev nested := category (profileEnds X Y)

variable (roof : FunctionalRoof X Y)

/-- The functional right projection is uniform on its displayed
    paired profile, using the actual chosen joint Kan operation. -/
def exitUniform : UniformFillers (over := (read roof.val.right).value) Cofibrations.original :=
  fixedProfileUniform roof.val.right
    ((joined_left (read roof.val.right) (read roof.val.left)) ▸
      DependentSum.composedKan (firstKan (family Y) (family X)) (Classical.choice roof.property.2))

private def profileSpan : SignatureNativeFixedCodeLineTransport.EndpointSpan (profileEnds X Y) where
  apex := family roof.val.apex
  leg
    | false => read roof.val.right
    | true => read roof.val.left
  cover
    | false => ⟨exitUniform X Y roof⟩
    | true => ⟨readUniform roof.val.left (Classical.choice roof.property.1)⟩

private theorem joinRead :
    (joint (profileSpan X Y roof)).value = joined (read roof.val.right) (read roof.val.left) := by
  apply Map.equal_of_apply_eq
  intro n point
  apply pair_ext
  · exact (congrArg (fun map => map.value.apply point) (joint_coordinate (profileSpan X Y roof) false)).trans
      (congrArg (fun map => map.apply point) (joined_left (read roof.val.right) (read roof.val.left))).symm
  · exact (congrArg (fun map => map.value.apply point) (joint_coordinate (profileSpan X Y roof) true)).trans
      (congrArg (fun map => map.apply point) (joined_right (read roof.val.right) (read roof.val.left))).symm

/-- The actual functional roof is a jointly fibrant span over both
    entirely named endpoint profiles. -/
def view : ReedySpan (profileEnds X Y) :=
  ⟨profileSpan X Y roof, (joinRead X Y roof).symm ▸ Classical.choice roof.property.2⟩

variable {roof next : FunctionalRoof X Y} (move : (roofs X Y).Hom roof next)

def viewMove : (nested X Y).Hom (view X Y roof) (view X Y next) where
  value := read move.value
  commutes
    | false => (read_comp move.value next.val.right).symm.trans (congrArg read move.right)
    | true => (read_comp move.value next.val.left).symm.trans (congrArg read move.left)

theorem viewMove_marked (marked : (originalMarks ends).weak move.value) :
    (originalMarks (profileEnds X Y)).weak (viewMove X Y move) :=
  ⟨readUniform move.value (Classical.choice marked)⟩

def viewFunctor : Functor (roofs X Y) (nested X Y) where
  obj := view X Y
  map := viewMove X Y
  map_id roof := SignatureNativeFixedCodeLineTransport.SpanMove.ext _ (read_id roof.val.apex)
  map_comp f g := SignatureNativeFixedCodeLineTransport.SpanMove.ext _ (read_comp f.value g.value)

variable (U : ReedySpan (profileEnds X Y))

private abbrev slotCover : Arrow U.span.apex (family X) := U.span.leg true
private abbrev slotExit : Arrow U.span.apex (family Y) := U.span.leg false
private abbrev slotUniform := Classical.choice (U.span.cover true)

private abbrev installApex := install U.span.apex (slotCover X Y U) (slotUniform X Y U)
private abbrev readApex := readInstalled U.span.apex (slotCover X Y U) (slotUniform X Y U)
private abbrev nameApex := nameInstalled U.span.apex (slotCover X Y U) (slotUniform X Y U)

private abbrev installCover := installedCover U.span.apex (slotCover X Y U) (slotUniform X Y U)
private abbrev installExit := write ((readApex X Y U).thenFamily (slotExit X Y U))

private theorem cover_reads : read (installCover X Y U) = (readApex X Y U).thenFamily (slotCover X Y U) :=
  installedCover_reads _ _ _

private theorem exit_reads : read (installExit X Y U) = (readApex X Y U).thenFamily (slotExit X Y U) :=
  read_write _

private def chart : Iso (family (installApex X Y U)).family.total U.span.apex.family.total where
  forward := (readApex X Y U).value
  backward := (nameApex X Y U).value
  backward_forward point := congrArg (fun map => map.value.apply point) (name_read_installed _ _ _)
  forward_backward point := congrArg (fun map => map.value.apply point) (read_name_installed _ _ _)

private theorem installedGood : Functional (installCover X Y U) (installExit X Y U) := by
  let paired := joined (read (installExit X Y U)) (read (installCover X Y U))
  have pairRead : paired = (readApex X Y U).value.thenMap (joint U.span).value := by
    apply Map.equal_of_apply_eq
    intro d point
    apply pair_ext
    · exact (congrArg (fun map => map.apply point)
        (joined_left (read (installExit X Y U)) (read (installCover X Y U)))).trans
        ((congrArg (fun map => map.value.apply point) (exit_reads X Y U)).trans
          (congrArg (fun map => map.value.apply ((readApex X Y U).value.apply point)) (joint_coordinate U.span false)).symm)
    · exact (congrArg (fun map => map.apply point)
        (joined_right (read (installExit X Y U)) (read (installCover X Y U)))).trans
        ((congrArg (fun map => map.value.apply point) (cover_reads X Y U)).trans
          (congrArg (fun map => map.value.apply ((readApex X Y U).value.apply point)) (joint_coordinate U.span true)).symm)
  let e := chart X Y U
  have reads : e.over paired = (joint U.span).value := Map.equal_of_apply_eq fun x =>
    (congrArg (fun m => m.apply (e.backward.apply x)) pairRead).trans
      (congrArg (joint U.span).value.apply (e.forward_backward x))
  exact ⟨e.readKan _ (reads.symm ▸ U.kan)⟩

/-- An actual nested Reedy span reinstalls as an original functional
    roof, reading both old endpoint maps through the exact profile chart. -/
def installRoof : FunctionalRoof X Y :=
  ⟨⟨installApex X Y U, installCover X Y U, installExit X Y U, trivial⟩,
    installedCover_marked _ _ _, installedGood X Y U⟩

section ProfileMotion

variable {U V : ReedySpan (profileEnds X Y)} (f : (nested X Y).Hom U V)

private def rawMove : (category ends).Hom (installApex X Y U) (installApex X Y V) :=
  write (((readApex X Y U).thenFamily f.value).thenFamily (nameApex X Y V))

private theorem raw_reads : read (rawMove X Y f) = ((readApex X Y U).thenFamily f.value).thenFamily (nameApex X Y V) :=
  read_write _

private theorem raw_cover :
    (category ends).thenDo (rawMove X Y f) (installCover X Y V) = installCover X Y U := by
  apply read_injective
  exact (read_comp (rawMove X Y f) (installCover X Y V)).trans
    ((congrArg (read (rawMove X Y f)).thenFamily (cover_reads X Y V)).trans
      ((congrArg (fun m => m.thenFamily ((readApex X Y V).thenFamily (slotCover X Y V))) (raw_reads X Y f)).trans
        ((congrArg (fun m => (((readApex X Y U).thenFamily f.value).thenFamily m).thenFamily (slotCover X Y V))
          (read_name_installed _ _ _)).trans
          ((congrArg (readApex X Y U).thenFamily (f.commutes true)).trans (cover_reads X Y U).symm))))

private theorem raw_exit :
    (category ends).thenDo (rawMove X Y f) (installExit X Y V) = installExit X Y U := by
  apply read_injective
  exact (read_comp (rawMove X Y f) (installExit X Y V)).trans
    ((congrArg (read (rawMove X Y f)).thenFamily (exit_reads X Y V)).trans
      ((congrArg (fun m => m.thenFamily ((readApex X Y V).thenFamily (slotExit X Y V))) (raw_reads X Y f)).trans
        ((congrArg (fun m => (((readApex X Y U).thenFamily f.value).thenFamily m).thenFamily (slotExit X Y V))
          (read_name_installed _ _ _)).trans
          ((congrArg (readApex X Y U).thenFamily (f.commutes false)).trans (exit_reads X Y U).symm))))

def installMove : (roofs X Y).Hom (installRoof X Y U) (installRoof X Y V) :=
  ⟨rawMove X Y f, raw_cover X Y f, raw_exit X Y f⟩

def installFunctor : Functor (nested X Y) (roofs X Y) where
  obj := installRoof X Y
  map := installMove X Y
  map_id R := Cocycle.Refinement.ext _ (read_injective (by
    exact (raw_reads X Y ((nested X Y).id R)).trans
      ((name_read_installed _ _ _).trans (read_id (installApex X Y R)).symm)))
  map_comp {R S T} first next := Cocycle.Refinement.ext _ (read_injective (by
    refine (raw_reads X Y ((nested X Y).thenDo first next)).trans ?_
    have cancels := read_name_installed S.span.apex (slotCover X Y S) (slotUniform X Y S)
    have staged := congrArg (fun m =>
      (((((readApex X Y R).thenFamily first.value).thenFamily m).thenFamily next.value).thenFamily (nameApex X Y T)))
      cancels.symm
    exact staged.trans
      ((congrArg (((readApex X Y R).thenFamily first.value).thenFamily (nameApex X Y S)).thenFamily
        (raw_reads X Y next).symm).trans
        ((congrArg (fun m => m.thenFamily (read (rawMove X Y next))) (raw_reads X Y first).symm).trans
          (read_comp _ _).symm))))

end ProfileMotion

/-- A marked functional refinement is an actual originally marked
    native span map between the retained roof apices. -/
def roofMarks : Marking (roofs X Y) where
  weak f := (originalMarks ends).weak f.value
  identity R := (originalMarks ends).identity R.val.apex
  compose f g := (originalMarks ends).compose f g

private def isoUniform {U V : Presheaf.{u}} (e : Iso U V) :
    UniformFillers (over := e.forward) Cofibrations.original :=
  UniformFillers.retract (larger := Map.identityMap V) {
    intoDomain := e.forward
    backDomain := e.backward
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare _ := rfl
    backSquare := e.forward_backward
    domainCancel := e.backward_forward
    baseCancel _ := rfl } (UniformFillers.identity _ _)

theorem installMove_marked {U V : ReedySpan (profileEnds X Y)} (f : (nested X Y).Hom U V)
    (marked : (originalMarks (profileEnds X Y)).weak f) : (roofMarks X Y).weak (installMove X Y f) :=
  write_marked _ (((isoUniform (chart X Y U)).compose (Classical.choice marked)).compose (isoUniform (chart X Y V).symm))

private abbrev nameRoof (roof : FunctionalRoof X Y) := nameApex X Y (view X Y roof)

private def originalComponent (roof : FunctionalRoof X Y) :
    (roofs X Y).Hom roof (installRoof X Y (view X Y roof)) where
  value := write (nameRoof X Y roof)
  left := by
    apply read_injective
    exact (read_comp (write (nameRoof X Y roof)) (installCover X Y (view X Y roof))).trans
      ((congrArg (fun map => map.thenFamily (read (installCover X Y (view X Y roof)))) (read_write (nameRoof X Y roof))).trans
        ((congrArg (nameRoof X Y roof).thenFamily (cover_reads X Y (view X Y roof))).trans
          (congrArg (fun name => name.thenFamily (read roof.val.left)) (read_name_installed _ _ _))))
  right := by
    apply read_injective
    exact (read_comp (write (nameRoof X Y roof)) (installExit X Y (view X Y roof))).trans
      ((congrArg (fun map => map.thenFamily (read (installExit X Y (view X Y roof)))) (read_write (nameRoof X Y roof))).trans
        ((congrArg (nameRoof X Y roof).thenFamily (exit_reads X Y (view X Y roof))).trans
          (congrArg (fun name => name.thenFamily (read roof.val.right)) (read_name_installed _ _ _))))

private theorem original_natural {U V : FunctionalRoof X Y} (move : (roofs X Y).Hom U V) :
    (roofs X Y).thenDo move (originalComponent X Y V) =
      (roofs X Y).thenDo (originalComponent X Y U) (installMove X Y (viewMove X Y move)) := by
  apply Cocycle.Refinement.ext _
  apply read_injective
  exact (read_comp move.value (originalComponent X Y V).value).trans
    ((congrArg (read move.value).thenFamily (read_write (nameRoof X Y V))).trans
      ((congrArg (fun m => ((m.thenFamily (read move.value)).thenFamily (nameRoof X Y V)))
        (read_name_installed _ _ _).symm).trans
        ((congrArg (nameRoof X Y U).thenFamily (raw_reads X Y (viewMove X Y move)).symm).trans
          ((congrArg (fun m => m.thenFamily (read (rawMove X Y (viewMove X Y move)))) (read_write (nameRoof X Y U)).symm).trans
            (read_comp _ _).symm))))

/-- The round trip on original functional roofs has a strict natural
    comparison preserving both original marked legs. -/
def originalUnit : Transformation (Nerve.identity (roofs X Y)) ((viewFunctor X Y).comp (installFunctor X Y)) :=
  ⟨originalComponent X Y, original_natural X Y⟩

theorem originalUnit_marked (roof : FunctionalRoof X Y) : (roofMarks X Y).weak ((originalUnit X Y).component roof) :=
  write_marked (nameRoof X Y roof) (isoUniform (chart X Y (view X Y roof)).symm)

private def nestedComponent (U : ReedySpan (profileEnds X Y)) :
    (nested X Y).Hom U (view X Y (installRoof X Y U)) where
  value := nameApex X Y U
  commutes
    | false => (congrArg (nameApex X Y U).thenFamily (exit_reads X Y U)).trans
        (congrArg (fun name => name.thenFamily (slotExit X Y U)) (read_name_installed _ _ _))
    | true => (congrArg (nameApex X Y U).thenFamily (cover_reads X Y U)).trans
        (congrArg (fun name => name.thenFamily (slotCover X Y U)) (read_name_installed _ _ _))

private theorem nested_natural {U V : ReedySpan (profileEnds X Y)} (f : (nested X Y).Hom U V) :
    (nested X Y).thenDo f (nestedComponent X Y V) =
      (nested X Y).thenDo (nestedComponent X Y U) (viewMove X Y (installMove X Y f)) :=
  SignatureNativeFixedCodeLineTransport.SpanMove.ext _
    ((congrArg (fun move => ((move.thenFamily f.value).thenFamily (nameApex X Y V)))
      (read_name_installed _ _ _).symm).trans
      (congrArg (nameApex X Y U).thenFamily (raw_reads X Y f).symm))

/-- The round trip on profile spans also has an originally marked
    natural comparison, supplied by the inverse of the literal chart. -/
def nestedUnit : Transformation (Nerve.identity (nested X Y)) ((installFunctor X Y).comp (viewFunctor X Y)) :=
  ⟨nestedComponent X Y, nested_natural X Y⟩

theorem nestedUnit_marked (U : ReedySpan (profileEnds X Y)) :
    (originalMarks (profileEnds X Y)).weak ((nestedUnit X Y).component U) :=
  ⟨isoUniform (chart X Y U).symm⟩

end
end NatCubical.Glue.Sections.SignatureNativeFixedFunctionalRoofProfiles

import CubicalSignatureNativeDiscreteClockObstruction
import CubicalSignatureDiscreteRelabelUniformity

namespace NatCubical.Glue.Sections.SignatureNativeDiscreteClockUniformity

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixPaths (Diagram Name Index Total)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativeDependentSortDisplays (sigmaIso)
open SignatureNativeSetTransportProfiles (discrete)
open SignatureNativeStationaryGraphReceipts (labelled labelArrow labelPaths)
open SignatureNativeDiscreteClockObstruction (clock tag lowerLabel tag_clock bijective_of_uniform GraphFill)
open SignatureDiscreteRelabelUniformity (Bijective)
open SignatureNativePiClockComparison (clocked lowerDrop lowerDropLift evaluate)
open SignatureNativeCodeLinePullbacks (Cylinder)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open BrownMappingPaths (paths endpoint applyPaths)
open CubicalMaps (Iso)
open DependentProduct (ArgumentSection matchingArgument)

universe u
noncomputable section
set_option maxHeartbeats 1800000

variable {B : Context.{u}} {I J : SignatureNativeUniverseRoofs.Model B} {L M : Type u}
  (move : SignatureNativeUniverseRoofs.Arrow I J) (relabel : L → M)

private abbrev priorPrefix := Prefix.native B
private abbrev display := native (priorPrefix (B := B)).paths
private abbrev f := labelArrow move relabel
private abbrev path := (priorPrefix (B := B)).paths (f move relabel)
private abbrev X := labelled I L
private abbrev Y := labelled J M
private abbrev A := (path move relabel).apex
private abbrev apexFamily := (display (B := B)).family (A move relabel)
private abbrev targetFamily := (display (B := B)).family (Y (J := J) (M := M))
private abbrev indexClock := evaluate (path move relabel).indexLine

abbrev ClockPoint := (clocked (apexFamily move relabel)).family.total
abbrev Requests :=
  (targetFamily (J := J) (M := M)).family.projection.pullback (indexClock move relabel)
abbrev matching := matchingArgument (clock move relabel)

private abbrev labelChart (K : SignatureNativeUniverseRoofs.Model B) (D : Type u) :=
  sigmaIso K (discrete K.family.total D)

private abbrev readTarget :=
  ((display (B := B)).read (Y (J := J) (M := M))).forward.thenMap (labelChart J M).backward

private theorem readTarget_index {d : Nat} (point : (targetFamily (J := J) (M := M)).family.total.At d) :
    ((readTarget (J := J) (M := M)).apply point).1 = (targetFamily (J := J) (M := M)).family.projection.apply point :=
  congrArg (fun map => map.apply point) ((display (B := B)).over (Y (J := J) (M := M)))

private theorem readTarget_injective {d : Nat} :
    Function.Injective (@Map.apply _ _ (readTarget (J := J) (M := M)) d) :=
  fun _ _ same =>
    Function.LeftInverse.injective ((display (B := B)).read (Y (J := J) (M := M))).backward_forward
      (Function.LeftInverse.injective (labelChart J M).forward_backward same)

private def requestIndex : Map (Requests move relabel) (Index (A move relabel)) where
  apply point := point.val.1.1
  natural _ _ := rfl

private abbrev requestClock := (targetFamily (J := J) (M := M)).family.projection.pullbackProjection (indexClock move relabel)

variable (back : M → L) (reads : ∀ label, relabel (back label) = label)

private def lowerCap : Map (Requests move relabel) (Total (X (I := I) (L := L))) :=
  let paired : Map (Requests move relabel) (discrete I.family.total L).family.total :=
    ⟨fun point => ⟨(path move relabel).left.index.value.apply point.val.1.1, back (tag J point.val.2)⟩,
      fun point sub => Sigma.ext ((path move relabel).left.index.value.natural point.val.1.1 sub)
        (heq_of_eq (congrArg back (congrArg (fun value : (discrete J.family.total M).family.total.At _ => value.2)
          ((readTarget (J := J) (M := M)).natural point.val.2 sub))))⟩
  paired.thenMap (labelChart I L).forward

private def lowerLine : Map (Requests move relabel) (paths (Total (Y (J := J) (M := M)))) :=
  let paired : Map (Requests move relabel) (paths (discrete J.family.total M).family.total) :=
    ⟨fun point => ⟨(path move relabel).indexLine.apply point.val.1.1, tag J point.val.2⟩,
      fun {_ e} point sub => by
        have tags : tag J point.val.2 = tag J ((Requests move relabel).restrict point sub).val.2 :=
          congrArg (fun value : (discrete J.family.total M).family.total.At e => value.2)
            ((readTarget (J := J) (M := M)).natural point.val.2 sub)
        exact Sigma.ext ((path move relabel).indexLine.natural point.val.1.1 sub) (heq_of_eq tags)⟩
  paired.thenMap (applyPaths (labelChart J M).forward)

include reads in
private theorem lowerLine_lower :
    (lowerLine move relabel).thenMap (endpoint _ false) = (lowerCap move relabel back).thenMap (f move relabel).total.value := by
  apply Map.equal_of_apply_eq
  intro d point
  let whole : (discrete J.family.total M).family.total.At (d+1) :=
    ⟨(path move relabel).indexLine.apply point.val.1.1, tag J point.val.2⟩
  let target : (discrete J.family.total M).family.total.At d :=
    ⟨move.value.apply ((path move relabel).left.index.value.apply point.val.1.1), relabel (back (tag J point.val.2))⟩
  change (Total (Y (J := J) (M := M))).restrict ((labelChart J M).forward.apply whole) (CubeSub.close false) =
    (labelChart J M).forward.apply target
  have cap : (discrete J.family.total M).family.total.restrict whole (CubeSub.close false) = target :=
    Sigma.ext (congrArg (fun map => map.apply point.val.1.1) (path move relabel).index_lower)
      (heq_of_eq (reads (tag J point.val.2)).symm)
  exact ((labelChart J M).forward.natural whole (CubeSub.close false)).symm.trans
    (congrArg (labelChart J M).forward.apply cap)

/-- Name a whole path over the actual index trajectory, from the
    selected lower label from a right inverse of the relabelling. -/
def rawName : Map (Requests move relabel) (Total (A move relabel)) :=
  (path move relabel).read {
    index := requestIndex move relabel
    value := lowerCap move relabel back
    line := lowerLine move relabel
    over := Map.equal_of_apply_eq fun _ => rfl
    starts := lowerLine_lower move relabel back reads
    projects := Map.equal_of_apply_eq fun _ => rfl }

private theorem rawName_index :
    (rawName move relabel back reads).thenMap (A move relabel).projection.value = requestIndex move relabel :=
  (path move relabel).read_index _

private theorem rawName_left :
    (rawName move relabel back reads).thenMap (path move relabel).left.total.value = lowerCap move relabel back :=
  (path move relabel).read_left _

private abbrev packedName := (rawName move relabel back reads).thenMap ((display (B := B)).read (A move relabel)).backward

private theorem packedName_fits {d : Nat} (point : (Requests move relabel).At d) :
    (apexFamily move relabel).family.projection.apply ((packedName move relabel back reads).apply point) = point.val.1.1 :=
  (congrArg (fun map => map.apply ((rawName move relabel back reads).apply point))
    ((display (B := B)).backward_over (A move relabel))).trans
    (congrArg (fun map => map.apply point) (rawName_index move relabel back reads))

private def choose : Map (Requests move relabel) (ClockPoint move relabel) :=
  liftMap (lowerDropLift (apexFamily move relabel)) (requestClock move relabel)
    (packedName move relabel back reads) (packedName_fits move relabel back reads)

private theorem choose_parameter {d : Nat} (point : (Requests move relabel).At d) :
    (clocked (apexFamily move relabel)).family.projection.apply ((choose move relabel back reads).apply point) = point.val.1 :=
  (lowerDropLift (apexFamily move relabel)).lift_parameter _ _ (packedName_fits move relabel back reads point)

private def rawApex {d : Nat} (point : (ClockPoint move relabel).At d) : (Total (A move relabel)).At d :=
  ((display (B := B)).read (A move relabel)).forward.apply ((lowerDrop (apexFamily move relabel)).value.apply point)

private theorem rawApex_index {d : Nat} (point : (ClockPoint move relabel).At d) :
    (A move relabel).projection.value.apply (rawApex move relabel point) = point.1.1 :=
  (congrArg (fun map => map.apply ((lowerDrop (apexFamily move relabel)).value.apply point))
    ((display (B := B)).over (A move relabel))).trans ((lowerDrop (apexFamily move relabel)).over point)

private theorem lowerLabel_reads {d : Nat} (point : (ClockPoint move relabel).At d) :
    lowerLabel move relabel point =
      ((labelChart I L).backward.apply ((path move relabel).left.total.value.apply (rawApex move relabel point))).2 := by
  change ((labelChart I L).backward.apply
    (((display (B := B)).read (X (I := I) (L := L))).forward.apply
      (((display (B := B)).read (X (I := I) (L := L))).backward.apply _))).2 = _
  exact congrArg (fun value => ((labelChart I L).backward.apply value).2)
    (((display (B := B)).read (X (I := I) (L := L))).forward_backward _)

private theorem choose_apex {d : Nat} (point : (Requests move relabel).At d) :
    rawApex move relabel ((choose move relabel back reads).apply point) = (rawName move relabel back reads).apply point :=
  (congrArg ((display (B := B)).read (A move relabel)).forward.apply
    ((lowerDropLift (apexFamily move relabel)).lift_value _ _ (packedName_fits move relabel back reads point))).trans
    (((display (B := B)).read (A move relabel)).forward_backward _)

private theorem choose_label {d : Nat} (point : (Requests move relabel).At d) :
    lowerLabel move relabel ((choose move relabel back reads).apply point) = back (tag J point.val.2) :=
  (lowerLabel_reads move relabel _).trans
    ((congrArg (fun value => ((labelChart I L).backward.apply ((path move relabel).left.total.value.apply value)).2)
      (choose_apex move relabel back reads point)).trans
      (congrArg (fun map => ((labelChart I L).backward.apply (map.apply point)).2)
        (rawName_left move relabel back reads)))

/-- A right inverse of the discrete label map supplies a natural
    section of the original native whole-clock matching map. -/
def sectionChoice : ArgumentSection (clock move relabel) where
  choose := choose move relabel back reads
  reads := by
    apply Map.equal_of_apply_eq
    intro d point
    let chosen := (choose move relabel back reads).apply point
    apply Subtype.ext
    change ((clocked (apexFamily move relabel)).family.projection.apply chosen, (clock move relabel).value.apply chosen) = point.val
    refine Prod.ext (choose_parameter move relabel back reads point) ?_
    apply readTarget_injective
    apply Sigma.ext
    · exact (readTarget_index ((clock move relabel).value.apply chosen)).trans
        (((clock move relabel).over chosen).trans
          ((congrArg (indexClock move relabel).apply (choose_parameter move relabel back reads point)).trans
            (point.property.symm.trans (readTarget_index point.val.2).symm)))
    · exact heq_of_eq ((tag_clock move relabel chosen).trans
        ((congrArg relabel (choose_label move relabel back reads point)).trans (reads (tag J point.val.2))))


section Injective

variable (injective : Function.Injective relabel)

include injective in
/-- At any generalized clock, two original matching values with the
    same request have the same lower label and the same entire
    target path. -/
theorem matching_injective {d : Nat} {first last : (ClockPoint move relabel).At d}
    (same : (matching move relabel).apply first = (matching move relabel).apply last) : first = last := by
  let earlier := rawApex move relabel first
  let later := rawApex move relabel last
  have parameters : first.1 = last.1 := congrArg (fun value => value.val.1) same
  have targets : (clock move relabel).value.apply first = (clock move relabel).value.apply last :=
    congrArg (fun value => value.val.2) same
  have index : (A move relabel).projection.value.apply earlier = (A move relabel).projection.value.apply later :=
    (rawApex_index move relabel first).trans ((congrArg Prod.fst parameters).trans (rawApex_index move relabel last).symm)
  have tags : lowerLabel move relabel first = lowerLabel move relabel last := injective
    ((tag_clock move relabel first).symm.trans ((congrArg (tag J) targets).trans (tag_clock move relabel last)))
  let left := (path move relabel).left
  have capIndex : (X (I := I) (L := L)).projection.value.apply (left.total.value.apply earlier) =
      (X (I := I) (L := L)).projection.value.apply (left.total.value.apply later) :=
    (left.commutes_at earlier).symm.trans ((congrArg left.index.value.apply index).trans (left.commutes_at later))
  have cap : left.total.value.apply earlier = left.total.value.apply later :=
    Function.LeftInverse.injective (labelChart I L).forward_backward
      (Sigma.ext capIndex (heq_of_eq ((lowerLabel_reads move relabel first).symm.trans
        (tags.trans (lowerLabel_reads move relabel last)))))
  have whole : (path move relabel).totalLine.apply earlier = (path move relabel).totalLine.apply later :=
    labelPaths J M
      ((congrArg (fun map => map.apply earlier) (path move relabel).projects).trans
        ((congrArg (path move relabel).indexLine.apply index).trans
          (congrArg (fun map => map.apply later) (path move relabel).projects).symm))
      ((congrArg (fun map => map.apply earlier) (path move relabel).total_lower).trans
        ((congrArg (f move relabel).total.value.apply cap).trans
          (congrArg (fun map => map.apply later) (path move relabel).total_lower).symm))
  have named : earlier = later := SignatureNativeDependentPathNames.ext_at (f move relabel) index cap whole
  exact (lowerDropLift (apexFamily move relabel)).ext parameters
    (Function.LeftInverse.injective ((display (B := B)).read (A move relabel)).backward_forward named)

end Injective

section Uniform

private def uniformOfIso {A D : Context.{u}} (iso : Iso A D) (cof : Cofibrations) :
    UniformFillers (over := iso.forward) cof :=
  UniformFillers.retract (larger := Map.identityMap D) {
    intoDomain := iso.forward
    backDomain := iso.backward
    intoBase := Map.identityMap D
    backBase := Map.identityMap D
    intoSquare _ := rfl
    backSquare := iso.forward_backward
    domainCancel := iso.backward_forward
    baseCancel _ := rfl } (UniformFillers.identity D cof)

/-- The actual whole native clock matching map is a cubical
    isomorphism for a bijective relabelling. -/
def matchingIso (bijective : Bijective relabel) : Iso (ClockPoint move relabel) (Requests move relabel) :=
  let inverse := fun label => Classical.choose (bijective.2 label)
  let sectioned := sectionChoice move relabel inverse (fun label => Classical.choose_spec (bijective.2 label))
  { forward := matching move relabel
    backward := sectioned.choose
    backward_forward point := matching_injective move relabel bijective.1
      (congrArg (fun map => map.apply ((matching move relabel).apply point)) sectioned.reads)
    forward_backward point := congrArg (fun map => map.apply point) sectioned.reads }

def uniformOfBijective (bijective : Bijective relabel) (cof : Cofibrations) :
    UniformFillers (over := matching move relabel) cof :=
  uniformOfIso (matchingIso move relabel bijective) cof

private theorem noRequests (empty : ¬ Nonempty (I.family.total.At 0)) {d : Nat} (point : (Requests move relabel).At d) :
    False :=
  empty ⟨I.family.total.restrict ((path move relabel).left.index.value.apply point.val.1.1) (fun _ => .bottom)⟩

def emptyIso (empty : ¬ Nonempty (I.family.total.At 0)) : Iso (ClockPoint move relabel) (Requests move relabel) where
  forward := matching move relabel
  backward := ⟨fun point => (noRequests move relabel empty point).elim, fun point _ => (noRequests move relabel empty point).elim⟩
  backward_forward point := (noRequests move relabel empty ((matching move relabel).apply point)).elim
  forward_backward point := (noRequests move relabel empty point).elim

def uniformOfEmpty (empty : ¬ Nonempty (I.family.total.At 0)) (cof : Cofibrations) :
    UniformFillers (over := matching move relabel) cof :=
  uniformOfIso (emptyIso move relabel empty) cof

theorem uniform_iff_at_vertex (vertex : I.family.total.At 0) :
    Nonempty (UniformFillers (over := matching move relabel) Cofibrations.original) ↔ Bijective relabel :=
  ⟨fun ⟨fills⟩ => bijective_of_uniform move relabel vertex fills,
    fun bijective => ⟨uniformOfBijective move relabel bijective Cofibrations.original⟩⟩

theorem graphUniform_iff_at_vertex (vertex : I.family.total.At 0) :
    Nonempty (GraphFill move relabel) ↔ Bijective relabel :=
  ⟨fun ⟨fills⟩ => bijective_of_uniform move relabel vertex (fills.original move relabel),
    fun bijective => ⟨uniformOfBijective move relabel bijective _⟩⟩

theorem uniform_iff :
    Nonempty (UniformFillers (over := matching move relabel) Cofibrations.original) ↔
      (Nonempty (I.family.total.At 0) → Bijective relabel) := by
  constructor
  · rintro ⟨fills⟩ ⟨vertex⟩
    exact bijective_of_uniform move relabel vertex fills
  · intro condition
    by_cases inhabited : Nonempty (I.family.total.At 0)
    · exact ⟨uniformOfBijective move relabel (condition inhabited) Cofibrations.original⟩
    · exact ⟨uniformOfEmpty move relabel inhabited Cofibrations.original⟩

end Uniform

end
end NatCubical.Glue.Sections.SignatureNativeDiscreteClockUniformity

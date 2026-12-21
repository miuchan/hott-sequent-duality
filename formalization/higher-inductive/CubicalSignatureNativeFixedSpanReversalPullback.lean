import CubicalSignatureNativeProfilePairMaps
import CubicalSignatureNativeProfilePullbacks
import CubicalSignatureNativeFixedSpanProfileChart

namespace NatCubical.Glue.Sections.SignatureNativeFixedSpanReversalPullback

open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model Arrow Marked)
open SignatureNativeEndpointSpanReedyFunctor (ReedySpan category)
open SignatureNativeFixedSpanRelativeEquivalence (family read read_id read_comp readUniform relativeInverse)
open SignatureNativeFixedSpanProfileChart (write read_write read_injective install installedCover
  installedCover_marked installedCover_reads nameInstalled readInstalled read_name_installed name_read_installed)
open SignatureNativeFixedSpanMappingPaths (allWeak Functional joined)
open SignatureNativeProfilePairMaps (pair pair_first pair_second first second hom_ext map_first map_second secondKan)
open SignatureNativeProfilePullbacks (cancelRight)
open SignatureNativeRelativeMappingPathContraction (QuasiInverse)
open SignatureNativeMappingPathUniformReflection (uniformOfQuasiInverse)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open SyntacticCwF.Hammock
open Reversals (WeakArrow Reversal FibreMove CartesianAlong)

universe u
noncomputable section

variable {A : Context.{u}} {ends : Bool → Model A}

abbrev Marks {X Y : ReedySpan ends} (arrow : (category ends).Hom X Y) :=
  SignatureNativeReedyEndpointSpans.marks ends arrow
abbrev Weak := WeakArrow (allWeak ends)
abbrev Object (arrow : Weak (ends := ends)) := Reversal (Marks (ends := ends)) Functional arrow

private abbrev spans := category ends
local infixr:70 " ≫ " => spans.thenDo

variable {a b : Weak (ends := ends)} (square : WeakArrow.Square a b) (target : Object b)

abbrev oldJoint := pair (read target.exit) (read target.cover)
abbrev oldKan := Classical.choice target.functional

abbrev change := SignatureNativeProfilePairMaps.map (read square.source) (read square.target)

private abbrev body := SignatureNativeProfilePullbacks.model (change square) (oldJoint target) (oldKan target)
private abbrev oldSide := SignatureNativeProfilePullbacks.right (change square) (oldJoint target) (oldKan target)
private abbrev joint := SignatureNativeProfilePullbacks.left (change square) (oldJoint target) (oldKan target)
private abbrev cone := SignatureNativeProfilePullbacks.total (change square) (oldJoint target) (oldKan target)

private abbrev pullCover := (joint square target).thenFamily (second (family a.source) (family a.target))
private abbrev pullExit := (joint square target).thenFamily (first (family a.source) (family a.target))

private theorem coneReads : (joint square target).thenFamily (change square) = (oldSide square target).thenFamily (oldJoint target) :=
  FamilyMap.equal_of_value_eq fun point => congrArg (fun map => map.apply point) (cone square target).square

theorem cover_square : (pullCover square target).thenFamily (read square.target) =
    (oldSide square target).thenFamily (read target.cover) :=
  (congrArg (joint square target).thenFamily (map_second (read square.source) (read square.target)).symm).trans
    ((congrArg (fun name => name.thenFamily (second (family b.source) (family b.target))) (coneReads square target)).trans
      (congrArg (oldSide square target).thenFamily (pair_second (read target.exit) (read target.cover))))

theorem exit_square : (pullExit square target).thenFamily (read square.source) =
    (oldSide square target).thenFamily (read target.exit) :=
  (congrArg (joint square target).thenFamily (map_first (read square.source) (read square.target)).symm).trans
    ((congrArg (fun name => name.thenFamily (first (family b.source) (family b.target))) (coneReads square target)).trans
      (congrArg (oldSide square target).thenFamily (pair_first (read target.exit) (read target.cover))))

private def comparisonInverse : QuasiInverse (oldSide square target) :=
  SignatureNativeProfileRightProper.rightProper (change square) (oldJoint target)
    (joint square target) (oldSide square target) (cone square target) (oldKan target)
    (SignatureNativeProfilePairMaps.mapInverse (relativeInverse square.source) (relativeInverse square.target))

private def coverInverse : QuasiInverse (pullCover square target) :=
  let previous := QuasiInverse.ofUniform (readUniform target.cover (Classical.choice target.coverIn))
  let both := (comparisonInverse square target).thenMap previous
  cancelRight (relativeInverse square.target) ((cover_square square target).symm ▸ both)

private def pullCoverUniform : UniformFillers (over := (pullCover square target).value) Cofibrations.original :=
  uniformOfQuasiInverse (pullCover square target)
    (DependentSum.composedKan (secondKan (family a.source) (family a.target))
      (SignatureNativeProfilePullbacks.leftKan (change square) (oldJoint target) (oldKan target)))
    (coverInverse square target)

/-- The selected relative pullback becomes an actual jointly fibrant
    span with both original signed legs. -/
def apex : ReedySpan ends :=
  install (body square target) (pullCover square target) (pullCoverUniform square target)

private abbrev readApex := readInstalled (body square target) (pullCover square target) (pullCoverUniform square target)
private abbrev nameApex := nameInstalled (body square target) (pullCover square target) (pullCoverUniform square target)

def cover : spans.Hom (apex square target) a.target :=
  installedCover (body square target) (pullCover square target) (pullCoverUniform square target)

def exit : spans.Hom (apex square target) a.source :=
  write ((readApex square target).thenFamily (pullExit square target))

def comparison : spans.Hom (apex square target) target.apex :=
  write ((readApex square target).thenFamily (oldSide square target))

theorem cover_reads : read (cover square target) = (readApex square target).thenFamily (pullCover square target) :=
  installedCover_reads (body square target) (pullCover square target) (pullCoverUniform square target)

theorem exit_reads : read (exit square target) = (readApex square target).thenFamily (pullExit square target) :=
  read_write _

theorem comparison_reads : read (comparison square target) = (readApex square target).thenFamily (oldSide square target) :=
  read_write _

theorem mapped_cover : comparison square target ≫ target.cover = cover square target ≫ square.target := by
  apply read_injective
  exact (read_comp (comparison square target) target.cover).trans
    ((congrArg (fun m => m.thenFamily (read target.cover)) (comparison_reads square target)).trans
      ((congrArg (readApex square target).thenFamily (cover_square square target).symm).trans
        ((congrArg (fun m => m.thenFamily (read square.target)) (cover_reads square target).symm).trans
          (read_comp (cover square target) square.target).symm)))

theorem mapped_exit : comparison square target ≫ target.exit = exit square target ≫ square.source := by
  apply read_injective
  exact (read_comp (comparison square target) target.exit).trans
    ((congrArg (fun m => m.thenFamily (read target.exit)) (comparison_reads square target)).trans
      ((congrArg (readApex square target).thenFamily (exit_square square target).symm).trans
        ((congrArg (fun m => m.thenFamily (read square.source)) (exit_reads square target).symm).trans
          (read_comp (exit square target) square.source).symm)))

theorem cover_marked : Marks (cover square target) :=
  installedCover_marked (body square target) (pullCover square target) (pullCoverUniform square target)

theorem functional : Functional (cover square target) (exit square target) := by
  let together := joined (read (exit square target)) (read (cover square target))
  have full : pair (read (exit square target)) (read (cover square target)) =
      (readApex square target).thenFamily (joint square target) := by
    apply hom_ext
    · exact (pair_first _ _).trans (exit_reads square target)
    · exact (pair_second _ _).trans (cover_reads square target)
  let e : CubicalMaps.Iso (family (apex square target)).family.total (body square target).family.total :=
    ⟨(readApex square target).value, (nameApex square target).value,
      fun x => congrArg (fun m => m.value.apply x) (name_read_installed _ _ _),
      fun x => congrArg (fun m => m.value.apply x) (read_name_installed _ _ _)⟩
  have exactJoint : e.over together = (joint square target).value :=
    Map.equal_of_apply_eq fun x =>
      (congrArg (fun m => m.value.apply (e.backward.apply x)) full).trans
        (congrArg (joint square target).value.apply (e.forward_backward x))
  exact ⟨e.readKan together (exactJoint.symm ▸ SignatureNativeProfilePullbacks.leftKan _ _ _)⟩

private theorem read_square {R S T U : ReedySpan ends} {f : spans.Hom R S} {g : spans.Hom S U}
    {h : spans.Hom R T} {k : spans.Hom T U} (equal : f ≫ g = h ≫ k) :
    (read f).thenFamily (read g) = (read h).thenFamily (read k) :=
  (read_comp f g).symm.trans ((congrArg read equal).trans (read_comp h k))

private theorem through {R S T U : ReedySpan ends} (f : spans.Hom R S) {g : spans.Hom S T} {h : spans.Hom T U}
    {m : spans.Hom S U} (reads : g ≫ h = m) : (f ≫ g) ≫ h = f ≫ m :=
  (spans.assoc _ _ _).trans (congrArg (spans.thenDo f) reads)

section Probes

variable {R : ReedySpan ends}
  (upper : spans.Hom R a.target) (lower : spans.Hom R a.source) (h : spans.Hom R target.apex)
  (coverRead : h ≫ target.cover = upper ≫ square.target)
  (exitRead : h ≫ target.exit = lower ≫ square.source)

private abbrev pairName := pair (read lower) (read upper)

include coverRead exitRead in
private theorem fits : (pairName upper lower).thenFamily (change square) = (read h).thenFamily (oldJoint target) :=
  hom_ext
    ((congrArg (pairName upper lower).thenFamily (map_first (read square.source) (read square.target))).trans
      ((congrArg (fun m => m.thenFamily (read square.source)) (pair_first (read lower) (read upper))).trans
        ((read_square exitRead).symm.trans (congrArg (read h).thenFamily (pair_first (read target.exit) (read target.cover))).symm)))
    ((congrArg (pairName upper lower).thenFamily (map_second (read square.source) (read square.target))).trans
      ((congrArg (fun m => m.thenFamily (read square.target)) (pair_second (read lower) (read upper))).trans
        ((read_square coverRead).symm.trans (congrArg (read h).thenFamily (pair_second (read target.exit) (read target.cover))).symm)))

private abbrev profileLift := SignatureNativeProfilePullbacks.lift (change square) (oldJoint target) (oldKan target)
  (pairName upper lower) (read h) (fits square target upper lower h coverRead exitRead)

/-- The actual ambient pullback lifts a compatible probe from any native span. -/
def lift : spans.Hom R (apex square target) :=
  write ((profileLift square target upper lower h coverRead exitRead).thenFamily (nameApex square target))

private theorem lift_reads : (read (lift square target upper lower h coverRead exitRead)).thenFamily (readApex square target) =
    profileLift square target upper lower h coverRead exitRead :=
  (congrArg (fun m => m.thenFamily (readApex square target)) (read_write (X := R) (Y := apex square target)
    ((profileLift square target upper lower h coverRead exitRead).thenFamily (nameApex square target)))).trans
    (congrArg (profileLift square target upper lower h coverRead exitRead).thenFamily (read_name_installed _ _ _))

private theorem profileLift_left :
    (profileLift square target upper lower h coverRead exitRead).thenFamily (joint square target) = pairName upper lower :=
  SignatureNativeProfilePullbacks.lift_left (change square) (oldJoint target) (oldKan target)
    (pairName upper lower) (read h) (fits square target upper lower h coverRead exitRead)

theorem lift_cover : lift square target upper lower h coverRead exitRead ≫ cover square target = upper := by
  let name := lift square target upper lower h coverRead exitRead
  apply read_injective
  exact (read_comp name (cover square target)).trans
    ((congrArg (read name).thenFamily (cover_reads square target)).trans
      ((congrArg (fun m => m.thenFamily (pullCover square target)) (lift_reads square target upper lower h coverRead exitRead)).trans
        ((congrArg (fun m => m.thenFamily (second (family a.source) (family a.target)))
          (profileLift_left square target upper lower h coverRead exitRead)).trans (pair_second (read lower) (read upper)))))

theorem lift_exit : lift square target upper lower h coverRead exitRead ≫ exit square target = lower := by
  let name := lift square target upper lower h coverRead exitRead
  apply read_injective
  exact (read_comp name (exit square target)).trans
    ((congrArg (read name).thenFamily (exit_reads square target)).trans
      ((congrArg (fun m => m.thenFamily (pullExit square target)) (lift_reads square target upper lower h coverRead exitRead)).trans
        ((congrArg (fun m => m.thenFamily (first (family a.source) (family a.target)))
          (profileLift_left square target upper lower h coverRead exitRead)).trans (pair_first (read lower) (read upper)))))

theorem lift_comparison : lift square target upper lower h coverRead exitRead ≫ comparison square target = h := by
  let name := lift square target upper lower h coverRead exitRead
  apply read_injective
  exact (read_comp name (comparison square target)).trans
    ((congrArg (read name).thenFamily (comparison_reads square target)).trans
      ((congrArg (fun m => m.thenFamily (oldSide square target)) (lift_reads square target upper lower h coverRead exitRead)).trans
        (SignatureNativeProfilePullbacks.lift_right _ _ _ _ _ _)))

end Probes

private theorem apex_ext {W : ReedySpan ends} {f g : spans.Hom W (apex square target)}
    (sameCover : f ≫ cover square target = g ≫ cover square target)
    (sameExit : f ≫ exit square target = g ≫ exit square target)
    (sameComparison : f ≫ comparison square target = g ≫ comparison square target) : f = g := by
  have previous : ((read f).thenFamily (readApex square target)).thenFamily (joint square target) =
      ((read g).thenFamily (readApex square target)).thenFamily (joint square target) :=
    hom_ext ((congrArg (read f).thenFamily (exit_reads square target)).symm.trans
      ((read_square sameExit).trans (congrArg (read g).thenFamily (exit_reads square target))))
      ((congrArg (read f).thenFamily (cover_reads square target)).symm.trans
        ((read_square sameCover).trans (congrArg (read g).thenFamily (cover_reads square target))))
  have next : ((read f).thenFamily (readApex square target)).thenFamily (oldSide square target) =
      ((read g).thenFamily (readApex square target)).thenFamily (oldSide square target) :=
    (congrArg (read f).thenFamily (comparison_reads square target)).symm.trans
      ((read_square sameComparison).trans (congrArg (read g).thenFamily (comparison_reads square target)))
  have same := SignatureNativeProfilePullbacks.hom_ext (change square) (oldJoint target) (oldKan target) previous next
  apply read_injective
  exact (congrArg (read f).thenFamily (name_read_installed _ _ _)).symm.trans
    ((congrArg (fun m => m.thenFamily (nameApex square target)) same).trans
      (congrArg (read g).thenFamily (name_read_installed _ _ _)))

private theorem graph_cover : (square.source ≫ target.unit) ≫ target.cover = a.value ≫ square.target :=
  (through square.source target.coverRead).trans square.commutes.symm

private theorem graph_exit : (square.source ≫ target.unit) ≫ target.exit = spans.id a.source ≫ square.source :=
  (through square.source target.exitRead).trans ((spans.then_id _).trans (spans.id_then _).symm)

private abbrev graph := lift square target a.value (spans.id a.source) (square.source ≫ target.unit)
  (graph_cover square target) (graph_exit square target)

private theorem graph_cover_reads : graph square target ≫ cover square target = a.value :=
  lift_cover square target _ _ _ _ _

private theorem graph_exit_reads : graph square target ≫ exit square target = spans.id a.source :=
  lift_exit square target _ _ _ _ _

private theorem graph_comparison : graph square target ≫ comparison square target = square.source ≫ target.unit :=
  lift_comparison square target _ _ _ _ _

/-- The strict graph unit in the chosen native functional pullback. -/
def pull : Object a where
  apex := apex square target
  cover := cover square target
  exit := exit square target
  coverIn := cover_marked square target
  functional := functional square target
  unit := graph square target
  unitWeak := trivial
  coverRead := graph_cover_reads square target
  exitRead := graph_exit_reads square target

section ReversalLift

variable {source : Object a} (h : spans.Hom source.apex target.apex)
  (coverRead : h ≫ target.cover = source.cover ≫ square.target)
  (exitRead : h ≫ target.exit = source.exit ≫ square.source)
  (unitRead : source.unit ≫ h = square.source ≫ target.unit)

private abbrev lifted := lift square target source.cover source.exit h coverRead exitRead

include unitRead in
private theorem lifted_unit : source.unit ≫ lifted square target h coverRead exitRead = graph square target :=
  apex_ext square target
    ((through source.unit (lift_cover square target _ _ _ _ _)).trans (source.coverRead.trans (graph_cover_reads square target).symm))
    ((through source.unit (lift_exit square target _ _ _ _ _)).trans (source.exitRead.trans (graph_exit_reads square target).symm))
    ((through source.unit (lift_comparison square target _ _ _ _ _)).trans (unitRead.trans (graph_comparison square target).symm))

private def liftReversal : FibreMove source (pull square target) :=
  ⟨lifted square target h coverRead exitRead, lift_cover square target _ _ _ _ _, lift_exit square target _ _ _ _ _,
    lifted_unit square target h coverRead exitRead unitRead⟩

private theorem liftReversal_unique (other : FibreMove source (pull square target))
    (reads : other.apex ≫ comparison square target = h) : other = liftReversal square target h coverRead exitRead unitRead :=
  FibreMove.ext (apex_ext square target (other.cover.trans (lift_cover square target _ _ _ _ _).symm)
    (other.exit.trans (lift_exit square target _ _ _ _ _).symm)
    (reads.trans (lift_comparison square target _ _ _ _ _).symm))

end ReversalLift

/-- The chosen native functional reversal is Cartesian over every strict
    weak square at fixed signed endpoints, with both triangles and the unit. -/
def cartesian : CartesianAlong square target where
  pull := pull square target
  comparison := comparison square target
  cover := mapped_cover square target
  exit := mapped_exit square target
  unit := graph_comparison square target
  lift := liftReversal square target
  lift_factors h l r _ := lift_comparison square target _ _ h l r
  lift_unique := liftReversal_unique square target

end
end NatCubical.Glue.Sections.SignatureNativeFixedSpanReversalPullback

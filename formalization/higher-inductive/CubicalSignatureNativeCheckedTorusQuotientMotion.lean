import CubicalSignatureNativeCheckedTorusJointReplacement
import CubicalSignatureNativeSqueezedAttachmentUniform
import CubicalSignatureNativeTorusStructuralSection

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusQuotientMotion

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeCheckedTorusFifthStrict (CheckedBoundary)
open SignatureNativeCheckedTorusRecordedGuard (Recorded seedIn horns)
open SignatureNativeCheckedTorusHornReplacement (Original Q atQ hornEnd)
open SignatureNativeCheckedTorusJointReplacement (Compatible hornTrack hornTrack_end destination)
open SignatureNativeTorusStructuralQuotient
  (Fifth Filled Invariant factor factor_reads filledQuotient fifthBoundary fifthQuotient fifth_seed selected_reads_exact)
open SignatureNativeTorusHornAttachment (FilledWedge Names)
open SignatureNativeTorusStructuralClock (squareClock filler_invariant)
open SignatureNativeTorusCheckedHornNames (fillerMap selected_reads)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeRawTorusProduct (boundaryInclusion)
open SignatureNativePrefixRelativeMapSpaces (Product snd tensor)
open SignatureNativePrefixCellAttachment (seed)
open SignatureNativeSqueezedAttachmentUniform (pushout_seed boundary)
open SignatureNativeUniformNameMotion (extend)
open SignatureNativeTorusStructuralSection (filledSection filled_retraction)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u

noncomputable section

variable (S : CheckedBoundary.{u}) (old : Original S)
  {V : Context.{u}} (joint : Map S.E V) (kan : Kan Cofibrations.original joint)
  (fits : Compatible S old joint)

include fits in
/-- The actual joint target descends as soon as the checked horns have
    the prescribed observations. The raw old name can still vary
    inside those same joint fibres. -/
theorem destination_invariant : Invariant (destination S old joint) := by
  intro order
  have hornRead : (Names.read ((atQ S seedIn).thenMap (destination S old joint))).onFiller order =
      (fillerMap S.reader order).thenMap joint :=
    (congrArg (fun value => (Names.read value).onFiller order) fits.symm).trans
      (congrArg (fun names => (names.onFiller order).thenMap joint) (selected_reads S.reader))
  exact (congrArg (atQ S squareClock.{u}).thenMap hornRead).trans
    ((congrArg (fun map => map.thenMap joint) (filler_invariant S.reader order)).trans hornRead.symm)

variable (respects : Invariant old.map.value)

abbrev originalFactor := factor old.map.value respects

abbrev target := (originalFactor S old respects).thenMap joint
private abbrev seedLift := atQ S (seed boundaryInclusion.{u} fifthBoundary.{u})
private abbrev quotientMap := atQ S fifthQuotient.{u}

private theorem quotient_target :
    (quotientMap S).thenMap (target S old joint respects) = destination S old joint :=
  congrArg (fun f => f.thenMap joint) (factor_reads old.map.value respects)

variable (sectionMap : Map Filled.{u} FilledWedge.{u})
  (sectionReads : sectionMap.thenMap filledQuotient = Map.identityMap _)

private theorem seed_reads :
    ((atQ S filledQuotient.{u}).thenMap (seedLift S)).thenMap (originalFactor S old respects) =
      (atQ S seedIn).thenMap old.map.value := by
  exact (congrArg (fun f => (atQ S f).thenMap (originalFactor S old respects)) fifth_seed).symm.trans
    (congrArg (atQ S seedIn).thenMap (factor_reads old.map.value respects))

include sectionReads in
private theorem lower_restrict :
    (atQ S sectionMap).thenMap (hornEnd S old false) = (seedLift S).thenMap (originalFactor S old respects) :=
  (congrArg (atQ S sectionMap).thenMap (seed_reads S old respects).symm).trans
    (congrArg (fun f => (atQ S f).thenMap ((seedLift S).thenMap (originalFactor S old respects))) sectionReads)

private abbrev rawHorn := hornTrack S old joint kan fits

/-- Keep the actual checked horn endpoints, using the chosen split
    representatives of the two squeezed squares as the domain. -/
def quotientHorn : RelativeMapHomotopy ((seedLift S).thenMap (target S old joint respects)) joint where
  line p := (rawHorn S old joint kan fits).line ((atQ S sectionMap).apply p)
  natural p sub := ((rawHorn S old joint kan fits).natural _ sub).trans
    (congrArg (rawHorn S old joint kan fits).line ((atQ S sectionMap).natural p sub))
  lineAt p := ((rawHorn S old joint kan fits).lineAt ((atQ S sectionMap).apply p)).trans
    (congrArg (fun f : Map (Product Filled.{u} (Q S)) S.E => V.restrict (joint.apply (f.apply p)) CubeSub.weaken)
      (lower_restrict S old respects sectionMap sectionReads))

theorem quotientHorn_end (side : Bool) :
    ((quotientHorn S old joint kan fits respects sectionMap sectionReads).atEnd side).value =
      (atQ S sectionMap).thenMap (hornEnd S old side) :=
  congrArg (atQ S sectionMap).thenMap (hornTrack_end S old joint kan fits side)

private def start : FamilyMap (target S old joint respects) joint (Map.identityMap V) :=
  ⟨originalFactor S old respects, fun _ => rfl⟩

private theorem extend_fifth :
    ∃ line : RelativeMapHomotopy (target S old joint respects) joint,
      (line.atEnd false).value = originalFactor S old respects ∧
        ∀ {d} (p : (Product Filled.{u} (Q S)).At d),
          line.line ((seedLift S).apply p) = (quotientHorn S old joint kan fits respects sectionMap sectionReads).line p :=
  extend (seedLift S) (start S old joint respects) (quotientHorn S old joint kan fits respects sectionMap sectionReads)
    ((quotientHorn_end S old joint kan fits respects sectionMap sectionReads false).trans
      (lower_restrict S old respects sectionMap sectionReads))
    (pushout_seed boundaryInclusion fifthBoundary (Q S) (boundary (Q S))) kan

/-- Lift the factored motion across the original fifth square while
    retaining its original lower name and the full squeezed horn
    trajectory. -/
def quotientLine : RelativeMapHomotopy (target S old joint respects) joint :=
  Classical.choose (extend_fifth S old joint kan fits respects sectionMap sectionReads)

private theorem quotient_start :
    ((quotientLine S old joint kan fits respects sectionMap sectionReads).atEnd false).value =
      originalFactor S old respects :=
  (Classical.choose_spec (extend_fifth S old joint kan fits respects sectionMap sectionReads)).1

private theorem quotient_seed (side : Bool) :
    (seedLift S).thenMap ((quotientLine S old joint kan fits respects sectionMap sectionReads).atEnd side).value =
      (atQ S sectionMap).thenMap (hornEnd S old side) := by
  refine (Map.equal_of_apply_eq fun p => ?_).trans
    (quotientHorn_end S old joint kan fits respects sectionMap sectionReads side)
  exact congrArg (fun value => S.E.restrict value (CubeSub.close side))
    ((Classical.choose_spec (extend_fifth S old joint kan fits respects sectionMap sectionReads)).2 p)

/-- Read the structurally factored motion on the original whole name.
    It retains the same joint request at every point. -/
def line : RelativeMapHomotopy (destination S old joint) joint where
  line p := (quotientLine S old joint kan fits respects sectionMap sectionReads).line ((quotientMap S).apply p)
  natural p sub := ((quotientLine S old joint kan fits respects sectionMap sectionReads).natural _ sub).trans
    (congrArg (quotientLine S old joint kan fits respects sectionMap sectionReads).line ((quotientMap S).natural p sub))
  lineAt p := ((quotientLine S old joint kan fits respects sectionMap sectionReads).lineAt ((quotientMap S).apply p)).trans
    (congrArg (fun f : Map (Product Globular.{u} (Q S)) V => V.restrict (f.apply p) CubeSub.weaken) (quotient_target S old joint respects))

theorem line_start :
    ((line S old joint kan fits respects sectionMap sectionReads).atEnd false).value = old.map.value :=
  (congrArg (quotientMap S).thenMap (quotient_start S old joint kan fits respects sectionMap sectionReads)).trans
    (factor_reads old.map.value respects)

theorem preserves (side : Bool) :
    ((line S old joint kan fits respects sectionMap sectionReads).atEnd side).value.thenMap joint =
      destination S old joint :=
  Map.equal_of_apply_eq (fun p => ((line S old joint kan fits respects sectionMap sectionReads).atEnd side).over p)

variable (parameter : Map V (Q S)) (keeps : joint.thenMap parameter = S.projection)

private theorem upper_horn_factor :
    (atQ S filledQuotient.{u}).thenMap
      ((seedLift S).thenMap (SignatureNativeTorusStructuralQuotient.selected S
        (SignatureNativeCheckedTorusJointReplacement.selected S old joint kan fits parameter keeps))) = horns S := by
  let chosen := SignatureNativeCheckedTorusJointReplacement.selected S old joint kan fits parameter keeps
  refine (congrArg (fun f : Map FilledWedge.{u} Fifth.{u} =>
    (atQ S f).thenMap (SignatureNativeTorusStructuralQuotient.selected S chosen)) fifth_seed).symm.trans ?_
  exact (congrArg (atQ S seedIn).thenMap (selected_reads_exact S chosen)).trans chosen.selected_seed

include keeps in
theorem line_upper_horns :
    (atQ S seedIn).thenMap ((line S old joint kan fits respects sectionMap sectionReads).atEnd true).value = horns S := by
  let picked := ((quotientLine S old joint kan fits respects sectionMap sectionReads).atEnd true).value
  let chosen := SignatureNativeCheckedTorusJointReplacement.selected S old joint kan fits parameter keeps
  have reads : (atQ S seedIn).thenMap (quotientMap S) =
      (atQ S filledQuotient.{u}).thenMap (seedLift S) := congrArg (atQ S) fifth_seed
  have restored : (atQ S filledQuotient.{u}).thenMap ((atQ S sectionMap).thenMap (horns S)) = horns S := by
    rw [← upper_horn_factor S old joint kan fits parameter keeps]
    have split : (atQ S sectionMap).thenMap (atQ S filledQuotient.{u}) = Map.identityMap _ :=
      congrArg (atQ S) sectionReads
    exact congrArg (fun f => (atQ S filledQuotient.{u}).thenMap
      (f.thenMap ((seedLift S).thenMap (SignatureNativeTorusStructuralQuotient.selected S chosen)))) split
  change ((atQ S seedIn).thenMap (quotientMap S)).thenMap picked = _
  exact (congrArg (fun f => f.thenMap picked) reads).trans
    ((congrArg (atQ S filledQuotient.{u}).thenMap
      (quotient_seed S old joint kan fits respects sectionMap sectionReads true)).trans restored)

/-- The upper endpoint is an actual recorded fifth model over the same
    lexical object. Both chosen J horns are the original evaluations. -/
def recorded : Recorded S where
  map := ⟨((line S old joint kan fits respects sectionMap sectionReads).atEnd true).value, fun p =>
    (congrArg (fun f => f.apply (((line S old joint kan fits respects sectionMap sectionReads).atEnd true).value.apply p))
      keeps).symm.trans
      ((congrArg (fun f => parameter.apply (f.apply p))
        (preserves S old joint kan fits respects sectionMap sectionReads true)).trans
        ((congrArg (fun f => f.apply (old.map.value.apply p)) keeps).trans (old.map.over p)))⟩
  selected_seed := line_upper_horns S old joint kan fits respects sectionMap sectionReads parameter keeps

/-- The entire comparison in the native lexical display, over the
    unchanged exterior parameter. -/
def displayLine : RelativeMapHomotopy (snd Globular.{u} (Q S)) S.projection where
  line := (line S old joint kan fits respects sectionMap sectionReads).line
  natural := (line S old joint kan fits respects sectionMap sectionReads).natural
  lineAt p :=
    (congrArg (fun f => f.apply ((line S old joint kan fits respects sectionMap sectionReads).line p)) keeps).symm.trans
      ((congrArg parameter.apply ((line S old joint kan fits respects sectionMap sectionReads).lineAt p)).trans
        ((parameter.natural ((destination S old joint).apply p) CubeSub.weaken).symm.trans
          (congrArg (fun q => (Q S).restrict q CubeSub.weaken)
            ((congrArg (fun f => f.apply (old.map.value.apply p)) keeps).trans (old.map.over p)))))

abbrev nativeLine := displayLine S old joint kan fits respects filledSection filled_retraction parameter keeps

abbrev nativeRecorded := recorded S old joint kan fits respects filledSection filled_retraction parameter keeps

theorem native_start : ((nativeLine S old joint kan fits respects parameter keeps).atEnd false).value = old.map.value :=
  line_start S old joint kan fits respects filledSection filled_retraction

theorem native_end : ((nativeLine S old joint kan fits respects parameter keeps).atEnd true).value =
    (nativeRecorded S old joint kan fits respects parameter keeps).map.value := rfl

/-- Both strict roof legs remain fixed on the complete trajectory. -/
theorem native_fixes {T : Context.{u}} (leg : Map V T) {d : Nat}
    (p : (Product Globular.{u} (Q S)).At d) :
    (joint.thenMap leg).apply ((nativeLine S old joint kan fits respects parameter keeps).line p) =
      T.restrict ((old.map.value.thenMap (joint.thenMap leg)).apply p) CubeSub.weaken :=
  (congrArg leg.apply ((line S old joint kan fits respects filledSection filled_retraction).lineAt p)).trans
    (leg.natural ((destination S old joint).apply p) CubeSub.weaken).symm

end

end NatCubical.Glue.Sections.SignatureNativeCheckedTorusQuotientMotion

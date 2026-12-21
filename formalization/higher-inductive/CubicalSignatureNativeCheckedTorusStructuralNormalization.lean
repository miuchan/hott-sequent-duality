import CubicalSignatureNativeCheckedTorusQuotientMotion
import CubicalSignatureNativeTorusStructuralNormalization
import CubicalSignatureAlgebraMapPathComposition

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusStructuralNormalization

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeCheckedTorusFifthStrict (CheckedBoundary)
open SignatureNativeCheckedTorusRecordedGuard (Recorded seedIn horns)
open SignatureNativeCheckedTorusHornReplacement (Original Q atQ wedgeIn)
open SignatureNativeCheckedTorusJointReplacement (Compatible destination)
open SignatureNativeTorusStructuralQuotient (Fifth Filled Invariant factor factor_reads fifthQuotient filledQuotient filled_horn fifth_seed)
open SignatureNativeTorusStructuralClock (squareClock squashSquare SquashedSquare quotientHorn square_idempotent)
open SignatureNativeTorusStructuralSection (filledSection filled_retraction)
open SignatureNativeTorusHornAttachment (FilledWedge Names filler namedWedge)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativePrefixRelativeMapSpaces (Product snd)
open SignatureNativePrefixCellAttachment (seed cell)
open SignatureNativeRawTorusProduct (boundaryInclusion)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RelativeMapHomotopy (concatenate concatenate_left concatenate_right)

universe u

noncomputable section

private theorem squash_stable : squareClock.{u}.thenMap squashSquare = squashSquare :=
  Map.equal_of_apply_eq fun point => Subtype.ext (congrArg (fun map => map.apply point) square_idempotent)

private theorem horn_stable (order : Bool) :
    squareClock.{u}.thenMap ((filler order).thenMap filledQuotient) = (filler order).thenMap filledQuotient := by
  rw [filled_horn]
  let hornCell : Map SquashedSquare.{u} Filled.{u} :=
    if order then cell quotientHorn SignatureNativeTorusStructuralQuotient.secondBoundary
    else (cell quotientHorn (SignatureNativeTorusHornAttachment.boundary false)).thenMap
      SignatureNativeTorusStructuralQuotient.filledSeed
  exact congrArg (fun map => map.thenMap hornCell) squash_stable

private def rebase {A X B : Context.{u}} {over : Map X B} {first next : Map A B}
    (same : first = next) (motion : RelativeMapHomotopy first over) : RelativeMapHomotopy next over where
  line := motion.line
  natural := motion.natural
  lineAt p := (motion.lineAt p).trans (congrArg (fun map => B.restrict (map.apply p) CubeSub.weaken) same)

variable (S : CheckedBoundary.{u}) (old : Original S)
  {V : Context.{u}} (joint : Map S.E V) (kan : Kan Cofibrations.original joint)
  (fits : Compatible S old joint)
  (parameter : Map V (Q S)) (keeps : joint.thenMap parameter = S.projection)

private abbrev domain := Product Globular.{u} (Q S)
private abbrev dest := destination S old joint
private abbrev quotient := atQ S fifthQuotient.{u}

private abbrev invariance := SignatureNativeCheckedTorusQuotientMotion.destination_invariant S old joint fits

private abbrev base := factor (dest S old joint) (invariance S old joint fits)

private theorem base_reads :
    (quotient S).thenMap (base S old joint fits) = dest S old joint :=
  factor_reads (dest S old joint) (invariance S old joint fits)

private def start : FamilyMap (SignatureNativeTorusStructuralNormalization.rawBase (base S old joint fits))
    joint (Map.identityMap V) :=
  ⟨old.map.value, fun point => congrArg (fun m => m.apply point) (base_reads S old joint fits).symm⟩

private def preprocessed : SignatureNativeTorusStructuralNormalization.Result
    (base S old joint fits) (start S old joint fits) :=
  Classical.choice (SignatureNativeTorusStructuralNormalization.normalize
    (base S old joint fits) (start S old joint fits) kan)

private abbrev pre := preprocessed S old joint kan fits

private abbrev midway := ((pre S old joint kan fits).line.atEnd true).value

private theorem midway_destination :
    (midway S old joint kan fits).thenMap joint = dest S old joint :=
  (Map.equal_of_apply_eq ((pre S old joint kan fits).line.atEnd true).over).trans (base_reads S old joint fits)

include keeps in
private theorem midway_over {d : Nat} (point : (domain S).At d) :
    S.projection.apply ((midway S old joint kan fits).apply point) = point.2 :=
  (congrArg (fun m => m.apply ((midway S old joint kan fits).apply point)) keeps).symm.trans
    ((congrArg (fun m => parameter.apply (m.apply point)) (midway_destination S old joint kan fits)).trans
      ((congrArg (fun m => m.apply (old.map.value.apply point)) keeps).trans (old.map.over point)))

private theorem midway_wedge : (atQ S wedgeIn).thenMap (midway S old joint kan fits) =
    (atQ S wedgeIn).thenMap old.map.value := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (congrArg (fun value => S.E.restrict value (CubeSub.close true))
    ((pre S old joint kan fits).fixesWedge point)).trans
    (restrict_weaken_close S.E (old.map.value.apply ((atQ S wedgeIn).apply point)) true)

/-- The raw preprocessor's upper endpoint has the original four checked
    declarations and actual unchanged wedge, and it factors through the
    two squeezed horns and the original fifth cell. -/
def intermediate : Original S where
  map := ⟨midway S old joint kan fits, midway_over S old joint kan fits parameter keeps⟩
  wedge := (midway_wedge S old joint kan fits).trans old.wedge

private theorem intermediate_fits :
    Compatible S (intermediate S old joint kan fits parameter keeps) joint :=
  fits.trans (congrArg (atQ S seedIn).thenMap (midway_destination S old joint kan fits)).symm

private theorem intermediate_invariant :
    Invariant (intermediate S old joint kan fits parameter keeps).map.value := by
  intro order
  let name := (pre S old joint kan fits).factored.value
  have factorization : (midway S old joint kan fits) = (quotient S).thenMap name :=
    (pre S old joint kan fits).finishes
  have read := congrArg (fun map => (Names.read ((atQ S seedIn).thenMap map)).onFiller order) factorization
  have seed_read : ((atQ S seedIn).thenMap (quotient S)) =
      (atQ S filledQuotient).thenMap (atQ S (seed boundaryInclusion SignatureNativeTorusStructuralQuotient.fifthBoundary)) :=
    congrArg (atQ S) fifth_seed
  have throughSeed := congrArg (fun map => ((atQ S (filler order)).thenMap map).thenMap name) seed_read
  have stationary := congrArg (fun map =>
    (atQ S map).thenMap ((atQ S (seed boundaryInclusion SignatureNativeTorusStructuralQuotient.fifthBoundary)).thenMap name))
    (horn_stable order)
  have raw := read.trans throughSeed
  exact (congrArg (atQ S squareClock).thenMap raw).trans (stationary.trans raw.symm)

private abbrev firstLine : RelativeMapHomotopy (dest S old joint) joint :=
  rebase (base_reads S old joint fits) (pre S old joint kan fits).line

private abbrev nextLine :=
  SignatureNativeCheckedTorusQuotientMotion.line S (intermediate S old joint kan fits parameter keeps) joint kan
    (intermediate_fits S old joint kan fits parameter keeps) (intermediate_invariant S old joint kan fits parameter keeps)
    filledSection filled_retraction

private abbrev nextAtOriginal : RelativeMapHomotopy (dest S old joint) joint :=
  rebase (midway_destination S old joint kan fits) (nextLine S old joint kan fits parameter keeps)

private theorem joins :
    (firstLine S old joint kan fits).atEnd true = (nextAtOriginal S old joint kan fits parameter keeps).atEnd false :=
  FamilyMap.equal_of_value_eq fun p => congrArg (fun m => m.apply p)
    (SignatureNativeCheckedTorusQuotientMotion.line_start S (intermediate S old joint kan fits parameter keeps)
      joint kan (intermediate_fits S old joint kan fits parameter keeps)
      (intermediate_invariant S old joint kan fits parameter keeps) filledSection filled_retraction).symm

/-- The alternate full normalization starts from any compatible raw
    name and concatenates the two actual motions over its fixed joint
    request. -/
def line : RelativeMapHomotopy (dest S old joint) joint :=
  concatenate kan (firstLine S old joint kan fits) (nextAtOriginal S old joint kan fits parameter keeps)
    (joins S old joint kan fits parameter keeps)

theorem line_start : ((line S old joint kan fits parameter keeps).atEnd false).value = old.map.value :=
  (congrArg FamilyMap.value (concatenate_left kan (firstLine S old joint kan fits)
    (nextAtOriginal S old joint kan fits parameter keeps) (joins S old joint kan fits parameter keeps))).trans
    (pre S old joint kan fits).starts

/-- The actual selected fifth name of the unchanged lexical model. -/
def recorded : Recorded S :=
  SignatureNativeCheckedTorusQuotientMotion.nativeRecorded S (intermediate S old joint kan fits parameter keeps)
    joint kan (intermediate_fits S old joint kan fits parameter keeps)
    (intermediate_invariant S old joint kan fits parameter keeps) parameter keeps

theorem line_end :
    ((line S old joint kan fits parameter keeps).atEnd true).value = (recorded S old joint kan fits parameter keeps).map.value :=
  congrArg FamilyMap.value (concatenate_right kan (firstLine S old joint kan fits)
    (nextAtOriginal S old joint kan fits parameter keeps) (joins S old joint kan fits parameter keeps))

theorem keeps_destination (side : Bool) :
    ((line S old joint kan fits parameter keeps).atEnd side).value.thenMap joint = dest S old joint :=
  Map.equal_of_apply_eq ((line S old joint kan fits parameter keeps).atEnd side).over

theorem chosen_horns :
    (atQ S seedIn).thenMap ((line S old joint kan fits parameter keeps).atEnd true).value = horns S :=
  (congrArg (atQ S seedIn).thenMap (line_end S old joint kan fits parameter keeps)).trans
    (recorded S old joint kan fits parameter keeps).selected_seed

/-- Read the full alternate motion in the unchanged lexical display. -/
def displayLine : RelativeMapHomotopy (snd Globular.{u} (Q S)) S.projection where
  line := (line S old joint kan fits parameter keeps).line
  natural := (line S old joint kan fits parameter keeps).natural
  lineAt p :=
    (congrArg (fun map => map.apply ((line S old joint kan fits parameter keeps).line p)) keeps).symm.trans
      ((congrArg parameter.apply ((line S old joint kan fits parameter keeps).lineAt p)).trans
        ((parameter.natural ((dest S old joint).apply p) CubeSub.weaken).symm.trans
          (congrArg (fun q => (Q S).restrict q CubeSub.weaken)
            ((congrArg (fun map => map.apply (old.map.value.apply p)) keeps).trans (old.map.over p)))))

theorem display_start :
    ((displayLine S old joint kan fits parameter keeps).atEnd false).value = old.map.value :=
  line_start S old joint kan fits parameter keeps

theorem display_end :
    ((displayLine S old joint kan fits parameter keeps).atEnd true).value =
      (recorded S old joint kan fits parameter keeps).map.value :=
  line_end S old joint kan fits parameter keeps

/-- Every strict observation of the full joint request stays fixed
    along the complete lexical trajectory. -/
theorem display_fixes {T : Context.{u}} (leg : Map V T) {d : Nat} (p : (domain S).At d) :
    (joint.thenMap leg).apply ((displayLine S old joint kan fits parameter keeps).line p) =
      T.restrict ((dest S old joint).thenMap leg |>.apply p) CubeSub.weaken :=
  (congrArg leg.apply ((line S old joint kan fits parameter keeps).lineAt p)).trans
    (leg.natural ((dest S old joint).apply p) CubeSub.weaken).symm

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusStructuralNormalization

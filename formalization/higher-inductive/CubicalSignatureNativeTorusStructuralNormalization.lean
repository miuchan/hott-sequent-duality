import CubicalSignatureNativeTorusStructuralDeformation
import CubicalSignatureNativeSqueezedAttachmentUniform
import CubicalSignatureNativeCodeLinePullbacks

namespace NatCubical.Glue.Sections.SignatureNativeTorusStructuralNormalization

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePathInputRule (Clock)
open SignatureNativeRawTorusProduct (Wedge boundaryInclusion)
open SignatureNativeTorusHornAttachment (FilledWedge Names namedWedge filler)
open SignatureNativeTorusCommonAttachments (faceMap globular)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeTorusStructuralClock (SquashedSquare quotientHorn squashSquare squareClock square_idempotent)
open SignatureNativeTorusStructuralQuotient (Filled Fifth filledQuotient fifthQuotient filled_horn fifth_onto Invariant factor factor_reads)
open SignatureNativeTorusStructuralSection (filledSection)
open SignatureNativeTorusStructuralDeformation (filledMotion motion_wedge filled_motion_end filled_motion_over)
open SignatureNativePrefixRelativeMapSpaces (Product tensor fst)
open SignatureNativePrefixCellAttachment (seed cell)
open SignatureNativeCodeLinePullbacks (Cylinder readLine)
open SignatureAlgebraMapCubes (forget)
open SignatureNativeUniformNameMotion (LiftsUniform extend)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u

noncomputable section

private abbrev withQ (Q : Context.{u}) {A B : Context.{u}} (f : Map A B) := tensor f (Map.identityMap Q)

variable {Q E B : Context.{u}} {over : Map E B} (base : Map (Product Fifth.{u} Q) B)

private abbrev boundary := faceMap globular.{u}
private abbrev oldHorns := withQ Q (seed boundaryInclusion boundary.{u})
private abbrev wedge := withQ Q namedWedge.{u}

abbrev forward := withQ Q fifthQuotient.{u}
abbrev rawBase := (forward (Q := Q)).thenMap base

variable (original : FamilyMap (rawBase base) over (Map.identityMap B))

private def reshape : Map (Cylinder (Product FilledWedge.{u} Q)) (Product (Product FilledWedge.{u} Clock.{u}) Q) :=
  ⟨fun point => ((point.1.1, ⟨point.2⟩), point.1.2), fun _ _ => rfl⟩

private abbrev sweep := reshape.thenMap (withQ Q filledMotion.{u})
private abbrev namedTrack := readLine (sweep.thenMap (oldHorns.thenMap original.value))

private theorem held :
    sweep.thenMap (oldHorns.thenMap (rawBase base)) =
      (forget (Product FilledWedge.{u} Q) 1).thenMap (oldHorns.thenMap (rawBase base)) := by
  apply Map.equal_of_apply_eq
  intro d point
  exact congrArg (fun map => base.apply
    ((seed boundaryInclusion SignatureNativeTorusStructuralQuotient.fifthBoundary).apply
      (map.apply (point.1.1, ⟨point.2⟩)), point.1.2)) filled_motion_over

private def hornMotion : RelativeMapHomotopy (oldHorns.thenMap (rawBase base)) over where
  line := (namedTrack base original).value
  natural := (namedTrack base original).natural
  lineAt {d} point := by
    let atFree : (Cylinder (Product FilledWedge.{u} Q)).At (d+1) :=
      ((Product FilledWedge Q).restrict point CubeSub.weaken, Quot.mk _ (fun _ => .literal 0 true))
    exact (original.over _).trans
      ((congrArg (fun map => map.apply atFree) (held base)).trans
        ((oldHorns.thenMap (rawBase base)).natural point CubeSub.weaken).symm)

private theorem horn_end (side : Bool) :
    ((hornMotion base original).atEnd side).value =
      if side then oldHorns.thenMap original.value
      else (withQ Q (filledQuotient.thenMap filledSection)).thenMap (oldHorns.thenMap original.value) := by
  apply Map.equal_of_apply_eq
  intro d point
  have endAt := (namedTrack base original).end_at point side
  cases side
  · exact endAt.trans (congrArg (fun (map : Map FilledWedge.{u} FilledWedge.{u}) =>
      (oldHorns.thenMap original.value).apply (map.apply point.1, point.2))
      (filled_motion_end false))
  · exact endAt.trans (congrArg (fun (map : Map FilledWedge.{u} FilledWedge.{u}) =>
      (oldHorns.thenMap original.value).apply (map.apply point.1, point.2))
      (filled_motion_end true))

private theorem horn_stays {d : Nat} (point : (Product Wedge.{u} Q).At d) :
    (hornMotion base original).line (wedge.apply point) =
      E.restrict ((wedge.thenMap oldHorns).thenMap original.value |>.apply point) CubeSub.weaken := by
  let rawTime : Clock.{u}.At (d+1) := ⟨Quot.mk _ (fun _ => .literal 0 true)⟩
  have onWedge := congrArg (fun map => map.apply (Wedge.restrict point.1 CubeSub.weaken, rawTime)) motion_wedge
  have pic := (congrArg (fun name => (oldHorns.thenMap original.value).apply (name, Q.restrict point.2 CubeSub.weaken))
    onWedge).trans
      (congrArg (fun name => (oldHorns.thenMap original.value).apply (name, Q.restrict point.2 CubeSub.weaken))
        ((namedWedge.{u}).natural point.1 CubeSub.weaken).symm)
  exact pic.trans ((oldHorns.thenMap original.value).natural (wedge.apply point) CubeSub.weaken).symm

private abbrev reversed := (hornMotion base original).reverse

private theorem reverse_end (side : Bool) :
    ((reversed base original).atEnd side).value = ((hornMotion base original).atEnd (!side)).value :=
  Map.equal_of_apply_eq fun point => (hornMotion base original).reverse_end point side

private theorem reverse_wedge {d : Nat} (point : (Product Wedge.{u} Q).At d) :
    (reversed base original).line (wedge.apply point) =
      E.restrict ((wedge.thenMap oldHorns).thenMap original.value |>.apply point) CubeSub.weaken := by
  change E.restrict ((hornMotion base original).line (wedge.apply point)) _ = _
  rw [horn_stays base original point, E.compose]
  rfl

private theorem squash_invariant : squareClock.{u}.thenMap squashSquare = squashSquare :=
  Map.equal_of_apply_eq fun point =>
    Subtype.ext (congrArg (fun map => map.apply point) square_idempotent)

private theorem retained_horn (order : Bool) :
    squareClock.{u}.thenMap ((filler order).thenMap filledQuotient) =
      (filler order).thenMap filledQuotient := by
  rw [filled_horn]
  let endHorn : Map SquashedSquare.{u} Filled.{u} :=
    if order then cell quotientHorn SignatureNativeTorusStructuralQuotient.secondBoundary
    else (cell quotientHorn (SignatureNativeTorusHornAttachment.boundary false)).thenMap
      SignatureNativeTorusStructuralQuotient.filledSeed
  exact congrArg (fun map => map.thenMap endHorn) squash_invariant

private theorem last_invariant {name : Map (Product Globular.{u} Q) E}
    (endHorns : oldHorns.thenMap name =
      (withQ Q (filledQuotient.thenMap filledSection)).thenMap (oldHorns.thenMap original.value)) :
    Invariant name := by
  intro order
  have read := congrArg (fun map => (Names.read map).onFiller order) endHorns
  have keep := congrArg (fun map => (withQ Q map).thenMap
    ((withQ Q filledSection).thenMap (oldHorns.thenMap original.value))) (retained_horn order)
  exact (congrArg (withQ Q squareClock).thenMap read).trans (keep.trans read.symm)

structure Result where
  line : RelativeMapHomotopy (rawBase base) over
  factored : FamilyMap base over (Map.identityMap B)
  starts : (line.atEnd false).value = original.value
  finishes : (line.atEnd true).value = (forward (Q := Q)).thenMap factored.value
  fixesWedge : ∀ {d} (point : (Product Wedge.{u} Q).At d),
    line.line ((wedge.thenMap oldHorns).apply point) =
      E.restrict (original.value.apply ((wedge.thenMap oldHorns).apply point)) CubeSub.weaken

/-- Deform a raw name over the fixed quotiented base into an actual
    factored name, retaining the entire original wedge on the line. -/
theorem normalize (kan : Kan Cofibrations.original over) : Nonempty (Result base original) := by
  have lower : ((reversed base original).atEnd false).value = oldHorns.thenMap original.value :=
    (reverse_end base original false).trans (horn_end base original true)
  have upper : ((reversed base original).atEnd true).value =
      (withQ Q (filledQuotient.thenMap filledSection)).thenMap (oldHorns.thenMap original.value) :=
    (reverse_end base original true).trans (horn_end base original false)
  have lifting : LiftsUniform (oldHorns (Q := Q)) :=
    SignatureNativeSqueezedAttachmentUniform.pushout_seed boundaryInclusion boundary Q
    (SignatureNativeSqueezedAttachmentUniform.boundary Q)
  obtain ⟨line, starts, named⟩ := extend oldHorns original (reversed base original) lower lifting kan
  have last : oldHorns.thenMap (line.atEnd true).value = ((reversed base original).atEnd true).value :=
    Map.equal_of_apply_eq fun point => congrArg (fun cube => E.restrict cube (CubeSub.close true)) (named point)
  let stable := last_invariant base original (last.trans upper)
  let picked := factor (line.atEnd true).value stable
  have reads : (forward (Q := Q)).thenMap picked = (line.atEnd true).value := factor_reads _ stable
  let chosen : FamilyMap base over (Map.identityMap B) := ⟨picked, by
    rintro d ⟨point, param⟩
    obtain ⟨root, rfl⟩ := fifth_onto point
    exact (congrArg (fun map => over.apply (map.apply (root, param))) reads).trans
      ((line.atEnd true).over (root, param))⟩
  refine ⟨⟨line, chosen, starts, reads.symm, fun point => ?_⟩⟩
  exact (named (wedge.apply point)).trans (reverse_wedge base original point)

end
end NatCubical.Glue.Sections.SignatureNativeTorusStructuralNormalization

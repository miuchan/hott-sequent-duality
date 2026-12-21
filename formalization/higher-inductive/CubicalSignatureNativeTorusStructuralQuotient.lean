import CubicalSignatureNativeTorusStructuralClock

namespace NatCubical.Glue.Sections.SignatureNativeTorusStructuralQuotient

open SignatureIdentityCompiler (Context)
open SignatureNativeTorusStructuralClock (SquashedSquare squareClock squashSquare includeSquare quotientHorn
  quotient_horn_reads filler_invariant)
open SignatureNativeTorusHornAttachment (Names FilledWedge namedWedge hornInclusion boundary filler)
open SignatureNativeRawTorusProduct (Wedge Circle ClockSquare boundaryInclusion)
open SignatureNativeTorusHornClockQuotient (embed_quotient)
open SignatureNativeRelativeKanSmallness (Small SmallAt pushout_small)
open SignatureNativeTorusCommonAttachments (faceMap globular)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativePrefixRelativeMapSpaces (Product tensor snd)
open SignatureNativePrefixCellAttachment (pushout seed cell descend glue)
open SignatureNativePrefixCellAttachmentCubes (descendProduct product_ext)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u

noncomputable section

private abbrev oldFirst := pushout hornInclusion.{u} (boundary false)
private abbrev oldFirstSeed := seed hornInclusion.{u} (boundary false)
private abbrev oldSecondBoundary := (boundary true).thenMap oldFirstSeed.{u}
private abbrev oldFifthBoundary := faceMap globular.{u}
private abbrev oldFifthSeed := seed boundaryInclusion oldFifthBoundary.{u}

abbrev First := pushout quotientHorn.{u} (boundary false)
abbrev firstSeed := seed quotientHorn.{u} (boundary false)
abbrev secondBoundary := (boundary true).thenMap firstSeed.{u}
abbrev Filled := pushout quotientHorn.{u} secondBoundary.{u}
abbrev filledSeed := seed quotientHorn.{u} secondBoundary.{u}

def firstQuotient : Map oldFirst.{u} First.{u} :=
  descend hornInclusion (boundary false) firstSeed (squashSquare.thenMap (cell quotientHorn (boundary false)))
    (glue quotientHorn (boundary false))

/-- Quotient both originally named horn squares while retaining the
    common point, the two loops and all three original horn faces. -/
def filledQuotient : Map FilledWedge.{u} Filled.{u} :=
  descend hornInclusion oldSecondBoundary (firstQuotient.thenMap filledSeed)
    (squashSquare.thenMap (cell quotientHorn secondBoundary)) (glue quotientHorn secondBoundary)

abbrev wedge := firstSeed.{u}.thenMap filledSeed
abbrev fifthBoundary := oldFifthBoundary.{u}.thenMap filledQuotient

/-- The four-face attaching map of the fifth cell is composed with the
    quotient of the two horns, and the fifth cell itself is retained. -/
abbrev Fifth := pushout boundaryInclusion fifthBoundary.{u}

def fifthQuotient : Map Globular.{u} Fifth.{u} :=
  descend boundaryInclusion oldFifthBoundary
    (filledQuotient.thenMap (seed boundaryInclusion fifthBoundary))
    (cell boundaryInclusion fifthBoundary)
    (glue boundaryInclusion fifthBoundary)

theorem filled_wedge : namedWedge.{u}.thenMap filledQuotient = wedge := rfl

theorem filled_horn (order : Bool) :
    (filler.{u} order).thenMap filledQuotient =
      squashSquare.thenMap (if order then cell quotientHorn secondBoundary
        else (cell quotientHorn (boundary false)).thenMap filledSeed) := by
  cases order <;> rfl

theorem fifth_seed :
    oldFifthSeed.{u}.thenMap fifthQuotient = filledQuotient.thenMap (seed boundaryInclusion fifthBoundary) := rfl

theorem fifth_cell :
    (cell boundaryInclusion oldFifthBoundary.{u}).thenMap fifthQuotient = cell boundaryInclusion fifthBoundary := rfl

private theorem push_onto {K D S D' S' : Context.{u}}
    {left : Map K D} {base : Map K S} {right : Map K D'} {next : Map K S'}
    (prior : Map S S') (added : Map D D')
    (fits : base.thenMap (prior.thenMap (seed right next)) = left.thenMap (added.thenMap (cell right next)))
    {d : Nat} (prior_onto : Function.Surjective (@prior.apply d))
    (added_onto : Function.Surjective (@added.apply d)) :
    Function.Surjective (@(descend left base (prior.thenMap (seed right next))
      (added.thenMap (cell right next)) fits).apply d) := by
  intro point
  induction point using Quot.ind with
  | mk point =>
    cases point with
    | inl point =>
      obtain ⟨root, same⟩ := prior_onto point
      exact ⟨(seed left base).apply root, congrArg (seed right next).apply same⟩
    | inr point =>
      obtain ⟨root, same⟩ := added_onto point
      exact ⟨(cell left base).apply root, congrArg (cell right next).apply same⟩

private theorem squash_onto {d : Nat} : Function.Surjective (@squashSquare.{u}.apply d) := by
  intro point
  exact ⟨includeSquare.apply point, Subtype.ext point.property⟩

private theorem first_onto {d : Nat} : Function.Surjective (@firstQuotient.{u}.apply d) :=
  push_onto (Map.identityMap Wedge.{u}) squashSquare (glue quotientHorn (boundary false)) (fun x => ⟨x, rfl⟩)
    squash_onto

theorem filled_onto {d : Nat} : Function.Surjective (@filledQuotient.{u}.apply d) :=
  push_onto firstQuotient squashSquare (glue quotientHorn secondBoundary) first_onto squash_onto

theorem fifth_onto {d : Nat} : Function.Surjective (@fifthQuotient.{u}.apply d) :=
  push_onto filledQuotient (Map.identityMap ClockSquare.{u}) (glue boundaryInclusion fifthBoundary)
    filled_onto (fun x => ⟨x, rfl⟩)

/-- The quotient uses only the original small square, its fixed support,
    and the three actual small attachments. -/
theorem small : Small.{u} Fifth.{u} := by
  let clockSmall := SignatureNativeRawTorusInitiality.clockSmall.{u}
  let squareSmall : Small.{u} ClockSquare.{u} := fun d => (clockSmall d).product (clockSmall d)
  let sqSmall : Small.{u} SquashedSquare.{u} :=
    fun d => SmallAt.of_injective Subtype.val (fun _ _ => Subtype.ext) (squareSmall d)
  let circleSmall := SignatureNativeRawTorusInitiality.circleSmall.{u}
  let wedgeSmall : Small.{u} Wedge.{u} :=
    fun d => SmallAt.of_injective Subtype.val (fun _ _ => Subtype.ext) ((circleSmall d).product (circleSmall d))
  exact pushout_small boundaryInclusion fifthBoundary
    (pushout_small quotientHorn secondBoundary (pushout_small quotientHorn (boundary false) wedgeSmall sqSmall) sqSmall)
    squareSmall

section Universal

variable {Q E : Context.{u}} (old : Map (Product Globular.{u} Q) E)

private abbrev oldHorns := (tensor oldFifthSeed (Map.identityMap Q)).thenMap old
private abbrev named := Names.read (oldHorns old)
private abbrev rawFiller (order : Bool) := (named old).onFiller order
private abbrev oldCell := (tensor (cell boundaryInclusion oldFifthBoundary) (Map.identityMap Q)).thenMap old

/-- All extra equations needed to make a recorded name descend. -/
abbrev Invariant :=
  ∀ order, (tensor squareClock (Map.identityMap Q)).thenMap (rawFiller old order) = rawFiller old order

private abbrev squashed (order : Bool) := (tensor includeSquare (Map.identityMap Q)).thenMap (rawFiller old order)

private theorem horn_agrees (order : Bool) :
    (tensor (boundary order) (Map.identityMap Q)).thenMap (named old).onWedge =
      (tensor quotientHorn (Map.identityMap Q)).thenMap (squashed old order) :=
  ((named old).agrees order).trans
    (congrArg (fun map => (tensor map (Map.identityMap Q)).thenMap (rawFiller old order)) quotient_horn_reads).symm

private def firstName : Map (Product First.{u} Q) E :=
  descendProduct quotientHorn (boundary false) Q (named old).onWedge (squashed old false) (horn_agrees old false)

private def filledName : Map (Product Filled.{u} Q) E :=
  descendProduct quotientHorn secondBoundary Q (firstName old) (squashed old true) (horn_agrees old true)

variable (respects : Invariant old)

include respects in
private theorem first_reads :
    (tensor firstQuotient (Map.identityMap Q)).thenMap (firstName old) =
      (tensor (seed hornInclusion oldSecondBoundary) (Map.identityMap Q)).thenMap (oldHorns old) := by
  apply product_ext hornInclusion (boundary false) Q
  · rfl
  · exact respects false

include respects in
private theorem filled_reads :
    (tensor filledQuotient (Map.identityMap Q)).thenMap (filledName old) = oldHorns old := by
  apply product_ext hornInclusion oldSecondBoundary Q
  · exact first_reads old respects
  · exact respects true

include respects in
private theorem fifth_agrees :
    (tensor fifthBoundary (Map.identityMap Q)).thenMap (filledName old) =
      (tensor boundaryInclusion (Map.identityMap Q)).thenMap (oldCell old) :=
  (congrArg (tensor oldFifthBoundary (Map.identityMap Q)).thenMap (filled_reads old respects)).trans
    (congrArg (fun map => (tensor map (Map.identityMap Q)).thenMap old) (glue boundaryInclusion oldFifthBoundary))

/-- Descend the original whole name, with its fifth cell unchanged, as
    soon as the two horn readings satisfy the squeeze equations. -/
def factor : Map (Product Fifth.{u} Q) E :=
  descendProduct boundaryInclusion fifthBoundary Q (filledName old) (oldCell old) (fifth_agrees old respects)

theorem factor_reads :
    (tensor fifthQuotient (Map.identityMap Q)).thenMap (factor old respects) = old := by
  apply product_ext boundaryInclusion oldFifthBoundary Q
  · exact filled_reads old respects
  · rfl

theorem factor_unique {first next : Map (Product Fifth.{u} Q) E}
    (same : (tensor fifthQuotient (Map.identityMap Q)).thenMap first =
      (tensor fifthQuotient (Map.identityMap Q)).thenMap next) : first = next := by
  apply Map.equal_of_apply_eq
  rintro d ⟨point, param⟩
  obtain ⟨probe, rfl⟩ := fifth_onto point
  exact congrArg (fun map => map.apply (probe, param)) same

end Universal

section Selected

open SignatureNativeCheckedTorusFifthStrict (CheckedBoundary)
open SignatureNativeCheckedTorusRecordedGuard (Recorded seedIn horns)
open SignatureNativeTorusCheckedHornNames (fillerMap selected_reads)

variable (S : CheckedBoundary.{u}) (named : Recorded S)

theorem selected_invariant : Invariant named.map.value := by
  intro order
  have fillerRead : rawFiller named.map.value order = fillerMap S.reader order :=
    (congrArg (fun name => (Names.read name).onFiller order) named.selected_seed).trans
      (congrArg (fun data => data.onFiller order) (selected_reads S.reader))
  exact (congrArg (tensor squareClock (Map.identityMap S.scope.total)).thenMap fillerRead).trans
    ((filler_invariant S.reader order).trans fillerRead.symm)

/-- Every checked recorded name factors through the actual two-horn
    quotient with its original fifth declaration. -/
abbrev selected := factor named.map.value (selected_invariant S named)

theorem selected_reads_exact :
    (tensor fifthQuotient (Map.identityMap S.scope.total)).thenMap (selected S named) = named.map.value :=
  factor_reads named.map.value (selected_invariant S named)

/-- The factorization remains over precisely the old parameters. -/
def selectedFamily : FamilyMap (snd Fifth.{u} S.scope.total) S.projection (Map.identityMap _) where
  value := selected S named
  over := by
    rintro d ⟨point, param⟩
    obtain ⟨origin, rfl⟩ := fifth_onto point
    exact (congrArg (fun map => S.projection.apply (map.apply (origin, param))) (selected_reads_exact S named)).trans
      (named.map.over (origin, param))

end Selected

end
end NatCubical.Glue.Sections.SignatureNativeTorusStructuralQuotient

import CubicalSignatureNativeRelativeKanOffSeed

namespace NatCubical.Glue.Sections.SignatureNativeRelativeKanGraphComparison

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object)
open SignatureNativeRelativeKanCompletion (free chosenKan seedUnit)
open SignatureNativeRelativeKanOffSeed (compositeOver compositeKan graphFamily)

universe u

noncomputable section

variable {M Q : Context.{u}} (seed : Object M) (base : Map M Q)
  (baseKan : Kan Cofibrations.original base)

abbrev relativeBox {d : Nat} (box : Box (seed.project.thenMap base) d)
    (allowed : Cofibrations.original.allows box.extent) :=
  DependentSum.secondBox baseKan ((graphFamily seed base).mapBox box) allowed

variable {d : Nat} {box : Box (seed.project.thenMap base) d}
  (allowed : Cofibrations.original.allows box.extent) (old : FillingImage box)
  (fits : seed.project.apply old.value = (relativeBox seed base baseKan box allowed).parameter)

private def relativeCopy : FillingImage (relativeBox seed base baseKan box allowed) where
  value := (seedUnit seed).val.apply old.value
  atParameter := (congrArg (fun (map : Map seed.total M) => map.apply old.value) (seedUnit seed).property).trans fits
  lower := ((seedUnit seed).val.natural old.value (CubeSub.close false)).trans (congrArg (seedUnit seed).val.apply old.lower)
  onSide sub active := ((seedUnit seed).val.natural old.value sub.lift).trans
    (congrArg (seedUnit seed).val.apply (old.onSide sub active))

private theorem allowTop (rank : Nat) : Cofibrations.original.allows (Extent.newest rank true) := ⟨.literal 0 true, rfl⟩

/-- Compare the newly chosen composite with the old filled image when
    the entire base line of the composed Kan request is identified.
    The comparison is performed in the completion over the joint base. -/
def path : (free seed).carrier.total.At (d + 1) :=
  (relativeCopy seed base baseKan allowed old fits).preservation (chosenKan seed) allowTop allowed

theorem path_lower :
    (free seed).carrier.total.restrict (path seed base baseKan allowed old fits) (CubeSub.close false) =
      (compositeKan seed base baseKan).compose ((graphFamily seed base).mapBox box) allowed :=
  (relativeCopy seed base baseKan allowed old fits).preservation_lower (chosenKan seed) allowTop allowed

theorem path_upper :
    (free seed).carrier.total.restrict (path seed base baseKan allowed old fits) (CubeSub.close true) =
      (seedUnit seed).val.apply (seed.total.restrict old.value (CubeSub.close true)) :=
  ((relativeCopy seed base baseKan allowed old fits).preservation_upper (chosenKan seed) allowTop allowed).trans
    ((seedUnit seed).val.natural old.value (CubeSub.close true))

theorem path_over :
    (free seed).carrier.project.apply (path seed base baseKan allowed old fits) =
      M.restrict (seed.project.apply (seed.total.restrict old.value (CubeSub.close true))) CubeSub.weaken :=
  ((relativeCopy seed base baseKan allowed old fits).preservation_at (chosenKan seed) allowTop allowed).trans
    (congrArg (fun value => M.restrict value CubeSub.weaken)
      ((congrArg (fun value => M.restrict value (CubeSub.close true)) fits.symm).trans
        (seed.project.natural old.value (CubeSub.close true))))

/-- The chosen comparison is stationary on all of the actual
    signed side probes of the original box. -/
theorem path_side (sub : CubeSub d e) (active : box.extent.holds sub) :
    (free seed).carrier.total.restrict (path seed base baseKan allowed old fits) sub.lift =
      (((graphFamily seed base).mapBox box).side.endpoint true).constantWall.value sub active :=
  (relativeCopy seed base baseKan allowed old fits).preservation_on_exterior (chosenKan seed) allowTop allowed sub active

private theorem secondBox_equal
    {first next : Box (compositeOver seed base) d} (same : first = next)
    (firstAllowed : Cofibrations.original.allows first.extent)
    (nextAllowed : Cofibrations.original.allows next.extent) :
    DependentSum.secondBox baseKan first firstAllowed = DependentSum.secondBox baseKan next nextAllowed := by
  cases same
  rfl

theorem relativeBox_pull (sub : CubeSub d e) :
    (relativeBox seed base baseKan box allowed).pull sub =
      relativeBox seed base baseKan (box.pull sub) (Cofibrations.original.pull allowed sub) :=
  (DependentSum.secondBox_pull baseKan ((graphFamily seed base).mapBox box) allowed sub).trans
    (secondBox_equal seed base baseKan ((graphFamily seed base).mapBox_pull box sub) _ _)

include fits in
theorem fits_pull (sub : CubeSub d e) :
    seed.project.apply (old.pull sub).value =
      (relativeBox seed base baseKan (box.pull sub) (Cofibrations.original.pull allowed sub)).parameter :=
  ((seed.project.natural old.value sub.lift).symm.trans
    (congrArg (fun value => M.restrict value sub.lift) fits)).trans
    (congrArg Box.parameter (relativeBox_pull seed base baseKan allowed sub))

/-- Exterior reindexing retains the chosen comparison and its
    prescribed old full filler. -/
theorem path_pull (sub : CubeSub d e) :
    (free seed).carrier.total.restrict (path seed base baseKan allowed old fits) sub.lift =
      path seed base baseKan (Cofibrations.original.pull allowed sub) (old.pull sub)
        (fits_pull seed base baseKan allowed old fits sub) :=
  ((relativeCopy seed base baseKan allowed old fits).preservation_pull (chosenKan seed) allowTop allowed sub).trans
    (FillingImage.preservation_equal _ _ _ _ (relativeBox_pull seed base baseKan allowed sub)
      ((seedUnit seed).val.natural old.value sub.lift) _)

theorem path_equal {nextBox : Box (seed.project.thenMap base) d}
    (sameBox : box = nextBox) (nextAllowed : Cofibrations.original.allows nextBox.extent)
    (next : FillingImage nextBox) (sameValue : old.value = next.value)
    (nextFits : seed.project.apply next.value = (relativeBox seed base baseKan nextBox nextAllowed).parameter) :
    path seed base baseKan allowed old fits = path seed base baseKan nextAllowed next nextFits := by
  cases sameBox
  have images : old = next := by
    cases old
    cases next
    cases sameValue
    rfl
  cases images
  rfl

end
end NatCubical.Glue.Sections.SignatureNativeRelativeKanGraphComparison

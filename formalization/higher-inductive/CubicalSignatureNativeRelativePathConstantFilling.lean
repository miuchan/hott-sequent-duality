import CubicalSignatureBrownMappingPathFibration

namespace NatCubical.Glue.Sections.SignatureNativeRelativePathConstantFilling

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint constant)
open BrownMappingPathFibration (RelativeEnds relativeEnds relativeEndsMap relativeEndsKan)

universe u

noncomputable section

variable {E B : Context.{u}} (over : Map E B)

private def lowerBase : Map (relativeEnds over) B where
  apply value := B.restrict value.named (CubeSub.close false)
  natural value sub := Box.end_restrict value.named sub false

/-- Read the original lower endpoint of a relative path box. -/
def lowerFamily : FamilyMap (relativeEndsMap over) over (lowerBase over) where
  value := endpoint E false
  over point := ((relativeEndsMap over).apply point).atEnd false

variable {d : Nat} (box : Box (relativeEndsMap over) d)

abbrev lowerBox := (lowerFamily over).mapBox box

/-- The requested lower endpoint already specifies a complete filler
    of the lower box, before any composition on the path family. -/
def endpointFiller : FillingImage (lowerBox over box) where
  value := box.parameter.point false
  atParameter := box.parameter.atEnd false
  lower := (congrArg (fun value : RelativeEnds over d => value.point false) box.capAt).symm
  onSide {e} sub active :=
    (congrArg (fun value : RelativeEnds over (e+1) => value.point false) (box.sideAt sub active)).symm

variable (filler : FillingImage (lowerBox over box))

/-- A stationary path box has constant cap and tubes, and its two
    endpoint methods are the very same whole filler. -/
structure StationaryData : Prop where
  cap : (constant E).apply (lowerBox over box).cap = box.cap
  tube : ∀ {e} (sub : CubeSub d e) (active : box.extent.holds sub),
    (constant E).apply ((lowerBox over box).side.value sub active) = box.side.value sub active
  endpoint : ∀ side, box.parameter.point side = filler.value
  base : box.parameter.named = B.restrict (lowerBox over box).parameter CubeSub.weaken

variable (data : StationaryData over box filler)

/-- The constant path on the whole lower filler is a complete filler
    of the actual relative box, including both prescribed endpoints. -/
def constantFiller : FillingImage box where
  value := (constant E).apply filler.value
  atParameter := by
    apply RelativeEnds.ext over
    · exact ((over.natural filler.value CubeSub.weaken).symm.trans
        (congrArg (fun point => B.restrict point CubeSub.weaken) filler.atParameter)).trans data.base.symm
    · funext side
      exact (restrict_weaken_close E filler.value side).trans (data.endpoint side).symm
  lower := ((constant E).natural filler.value (CubeSub.close false)).trans
    ((congrArg (constant E).apply filler.lower).trans data.cap)
  onSide sub active := ((constant E).natural filler.value sub.lift).trans
    ((congrArg (constant E).apply (filler.onSide sub active)).trans (data.tube sub active))

variable (kan : Kan Cofibrations.original over) (allowed : Cofibrations.original.allows box.extent)

/-- Compare the standard relative chosen composite to the constant
    path by adding the full constant filler on the upper face of a
    fresh exterior direction. -/
def correction : (paths E).At (d+1) :=
  (constantFiller over box filler data).preservation (relativeEndsKan over kan) (fun rank => Extent.newest_allowed rank true) allowed

theorem correction_lower :
    (paths E).restrict (correction over box filler data kan allowed) (CubeSub.close false) =
      (relativeEndsKan over kan).compose box allowed :=
  (constantFiller over box filler data).preservation_lower (relativeEndsKan over kan) (fun rank => Extent.newest_allowed rank true) allowed

theorem correction_upper :
    (paths E).restrict (correction over box filler data kan allowed) (CubeSub.close true) =
      (constant E).apply (E.restrict filler.value (CubeSub.close true)) :=
  ((constantFiller over box filler data).preservation_upper (relativeEndsKan over kan) (fun rank => Extent.newest_allowed rank true) allowed).trans
    ((constant E).natural filler.value (CubeSub.close true))

theorem correction_request : (relativeEndsMap over).apply (correction over box filler data kan allowed) =
    (relativeEnds over).restrict box.upper CubeSub.weaken :=
  (constantFiller over box filler data).preservation_at (relativeEndsKan over kan) (fun rank => Extent.newest_allowed rank true) allowed

/-- Both endpoints of the comparison remain constant during the
    correction, over the original exact endpoint request. -/
theorem correction_fixes_endpoint (side : Bool) :
    (endpoint E side).apply (correction over box filler data kan allowed) =
      E.restrict (box.upper.point side) CubeSub.weaken :=
  congrArg (fun request => request.point side) (correction_request over box filler data kan allowed)

/-- On all original side probes the correction is the constant
    homotopy of the already prescribed upper side. -/
theorem correction_on_side {e : Nat} (sub : CubeSub d e) (active : box.extent.holds sub) :
    (paths E).restrict (correction over box filler data kan allowed) sub.lift =
      (constant (paths E)).apply ((box.side.endpoint true).value sub active) :=
  (constantFiller over box filler data).preservation_on_exterior
    (relativeEndsKan over kan) (fun rank => Extent.newest_allowed rank true) allowed sub active

end

section PullData

variable {E B : Context.{u}} (over : Map E B) {d e : Nat}
  (box : Box (relativeEndsMap over) d) (data : StationaryData over box (endpointFiller over box))

include data in
/-- Constant cap and tubes and equality of the complete endpoint
    methods all persist under an arbitrary cubical restriction. -/
theorem pull_stationary (sub : CubeSub d e) :
    StationaryData over (box.pull sub) (endpointFiller over (box.pull sub)) where
  cap :=
    (congrArg (constant E).apply ((endpoint E false).natural box.cap sub).symm).trans
      (((constant E).natural _ sub).symm.trans
        (congrArg (fun value => (paths E).restrict value sub) data.cap))
  tube probe active := data.tube (sub.thenDo probe) active
  endpoint side := congrArg (fun value => E.restrict value sub.lift) (data.endpoint side)
  base :=
    (congrArg (fun value => B.restrict value sub.lift.lift) data.base).trans
      ((restrict_weaken_lift B _ sub.lift).trans
        (congrArg (fun value => B.restrict value CubeSub.weaken) ((lowerBase over).natural box.parameter sub.lift)))

end PullData

section Restriction

variable {E B : Context.{u}} (over : Map E B)
  {d e : Nat} (box : Box (relativeEndsMap over) d) (next : Box (relativeEndsMap over) e)
  (data : StationaryData over box (endpointFiller over box))
  (nextData : StationaryData over next (endpointFiller over next))
  (kan : Kan Cofibrations.original over)
  (allowed : Cofibrations.original.allows box.extent) (nextAllowed : Cofibrations.original.allows next.extent)

/-- This correction uses only the actual relative request. Pulling
    the request pulls the whole correction, including its new clock. -/
theorem endpoint_correction_pull (sub : CubeSub d e) (reads : box.pull sub = next) :
    (paths E).restrict (correction over box (endpointFiller over box) data kan allowed) sub.lift =
      correction over next (endpointFiller over next) nextData kan nextAllowed := by
  let image := constantFiller over box (endpointFiller over box) data
  let nextImage := constantFiller over next (endpointFiller over next) nextData
  let pathKan := relativeEndsKan over kan
  let positive := fun rank => Extent.newest_allowed rank true
  have images : (image.pull sub).value = nextImage.value :=
    ((constant E).natural _ sub.lift).trans
      (congrArg (fun value => (constant E).apply (value.point false)) (congrArg Box.parameter reads))
  exact (image.preservation_pull pathKan positive allowed sub).trans
    (FillingImage.preservation_equal (image.pull sub) pathKan positive
      (Cofibrations.original.pull allowed sub) (next := nextImage) reads images nextAllowed)

end Restriction

end NatCubical.Glue.Sections.SignatureNativeRelativePathConstantFilling

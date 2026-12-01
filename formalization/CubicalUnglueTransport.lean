import CubicalCCHMGlue
import CubicalPresheafLineEquivalence

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub Dimension)

namespace Data

variable {context : Presheaf.{u}} {face : Face context} {data : Data.{u,v} context face}
variable (baseKan : Kan Cofibrations.original data.baseOver) (partKan : Kan Cofibrations.original data.partFaceOver)
variable (test : face.Test)
variable (presented : ∀ {d} (parameter : context.At d),
  ∃ guard : Dimension d, Extent.atParameter face parameter = Extent.formula guard)
variable (equivalence : FibreExtension (data := data) (cof := Cofibrations.original))
variable (box : Box data.contextMap d) (allowed : Cofibrations.original.allows box.extent)

private abbrev chosen := cchmEndpointExtension baseKan partKan test presented equivalence

/-- The final correction filler is an actual comparison from the
    unglued base composite to the ungluing of the Glue composite. -/
def unglueCompositionPath : data.Base.At (d+1) :=
  let correction := chosen baseKan partKan test presented equivalence
  baseKan.cchmFilling.fill ((correction.choose box allowed).correctedBox test)
    (Cofibrations.original.union (correction.upperAllowed box allowed) allowed)

theorem unglueCompositionPath_at :
    data.baseOver.apply (unglueCompositionPath baseKan partKan test presented equivalence box allowed) =
      context.restrict box.upper CubeSub.weaken := by
  exact baseKan.cchmFilling.atParameter _ _

theorem unglueCompositionPath_lower :
    data.Base.restrict (unglueCompositionPath baseKan partKan test presented equivalence box allowed) (CubeSub.close false) =
      approximation baseKan box allowed :=
  baseKan.cchmFilling.lower _ _

theorem unglueCompositionPath_upper :
    data.Base.restrict (unglueCompositionPath baseKan partKan test presented equivalence box allowed) (CubeSub.close true) =
      data.unglue.apply ((cchmGlueKan baseKan partKan test presented equivalence).compose box allowed) :=
  baseKan.cchmFilling.upper _ _

theorem unglueCompositionPath_natural (sub : CubeSub d e) :
    data.Base.restrict (unglueCompositionPath baseKan partKan test presented equivalence box allowed) sub.lift =
      unglueCompositionPath baseKan partKan test presented equivalence (box.pull sub) (Cofibrations.original.pull allowed sub) := by
  let correction := chosen baseKan partKan test presented equivalence
  let first := (correction.choose box allowed).correctedBox test
  let admissible := Cofibrations.original.union (correction.upperAllowed box allowed) allowed
  exact (baseKan.cchmFilling.natural first admissible sub).trans
    (baseKan.cchmFilling.fill_equal (correction.correctedBox_pull test box allowed sub) _ _)

theorem unglueCompositionPath_congr {next : Box data.contextMap d} (same : box = next)
    (nextAllowed : Cofibrations.original.allows next.extent) :
    unglueCompositionPath baseKan partKan test presented equivalence box allowed =
      unglueCompositionPath baseKan partKan test presented equivalence next nextAllowed := by
  subst next
  rfl

end Data

namespace Kan

variable {family : Presheaf.{u}} {context : Presheaf.{v}} {over : Map family context}
variable (kan : Kan Cofibrations.original over)
variable (parameter : context.At d) (first next : family.At (d+1))
variable (firstAt : over.apply first = context.restrict parameter CubeSub.weaken)
variable (nextAt : over.apply next = context.restrict parameter CubeSub.weaken)
variable (joins : family.restrict first (CubeSub.close true) = family.restrict next (CubeSub.close false))

include firstAt in
private theorem atStart :
    over.apply (family.restrict first (CubeSub.close false)) = parameter :=
  (over.natural first _).symm.trans
    ((congrArg (fun value => context.restrict value (CubeSub.close false)) firstAt).trans
      (restrict_weaken_close context parameter false))

def concatenateBox : TwoWallBox over d where
  line := context.restrict parameter CubeSub.weaken
  cap := first
  capAt := firstAt.trans
    (congrArg (fun value => context.restrict value CubeSub.weaken) (restrict_weaken_close context parameter false)).symm
  walls side := if side then next else family.restrict (family.restrict first (CubeSub.close false)) CubeSub.weaken
  wallAt side := by
    cases side
    · exact (over.natural _ _).symm.trans
        (congrArg (fun value => context.restrict value CubeSub.weaken) (atStart parameter first firstAt))
    · exact nextAt
  wallLower side := by
    cases side
    · exact restrict_weaken_close family _ _
    · exact joins.symm

/-- Concatenate two actual paths in the constant family, by composition
    with the two endpoint walls of the first path. -/
def concatenate : family.At (d+1) :=
  kan.compose (concatenateBox parameter first next firstAt nextAt joins).box
    (TwoWallBox.allowed (concatenateBox parameter first next firstAt nextAt joins))

theorem concatenate_at :
    over.apply (kan.concatenate parameter first next firstAt nextAt joins) = context.restrict parameter CubeSub.weaken := by
  let input := concatenateBox parameter first next firstAt nextAt joins
  refine (kan.atUpper input.box input.allowed).trans ?_
  change context.restrict (context.restrict (context.restrict parameter CubeSub.weaken) CubeSub.weaken.lift)
    (CubeSub.close true) = _
  exact (Box.end_restrict (context.restrict parameter CubeSub.weaken) CubeSub.weaken true).symm.trans
    (congrArg (fun value => context.restrict value CubeSub.weaken) (restrict_weaken_close context parameter true))

theorem concatenate_end (side : Bool) :
    family.restrict (kan.concatenate parameter first next firstAt nextAt joins) (CubeSub.close side) =
      if side then family.restrict next (CubeSub.close true) else family.restrict first (CubeSub.close false) := by
  let input := concatenateBox parameter first next firstAt nextAt joins
  let active := Extent.newest_close_active d side
  have boundary : input.box.extent.holds (CubeSub.close side) := by
    cases side
    · exact .inl active
    · exact .inr active
  refine (kan.onSide input.box input.allowed (CubeSub.close side) boundary).trans ?_
  cases side
  · change family.restrict (input.side.value (CubeSub.close false) (.inl active)) (CubeSub.close true) = _
    rw [input.side_zero (CubeSub.close false) active]
    change family.restrict (family.restrict (family.restrict (family.restrict first (CubeSub.close false))
      CubeSub.weaken) (CubeSub.weaken.thenDo (CubeSub.close false)).lift) (CubeSub.close true) = _
    rw [weaken_close, cube_lift_identity, family.identity, restrict_weaken_close]
    rfl
  · change family.restrict (input.side.value (CubeSub.close true) (.inr active)) (CubeSub.close true) = _
    rw [input.side_one (CubeSub.close true) active]
    change family.restrict (family.restrict next (CubeSub.weaken.thenDo (CubeSub.close true)).lift) (CubeSub.close true) = _
    rw [weaken_close, cube_lift_identity, family.identity]
    rfl

theorem concatenate_natural (sub : CubeSub d e)
    (movedFirstAt : over.apply (family.restrict first sub.lift) =
      context.restrict (context.restrict parameter sub) CubeSub.weaken)
    (movedNextAt : over.apply (family.restrict next sub.lift) =
      context.restrict (context.restrict parameter sub) CubeSub.weaken)
    (movedJoin : family.restrict (family.restrict first sub.lift) (CubeSub.close true) =
      family.restrict (family.restrict next sub.lift) (CubeSub.close false)) :
    family.restrict (kan.concatenate parameter first next firstAt nextAt joins) sub.lift =
      kan.concatenate (context.restrict parameter sub) (family.restrict first sub.lift)
        (family.restrict next sub.lift) movedFirstAt movedNextAt movedJoin := by
  let initial := concatenateBox parameter first next firstAt nextAt joins
  let moved := concatenateBox (context.restrict parameter sub) (family.restrict first sub.lift)
    (family.restrict next sub.lift) movedFirstAt movedNextAt movedJoin
  have exactBox : initial.pull sub = moved := by
    apply TwoWallBox.eq_fields
    · exact restrict_weaken_lift context parameter sub
    · rfl
    · intro side
      cases side
      · change family.restrict (family.restrict (family.restrict first (CubeSub.close false)) CubeSub.weaken) sub.lift =
          family.restrict (family.restrict (family.restrict first sub.lift) (CubeSub.close false)) CubeSub.weaken
        exact (restrict_weaken_lift family (family.restrict first (CubeSub.close false)) sub).trans
          (congrArg (fun value => family.restrict value CubeSub.weaken) (Box.end_restrict first sub false))
      · rfl
  exact (kan.natural initial.box initial.allowed sub.lift).trans
    (kan.compose_equal ((initial.box_pull sub).trans (congrArg TwoWallBox.box exactBox)) _ moved.allowed)

theorem concatenate_congr {otherFirst otherNext : family.At (d+1)} (firstEq : first = otherFirst)
    (nextEq : next = otherNext)
    (otherFirstAt : over.apply otherFirst = context.restrict parameter CubeSub.weaken)
    (otherNextAt : over.apply otherNext = context.restrict parameter CubeSub.weaken)
    (otherJoin : family.restrict otherFirst (CubeSub.close true) = family.restrict otherNext (CubeSub.close false)) :
    kan.concatenate parameter first next firstAt nextAt joins =
      kan.concatenate parameter otherFirst otherNext otherFirstAt otherNextAt otherJoin := by
  subst otherFirst otherNext
  rfl

end Kan

end NatCubical.Glue.Sections

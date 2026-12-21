import CubicalSignatureNativeCheckedTorusNamedRoofReads
import CubicalSignatureNativeCheckedTorusPhysicalMotion
import CubicalSignatureNativeCheckedTorusRoofSetup
import CubicalSignatureNativeSmallAttachmentPhysicalRefinement

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusPhysicalReadData

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeCheckedTorusRoofSetup (setup)
open SignatureNativeCheckedTorusRoofRetag (recover_name nativeLeg_display atRecovered)
open SignatureNativeCheckedTorusRoofMotion
  (Setup motion start firstLeg nextLeg firstMove nextMove first_start next_start final_recorded)
open SignatureNativeCheckedTorusPathReification (apex leftLeg rightLeg smallApex left_marked)
open SignatureNativeCheckedTorusPhysicalMotion (reified_path left_chart right_chart)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow Marked category)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentRoofConnector (Roof physical normalProject towardLeft towardRight)
open SignatureNativeSmallAttachmentPhysicalMotion (reified)
open SignatureNativeSmallAttachmentPhysicalRefinement (ReifiedMotion)
open SignatureNativeSmallAttachmentMovingNaturality (Motion Move endFunctor)
open SignatureNativeSmallAttachmentMovingRoofs (fixed roof)
open SignatureNativeSmallKanDisplay (decode)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeRelativeKanSmallness (Small)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection

universe u

noncomputable section

private theorem same_display {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths}
    {attached : Attachment arity} {A Z : Model attached} {f g : Arrow A Z} (same : f.display = g.display) : f = g := by
  cases f
  cases g
  cases same
  rfl

private theorem castReads {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths}
    {attached : Attachment arity} {A A' Z : Model attached} (source : A = A') {f : Arrow A Z} {g : Arrow A' Z}
    (same : f = MarkedComma.castArrow (A := category attached) source.symm rfl g) :
    HEq f.value g.value ∧ HEq f.old g.old ∧ (Marked attached g → Marked attached f) := by
  cases source
  subst f
  exact ⟨HEq.rfl, HEq.rfl, id⟩

def readArrows {K : Context.{u}} {P : Prefix K}
    {arity : Shape P.paths} {cell : Context.{u}} {X Y : Model (attachment arity cell)}
    (R : Roof arity cell (X := X) (Y := Y)) (small : Small.{u} (physical arity cell R))
    {A : Model (attachment arity cell)} (moving : Motion (attachment arity cell))
    (start : moving.start = A) (named : A = reified arity cell R small)
    (left : Move moving (fixed X)) (right : Move moving (fixed Y))
    (f : Arrow A X) (g : Arrow A Y)
    (leftName : left.start = MarkedComma.castArrow (A := category (attachment arity cell)) start.symm rfl f)
    (rightName : right.start = MarkedComma.castArrow (A := category (attachment arity cell)) start.symm rfl g)
    (leftMap : HEq f.value ((decode (normalProject arity cell R) small).value.thenMap (towardLeft arity cell R).value))
    (rightMap : HEq g.value ((decode (normalProject arity cell R) small).value.thenMap (towardRight arity cell R).value))
    (leftOld : HEq f.old R.left.old) (rightOld : HEq g.old R.right.old)
    (mark : Marked (attachment arity cell) f) :=
  let first := castReads start leftName
  let next := castReads start rightName
  ReifiedMotion.read (R := R) small moving (start.trans named) left right
    (first.1.trans leftMap) (next.1.trans rightMap) (first.2.1.trans leftOld) (next.2.1.trans rightOld) (first.2.2 mark)

theorem upperApex {K : Context.{u}} {P : Prefix K}
    {arity : Shape P.paths} {cell : Context.{u}} {X Y : Model (attachment arity cell)} {R : Roof arity cell (X := X) (Y := Y)}
    {moving : Motion (attachment arity cell)} {left : Move moving (fixed X)} {right : Move moving (fixed Y)}
    {mark : Marked (attachment arity cell) left.start} {M : ReifiedMotion arity cell R}
    (same : M.upper = roof left right mark true) {target : Model (attachment arity cell)}
    (ends : (endFunctor (attachment arity cell) true).obj moving = target) :
    M.upper.apex = target :=
  (congrArg (fun value : Roof arity cell (X := X) (Y := Y) => value.apex) same).trans ends

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

abbrev attached := attachment site.input Globular.{u}
abbrev D := @diagram K P scope site host converts
abbrev view := @global K P scope site host converts

variable {X Y : RecordedModel (D site host converts)}
  (R : Roof site.input Globular.{u} (X := (view site host converts).obj X) (Y := (view site host converts).obj Y))
  (smallA : Small.{u} R.apex.total) (smallY : Small.{u} ((view site host converts).obj Y).total)

abbrev refined := apex site R.left R.right R.cover smallA smallY
abbrev leftPathLeg := leftLeg site R.left R.right R.cover smallA smallY
abbrev rightPathLeg := rightLeg site R.left R.right R.cover smallA smallY
abbrev physicalSmall := smallApex site R.right smallA smallY
abbrev prepared := @setup K P scope site host converts X Y R smallA smallY
private theorem startEq :
    (@start K P scope site host converts X Y (prepared site host converts R smallA smallY)) =
      refined site host converts R smallA smallY :=
  @recover_name K P scope site host converts (refined site host converts R smallA smallY)

abbrev moving := motion site host converts (prepared site host converts R smallA smallY)
abbrev leftMove := firstMove site host converts (prepared site host converts R smallA smallY)
abbrev rightMove := nextMove site host converts (prepared site host converts R smallA smallY)
private abbrev leftStart := firstLeg site host converts (prepared site host converts R smallA smallY)
private abbrev rightStart := nextLeg site host converts (prepared site host converts R smallA smallY)

theorem startsAtPath :
    (moving site host converts R smallA smallY).start = refined site host converts R smallA smallY :=
  startEq site host converts R smallA smallY

private theorem first_leg_eq :
    leftStart site host converts R smallA smallY =
      @atRecovered K P scope site host converts (refined site host converts R smallA smallY) X
        (leftPathLeg site host converts R smallA smallY) :=
  same_display (@nativeLeg_display K P scope site host converts (refined site host converts R smallA smallY) X
    (leftPathLeg site host converts R smallA smallY))

private theorem next_leg_eq :
    rightStart site host converts R smallA smallY =
      @atRecovered K P scope site host converts (refined site host converts R smallA smallY) Y
        (rightPathLeg site host converts R smallA smallY) :=
  same_display (@nativeLeg_display K P scope site host converts (refined site host converts R smallA smallY) Y
    (rightPathLeg site host converts R smallA smallY))

theorem first_move_eq :
    (leftMove site host converts R smallA smallY).start =
      MarkedComma.castArrow (A := category (attached site))
        (startsAtPath site host converts R smallA smallY).symm rfl (leftPathLeg site host converts R smallA smallY) :=
  (@first_start K P scope site host converts X Y (prepared site host converts R smallA smallY)).trans
    (first_leg_eq site host converts R smallA smallY)

theorem next_move_eq :
    (rightMove site host converts R smallA smallY).start =
      MarkedComma.castArrow (A := category (attached site))
        (startsAtPath site host converts R smallA smallY).symm rfl (rightPathLeg site host converts R smallA smallY) :=
  (@next_start K P scope site host converts X Y (prepared site host converts R smallA smallY)).trans
    (next_leg_eq site host converts R smallA smallY)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusPhysicalReadData

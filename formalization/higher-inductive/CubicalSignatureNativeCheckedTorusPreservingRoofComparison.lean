import CubicalSignatureNativePreservingRoofTriangles
import CubicalSignatureNativeCheckedTorusSameCarrierConnector
import CubicalSignatureNativeCheckedTorusRecordedRefinement

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusPreservingRoofComparison

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel RecordedArrow models)
open SignatureNativeCheckedTorusRecordedArrows.Native (RecordedMarked)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusConnectorTriangles (RecordedRoof UpperReads earlier_comp)
open SignatureNativeCheckedTorusConnectorLift (ReselectedConnector)
open SignatureNativeCheckedTorusFifthStrict (Diagram)
open PrincipalMatching (SortCategory)
open SignatureNativeCheckedTorusSameCarrierConnector (readConnector firstArrow nextArrow firstNative nextNative)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeSmallAttachmentModels (Model Arrow)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentRoofConnector (Roof paired normalKan)
open SignatureNativeSmallAttachmentPhysicalRefinement (ReifiedMotion)
open SignatureNativePreservingRoofComparison
  (pairProject pairChoice sideStock sideAlternate sideStock_keeps sideAlternate_keeps stockTerm alternateTerm
   stockEndpoint alternateEndpoint stock_read_keeps alternate_read_keeps stock_cartesian track track_start track_finish)
open SignatureNativePreservingRoofTriangles (stock alternate source towardStock towardAlternate fixed_left fixed_right)
open SignatureNativeSameCarrierNamedConnector (Endpoint toFirst toNext)
open SignatureNativePrefixRelativeMapSpaces (snd)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open GuardedCarrierReflection

universe u v w

noncomputable section

section Retag

variable {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths} {cell : Context.{u}} {old : P.models.Obj}
  {E M : Context.{u}} {matching : Map E M} {index : Map M (arity.space old)}
  {term : FamilyMap (snd cell (arity.space old)) (matching.thenMap index) (Map.identityMap _)}
  {Y Z : Model (attachment arity cell)} (same : Y = Z)
  (endpoint : Endpoint arity cell old matching index Y term)

private def retag : Endpoint arity cell old matching index Z term := same ▸ endpoint

private theorem retag_keeps {chosen : Kan Cofibrations.original (matching.thenMap index)}
    (keeps : endpoint.family.Preserves chosen Y.family.kan) :
    (retag same endpoint).family.Preserves chosen Z.family.kan := by
  cases same
  exact keeps

private def retag_lift (lift : endpoint.family.Lift) : (retag same endpoint).family.Lift := by
  cases same
  exact lift

private theorem retag_mark (mark : P.Marked endpoint.earlier) : P.Marked (retag same endpoint).earlier := by
  cases same
  exact mark

private theorem retag_arrow {W : Model (attachment arity cell)}
    (connect : ∀ D : Model (attachment arity cell), Endpoint arity cell old matching index D term → Arrow W D) :
    HEq (connect Y endpoint) (connect Z (retag same endpoint)) := by
  cases same
  rfl

include same in
private theorem comp_retag {W T : Model (attachment arity cell)} {first : Arrow W Y} {next : Arrow W Z}
    {a : Arrow Y T} {b : Arrow Z T} (firstReads : HEq first next) (secondReads : HEq a b) :
    next.thenDo b = first.thenDo a := by
  cases same
  cases eq_of_heq firstReads
  cases eq_of_heq secondReads
  rfl

end Retag

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
attribute [local irreducible] SignatureNativeCheckedTorusFifthStrict.Native.diagram
attribute [local irreducible] SignatureNativeCheckedTorusRecordedGlobal.global
set_option allowUnsafeReducibility true in
attribute [local reducible] SignatureNativeCheckedTorusRecordedArrows.models
  SignatureNativeSmallAttachmentModels.category
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

private abbrev D := @diagram K P scope site host (@converts)
private abbrev view := @global K P scope site host (@converts)
private abbrev native := (@installed K P scope site host (@converts)).models
private abbrev named (R : RecordedModel (D site host converts)) : Model (attachment site.input Globular.{u}) :=
  (view site host converts).obj R
private abbrev marks : ∀ {X Y : (native site host converts).Obj}, (native site host converts).Hom X Y → Prop :=
  @SignatureNativeMixedPrefixes.Prefix.Marked K (installed site host converts)

variable {X Y : RecordedModel (D site host converts)}
  {R : Roof site.input Globular.{u} (X := named site host converts X) (Y := named site host converts Y)}
  (motion : ReifiedMotion site.input Globular.{u} R)
  (leftKeeps : R.left.display.value.Preserves R.apex.family.kan (named site host converts X).family.kan)
  (rightKeeps : R.right.display.value.Preserves R.apex.family.kan (named site host converts Y).family.kan)
  (oldRoof newRoof : RecordedRoof site host converts X Y)
  (oldReads : UpperReads site host converts motion.upper oldRoof)
  (newReads : UpperReads site host converts (alternate site.input Globular.{u} R rightKeeps) newRoof)

private abbrev geometric := stock site.input Globular.{u} R motion
private theorem stock_upper : geometric site host converts motion = motion.upper := motion.upper_eq

private abbrev checkedStock := (congrArg (fun roof : Roof site.input Globular.{u} (X := named site host converts X) (Y := named site host converts Y) =>
  roof.apex) (stock_upper site host converts motion)).trans oldReads.apex

private abbrev oldEndpoint := retag (checkedStock site host converts motion oldRoof oldReads)
  (stockEndpoint site.input Globular.{u} R motion)
private abbrev newEndpoint := retag newReads.apex (alternateEndpoint site.input Globular.{u} R rightKeeps)

abbrev first := @firstArrow K P scope site host (@converts) oldRoof.apex R.apex.old
  _ _ (paired site.input Globular.{u} R) (pairProject site.input Globular.{u} R) _
  (oldEndpoint site host converts motion oldRoof oldReads) motion.small (sideStock site.input Globular.{u} R)
  (sideAlternate site.input Globular.{u} R rightKeeps) (pairChoice site.input Globular.{u} R)
  (sideStock_keeps site.input Globular.{u} R) (sideAlternate_keeps site.input Globular.{u} R leftKeeps rightKeeps)
  (normalKan site.input Globular.{u} R) (track site.input Globular.{u} R motion) (track_start site.input Globular.{u} R motion)

abbrev next := @nextArrow K P scope site host (@converts) newRoof.apex R.apex.old
  _ _ (paired site.input Globular.{u} R) (pairProject site.input Globular.{u} R) _ _
  (newEndpoint site host converts rightKeeps newRoof newReads) motion.small (sideStock site.input Globular.{u} R)
  (sideAlternate site.input Globular.{u} R rightKeeps) (pairChoice site.input Globular.{u} R)
  (sideStock_keeps site.input Globular.{u} R) (sideAlternate_keeps site.input Globular.{u} R leftKeeps rightKeeps)
  (normalKan site.input Globular.{u} R) (track site.input Globular.{u} R motion)
  (track_start site.input Globular.{u} R motion) (track_finish site.input Globular.{u} R motion)

private theorem first_arrow :
    HEq (towardStock site.input Globular.{u} R motion leftKeeps rightKeeps)
      (first site host converts motion leftKeeps rightKeeps oldRoof oldReads) :=
  retag_arrow (checkedStock site host converts motion oldRoof oldReads) (stockEndpoint site.input Globular.{u} R motion)
    (fun _ endpoint =>
      toFirst site.input Globular.{u} R.apex.old (paired site.input Globular.{u} R) (pairProject site.input Globular.{u} R)
        endpoint motion.small (sideStock site.input Globular.{u} R)
        (sideAlternate site.input Globular.{u} R rightKeeps) (pairChoice site.input Globular.{u} R)
        (sideStock_keeps site.input Globular.{u} R) (sideAlternate_keeps site.input Globular.{u} R leftKeeps rightKeeps)
        (normalKan site.input Globular.{u} R) (track site.input Globular.{u} R motion) (track_start site.input Globular.{u} R motion))

private theorem next_arrow :
    HEq (towardAlternate site.input Globular.{u} R motion leftKeeps rightKeeps)
      (next site host converts motion leftKeeps rightKeeps newRoof newReads) :=
  retag_arrow newReads.apex (alternateEndpoint site.input Globular.{u} R rightKeeps)
    (fun _ endpoint =>
      toNext site.input Globular.{u} R.apex.old (paired site.input Globular.{u} R) (pairProject site.input Globular.{u} R)
        endpoint motion.small (sideStock site.input Globular.{u} R)
        (sideAlternate site.input Globular.{u} R rightKeeps) (pairChoice site.input Globular.{u} R)
        (sideStock_keeps site.input Globular.{u} R) (sideAlternate_keeps site.input Globular.{u} R leftKeeps rightKeeps)
        (normalKan site.input Globular.{u} R) (track site.input Globular.{u} R motion)
        (track_start site.input Globular.{u} R motion) (track_finish site.input Globular.{u} R motion))

include oldReads in
private theorem stock_left : HEq (geometric site host converts motion).left ((view site host converts).map oldRoof.left) :=
  let read : HEq (geometric site host converts motion).left motion.upper.left :=
    (show ∀ {A B : Roof site.input Globular.{u} (X := named site host converts X) (Y := named site host converts Y)},
      A = B → HEq A.left B.left from fun same => same ▸ HEq.rfl) (stock_upper site host converts motion)
  read.trans oldReads.left

include oldReads in
private theorem stock_right : HEq (geometric site host converts motion).right ((view site host converts).map oldRoof.right) :=
  let read : HEq (geometric site host converts motion).right motion.upper.right :=
    (show ∀ {A B : Roof site.input Globular.{u} (X := named site host converts X) (Y := named site host converts Y)},
      A = B → HEq A.right B.right from fun same => same ▸ HEq.rfl) (stock_upper site host converts motion)
  read.trans oldReads.right

theorem first_fixed :
    (first site host converts motion leftKeeps rightKeeps oldRoof oldReads).thenDo ((view site host converts).map oldRoof.left) =
      (next site host converts motion leftKeeps rightKeeps newRoof newReads).thenDo ((view site host converts).map newRoof.left) :=
  (comp_retag (checkedStock site host converts motion oldRoof oldReads)
    (first_arrow site host converts motion leftKeeps rightKeeps oldRoof oldReads)
    (stock_left site host converts motion oldRoof oldReads)).trans
    ((fixed_left site.input Globular.{u} R motion leftKeeps rightKeeps).trans
      (comp_retag newReads.apex (next_arrow site host converts motion leftKeeps rightKeeps newRoof newReads) newReads.left).symm)

theorem next_fixed :
    (first site host converts motion leftKeeps rightKeeps oldRoof oldReads).thenDo ((view site host converts).map oldRoof.right) =
      (next site host converts motion leftKeeps rightKeeps newRoof newReads).thenDo ((view site host converts).map newRoof.right) :=
  (comp_retag (checkedStock site host converts motion oldRoof oldReads)
    (first_arrow site host converts motion leftKeeps rightKeeps oldRoof oldReads)
    (stock_right site host converts motion oldRoof oldReads)).trans
    ((fixed_right site.input Globular.{u} R motion leftKeeps rightKeeps).trans
      (comp_retag newReads.apex (next_arrow site host converts motion leftKeeps rightKeeps newRoof newReads) newReads.right).symm)

abbrev connector :=
  @readConnector K P scope site host (@converts) oldRoof.apex newRoof.apex R.apex.old
    _ _ (paired site.input Globular.{u} R) (pairProject site.input Globular.{u} R) _ _
    (oldEndpoint site host converts motion oldRoof oldReads) (newEndpoint site host converts rightKeeps newRoof newReads)
    motion.small (sideStock site.input Globular.{u} R) (sideAlternate site.input Globular.{u} R rightKeeps)
    (pairChoice site.input Globular.{u} R) (sideStock_keeps site.input Globular.{u} R)
    (sideAlternate_keeps site.input Globular.{u} R leftKeeps rightKeeps) (normalKan site.input Globular.{u} R)
    (track site.input Globular.{u} R motion) (track_start site.input Globular.{u} R motion) (track_finish site.input Globular.{u} R motion)
    (retag_keeps (checkedStock site host converts motion oldRoof oldReads) (stockEndpoint site.input Globular.{u} R motion)
      (stock_read_keeps site.input Globular.{u} R motion))
    (retag_keeps newReads.apex (alternateEndpoint site.input Globular.{u} R rightKeeps)
      (alternate_read_keeps site.input Globular.{u} R rightKeeps))
    (retag_mark (checkedStock site host converts motion oldRoof oldReads) (stockEndpoint site.input Globular.{u} R motion)
      (P.identityMarked R.apex.old))
    (retag_lift (checkedStock site host converts motion oldRoof oldReads) (stockEndpoint site.input Globular.{u} R motion)
      (stock_cartesian site.input Globular.{u} R motion))

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusPreservingRoofComparison

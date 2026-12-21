import CubicalSignatureNativeRaisedPresentedFactor

namespace NatCubical.Glue.Sections.SignatureNativeRaisedPresentedCompatibility

open SignatureIdentityCompiler (Context)
open SignatureNativeRelativeKanSmallness (raised)
open SignatureNativeRaisedTableSupport (raiseObject)
open SignatureNativeRaisedStructuralCharts (Chart)
open SignatureNativeRaisedStructuralGuards (comparisonChart ComparisonMatch)
open SignatureNativeRaisedPresentedComparison (Presented observe observe_amalgam)
open SignatureNativeRaisedPresentedFactor (observe_injective)
open SignatureNativePrefixRecursiveCellTower (Object Move Endofunctor)
open SignatureNativePrefixRecursiveFixedGuards (PreservesMonos)
open SignatureNativePrefixRawArityMonos (Comparison)

universe u

noncomputable section

variable {A : Context.{u}} {F H : Endofunctor A} {G L : Endofunctor (raised A)}

theorem observe_comparison (source : Chart F G) (target : Chart H L)
    {old : Comparison F H} {new : Comparison G L} (reads : ComparisonMatch source target old new)
    {X : Object A} {Y : Object (raised A)} (move : Move (raiseObject X) Y) {d : Nat} (point : (F.obj X).total.At d) :
    observe target move ((old.value X).val.apply point) =
      (new.value Y).val.apply (observe source move point) :=
  (congrArg (fun route : Move (raiseObject (F.obj X)) (L.obj (raiseObject X)) =>
    (L.map move).val.apply (route.val.apply ⟨point⟩)) (reads X)).symm.trans
    (congrArg (fun route => route.val.apply ((source.name X).val.apply ⟨point⟩)) (new.natural move))

section Compatible

variable {I : Endofunctor A} {J : Endofunctor (raised A)}
  (left : Chart F G) (right : Chart H L) (common : Chart I J)
  {leftCmp : Comparison F I} {rightCmp : Comparison H I} {leftUp : Comparison G J} {rightUp : Comparison L J}
  (leftReads : ComparisonMatch left common leftCmp leftUp) (rightReads : ComparisonMatch right common rightCmp rightUp)
  (mono : PreservesMonos J) (leftProbes : Presented left) (rightProbes : Presented right)

private abbrev Side := ULift.{u+1,0} Bool

include mono leftProbes rightProbes in
/-- A compatible pair is captured by one old carrier. Equality of
the two actual comparison values is reflected along its monic image,
using the promoted common arity. -/
theorem compatible : Presented (comparisonChart left common right leftCmp rightCmp leftUp rightUp leftReads rightReads) := by
  intro Y d point
  obtain ⟨a⟩ := leftProbes Y point.val.1
  obtain ⟨b⟩ := rightProbes Y point.val.2
  let parts : Side.{u} → Object A
    | ⟨false⟩ => a.old
    | ⟨true⟩ => b.old
  let views (side : Side.{u}) : Move (raiseObject (parts side)) Y := by
    cases side with
    | up value => cases value <;> first | exact a.view | exact b.view
  let old := SignatureNativeRaisedProbeAmalgam.object parts views
  let embed := SignatureNativeRaisedProbeAmalgam.embed parts views
  let leftAt := (F.map (SignatureNativeRaisedProbeAmalgam.insert parts views ⟨false⟩)).val.apply a.input
  let rightAt := (H.map (SignatureNativeRaisedProbeAmalgam.insert parts views ⟨true⟩)).val.apply b.input
  have atLeft : observe left embed leftAt = point.val.1 :=
    (observe_amalgam left parts views ⟨false⟩ a.input).trans a.reads
  have atRight : observe right embed rightAt = point.val.2 :=
    (observe_amalgam right parts views ⟨true⟩ b.input).trans b.reads
  have fits : (rightCmp.value old).val.apply rightAt = (leftCmp.value old).val.apply leftAt :=
    observe_injective common mono embed (SignatureNativeRaisedProbeAmalgam.embed_mono parts views) d
      ((observe_comparison right common rightReads embed rightAt).trans
        ((congrArg (rightUp.value Y).val.apply atRight).trans
          (point.property.trans ((observe_comparison left common leftReads embed leftAt).trans
            (congrArg (leftUp.value Y).val.apply atLeft)).symm)))
  exact ⟨⟨old, embed, ⟨(leftAt, rightAt), fits⟩, Subtype.ext (Prod.ext atLeft atRight)⟩⟩

end Compatible
end
end NatCubical.Glue.Sections.SignatureNativeRaisedPresentedCompatibility

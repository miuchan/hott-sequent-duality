import CubicalSignatureNativeClockGraphPrescription
import CubicalSignatureNativeSplitLabelClocked
import CubicalSignatureNativeThinIndexClockSections

namespace NatCubical.Glue.Sections.SignatureNativeClockGraphChoice

open SignatureIdentityCompiler (Context)
open SignatureNativePiClockComparison (clockLower lowerDrop argumentClock evaluate evaluate_signed signedRequest
  SignedChoiceAgreement GraphArguments)
open SignatureNativeClockGraphPrescription (drawRequest drawRequest_injective drawChoice drawChoice_matches drawChoice_drop
  OldRequest cofibrations)
open SignatureNativeSignedClockFilling (Requests)
open SignatureNativeRelativeClockSections (Patch)
open SignatureNativePiAdjoinedGraph (image observedFace imageChart imageChart_reads)
open SignatureNativeGuardedCellFilling (inclusion extend extend_over extend_on_face)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint applyPaths constant)
open BrownDenominators (UniformFillers)
open DependentProduct (ArgumentSection matchingArgument)

universe u

noncomputable section
set_option maxHeartbeats 1500000

section Graph

variable {R A D : Context.{u}} {W : Fibrant.{u+1,u} R} {U : Fibrant.{u+1,u} A} {V : Fibrant.{u+1,u} D}
  (base : Map A (paths D)) (lower : Map U.family.total (paths V.family.total))
  (lowerBase : lower.thenMap (applyPaths V.family.projection) = U.family.projection.thenMap base)
  {drawBase : Map R A} {endBase : Map R D}
  (drawLower : FamilyMap W.family.projection U.family.projection drawBase)
  (endLower : FamilyMap W.family.projection V.family.projection endBase)
  (baseGraph : drawBase.thenMap base = endBase.thenMap (constant D))
  (lowerGraph : drawLower.value.thenMap lower = endLower.value.thenMap (constant V.family.total))
  (ordinary : ArgumentSection endLower)
  (mono : ∀ {d} {first next : R.At d}, drawBase.apply first = drawBase.apply next → first = next)

private abbrev graphFace := observedFace (image (drawRequest (V := V) base baseGraph))
private abbrev chart := imageChart (drawRequest (V := V) base baseGraph) (drawRequest_injective base baseGraph mono)
private abbrev projection := matchingArgument (clockLower base lower lowerBase)

private def patch : Patch (projection base lower lowerBase) (graphFace (V := V) base baseGraph) :=
  Patch.ofNames (projection := projection base lower lowerBase) (face := graphFace (V := V) base baseGraph)
    (chart base baseGraph mono) (drawChoice drawLower endLower ordinary)
    ((drawChoice_matches base lower lowerBase drawLower endLower baseGraph lowerGraph ordinary).trans
      (imageChart_reads (drawRequest (V := V) base baseGraph) (drawRequest_injective base baseGraph mono)).symm)

variable (uniform : UniformFillers (over := projection base lower lowerBase) (cofibrations (V := V) base baseGraph))

/-- Extend the prescribed ordinary choice along the whole stationary
    request graph. Signed choices can then be read from this section. -/
def choose : ArgumentSection (clockLower base lower lowerBase) where
  choose := extend (graphFace (V := V) base baseGraph) uniform (Map.identityMap _)
    (patch base lower lowerBase drawLower endLower baseGraph lowerGraph ordinary mono).pick
    (patch base lower lowerBase drawLower endLower baseGraph lowerGraph ordinary mono).over
  reads := extend_over (graphFace (V := V) base baseGraph) uniform _ _
    (patch base lower lowerBase drawLower endLower baseGraph lowerGraph ordinary mono).over

private theorem read_drawn :
    (drawRequest (V := V) base baseGraph).thenMap
      (choose base lower lowerBase drawLower endLower baseGraph lowerGraph ordinary mono uniform).choose =
        drawChoice drawLower endLower ordinary := by
  let graph := graphFace (V := V) base baseGraph
  let named := chart (V := V) base baseGraph mono
  let boundary := patch base lower lowerBase drawLower endLower baseGraph lowerGraph ordinary mono
  have source := imageChart_reads (drawRequest (V := V) base baseGraph) (drawRequest_injective base baseGraph mono)
  have read := extend_on_face graph uniform (Map.identityMap _) boundary.pick boundary.over
  have onNames := Patch.ofNames_read (projection := projection base lower lowerBase) (face := graph)
    named (drawChoice drawLower endLower ordinary)
    ((drawChoice_matches base lower lowerBase drawLower endLower baseGraph lowerGraph ordinary).trans source.symm)
  let result := (choose base lower lowerBase drawLower endLower baseGraph lowerGraph ordinary mono uniform).choose
  exact (congrArg (fun map => map.thenMap result) source.symm).trans
    ((congrArg named.forward.thenMap read).trans onNames)

theorem choose_graph : GraphArguments base lower lowerBase drawLower endLower
    (choose base lower lowerBase drawLower endLower baseGraph lowerGraph ordinary mono uniform) ordinary := by
  intro d parameter arg clockFits endFits
  let point : (Cylinder (OldRequest (V := V) endBase)).At d := (⟨(parameter.1, arg), endFits⟩, parameter.2)
  have selected := congrArg (fun map => map.apply point)
    (read_drawn base lower lowerBase drawLower endLower baseGraph lowerGraph ordinary mono uniform)
  exact (congrArg (lowerDrop U).value.apply selected).trans (drawChoice_drop drawLower endLower ordinary point)

end Graph

section Signed

variable {A D : Context.{u}} {U : Fibrant.{u+1,u} A} {V : Fibrant.{u+1,u} D}
  (base : Map A (paths D)) (lower : Map U.family.total (paths V.family.total))
  (lowerBase : lower.thenMap (applyPaths V.family.projection) = U.family.projection.thenMap base)
  (full : ArgumentSection (clockLower base lower lowerBase)) (side : Bool)
  {signedBase : Map A D} (signedLower : FamilyMap U.family.projection V.family.projection signedBase)
  (baseRead : base.thenMap (endpoint D side) = signedBase)
  (lowerRead : lower.thenMap (endpoint V.family.total side) = signedLower.value)

private def includeSign : Map (V.family.projection.pullback signedBase) (Requests (V := V) base) where
  apply point := signedRequest base side baseRead point.val.1 point.val.2 point.property
  natural point sub := Subtype.ext (Prod.ext ((endpointMap A side).natural point.val.1 sub) rfl)

/-- The full chosen section itself determines signed choices for each
    of the original comparison maps, by literal clock restriction. -/
def restrictSigned : ArgumentSection signedLower where
  choose := ((includeSign base side baseRead).thenMap full.choose).thenMap (lowerDrop U).value
  reads := Map.equal_of_apply_eq fun point => by
    let request := (includeSign base side baseRead).apply point
    let chosen := full.choose.apply request
    have clock : (argumentClock U).apply chosen = (endpointMap U.family.total side).apply ((lowerDrop U).value.apply chosen) :=
      Prod.ext rfl (congrArg (fun named : (Cylinder A).At _ => named.2) (full.parameter request))
    have reads : (clockLower base lower lowerBase).value.apply chosen = signedLower.value.apply ((lowerDrop U).value.apply chosen) :=
      (congrArg (evaluate lower).apply clock).trans
        (congrArg (fun name => name.apply ((lowerDrop U).value.apply chosen)) ((evaluate_signed lower side).trans lowerRead))
    have atSite : U.family.projection.apply ((lowerDrop U).value.apply chosen) = point.val.1 :=
      congrArg (fun named : (Cylinder A).At _ => named.1) (full.parameter request)
    exact Subtype.ext (Prod.ext atSite ((reads.symm).trans (full.argument request)))

theorem restrictSigned_agrees : SignedChoiceAgreement base lower lowerBase side signedLower baseRead full
    (restrictSigned base lower lowerBase full side signedLower baseRead lowerRead) :=
  fun _ _ _ => rfl

end Signed
end
end NatCubical.Glue.Sections.SignatureNativeClockGraphChoice

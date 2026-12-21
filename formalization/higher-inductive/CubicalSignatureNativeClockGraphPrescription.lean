import CubicalSignatureNativeSignedClockFilling
import CubicalSignatureNativePiAdjoinedGraph
import CubicalSignatureNativeCompactPiPathAssembly

namespace NatCubical.Glue.Sections.SignatureNativeClockGraphPrescription

open SignatureIdentityCompiler (Context)
open SignatureNativePiClockComparison (clockLower clocked lowerDrop lowerDropLift argumentClock evaluate evaluate_pre
  SignedChoiceAgreement GraphArguments)
open SignatureNativeCompactPiPathAssembly (drop evaluate_constant)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap)
open SignatureNativeCodeLineGeometry (cylinderMap)
open SignatureNativeSignedClockFilling (Requests SignedData clock)
open SignatureNativeRelativeClockSections (Patch signedFace signed_disjoint)
open SignatureNativePrefixSignedClockSystems (single_holds)
open SignatureNativePiAdjoinedGraph (adjoin image observedFace imageChart imageChart_reads original_allowed)
open SignatureNativeGuardedCellFilling (faceContext inclusion extend extend_over extend_on_face)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)
open BrownMappingPaths (paths applyPaths constant)
open BrownDenominators (UniformFillers)
open DependentProduct (ArgumentSection matchingArgument)

universe u

noncomputable section
set_option maxHeartbeats 2000000

variable {R A D : Context.{u}} {W : Fibrant.{u+1,u} R} {U : Fibrant.{u+1,u} A} {V : Fibrant.{u+1,u} D}
  (base : Map A (paths D)) (lower : Map U.family.total (paths V.family.total))
  (lowerBase : lower.thenMap (applyPaths V.family.projection) = U.family.projection.thenMap base)
  {drawBase : Map R A} {endBase : Map R D}
  (drawLower : FamilyMap W.family.projection U.family.projection drawBase)
  (endLower : FamilyMap W.family.projection V.family.projection endBase)
  (baseGraph : drawBase.thenMap base = endBase.thenMap (constant D))
  (lowerGraph : drawLower.value.thenMap lower = endLower.value.thenMap (constant V.family.total))
  (ordinary : ArgumentSection endLower)

abbrev OldRequest {V : Fibrant.{u+1,u} D} (endBase : Map R D) := V.family.projection.pullback endBase

private abbrev matching := matchingArgument (clockLower base lower lowerBase)

include baseGraph in
private theorem evaluate_base_graph : (cylinderMap drawBase).thenMap (evaluate base) = (drop R).thenMap endBase :=
  (evaluate_pre drawBase base).symm.trans ((congrArg evaluate baseGraph).trans (evaluate_constant endBase))

/-- The original argument request retains its whole clock when drawn
    into the actual matching request above the native path vertex. -/
def drawRequest : Map (Cylinder (OldRequest (V := V) endBase)) (Requests (V := V) base) where
  apply point := ⟨((drawBase.apply point.1.val.1, point.2), point.1.val.2), point.1.property.trans
    (congrArg (fun map => map.apply (point.1.val.1, point.2)) (evaluate_base_graph base baseGraph)).symm⟩
  natural point sub := Subtype.ext (Prod.ext (Prod.ext (drawBase.natural point.1.val.1 sub) rfl) rfl)

theorem drawRequest_injective
    (mono : ∀ {d} {first next : R.At d}, drawBase.apply first = drawBase.apply next → first = next)
    {d : Nat} {first next : (Cylinder (OldRequest (V := V) endBase)).At d}
    (same : (drawRequest (V := V) base baseGraph).apply first = (drawRequest (V := V) base baseGraph).apply next) : first = next :=
  Prod.ext (Subtype.ext (Prod.ext (mono (congrArg (fun req => req.val.1.1) same)) (congrArg (fun req => req.val.2) same)))
    (congrArg (fun req => req.val.1.2) same)

private def graphParameter : Map (Cylinder (OldRequest (V := V) endBase)) (Cylinder A) :=
  (cylinderMap ((V.family.projection.pullbackProjection endBase).thenMap drawBase))

private def graphValue : Map (Cylinder (OldRequest (V := V) endBase)) U.family.total :=
  ((drop (OldRequest (V := V) endBase)).thenMap ordinary.choose).thenMap drawLower.value

private theorem graphValue_parameter {d : Nat} (point : (Cylinder (OldRequest (V := V) endBase)).At d) :
    U.family.projection.apply ((graphValue drawLower endLower ordinary).apply point) =
      ((graphParameter (V := V) (drawBase := drawBase) (endBase := endBase)).apply point).1 :=
  (drawLower.over (ordinary.choose.apply point.1)).trans (congrArg drawBase.apply (ordinary.parameter point.1))

/-- A canonical matching lift on the drawn graph is the original selected
    value drawn at the actual graph parameter and requested clock. -/
def drawChoice : Map (Cylinder (OldRequest (V := V) endBase)) (clocked U).family.total :=
  liftMap (lowerDropLift U) graphParameter (graphValue drawLower endLower ordinary) (graphValue_parameter drawLower endLower ordinary)

theorem drawChoice_drop {d : Nat} (point : (Cylinder (OldRequest (V := V) endBase)).At d) :
    (lowerDrop U).value.apply ((drawChoice drawLower endLower ordinary).apply point) =
      drawLower.value.apply (ordinary.choose.apply point.1) :=
  (lowerDropLift U).lift_value _ _ (graphValue_parameter drawLower endLower ordinary point)

private theorem drawChoice_parameter {d : Nat} (point : (Cylinder (OldRequest (V := V) endBase)).At d) :
    (clocked U).family.projection.apply ((drawChoice drawLower endLower ordinary).apply point) =
      (graphParameter (V := V) (drawBase := drawBase) (endBase := endBase)).apply point :=
  (lowerDropLift U).lift_parameter _ _ (graphValue_parameter drawLower endLower ordinary point)

include lowerGraph in
theorem drawChoice_matches : (drawChoice drawLower endLower ordinary).thenMap (matching base lower lowerBase) =
    drawRequest (V := V) base baseGraph := by
  apply Map.equal_of_apply_eq
  intro d point
  apply Subtype.ext
  refine Prod.ext (drawChoice_parameter drawLower endLower ordinary point) ?_
  have chart : (argumentClock U).apply ((drawChoice drawLower endLower ordinary).apply point) =
      (cylinderMap drawLower.value).apply (ordinary.choose.apply point.1, point.2) := by
    exact Prod.ext (drawChoice_drop drawLower endLower ordinary point)
      (congrArg (fun place : (Cylinder A).At d => place.2) (drawChoice_parameter drawLower endLower ordinary point))
  have stationary := (evaluate_pre drawLower.value lower).symm.trans
    ((congrArg evaluate lowerGraph).trans (evaluate_constant endLower.value))
  change (evaluate lower).apply ((argumentClock U).apply ((drawChoice drawLower endLower ordinary).apply point)) = point.1.val.2
  exact (congrArg (evaluate lower).apply chart).trans ((congrArg (fun map => map.apply (ordinary.choose.apply point.1, point.2))
    stationary).trans (ordinary.argument point.1))

variable (signs : ∀ side, SignedData (U := U) (V := V) base lower side)

private abbrev originalSign (side : Bool) := signedFace (clock (V := V) base) side

def graphSign (side : Bool) : Map (OldRequest (V := V) endBase) (faceContext (originalSign (V := V) base side)) where
  apply point := ⟨(drawRequest (V := V) base baseGraph).apply ((endpointMap _ side).apply point),
    (single_holds side ((clock (V := V) base).apply
      ((drawRequest (V := V) base baseGraph).apply ((endpointMap _ side).apply point)))).mpr rfl⟩
  natural point sub := Subtype.ext
    (((endpointMap (OldRequest (V := V) endBase) side).thenMap (drawRequest (V := V) base baseGraph)).natural point sub)

/-- The ordinary graph and specified signed choices have to make the
    same actual argument choice at the two original graph endpoints. -/
def Compatible : Prop :=
  ∀ (side : Bool) {d : Nat} (point : (OldRequest (V := V) endBase).At d),
    (signs side).choice.choose.apply ((signs side).read.apply ((graphSign base baseGraph side).apply point)) =
      drawLower.value.apply (ordinary.choose.apply point)

abbrev cofibrations := adjoin (image (drawRequest (V := V) base baseGraph))

private def signed (side : Bool) : CofibrantParameterFace (cofibrations (V := V) base baseGraph) (Requests (V := V) base) where
  extent := (originalSign (V := V) base side).extent
  pull := (originalSign (V := V) base side).pull
  allows point := original_allowed _ ((originalSign (V := V) base side).allows point)
  test := (originalSign (V := V) base side).test

private abbrev graph := observedFace (image (drawRequest (V := V) base baseGraph))

variable (mono : ∀ {d} {first next : R.At d}, drawBase.apply first = drawBase.apply next → first = next)

private def chart : Iso (Cylinder (OldRequest (V := V) endBase)) (faceContext (graph (V := V) base baseGraph)) :=
  imageChart (drawRequest (V := V) base baseGraph) (drawRequest_injective base baseGraph mono)

private theorem chart_reads : (chart base baseGraph mono).forward.thenMap (inclusion (graph (V := V) base baseGraph)) =
    drawRequest (V := V) base baseGraph :=
  imageChart_reads (drawRequest (V := V) base baseGraph) (drawRequest_injective base baseGraph mono)

private def patchGraph : Patch (matching base lower lowerBase) (graph (V := V) base baseGraph) :=
  Patch.ofNames (projection := matching base lower lowerBase) (face := graph (V := V) base baseGraph)
    (chart base baseGraph mono) (drawChoice drawLower endLower ordinary)
    ((drawChoice_matches base lower lowerBase drawLower endLower baseGraph lowerGraph ordinary).trans
      (chart_reads base baseGraph mono).symm)

private def patchSign (side : Bool) : Patch (matching base lower lowerBase) (signed (V := V) base baseGraph side) :=
  ⟨((signs side).patch lowerBase).pick, ((signs side).patch lowerBase).over⟩

variable (compatible : Compatible base lower drawLower endLower baseGraph ordinary signs)

include compatible in
private theorem patches_agree (side : Bool) :
    (patchSign base lower lowerBase baseGraph signs side).Agrees
      (patchGraph base lower lowerBase drawLower endLower baseGraph lowerGraph ordinary mono) := by
  intro d request seen onGraph
  let displayed : (faceContext (graph (V := V) base baseGraph)).At d := ⟨request, onGraph⟩
  let source := (chart base baseGraph mono).backward.apply displayed
  have drawReads : (drawRequest (V := V) base baseGraph).apply source = request :=
    (congrArg (fun map => map.apply source) (chart_reads base baseGraph mono)).symm.trans
      (congrArg Subtype.val ((chart base baseGraph mono).forward_backward displayed))
  have signReads : source.2 = ((endpointMap (OldRequest (V := V) endBase) side).apply source.1).2 :=
    (congrArg (fun point => point.val.1.2) drawReads).trans ((single_holds side ((clock (V := V) base).apply request)).mp seen)
  have sourceSigned : ((endpointMap (OldRequest (V := V) endBase) side).apply source.1) = source :=
    Prod.ext rfl signReads.symm
  have signName : (graphSign base baseGraph side).apply source.1 = ⟨request, seen⟩ :=
    Subtype.ext ((congrArg (drawRequest (V := V) base baseGraph).apply sourceSigned).trans drawReads)
  let signPoint : (faceContext (originalSign (V := V) base side)).At d := ⟨request, seen⟩
  let signValue := (patchSign base lower lowerBase baseGraph signs side).pick.apply signPoint
  let graphValue := (patchGraph base lower lowerBase drawLower endLower baseGraph lowerGraph ordinary mono).pick.apply displayed
  apply (lowerDropLift U).ext
  · exact (congrArg (fun point => point.val.1) ((patchSign base lower lowerBase baseGraph signs side).reads signPoint)).trans
      (congrArg (fun point => point.val.1) ((patchGraph base lower lowerBase drawLower endLower baseGraph lowerGraph ordinary mono).reads displayed)).symm
  · change (lowerDrop U).value.apply (((signs side).patch lowerBase).pick.apply signPoint) =
      (lowerDrop U).value.apply ((drawChoice drawLower endLower ordinary).apply source)
    exact ((signs side).choose_drop signPoint).trans
      ((congrArg (fun point => (signs side).choice.choose.apply ((signs side).read.apply point)) signName.symm).trans
        ((compatible side source.1).trans (drawChoice_drop drawLower endLower ordinary source).symm))

private theorem signs_disjoint :
    (patchSign base lower lowerBase baseGraph signs false).Agrees (patchSign base lower lowerBase baseGraph signs true) :=
  fun point first next => (signed_disjoint (clock (V := V) base) point first next).elim

private abbrev signsPatch :=
  (patchSign base lower lowerBase baseGraph signs false).merge (patchSign base lower lowerBase baseGraph signs true)
    (signs_disjoint base lower lowerBase baseGraph signs)

include compatible in
private theorem signs_agree : (signsPatch base lower lowerBase baseGraph signs).Agrees
    (patchGraph base lower lowerBase drawLower endLower baseGraph lowerGraph ordinary mono) := by
  intro d point either seen
  rcases either with first | next
  · exact ((patchSign base lower lowerBase baseGraph signs false).merge_left (patchSign base lower lowerBase baseGraph signs true)
      (signs_disjoint base lower lowerBase baseGraph signs) point first).trans
      (patches_agree base lower lowerBase drawLower endLower baseGraph lowerGraph ordinary signs mono compatible false point first seen)
  · exact ((patchSign base lower lowerBase baseGraph signs false).merge_right (patchSign base lower lowerBase baseGraph signs true)
      (signs_disjoint base lower lowerBase baseGraph signs) point next).trans
      (patches_agree base lower lowerBase drawLower endLower baseGraph lowerGraph ordinary signs mono compatible true point next seen)

private abbrev combined := (signsPatch base lower lowerBase baseGraph signs).merge
  (patchGraph base lower lowerBase drawLower endLower baseGraph lowerGraph ordinary mono)
  (signs_agree base lower lowerBase drawLower endLower baseGraph lowerGraph ordinary signs mono compatible)

variable (uniform : UniformFillers (over := matching base lower lowerBase) (cofibrations (V := V) base baseGraph))

private abbrev covered := ((signed (V := V) base baseGraph false).union (signed (V := V) base baseGraph true)).union
  (graph (V := V) base baseGraph)

private theorem boundary_over : (combined base lower lowerBase drawLower endLower baseGraph lowerGraph ordinary signs mono compatible).pick.thenMap
      (matching base lower lowerBase) = (inclusion (covered (V := V) base baseGraph)).thenMap (Map.identityMap _) :=
  (combined base lower lowerBase drawLower endLower baseGraph lowerGraph ordinary signs mono compatible).over

/-- Uniform filling on the actual combined extent provides the full
    clock argument section with the prescribed two signs and graph. -/
def choose : ArgumentSection (clockLower base lower lowerBase) where
  choose := extend (covered (V := V) base baseGraph) uniform (Map.identityMap _)
    (combined base lower lowerBase drawLower endLower baseGraph lowerGraph ordinary signs mono compatible).pick
    (boundary_over base lower lowerBase drawLower endLower baseGraph lowerGraph ordinary signs mono compatible)
  reads := extend_over (covered (V := V) base baseGraph) uniform _ _
    (boundary_over base lower lowerBase drawLower endLower baseGraph lowerGraph ordinary signs mono compatible)

private theorem choose_boundary :
    (inclusion (covered (V := V) base baseGraph)).thenMap
        (choose base lower lowerBase drawLower endLower baseGraph lowerGraph ordinary signs mono compatible uniform).choose =
      (combined base lower lowerBase drawLower endLower baseGraph lowerGraph ordinary signs mono compatible).pick :=
  extend_on_face (covered (V := V) base baseGraph) uniform _ _
    (boundary_over base lower lowerBase drawLower endLower baseGraph lowerGraph ordinary signs mono compatible)

theorem choose_graph :
    GraphArguments base lower lowerBase drawLower endLower
      (choose base lower lowerBase drawLower endLower baseGraph lowerGraph ordinary signs mono compatible uniform) ordinary := by
  intro d parameter arg clockFits endFits
  let input : (Cylinder (OldRequest (V := V) endBase)).At d := (⟨(parameter.1, arg), endFits⟩, parameter.2)
  let named := (chart base baseGraph mono).forward.apply input
  have same := congrArg (fun map => map.apply input) (chart_reads base baseGraph mono)
  let site : (faceContext (covered (V := V) base baseGraph)).At d := ⟨named.val, Or.inr named.property⟩
  have choiceRead := congrArg (fun map => map.apply site)
    (choose_boundary base lower lowerBase drawLower endLower baseGraph lowerGraph ordinary signs mono compatible uniform)
  have graphRead := (signsPatch base lower lowerBase baseGraph signs).merge_right
    (patchGraph base lower lowerBase drawLower endLower baseGraph lowerGraph ordinary mono)
    (signs_agree base lower lowerBase drawLower endLower baseGraph lowerGraph ordinary signs mono compatible) named.val named.property
  have sourceRead := congrArg (fun map => map.apply input) (Patch.ofNames_read (projection := matching base lower lowerBase)
    (face := graph (V := V) base baseGraph)
    (chart base baseGraph mono) (drawChoice drawLower endLower ordinary)
    ((drawChoice_matches base lower lowerBase drawLower endLower baseGraph lowerGraph ordinary).trans
      (chart_reads base baseGraph mono).symm))
  let selection := (choose base lower lowerBase drawLower endLower baseGraph lowerGraph ordinary signs mono compatible uniform).choose
  have reads : selection.apply ⟨((cylinderMap drawBase).apply parameter, arg), clockFits⟩ =
      (drawChoice drawLower endLower ordinary).apply input :=
    (congrArg selection.apply same.symm).trans (choiceRead.trans (graphRead.trans sourceRead))
  exact (congrArg (lowerDrop U).value.apply reads).trans (drawChoice_drop drawLower endLower ordinary input)

theorem choose_signed (side : Bool) :
    SignedChoiceAgreement base lower lowerBase side (signs side).comparison (signs side).baseRead
      (choose base lower lowerBase drawLower endLower baseGraph lowerGraph ordinary signs mono compatible uniform) (signs side).choice := by
  intro d parameter arg fits
  let named := (signs side).name.apply ⟨(parameter, arg), fits⟩
  have same : ∀ (site : (faceContext (covered (V := V) base baseGraph)).At d), _ :=
    fun site => congrArg (fun map => map.apply site)
      (choose_boundary base lower lowerBase drawLower endLower baseGraph lowerGraph ordinary signs mono compatible uniform)
  have read : (signs side).read.apply named = ⟨(parameter, arg), fits⟩ := (signs side).read_name _
  refine Eq.trans ?_ (congrArg (signs side).choice.choose.apply read)
  have agreed : ∀ (side : Bool) (named : (faceContext (originalSign (V := V) base side)).At d),
      (choose base lower lowerBase drawLower endLower baseGraph lowerGraph ordinary signs mono compatible uniform).choose.apply named.val =
        (patchSign base lower lowerBase baseGraph signs side).pick.apply named := by
    intro side point
    cases side
    · have seen : (covered (V := V) base baseGraph).Holds point.val := Or.inl (Or.inl point.property)
      exact (same ⟨point.val, seen⟩).trans
        (((signsPatch base lower lowerBase baseGraph signs).merge_left
          (patchGraph base lower lowerBase drawLower endLower baseGraph lowerGraph ordinary mono)
          (signs_agree base lower lowerBase drawLower endLower baseGraph lowerGraph ordinary signs mono compatible)
          point.val (Or.inl point.property)).trans
          ((patchSign base lower lowerBase baseGraph signs false).merge_left (patchSign base lower lowerBase baseGraph signs true)
            (signs_disjoint base lower lowerBase baseGraph signs) point.val point.property))
    · have seen : (covered (V := V) base baseGraph).Holds point.val := Or.inl (Or.inr point.property)
      exact (same ⟨point.val, seen⟩).trans
        (((signsPatch base lower lowerBase baseGraph signs).merge_left
          (patchGraph base lower lowerBase drawLower endLower baseGraph lowerGraph ordinary mono)
          (signs_agree base lower lowerBase drawLower endLower baseGraph lowerGraph ordinary signs mono compatible)
          point.val (Or.inr point.property)).trans
          ((patchSign base lower lowerBase baseGraph signs false).merge_right (patchSign base lower lowerBase baseGraph signs true)
            (signs_disjoint base lower lowerBase baseGraph signs) point.val point.property))
  exact (congrArg (lowerDrop U).value.apply (agreed side named)).trans ((signs side).choose_drop named)

/-- Compatibility is forced at the actual intersections by any section
    satisfying both the whole graph and the signed argument equations. -/
theorem compatible_of_choice (selected : ArgumentSection (clockLower base lower lowerBase))
    (onGraph : GraphArguments base lower lowerBase drawLower endLower selected ordinary)
    (atSigns : ∀ side, SignedChoiceAgreement base lower lowerBase side (signs side).comparison
      (signs side).baseRead selected (signs side).choice) :
    Compatible base lower drawLower endLower baseGraph ordinary signs := by
  intro side d point
  let endpointSite := (endpointMap (OldRequest (V := V) endBase) side).apply point
  let request := (drawRequest (V := V) base baseGraph).apply endpointSite
  let facePoint := (graphSign base baseGraph side).apply point
  let signedRequest := (signs side).read.apply facePoint
  have named : ((signs side).name.apply signedRequest).val = request :=
    congrArg Subtype.val ((signs side).name_read facePoint)
  have signedRead := atSigns side signedRequest.val.1 signedRequest.val.2 signedRequest.property
  have graphRead := onGraph (point.val.1, endpointSite.2) point.val.2 request.property point.property
  exact signedRead.symm.trans ((congrArg (fun site => (lowerDrop U).value.apply (selected.choose.apply site)) named).trans graphRead)

include uniform lowerGraph mono in
/-- In the class generated by the actual graph, compatibility at the two
    intersections is exactly the condition for a choice preserving all
    three prescriptions, given uniform relative filling. -/
theorem exists_choice_iff_compatible :
    (∃ selected : ArgumentSection (clockLower base lower lowerBase),
      GraphArguments base lower lowerBase drawLower endLower selected ordinary ∧
        ∀ side, SignedChoiceAgreement base lower lowerBase side (signs side).comparison
          (signs side).baseRead selected (signs side).choice) ↔
    Compatible base lower drawLower endLower baseGraph ordinary signs := by
  constructor
  · rintro ⟨selected, onGraph, atSigns⟩
    exact compatible_of_choice base lower lowerBase drawLower endLower baseGraph ordinary signs selected onGraph atSigns
  · intro agrees
    exact ⟨choose base lower lowerBase drawLower endLower baseGraph lowerGraph ordinary signs mono agrees uniform,
      choose_graph base lower lowerBase drawLower endLower baseGraph lowerGraph ordinary signs mono agrees uniform,
      choose_signed base lower lowerBase drawLower endLower baseGraph lowerGraph ordinary signs mono agrees uniform⟩

end
end NatCubical.Glue.Sections.SignatureNativeClockGraphPrescription

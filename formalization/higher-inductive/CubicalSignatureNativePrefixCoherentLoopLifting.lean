import CubicalSignatureNativePrefixLoopPairLifting
import CubicalSignatureNativePrefixCodeLineEmptyArity

namespace NatCubical.Glue.Sections.SignatureNativePrefixCoherentLoopLifting

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureAlgebraMapCubes (forget)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap readLine)
open SignatureNativePrefixCodeLineEmptyArity (emptyContext)
open SignatureNativePathInputRule (Clock clockGuard)
open SignatureNativeClockEndpoints (clockGuard_iff readSign readSign_end readSign_restrict)
open SignatureNativeGuardedCellFilling (faceContext pullFace inclusion)
open SignatureNativePrefixRelativeMapSpaces (restrict atZero fromZero restrict_zero SliceMap)
open SignatureNativePrefixLoopPairLifting (LiftsMonos Mono PairLifts restrictionLifts)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators (ContractedFibres)

universe u

noncomputable section

/-- Extensions of natural maps along the original cofibrant parameter
    faces. These include the empty face and both ends of a cylinder. -/
def FaceLifts {S T : Context.{u}} (projection : Map S T) : Prop :=
  ∀ {K : Context.{u}} (face : CofibrantParameterFace Cofibrations.original K)
    (side : Map (faceContext face) S) (goal : Map K T),
      side.thenMap projection = (inclusion face).thenMap goal →
      ∃ selected : Map K S, (inclusion face).thenMap selected = side ∧ selected.thenMap projection = goal

private def emptyFace (K : Context.{u}) : CofibrantParameterFace Cofibrations.original K where
  extent _ := Extent.empty _
  pull _ sub := Extent.formula_pull .bottom sub
  allows _ := Extent.empty_allowed _
  test _ _ := isFalse Extent.empty_elim

variable {S T : Context.{u}} (over : Map S T) (lifts : FaceLifts over)

private def emptyMap (T S : Context.{u}) : Map (faceContext (emptyFace T)) S :=
  ⟨fun point => (Extent.empty_elim point.property).elim, fun point _ => (Extent.empty_elim point.property).elim⟩

include lifts in
private theorem centre_exists : ∃ centre : Map T S, centre.thenMap over = Map.identityMap T := by
  obtain ⟨centre, _, over⟩ := lifts (emptyFace T) (emptyMap T S) (Map.identityMap T)
    (Map.equal_of_apply_eq fun point => (Extent.empty_elim point.property).elim)
  exact ⟨centre, over⟩

private def centre : Map T S := Classical.choose (centre_exists over lifts)

private theorem centre_over : (centre over lifts).thenMap over = Map.identityMap T := Classical.choose_spec (centre_exists over lifts)

private def clock (S : Context.{u}) : Map (Cylinder S) Clock.{u} := ⟨fun point => ⟨point.2⟩, fun _ _ => rfl⟩

private abbrev ends (S : Context.{u}) := pullFace clockGuard (clock S)

private def side (S : Context.{u}) (sign : Bool) : Map S (faceContext (ends S)) where
  apply point := ⟨(endpointMap S sign).apply point, (clockGuard_iff.{u} _).mpr ⟨sign, rfl⟩⟩
  natural point sub := Subtype.ext ((endpointMap S sign).natural point sub)

private def boundary : Map (faceContext (ends S)) S where
  apply point := if readSign point.val.2 then point.val.1 else (centre over lifts).apply (over.apply point.val.1)
  natural point sub := by
    have retains := readSign_restrict.{u} point.val.2 point.property sub
    change S.restrict (if readSign point.val.2 then point.val.1 else (centre over lifts).apply (over.apply point.val.1)) sub =
      if readSign ((representable 1).restrict point.val.2 sub) then S.restrict point.val.1 sub
      else (centre over lifts).apply (over.apply (S.restrict point.val.1 sub))
    rw [retains]
    cases readSign point.val.2 with
    | false => exact (((over.thenMap (centre over lifts)).natural point.val.1 sub))
    | true => rfl

private theorem boundary_over : (boundary over lifts).thenMap over =
    (inclusion (ends S)).thenMap ((forget S 1).thenMap over) := by
  apply Map.equal_of_apply_eq
  intro d point
  change over.apply (if readSign point.val.2 then point.val.1 else (centre over lifts).apply (over.apply point.val.1)) = _
  cases readSign point.val.2
  · exact congrArg (fun map => map.apply (over.apply point.val.1)) (centre_over over lifts)
  · rfl

private theorem boundary_side (sign : Bool) : (side S sign).thenMap (boundary over lifts) =
    if sign then Map.identityMap S else over.thenMap (centre over lifts) := by
  apply Map.equal_of_apply_eq
  intro d parameter
  change (if readSign (RelativeMapHomotopy.endPosition sign) then parameter else (centre over lifts).apply (over.apply parameter)) = _
  rw [readSign_end]
  cases sign <;> rfl

private theorem contraction_exists : ∃ complete : Map (Cylinder S) S,
    (inclusion (ends S)).thenMap complete = boundary over lifts ∧ complete.thenMap over = (forget S 1).thenMap over :=
  lifts (ends S) (boundary over lifts)
    ((forget S 1).thenMap over) (boundary_over over lifts)

private def complete := Classical.choose (contraction_exists over lifts)

private theorem complete_side (sign : Bool) : (endpointMap S sign).thenMap (complete over lifts) =
    if sign then Map.identityMap S else over.thenMap (centre over lifts) :=
  (congrArg (side S sign).thenMap (Classical.choose_spec (contraction_exists over lifts)).1).trans (boundary_side over lifts sign)

/-- Two whole parameter lifts, against the empty mono and the original
    signed endpoint mono, give a natural vertical contraction. -/
def contractedOfFaceLifts : ContractedFibres over where
  centre := centre over lifts
  sectionAt parameter := congrArg (fun map => map.apply parameter) (centre_over over lifts)
  line := (readLine (complete over lifts)).value
  overLine {d} parameter := (congrArg (fun map => map.apply
    (S.restrict parameter CubeSub.weaken, Quot.mk _ (fun _ : Fin 1 => .literal 0 true : CubeSub 1 (d+1))))
      (Classical.choose_spec (contraction_exists over lifts)).2).trans (over.natural parameter CubeSub.weaken).symm
  lower member := ((readLine (complete over lifts)).end_at member false).trans
    (congrArg (fun map => map.apply member) (complete_side over lifts false))
  upper member := ((readLine (complete over lifts)).end_at member true).trans
    (congrArg (fun map => map.apply member) (complete_side over lifts true))
  natural member sub := (readLine (complete over lifts)).natural member sub

variable (monicLifts : LiftsMonos over)

/-- Lifting all monomorphisms supplies the two faces used by the same
    vertical contraction. -/
def contractedOfLifts : ContractedFibres over :=
  contractedOfFaceLifts over (fun face side goal fits =>
    monicLifts (inclusion face) (fun _ _ _ eq => Subtype.ext eq) side goal fits)

section Loop

open SignatureNativePrefixLoopAttachment (attachment projection Loop)

variable {A R E : Context.{u}} (overR : Map R A) (overE : Map E A) (loop : Loop overR)

private theorem replacement_over : loop.name.value.thenMap overR = projection A := Map.equal_of_apply_eq loop.name.over

abbrev restriction := restrict (projection A) overE overR loop.name.value (replacement_over overR loop)

/-- A fibrant representative of the original point and loop computes
    coherent extensions when its attachment has the stated concrete pair
    lifting condition against the target fibration. -/
def contractedLoop (mono : Mono loop.name.value) (pairs : PairLifts overR overE loop.name.value) :
    ContractedFibres (restriction overR overE loop) :=
  contractedOfLifts _ (restrictionLifts (projection A) overR overE loop.name.value (replacement_over overR loop) mono pairs)

variable (mono : Mono loop.name.value) (pairs : PairLifts overR overE loop.name.value) (requested : Loop overE)

private abbrev requestedVertex := fromZero (projection A) overE ⟨requested.name.value, Map.equal_of_apply_eq requested.name.over⟩

/-- The centre yields an actual ordinary slice map from the representative
    preserving both written constructors at rank zero. -/
def extension : SliceMap overR overE :=
  atZero overR overE ((contractedLoop overR overE loop mono pairs).centre.apply (requestedVertex overE requested))

theorem extension_over_attachment : loop.name.value.thenMap (extension overR overE loop mono pairs requested).val =
    requested.name.value := by
  let lifts := contractedLoop overR overE loop mono pairs
  let vertex := requestedVertex overE requested
  have preserved := congrArg (fun cube => (atZero (projection A) overE cube).val) (lifts.sectionAt vertex)
  exact (restrict_zero (projection A) overE overR loop.name.value (replacement_over overR loop) (lifts.centre.apply vertex)).symm.trans preserved

theorem extension_loop : loop.line.thenMap (extension overR overE loop mono pairs requested).val = requested.line :=
  congrArg (SignatureNativePrefixLoopAttachment.names A).thenMap (extension_over_attachment overR overE loop mono pairs requested)

theorem extension_point : loop.point.thenMap (extension overR overE loop mono pairs requested).val = requested.point :=
  (congrArg (fun map => map.thenMap (extension overR overE loop mono pairs requested).val) loop.name_point.symm).trans
    ((congrArg (SignatureNativePrefixLoopAttachment.vertex A).thenMap
      (extension_over_attachment overR overE loop mono pairs requested)).trans requested.name_point)

end Loop

end
end NatCubical.Glue.Sections.SignatureNativePrefixCoherentLoopLifting

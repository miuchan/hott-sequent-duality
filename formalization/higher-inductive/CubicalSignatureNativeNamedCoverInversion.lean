import CubicalSignatureNativeMovingLeftLiftHomotopy
import CubicalSignatureNativeSmallAttachmentMovingNames
import CubicalSignatureNativeSmallAttachmentSplitEquivalence

namespace NatCubical.Glue.Sections.SignatureNativeNamedCoverInversion

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow Marked category)
open SignatureNativeSmallAttachmentSplitEquivalence (DisplayAt arrow)
open SignatureNativeSmallAttachmentHomotopy
  (Localized includeMaps pathModel endpointArrow endpoints_localized equal_of_relative witness witness_endpoint)
open SignatureNativeSmallAttachmentMovingNames (model endModel atEnd end_marked)
open SignatureNativeCheckedLoopHomotopy (stationary evaluateFamily_trajectory)
open SignatureNativeLinePathSpans (trajectory nameMap nameMap_trajectory)
open SignatureNativeKanLeftLifting (Lifts)
open SignatureNativeLeftLiftHomotopy (connect)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint constant)
open BrownDenominators (ContractedFibres)
open RoofLocalization (Inverse)
open GuardedCarrierReflection

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {arity : Shape P.paths}

structure Situation (attached : Attachment arity) (old : P.models.Obj) where
  X : DisplayAt attached old
  Y : DisplayAt attached old
  forward : FamilyMap X.family.family.projection Y.family.family.projection (Map.identityMap _)
  forwardReads : X.name.value.thenMap forward.value = Y.name.value
  rawTarget : Context.{u}
  atR : Map rawTarget (arity.space old)
  raw : FamilyMap (attached.project old) atR (Map.identityMap _)
  target : FamilyMap atR Y.family.family.projection (Map.identityMap _)
  targetReads : raw.value.thenMap target.value = Y.name.value
  contract : ContractedFibres raw.value
  targetLifts : Lifts target.value

namespace Situation

variable {attached : Attachment arity} {old : P.models.Obj} (s : Situation attached old)

private def request : Map s.rawTarget s.X.family.family.total := s.contract.centre.thenMap s.X.name.value

private theorem request_over : s.request.thenMap s.X.family.family.projection = s.atR :=
  Map.equal_of_apply_eq fun point => (s.X.name.over (s.contract.centre.apply point)).trans
    (((s.raw.over (s.contract.centre.apply point)).symm).trans (congrArg s.atR.apply (s.contract.sectionAt point)))

private theorem backExists :
    ∃ back : Map s.Y.family.family.total s.X.family.family.total,
      s.target.value.thenMap back = s.request ∧ back.thenMap s.X.family.family.projection = s.Y.family.family.projection :=
  s.targetLifts s.X.family.family.projection s.X.family.kan s.request s.Y.family.family.projection
    (s.request_over.trans (Map.equal_of_apply_eq s.target.over).symm)

private def back : FamilyMap s.Y.family.family.projection s.X.family.family.projection (Map.identityMap _) :=
  let selected := Classical.choose_spec (s.backExists)
  ⟨Classical.choose (s.backExists), fun point => congrArg (fun map => map.apply point) selected.2⟩

private theorem backReads :
    s.target.value.thenMap s.back.value = s.request :=
  (Classical.choose_spec s.backExists).1

private def seedPath : RelativeMapHomotopy (attached.project old) s.X.family.family.projection where
  line point := s.X.name.value.apply (s.contract.line point)
  lineAt point := (s.X.name.over (s.contract.line point)).trans
    ((s.raw.over (s.contract.line point)).symm.trans
      ((congrArg s.atR.apply (s.contract.overLine point)).trans
        (((s.atR.natural (s.raw.value.apply point) CubeSub.weaken).symm).trans
          (congrArg (fun value => (arity.space old).restrict value CubeSub.weaken) (s.raw.over point)))))
  natural point sub := (s.X.name.value.natural (s.contract.line point) sub.lift).trans
    (congrArg s.X.name.value.apply (s.contract.natural point sub))

private theorem seedPathEnds (side : Bool) :
    (s.seedPath.atEnd side).value =
      if side then s.X.name.value else s.raw.value.thenMap s.request := by
  apply Map.equal_of_apply_eq
  intro d point
  refine (s.X.name.value.natural (s.contract.line point) (CubeSub.close side)).trans ?_
  cases side
  · exact congrArg s.X.name.value.apply (s.contract.lower point)
  · exact congrArg s.X.name.value.apply (s.contract.upper point)

private abbrev path := model attached s.X.model (s.seedPath)
private abbrev former : DisplayAt attached old := ⟨s.X.family, s.seedPath.atEnd false⟩

private theorem back_named :
    s.Y.name.value.thenMap s.back.value = s.former.name.value :=
  (congrArg (fun map => map.thenMap s.back.value) s.targetReads.symm).trans
    ((congrArg s.raw.value.thenMap s.backReads).trans (s.seedPathEnds false).symm)

private theorem outside_named : s.former.name.value.thenMap s.forward.value = s.Y.name.value := by
  refine (congrArg (fun map => map.thenMap s.forward.value) (s.seedPathEnds false)).trans ?_
  refine (congrArg (fun map => (s.raw.value.thenMap s.contract.centre).thenMap map) s.forwardReads).trans ?_
  rw [← s.targetReads]
  exact Map.equal_of_apply_eq fun point => congrArg s.target.value.apply (s.contract.sectionAt (s.raw.value.apply point))

private def inward : Arrow s.Y.model s.former.model :=
  arrow s.Y s.former s.back (s.back_named)

private def outside : Arrow s.former.model s.Y.model :=
  arrow s.former s.Y s.forward (s.outside_named)

private abbrev actual : Arrow s.X.model s.Y.model := arrow s.X s.Y s.forward s.forwardReads

private def low : Arrow s.path s.former.model :=
  atEnd attached s.X.model s.seedPath false

private def high : Arrow s.path s.X.model where
  display := (atEnd attached s.X.model s.seedPath true).display
  reads := ((atEnd attached s.X.model s.seedPath true).reads).trans
    (congrArg (attached.map (P.models.id old)).value.thenMap (s.seedPathEnds true))

private theorem highMarked : Marked attached s.high :=
  end_marked attached s.X.model s.seedPath true

private abbrev Q (_s : Situation attached old) := includeMaps attached
private abbrev L (_s : Situation attached old) := Localized attached

section Witness

variable (sourceLifts : Lifts s.X.name.value)

private theorem path_starts :
    (s.seedPath.atEnd false).value = s.X.name.value.thenMap (s.forward.value.thenMap s.back.value) :=
  s.back_named.symm.trans
    (congrArg (fun map => map.thenMap s.back.value) s.forwardReads.symm)

private def extension :=
  SignatureNativeMovingLeftLiftHomotopy.extend s.X.name
    (s.forward.thenFamily s.back) (FamilyMap.identityFamily s.X.family.family.projection)
    s.seedPath (s.path_starts)
    (s.seedPathEnds true) sourceLifts s.X.family.kan

private def extensionWhole : Map s.X.family.family.total (paths s.X.family.family.total) :=
  ⟨(s.extension sourceLifts).path.line, (s.extension sourceLifts).path.natural⟩

private def nameExtension : Map s.X.family.family.total s.path.total :=
  (SignatureNativeLinePathSpans.nameMap stationary s.X.family s.X.family.family.projection
    (s.extensionWhole sourceLifts) (s.extension sourceLifts).path.lineAt).value

private theorem nameExtension_reads {d : Nat} (point : s.X.family.family.total.At d) :
    (trajectory stationary s.X.family).apply ((s.nameExtension sourceLifts).apply point) =
      (s.extension sourceLifts).path.line point :=
  nameMap_trajectory stationary s.X.family s.X.family.family.projection
    (s.extensionWhole sourceLifts) (s.extension sourceLifts).path.lineAt point

private theorem moving_reads {d : Nat} (point : (attached.total old).At d) :
    (trajectory stationary s.X.family).apply (s.path.name.value.apply point) = s.seedPath.line point :=
  nameMap_trajectory stationary s.X.family (attached.project old)
    (⟨s.seedPath.line, s.seedPath.natural⟩ : Map (attached.total old) (paths s.X.family.family.total))
    s.seedPath.lineAt point

private def introPath : Arrow s.X.model s.path where
  display := ⟨P.models.id old, ⟨(s.nameExtension sourceLifts), fun point =>
    (congrArg (fun map => map.apply (s.X.family.family.projection.apply point)) (arity.change_id old)).symm⟩⟩
  reads := by
    apply Map.equal_of_apply_eq
    intro d point
    apply SignatureNativeLinePathSpans.ext stationary s.X.family
    · exact (s.X.name.over point).trans
        ((s.path.name.over ((attached.map (P.models.id old)).value.apply point)).trans
          (congrArg (fun (map : Map (attached.total old) (attached.total old)) => (attached.project old).apply (map.apply point)) (attached.map_id old))).symm
    · exact ((s.nameExtension_reads sourceLifts) (s.X.name.value.apply point)).trans
        (((s.extension sourceLifts).agrees point).trans
          ((s.moving_reads ((attached.map (P.models.id old)).value.apply point)).trans
            (congrArg (fun map => s.seedPath.line (map.apply point)) (attached.map_id old))).symm)

private theorem intro_end (side : Bool) :
    (s.introPath sourceLifts).value.thenMap
      (atEnd attached s.X.model s.seedPath side).value =
        ((s.extension sourceLifts).path.atEnd side).value :=
  (congrArg (s.introPath sourceLifts).value.thenMap
    (evaluateFamily_trajectory s.X.family side)).trans
      (Map.equal_of_apply_eq fun point => congrArg (endpoint s.X.family.family.total side).apply
        ((s.nameExtension_reads sourceLifts) point))

private theorem intro_low :
    (s.introPath sourceLifts).thenDo s.low =
      s.actual.thenDo s.inward :=
  Arrow.ext rfl (((s.intro_end sourceLifts) false).trans
    (s.extension sourceLifts).lower_exact)

private theorem intro_high :
    (s.introPath sourceLifts).thenDo s.high = Arrow.id s.X.model :=
  Arrow.ext (P.models.id_then _) (((s.intro_end sourceLifts) true).trans
    (s.extension sourceLifts).upper_exact)

end Witness

section Post

private def postLine : RelativeMapHomotopy (s.path.project.thenMap (arity.change (P.models.id old))) s.Y.family.family.projection where
  line point := s.forward.value.apply ((trajectory stationary s.X.family).apply point)
  lineAt point := by
    have over := s.forward.over ((trajectory stationary s.X.family).apply point)
    change s.Y.family.family.projection.apply (s.forward.value.apply ((trajectory stationary s.X.family).apply point)) =
      (arity.space old).restrict ((arity.change (P.models.id old)).apply (s.path.project.apply point)) CubeSub.weaken
    refine over.trans ?_
    change (arity.space old).restrict (s.path.project.apply point) CubeSub.weaken = _
    exact congrArg (fun (map : Map (arity.space old) (arity.space old)) =>
      (arity.space old).restrict (map.apply (s.path.project.apply point)) CubeSub.weaken) (arity.change_id old).symm
  natural point sub := (s.forward.value.natural ((trajectory stationary s.X.family).apply point) sub.lift).trans
    (congrArg s.forward.value.apply ((trajectory stationary s.X.family).natural point sub))

private theorem post_fixed :
    SignatureNativeSmallAttachmentHomotopy.FixesAttachment attached s.Y.model (source := s.path)
      (P.models.id old) s.postLine := by
  intro d point
  change s.forward.value.apply ((trajectory stationary s.X.family).apply (s.path.name.value.apply point)) = _
  refine (congrArg s.forward.value.apply (s.moving_reads point)).trans ?_
  have vertical := (s.contract.overLine point).trans (s.raw.value.natural point CubeSub.weaken)
  exact (congrArg (fun map => map.apply (s.contract.line point)) s.forwardReads).trans
    ((congrArg (fun map => map.apply (s.contract.line point)) s.targetReads.symm).trans
      ((congrArg s.target.value.apply vertical).trans
        ((congrArg (fun map => map.apply (((attached.total old).restrict point CubeSub.weaken))) s.targetReads).trans
          ((s.Y.name.value.natural point CubeSub.weaken).symm.trans
            (congrArg (fun (map : Map (attached.total old) (attached.total old)) =>
              s.Y.family.family.total.restrict (s.Y.name.value.apply (map.apply point)) CubeSub.weaken)
              (attached.map_id old).symm)))))

private def post : Arrow s.path (pathModel attached s.Y.model) :=
  witness attached s.Y.model (P.models.id old) (s.postLine)
    (s.post_fixed)

private theorem post_ends (side : Bool) :
    (s.postLine |>.atEnd side).value =
      (atEnd attached s.X.model s.seedPath side).value.thenMap s.forward.value := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (s.forward.value.natural ((trajectory stationary s.X.family).apply point) (CubeSub.close side)).trans
    (congrArg s.forward.value.apply (congrArg (fun map => map.apply point) (evaluateFamily_trajectory s.X.family side)).symm)

private theorem post_low :
    s.post.thenDo (endpointArrow attached s.Y.model false) =
      s.low.thenDo s.outside :=
  witness_endpoint attached s.Y.model _ _ s.post_fixed false
    _ (P.models.id_then _) (s.post_ends false).symm

private theorem post_high :
    s.post.thenDo (endpointArrow attached s.Y.model true) =
      s.high.thenDo s.actual :=
  witness_endpoint attached s.Y.model _ _ s.post_fixed true
    _ (P.models.id_then _) (s.post_ends true).symm

end Post

private theorem inward_outside :
    s.Q.map (s.inward.thenDo s.outside) =
      s.Q.map (Arrow.id s.Y.model) := by
  let first := s.back.thenFamily s.forward
  let next := FamilyMap.identityFamily s.Y.family.family.projection
  have square : s.target.value.thenMap first.value = s.target.value.thenMap next.value :=
    (congrArg (fun map => map.thenMap s.forward.value) s.backReads).trans
      ((congrArg s.contract.centre.thenMap s.forwardReads).trans
        ((congrArg s.contract.centre.thenMap s.targetReads.symm).trans
          (Map.equal_of_apply_eq fun point => congrArg s.target.value.apply (s.contract.sectionAt point))))
  let path := connect s.target.value first next square s.targetLifts s.Y.family.kan
  let retagged : RelativeMapHomotopy (s.Y.family.family.projection.thenMap (arity.change (P.models.id old))) s.Y.family.family.projection :=
    { line := path.whole.line
      natural := path.whole.natural
      lineAt := fun point => (path.whole.lineAt point).trans
        (congrArg (fun m => (arity.space old).restrict (m.apply (s.Y.family.family.projection.apply point)) CubeSub.weaken)
          (arity.change_id old).symm) }
  have fixed : SignatureNativeSmallAttachmentHomotopy.FixesAttachment attached s.Y.model (source := s.Y.model)
      (P.models.id old) retagged := by
    intro d point
    refine (congrArg path.whole.line (congrArg (fun map => map.apply point) s.targetReads.symm)).trans ?_
    exact (path.stationary (s.raw.value.apply point)).trans
      (congrArg (fun value => s.Y.model.total.restrict value CubeSub.weaken)
        ((congrArg (fun map => map.apply (s.raw.value.apply point)) square).trans
          ((congrArg (fun map => map.apply point) s.targetReads).trans
            (congrArg (fun map => s.Y.name.value.apply (map.apply point)) (attached.map_id old).symm))))
  exact equal_of_relative attached s.Y.model (source := s.Y.model) (P.models.id old) retagged fixed
    (s.inward.thenDo s.outside)
    (Arrow.id s.Y.model) (show P.models.thenDo (P.models.id old) (P.models.id old) = _ from P.models.id_then _) rfl
    path.lower path.upper

variable (sourceLifts : Lifts s.X.name.value)

/-- A split contraction before completion suffices to identify the
    strict comparison in the original marked category of named displays. -/
def invert : Inverse (s.Q.map s.actual) := by
  let lowInv := Localization.inverts (D := category attached) (Marked attached) (s.low)
    (end_marked attached s.X.model s.seedPath false)
  let pick := s.Q.map (s.inward)
  let exit := s.Q.map (s.high)
  let go := s.Q.map (s.actual)
  let old := s.Q.map (s.outside)
  let into := s.Q.map (s.introPath sourceLifts)
  let project := s.Q.map (s.low)
  have down : s.L.thenDo into project = s.L.thenDo go pick :=
    (s.Q.map_comp _ _).symm.trans ((congrArg s.Q.map
      (s.intro_low sourceLifts)).trans (s.Q.map_comp _ _))
  have up : s.L.thenDo into exit = s.L.id _ :=
    (s.Q.map_comp _ _).symm.trans ((congrArg s.Q.map
      (s.intro_high sourceLifts)).trans (s.Q.map_id _))
  have postSquare : s.L.thenDo project old = s.L.thenDo exit go :=
    (s.Q.map_comp _ _).symm.trans
      ((congrArg s.Q.map s.post_low.symm).trans
        ((s.Q.map_comp _ _).trans
          ((congrArg (s.L.thenDo (s.Q.map s.post))
            (endpoints_localized attached s.Y.model)).trans
            ((s.Q.map_comp _ _).symm.trans
              ((congrArg s.Q.map s.post_high).trans (s.Q.map_comp _ _))))))
  have left : s.L.thenDo (s.L.thenDo go pick) lowInv.inv = into := by
    apply Inverse.cancel_right lowInv
    exact (s.L.assoc _ _ _).trans ((congrArg (s.L.thenDo (s.L.thenDo go pick)) lowInv.inv_forward).trans
      ((s.L.then_id _).trans down.symm))
  have right : s.L.thenDo lowInv.inv (s.L.thenDo exit go) = old :=
    (congrArg (s.L.thenDo lowInv.inv) postSquare.symm).trans
      ((s.L.assoc _ _ _).symm.trans ((congrArg (fun map => s.L.thenDo map old) lowInv.inv_forward).trans (s.L.id_then _)))
  refine ⟨s.L.thenDo pick (s.L.thenDo lowInv.inv exit), ?_, ?_⟩
  · exact (s.L.assoc _ _ _).symm.trans ((s.L.assoc _ _ _).symm.trans
      ((congrArg (fun map => s.L.thenDo map exit) left).trans up))
  · exact (s.L.assoc _ _ _).trans
      ((congrArg (s.L.thenDo pick) ((s.L.assoc _ _ _).trans right)).trans
        ((s.Q.map_comp _ _).symm.trans (s.inward_outside.trans (s.Q.map_id _))))

end Situation
end
end NatCubical.Glue.Sections.SignatureNativeNamedCoverInversion

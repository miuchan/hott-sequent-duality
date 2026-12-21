import CubicalRussellStrictConnection
import CubicalRussellIsoPath
import CubicalGlueComparisonKan

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub)

namespace FamilyMap

section ExactInverse

variable {base : Presheaf.{0}} {source target : Presheaf.{u}}
variable {sourceOver : Map source base} {targetOver : Map target base}
variable (map : FamilyMap sourceOver targetOver (Map.identityMap base)) (lift : map.Lift)

def inverseMap : FamilyMap targetOver sourceOver (Map.identityMap base) where
  value := {
    apply := fun value => lift.lift (targetOver.apply value) value rfl
    natural := by
      intro d e value sub
      let member := lift.lift (targetOver.apply value) value rfl
      let next := target.restrict value sub
      apply lift.ext
      · exact (sourceOver.natural member sub).symm.trans
          ((congrArg (fun site => base.restrict site sub) (lift.lift_parameter _ _ _)).trans
            ((targetOver.natural value sub).trans (lift.lift_parameter (targetOver.apply next) next rfl).symm))
      · exact (map.value.natural member sub).symm.trans
          ((congrArg (fun point => target.restrict point sub) (lift.lift_value _ _ _)).trans
            (lift.lift_value (targetOver.apply next) next rfl).symm)
  }
  over value := lift.lift_parameter (targetOver.apply value) value rfl

theorem inverse_right {d : Nat} (member : target.At d) :
    map.value.apply ((inverseMap map lift).value.apply member) = member :=
  lift.lift_value (targetOver.apply member) member rfl

theorem inverse_left {d : Nat} (member : source.At d) :
    (inverseMap map lift).value.apply (map.value.apply member) = member := by
  apply lift.ext
  · exact ((inverseMap map lift).over (map.value.apply member)).trans (map.over member)
  · exact inverse_right map lift (map.value.apply member)

end ExactInverse

end FamilyMap

namespace DisplayedGlueInput

private theorem encode_decode_at {context : Presheaf.{0}} (input : DisplayedGlueInput.{u} context)
    {e : Nat} {parameter : context.At e} (value : input.glueData.Value parameter) :
    input.normalizedGlueEncodeAt (input.normalizedGlueDecodeAt value) = value := by
  by_cases active : input.face.holds parameter
  · rw [input.normalizedGlueEncodeAt_active _ active, input.normalizedGlueDecodeAt_active _ active]
    refine (congrArg input.glueData.fromPart ?_).trans (input.glueData.fromPart_openAt value active)
    let piece := value.openAt active
    change (⟨⟨⟨parameter, active⟩, cast (congrArg input.part.family.fibre (Subtype.ext piece.property))
      piece.val.2⟩, rfl⟩ : input.glueData.PartAt parameter) = piece
    rcases piece with ⟨⟨⟨source, supported⟩, member⟩, exposed⟩
    change source = parameter at exposed
    subst source
    rfl
  · unfold normalizedGlueEncodeAt normalizedGlueDecodeAt
    rw [dite_eq_right active, dite_eq_right active]
    simp

private theorem decode_encode_at {context : Presheaf.{0}} (input : DisplayedGlueInput.{u} context)
    {e : Nat} {parameter : context.At e} (member : input.normalizedGlueFibre parameter) :
    input.normalizedGlueDecodeAt (input.normalizedGlueEncodeAt member) = member := by
  by_cases active : input.face.holds parameter
  · unfold normalizedGlueDecodeAt
    rw [dite_eq_left active, input.normalizedGlueEncodeAt_active _ active, input.glueData.openAt_fromPart]
    change cast (input.normalizedGlueFibre_active parameter active).symm
      (cast (input.normalizedGlueFibre_active parameter active) member) = member
    simp
  · unfold normalizedGlueEncodeAt normalizedGlueDecodeAt
    rw [dite_eq_right active, dite_eq_right active]
    simp

def normalizedPresentation {context : Presheaf.{0}} (input : DisplayedGlueInput.{u} context) :
    FamilyMap.Presentation input.glueData.contextMap input.normalizedGlueFamily.projection where
  encode := ⟨input.normalizedGlueEncode, fun _ => rfl⟩
  decode := ⟨input.normalizedGlueDecode, fun _ => rfl⟩
  encode_decode value := Sigma.ext rfl (heq_of_eq (input.encode_decode_at value.2))
  decode_encode member := Sigma.ext rfl (heq_of_eq (input.decode_encode_at member.2))

end DisplayedGlueInput

end NatCubical.Glue.Sections

namespace NatCubical.Glue.Sections.Russell.NaturalTypeLine

open BoundSides (CubeSub Dimension)

universe u

variable {n m : Nat} (line : NatCubical.Glue.Sections.NaturalTypeLine (representable n) (representable m))
variable (ambient : RussellCode.{u} m)
variable (cap : RussellCode.{u} n) (atCap : line.endType ambient true = cap)
variable (extent : Extent n) (allowed : Cofibrations.original.allows extent)
variable (test : ∀ {e} (sub : CubeSub n e), Decidable (extent.holds sub))
variable (source : RussellCode.{u} n) (atSource : line.endType ambient false = source)

private abbrev boxInput := reversedComposition line ambient cap atCap extent allowed test
private abbrev capExtent := extent.asFace.context

include atSource in
theorem reversedInput_upperType :
    (boxInput line ambient cap atCap extent allowed test).upperType = source.reindex extent.includeFace := by
  let input := boxInput line ambient cap atCap extent allowed test
  let wall := input.side.lineMap input.test
  let endpoint := extent.endMap true
  have codes : endpoint.thenMap wall = extent.includeFace.thenMap source.classify := by
    apply Map.equal_of_apply_eq
    intro e parameter
    rcases parameter with ⟨name, active⟩
    induction name using Quot.ind with
    | mk sub =>
      exact (input.side.lineMap_end test sub active true).trans
        ((reversedWall_endpoint line ambient extent sub active true).trans
          (congrArg (fun code => russellUniverse.restrict code sub) atSource))
  change (decodeFibrant wall).reindex endpoint = _
  exact (decodeFibrant_reindex wall endpoint).trans ((congrArg decodeFibrant codes).trans
    ((decodeFibrant_reindex source.classify extent.includeFace).symm.trans
      (congrArg (fun code : RussellCode.{u} n => code.reindex extent.includeFace) (decodeFibrant_classify source))))

private def endpointIdentification {base : Presheaf.{0}} {first next : Fibrant.{0,u} base}
    (same : first = next) : FamilyMap first.family.projection next.family.projection (Map.identityMap base) := by
  subst next
  exact FamilyMap.identityFamily first.family.projection

private theorem identification_members {base : Presheaf.{0}} {first next : Fibrant.{0,u} base}
    (same : first = next) {f : Nat} (member : first.family.total.At f) :
    HEq ((endpointIdentification same).value.apply member).2 member.2 := by
  subst next
  rfl

private theorem identification_preserves {base : Presheaf.{0}} {first next : Fibrant.{0,u} base}
    (same : first = next) : (endpointIdentification same).Preserves first.kan next.kan := by
  subst next
  exact FamilyMap.identity_preserves first.kan

private theorem projected_member {base context : Presheaf.{0}} {natural : NatCubical.Glue.Sections.NaturalTypeLine base context}
    {type : Fibrant.{0,u} context} {side : Bool} {endpoint : Fibrant.{0,u} base}
    (agrees : natural.endType type side = endpoint) {f : Nat} (member : endpoint.family.total.At f) :
    HEq ((natural.includeEndpoint type side agrees).value.apply member).2 member.2 := by
  subst endpoint
  rfl

private def endpointLift {base context : Presheaf.{0}} {natural : NatCubical.Glue.Sections.NaturalTypeLine base context}
    {type : Fibrant.{0,u} context} {side : Bool} {endpoint : Fibrant.{0,u} base}
    (agrees : natural.endType type side = endpoint) : (natural.includeEndpoint type side agrees).Lift := by
  subst endpoint
  exact natural.endLift type side

private theorem second_heq {I : Type} {F : I → Type u} {left right : Sigma F} (same : left = right) :
    HEq left.2 right.2 := by
  subst right
  rfl

abbrev directEquivalence := line.equivalenceAt ambient atSource atCap
abbrev directData := (directEquivalence line ambient cap atCap source atSource).restrictedData extent.asFace

def partIdentification :
    FamilyMap (boxInput line ambient cap atCap extent allowed test).upperType.family.projection
      (source.reindex extent.includeFace).family.projection (Map.identityMap extent.asFace.context) :=
  endpointIdentification (reversedInput_upperType line ambient cap atCap extent allowed test source atSource)

theorem partIdentification_preserves :
    (partIdentification line ambient cap atCap extent allowed test source atSource).Preserves
      (boxInput line ambient cap atCap extent allowed test).upperType.kan (source.reindex extent.includeFace).kan :=
  identification_preserves (reversedInput_upperType line ambient cap atCap extent allowed test source atSource)

private theorem wallSite_endpoint {f : Nat} (parameter : extent.asFace.context.At f) (side : Bool) :
    (wallSites line extent test).apply ((extent.endMap side).apply parameter) =
      (line.endMap (!side)).apply parameter.val := by
  refine (congrArg (wallSites line extent test).apply (extent.lineAt_end parameter side).symm).trans ?_
  refine ((wallSites line extent test).natural (extent.lineAt parameter) (CubeSub.close side)).symm.trans ?_
  exact (congrArg (fun name => (representable m).restrict name (CubeSub.close side))
    (wallSites_lineAt line extent test parameter)).trans
      (restrict_reverseLine_close (representable m) (line.line parameter.val) side)

private theorem forward_congr {f : Nat} {first next : (representable m).At (f+1)}
    {left right : ambient.family.total.At f} (names : first = next) (members : left = right)
    (firstAt : left.1 = (representable m).restrict first (CubeSub.close false))
    (nextAt : right.1 = (representable m).restrict next (CubeSub.close false)) :
    ambient.kan.lineForward first left firstAt = ambient.kan.lineForward next right nextAt := by
  subst next right
  rfl

section Values

variable {f : Nat}
variable (piece : (boxInput line ambient cap atCap extent allowed test).upperType.family.total.At f)

abbrev actualSource : source.family.total.At f :=
  (source.family.reindexFamilyMap extent.includeFace).value.apply
    ((partIdentification line ambient cap atCap extent allowed test source atSource).value.apply piece)

theorem actualSource_parameter :
    (actualSource line ambient cap atCap extent allowed test source atSource piece).1 = piece.1.val :=
  congrArg Subtype.val ((partIdentification line ambient cap atCap extent allowed test source atSource).over piece)

theorem ambientPiece_identifies :
    ambientPiece line ambient cap atCap extent allowed test piece =
      (line.includeEndpoint ambient false atSource).value.apply
        (actualSource line ambient cap atCap extent allowed test source atSource piece) := by
  let input := boxInput line ambient cap atCap extent allowed test
  let actual := actualSource line ambient cap atCap extent allowed test source atSource piece
  have member : HEq (ambientPiece line ambient cap atCap extent allowed test piece).2 piece.2 :=
    ambient.family.realizedMap_value (wallSites line extent test)
      (congrArg Fibrant.family (wallType_eq line ambient cap atCap extent allowed test).symm)
      (input.fromUpper.value.apply piece)
  have projected : HEq ((line.includeEndpoint ambient false atSource).value.apply actual).2 piece.2 :=
    (projected_member atSource actual).trans
      (identification_members (reversedInput_upperType line ambient cap atCap extent allowed test source atSource) piece)
  refine Sigma.ext ?_ (member.trans projected.symm)
  exact (ambientPiece_at line ambient cap atCap extent allowed test piece).trans
    ((congrArg (line.endMap false).apply (actualSource_parameter line ambient cap atCap extent allowed test source atSource piece).symm).trans
      ((line.includeEndpoint ambient false atSource).over actual).symm)

end Values

section Target

variable {f : Nat} (member : cap.family.total.At f) (active : extent.asFace.holds member.1)

theorem ambientTarget_identifies :
    (wallInclude line ambient cap atCap extent allowed test).value.apply
      ((boxInput line ambient cap atCap extent allowed test).embedLower member active) =
        (line.includeEndpoint ambient true atCap).value.apply member := by
  let input := boxInput line ambient cap atCap extent allowed test
  let inWall := input.embedLower member active
  let comparison := wallInclude line ambient cap atCap extent allowed test
  let parameter := input.faceParameter member active
  have internal : HEq inWall.2 (input.lowerMember member active).2 := HEq.rfl
  have actual : HEq (input.lowerMember member active).2 member.2 :=
    (input.cap.family.realizedMap_value _ _ (input.lowerMember member active)).symm.trans
      (second_heq (input.lowerMember_value member active))
  have memberCompare : HEq (comparison.value.apply inWall).2 member.2 :=
    (ambient.family.realizedMap_value (wallSites line extent test)
      (congrArg Fibrant.family (wallType_eq line ambient cap atCap extent allowed test).symm) inWall).trans
        (internal.trans actual)
  refine Sigma.ext ?_ (memberCompare.trans (projected_member atCap member).symm)
  exact (comparison.over inWall).trans
    ((congrArg (wallSites line extent test).apply (input.embedLower_at member active)).trans
      ((wallSite_endpoint line extent test parameter false).trans
        ((line.includeEndpoint ambient true atCap).over member).symm))

end Target

/-- The normalized reversed wall and the direct forward line use the
    same map of actual displayed endpoint families. -/
theorem raw_forward_eq {f : Nat} (piece : (boxInput line ambient cap atCap extent allowed test).upperType.family.total.At f) :
    (boxInput line ambient cap atCap extent allowed test).glueData.forward.apply piece =
    (directData line ambient cap atCap extent source atSource).forward.apply
      ((partIdentification line ambient cap atCap extent allowed test source atSource).value.apply piece) := by
  let input := boxInput line ambient cap atCap extent allowed test
  let moved := input.glueData.forward.apply piece
  let original := actualSource line ambient cap atCap extent allowed test source atSource piece
  let other := (directEquivalence line ambient cap atCap source atSource).forward.value.apply original
  have names : piece.1.val = moved.1 := (input.glueData.over piece).symm
  have active : extent.asFace.holds moved.1 := names ▸ piece.1.property
  apply (endpointLift atCap).ext
  · exact (input.glueData.over piece).trans
      ((actualSource_parameter line ambient cap atCap extent allowed test source atSource piece).symm.trans
        ((directEquivalence line ambient cap atCap source atSource).forward.over original).symm)
  · refine (ambientTarget_identifies line ambient cap atCap extent allowed test moved active).symm.trans ?_
    refine (glueForward_decoded line ambient cap atCap extent allowed test piece active).trans ?_
    have names := congrArg line.line (actualSource_parameter line ambient cap atCap extent allowed test source atSource piece).symm
    have members := ambientPiece_identifies line ambient cap atCap extent allowed test source atSource piece
    exact (forward_congr ambient names members _ _).trans
      ((line.equivalenceAt_transport ambient atSource atCap original).symm)

/-- Raw exact comparison on the same context and extent. The chosen
    extensions are compared separately. -/
def glueComparison :
    Data.GlueComparison (boxInput line ambient cap atCap extent allowed test).glueData
      (directData line ambient cap atCap extent source atSource) (Map.identityMap (representable n)) where
  face _ := Iff.rfl
  base := FamilyMap.identityFamily cap.family.projection
  part :=
    ⟨(partIdentification line ambient cap atCap extent allowed test source atSource).value,
      fun piece => congrArg Subtype.val ((partIdentification line ambient cap atCap extent allowed test source atSource).over piece)⟩
  forward piece := raw_forward_eq line ambient cap atCap extent allowed test source atSource piece

section ChosenExtensions

private theorem directExtension_embeds {f : Nat} (base : cap.family.total.At f) {boundaryExtent : Extent f}
    (boundary : Data.FibreBoundary (data := Data.fullFibreData
      (directEquivalence line ambient cap atCap source atSource).forward) base boundaryExtent)
    (legal : Cofibrations.original.allows boundaryExtent)
    {named : (representable m).At (f+1)} {target : ambient.family.total.At f}
    (given : LineFibreBoundary ambient.kan named target boundaryExtent)
    (names : line.line base.1 = named)
    (targets : (line.includeEndpoint ambient true atCap).value.apply base = target)
    (sources : ∀ {e} (sub : CubeSub f e) (visible : boundaryExtent.holds sub),
      (line.includeEndpoint ambient false atSource).value.apply (boundary.piece.value sub visible) = given.sources.value sub visible)
    (paths : ∀ {e} (sub : CubeSub f e) (visible : boundaryExtent.holds sub),
      (line.includeEndpoint ambient true atCap).value.apply (boundary.path.value sub visible) = given.paths.value sub visible)
    (atTarget : target.1 = (representable m).restrict named (CubeSub.close true)) :
    let point := (directEquivalence line ambient cap atCap source atSource).fibreExtension.extend base boundaryExtent
      True.intro legal boundary
    ((line.includeEndpoint ambient false atSource).value.apply point.piece,
      (line.includeEndpoint ambient true atCap).value.apply point.path) =
      ((given.extend atTarget legal).source, (given.extend atTarget legal).path) := by
  subst source cap
  let own := line.toLineBoundary ambient base boundary
  let oldPoint := line.extendLine ambient base legal boundary
  let ownAt := (line.endInclude ambient true).over base
  have sameBoundary : HEq own given := LineFibreBoundary.heq_fields names targets rfl
    (fun sub before after => sources sub before) (fun sub before after => paths sub before)
  have same : HEq oldPoint (given.extend atTarget legal) :=
    LineFibreBoundary.extend_congr names targets rfl sameBoundary ownAt atTarget legal legal
  exact Prod.ext
    ((line.sourceOf_embedded ambient base oldPoint).trans (LineFibrePoint.source_heq names targets same))
    ((line.pathOf_embedded ambient base oldPoint).trans (LineFibrePoint.path_heq names targets same))

private def fullBoundary {f : Nat} {base : cap.family.total.At f} {boundaryExtent : Extent f}
    (boundary : Data.FibreBoundary (data := directData line ambient cap atCap extent source atSource) base boundaryExtent) :
    Data.FibreBoundary (data := Data.fullFibreData (directEquivalence line ambient cap atCap source atSource).forward)
      base boundaryExtent where
  piece :=
    { value := fun sub active => (source.family.reindexFamilyMap extent.includeFace).value.apply (boundary.piece.value sub active)
      natural := fun sub next before after => ((source.family.reindexFamilyMap extent.includeFace).value.natural _ next).trans
        (congrArg (source.family.reindexFamilyMap extent.includeFace).value.apply (boundary.piece.natural sub next before after))
      congruent := fun same before after =>
        congrArg (source.family.reindexFamilyMap extent.includeFace).value.apply (boundary.piece.congruent same before after) }
  path := boundary.path
  pathAt := boundary.pathAt
  lower := boundary.lower
  upper := boundary.upper

private theorem restrictedSource_projects {f : Nat} (base : cap.family.total.At f) {boundaryExtent : Extent f}
    (boundary : Data.FibreBoundary (data := directData line ambient cap atCap extent source atSource) base boundaryExtent)
    (active : extent.asFace.holds base.1) (legal : Cofibrations.original.allows boundaryExtent) :
    let global := (directEquivalence line ambient cap atCap source atSource).fibreExtension.extend base boundaryExtent
      True.intro legal (fullBoundary line ambient cap atCap extent source atSource boundary)
    let chosen := ((directEquivalence line ambient cap atCap source atSource).restrictedExtension extent.asFace).extend
      base boundaryExtent active legal boundary
    (source.family.reindexFamilyMap extent.includeFace).value.apply chosen.piece = global.piece := by
  let global := (directEquivalence line ambient cap atCap source atSource).fibreExtension.extend base boundaryExtent
    True.intro legal (fullBoundary line ambient cap atCap extent source atSource boundary)
  exact (source.family.reindexLift extent.includeFace).lift_value ⟨base.1, active⟩ global.piece global.pieceAt

private theorem embed_projectedPath {f : Nat} (base : cap.family.total.At f)
    (active : extent.asFace.holds base.1)
    (point : LineFibrePoint (boxInput line ambient cap atCap extent allowed test).lineType.kan
      ((boxInput line ambient cap atCap extent allowed test).reversedAt
        ((boxInput line ambient cap atCap extent allowed test).faceParameter base active))
        ((boxInput line ambient cap atCap extent allowed test).embedLower base active))
    (visible : extent.asFace.holds ((boxInput line ambient cap atCap extent allowed test).projectPath base active point).1) :
    (boxInput line ambient cap atCap extent allowed test).embedLower
      ((boxInput line ambient cap atCap extent allowed test).projectPath base active point) visible = point.path := by
  let input := boxInput line ambient cap atCap extent allowed test
  let parameter := input.faceParameter base active
  let pathName := input.exterior.restrict parameter CubeSub.weaken
  let raw := input.projectPath base active point
  have typing : point.path.1 = (extent.endMap false).apply pathName :=
    point.pathAt.trans
      ((congrArg (fun site => input.cylinder.restrict site CubeSub.weaken)
        (input.reversedAt_end parameter true)).trans
          ((extent.endMap false).natural parameter CubeSub.weaken))
  let target := input.lowerLift.lift pathName point.path typing
  have resolved : raw = input.lowerToCap.value.apply target := rfl
  have compare : input.lowerMember raw visible = target := by
    apply input.lowerToCapLift.ext
    · exact (input.lowerMember_over raw visible).trans (Subtype.ext ((input.lowerToCap.over target).trans
        (congrArg Subtype.val (input.lowerLift.lift_parameter pathName point.path typing))))
    · exact (input.lowerMember_value raw visible).trans resolved
  exact (congrArg input.fromLower.value.apply compare).trans (input.lowerLift.lift_value pathName point.path typing)

theorem glueComparison_preservesExtension :
    (glueComparison line ambient cap atCap extent allowed test source atSource).PreservesFibreExtension
      (boxInput line ambient cap atCap extent allowed test).fibreExtension
      ((directEquivalence line ambient cap atCap source atSource).restrictedExtension extent.asFace) := by
  intro f base boundaryExtent active nextActive legal boundary
  let input := boxInput line ambient cap atCap extent allowed test
  let raw := input.glueData
  let compare := glueComparison line ambient cap atCap extent allowed test source atSource
  let view := wallInclude line ambient cap atCap extent allowed test
  let preserve : view.Preserves input.lineType.kan ambient.kan :=
    wallInclude_preserves line ambient cap atCap extent allowed test
  let parameter := input.faceParameter base active
  let boundaryInWall := input.toLineFibreBoundary base active boundary
  let displayed := view.mapLineFibreBoundary preserve boundaryInWall
  let capAt := input.embedLower_targetAt base active
  let actual := input.extendLine base active legal boundary
  let moved := (compare.mapFibreBoundary boundary)
  let asEquiv := directEquivalence line ambient cap atCap source atSource
  let boundaryFull := fullBoundary line ambient cap atCap extent source atSource moved
  let oldChosen := input.fibreExtension.extend base boundaryExtent active legal boundary
  let newChosen := (asEquiv.restrictedExtension extent.asFace).extend base boundaryExtent nextActive legal moved
  let whole := asEquiv.fibreExtension.extend base boundaryExtent True.intro legal boundaryFull
  have names : line.line base.1 = (wallSites line extent test).apply (input.reversedAt parameter) := by
    refine Eq.symm ?_
    refine ((wallSites line extent test).natural (extent.lineAt parameter) (reverseLineSub f)).symm.trans ?_
    exact (congrArg (fun site => (representable m).restrict site (reverseLineSub f))
      (wallSites_lineAt line extent test parameter)).trans
        (restrict_reverseLine_twice (representable m) (line.line base.1))
  have target : (line.includeEndpoint ambient true atCap).value.apply base = view.value.apply (input.embedLower base active) :=
    (ambientTarget_identifies line ambient cap atCap extent allowed test base active).symm
  have fields := directExtension_embeds line ambient cap atCap source atSource base boundaryFull legal displayed names target
    (fun sub visible => (ambientPiece_identifies line ambient cap atCap extent allowed test source atSource (boundary.piece.value sub visible)).symm)
    (fun sub visible => by
      have name : (boundary.path.value sub visible).1 = (representable n).restrict base.1 (sub.thenDo CubeSub.weaken) :=
        boundary.pathAt sub visible
      have pathActive := name.symm ▸ extent.asFace.stable active (sub.thenDo CubeSub.weaken)
      exact (ambientTarget_identifies line ambient cap atCap extent allowed test (boundary.path.value sub visible) pathActive).symm)
    (view.endpointAt capAt)
  have extMapped := FamilyMap.Preserves.extendLineFibre view preserve capAt boundaryInWall legal
  have srcEmbedded : (line.includeEndpoint ambient false atSource).value.apply whole.piece = view.value.apply actual.source :=
    (congrArg Prod.fst fields).trans
      ((congrArg LineFibrePoint.source extMapped).symm)
  have pathEmbedded : (line.includeEndpoint ambient true atCap).value.apply whole.path = view.value.apply actual.path :=
    (congrArg Prod.snd fields).trans
      ((congrArg LineFibrePoint.path extMapped).symm)
  have sourceParam : (compare.part.value.apply oldChosen.piece).1 = newChosen.piece.1 := by
    exact ((partIdentification line ambient cap atCap extent allowed test source atSource).over oldChosen.piece).trans
      (input.projectPiece_parameter base active actual)
  have restrictNew := restrictedSource_projects line ambient cap atCap extent source atSource base moved nextActive legal
  apply Prod.ext
  · apply (source.family.reindexLift extent.includeFace).ext
    · exact sourceParam
    · apply (endpointLift atSource).ext
      · exact congrArg Subtype.val sourceParam
      · refine (ambientPiece_identifies line ambient cap atCap extent allowed test source atSource oldChosen.piece).symm.trans ?_
        refine (congrArg view.value.apply (input.projectPiece_member base active actual)).trans ?_
        exact srcEmbedded.symm.trans (congrArg (line.includeEndpoint ambient false atSource).value.apply restrictNew).symm
  · change oldChosen.path = newChosen.path
    apply (endpointLift atCap).ext
    · exact (input.projectPath_parameter base active actual).trans newChosen.pathAt.symm
    · have landmark : oldChosen.path.1 = (representable n).restrict base.1 CubeSub.weaken := oldChosen.pathAt
      have pathVisible := landmark.symm ▸ extent.asFace.stable active CubeSub.weaken
      exact (ambientTarget_identifies line ambient cap atCap extent allowed test oldChosen.path pathVisible).symm.trans
        ((congrArg view.value.apply (embed_projectedPath line ambient cap atCap extent allowed test base active actual pathVisible)).trans
          pathEmbedded.symm)


end ChosenExtensions

def directGlueInput : DisplayedGlueInput.{u} (representable n) where
  face := extent.asFace
  base := cap
  part := source.reindex extent.includeFace
  forward := (directEquivalence line ambient cap atCap source atSource).restrictedForward extent.asFace
  over := (directEquivalence line ambient cap atCap source atSource).restrictedForward_over extent.asFace
  test := extent.faceTest test
  presented := extent.original_presentation allowed

abbrev directExtension : Data.FibreExtension
    (data := (directGlueInput line ambient cap atCap extent allowed test source atSource).glueData)
    (cof := Cofibrations.original) :=
  (directEquivalence line ambient cap atCap source atSource).restrictedExtension extent.asFace

theorem raw_glue_preserves :
    (glueComparison line ambient cap atCap extent allowed test source atSource).familyMap.Preserves
      ((boxInput line ambient cap atCap extent allowed test).strictGlueRawKan
        (boxInput line ambient cap atCap extent allowed test).fibreExtension)
      ((directData line ambient cap atCap extent source atSource).cchmGlueKan
        cap.kan (source.reindex extent.includeFace).kan (extent.faceTest test) (extent.original_presentation allowed)
        (directExtension line ambient cap atCap extent allowed test source atSource)) :=
  (glueComparison line ambient cap atCap extent allowed test source atSource).cchmGlueKan_preserves
    cap.kan cap.kan (boxInput line ambient cap atCap extent allowed test).upperType.kan
    (source.reindex extent.includeFace).kan (FamilyMap.identity_preserves cap.kan)
    (partIdentification_preserves line ambient cap atCap extent allowed test source atSource)
    (extent.faceTest test) (extent.faceTest test) (extent.original_presentation allowed) (extent.original_presentation allowed)
    (boxInput line ambient cap atCap extent allowed test).fibreExtension
    (directExtension line ambient cap atCap extent allowed test source atSource)
    (glueComparison_preservesExtension line ambient cap atCap extent allowed test source atSource)


private def identityLift {base : Presheaf.{0}} {type : Presheaf.{u}}
    (over : Map type base) : (FamilyMap.identityFamily over).Lift where
  lift _ value _ := value
  lift_parameter _ _ names := names
  lift_value _ _ _ := rfl
  ext _ equal := equal

private def changePartMap {extent : Extent n} {first next : Fibrant.{0,u} extent.asFace.context}
    (equal : first = next) : FamilyMap (first.family.projection.thenMap extent.includeFace)
      (next.family.projection.thenMap extent.includeFace) (Map.identityMap (representable n)) :=
  ⟨(endpointIdentification equal).value, fun value => congrArg Subtype.val ((endpointIdentification equal).over value)⟩

private def changePartLift {extent : Extent n} {first next : Fibrant.{0,u} extent.asFace.context}
    (equal : first = next) : (changePartMap equal).Lift := by
  subst next
  exact identityLift _

def glueComparison_lift : (glueComparison line ambient cap atCap extent allowed test source atSource).familyMap.Lift :=
  (glueComparison line ambient cap atCap extent allowed test source atSource).familyLift
    (identityLift cap.family.projection)
    (changePartLift (reversedInput_upperType line ambient cap atCap extent allowed test source atSource))


abbrev directCode :=
  (directGlueInput line ambient cap atCap extent allowed test source atSource).normalizedGlueCode
    (directExtension line ambient cap atCap extent allowed test source atSource)

private abbrev directRawKan :=
  (directData line ambient cap atCap extent source atSource).cchmGlueKan
    cap.kan (source.reindex extent.includeFace).kan (extent.faceTest test) (extent.original_presentation allowed)
    (directExtension line ambient cap atCap extent allowed test source atSource)

def reversedPresentation :
    FamilyMap.Presentation (directData line ambient cap atCap extent source atSource).contextMap
      (boxInput line ambient cap atCap extent allowed test).strictComposeCode.family.projection where
  encode := (boxInput line ambient cap atCap extent allowed test).strictComposePresentation.encode.thenFamily
    (glueComparison line ambient cap atCap extent allowed test source atSource).familyMap
  decode := (FamilyMap.inverseMap (glueComparison line ambient cap atCap extent allowed test source atSource).familyMap
      (glueComparison_lift line ambient cap atCap extent allowed test source atSource)).thenFamily
    (boxInput line ambient cap atCap extent allowed test).strictComposePresentation.decode
  encode_decode member := by
    let input := boxInput line ambient cap atCap extent allowed test
    let strict := input.strictComposePresentation
    let map := (glueComparison line ambient cap atCap extent allowed test source atSource).familyMap
    let lift := glueComparison_lift line ambient cap atCap extent allowed test source atSource
    exact (congrArg map.value.apply (strict.encode_decode ((FamilyMap.inverseMap map lift).value.apply member))).trans
      (FamilyMap.inverse_right map lift member)
  decode_encode member := by
    let input := boxInput line ambient cap atCap extent allowed test
    let strict := input.strictComposePresentation
    let map := (glueComparison line ambient cap atCap extent allowed test source atSource).familyMap
    let lift := glueComparison_lift line ambient cap atCap extent allowed test source atSource
    exact (congrArg strict.decode.value.apply (FamilyMap.inverse_left map lift (strict.encode.value.apply member))).trans
      (strict.decode_encode member)

theorem reversedPresentation_kan :
    (reversedPresentation line ambient cap atCap extent allowed test source atSource).kan
      (directRawKan line ambient cap atCap extent allowed test source atSource) =
        (boxInput line ambient cap atCap extent allowed test).strictComposeCode.kan := by
  apply FamilyMap.Presentation.kan_exact
  let input := boxInput line ambient cap atCap extent allowed test
  intro e box legal
  exact FamilyMap.Preserves.thenFamily (input.strictComposePresentation.encode_preserves (input.strictGlueRawKan input.fibreExtension))
    (raw_glue_preserves line ambient cap atCap extent allowed test source atSource) box legal

def strictToDirectIso :
    FibrantIso (boxInput line ambient cap atCap extent allowed test).strictComposeCode
      (directCode line ambient cap atCap extent allowed test source atSource) := by
  let old := boxInput line ambient cap atCap extent allowed test
  let next := directGlueInput line ambient cap atCap extent allowed test source atSource
  let kan := directRawKan line ambient cap atCap extent allowed test source atSource
  let first := reversedPresentation line ambient cap atCap extent allowed test source atSource
  let chosen := FibrantIso.ofPresentations first next.normalizedPresentation kan
  have same := reversedPresentation_kan line ambient cap atCap extent allowed test source atSource
  refine ⟨chosen.forward, chosen.backward, chosen.backward_forward, chosen.forward_backward, ?_, ?_⟩
  · intro e box legal
    have sourceOutput := congrArg (fun operation => chosen.forward.value.apply (operation.compose box legal)) same
    exact sourceOutput.symm.trans (chosen.forward_preserves box legal)
  · intro e box legal
    exact (chosen.backward_preserves box legal).trans
      (congrArg (fun operation => operation.compose (chosen.backward.mapBox box) legal) same)

theorem strictToDirectIso_forward {e : Nat}
    (member : (boxInput line ambient cap atCap extent allowed test).strictComposeCode.family.total.At e) :
    (strictToDirectIso line ambient cap atCap extent allowed test source atSource).forward.value.apply member =
      (directGlueInput line ambient cap atCap extent allowed test source atSource).normalizedGlueDecode.apply
        ((reversedPresentation line ambient cap atCap extent allowed test source atSource).encode.value.apply member) :=
  rfl

private theorem cast_heq {before after : Type u} (same : before = after) (member : before) :
    HEq (cast same member) member := by
  subst after
  rfl

section Active

variable {e : Nat} (parameter : (representable n).At e) (active : extent.asFace.holds parameter)

private theorem raw_upper_map
    (before : (boxInput line ambient cap atCap extent allowed test).upperType.family.fibre ⟨parameter, active⟩)
    (after : (source.reindex extent.includeFace).family.fibre ⟨parameter, active⟩) (members : HEq before after) :
    (glueComparison line ambient cap atCap extent allowed test source atSource).familyMap.value.apply
      ((boxInput line ambient cap atCap extent allowed test).upperRawValue parameter active before) =
    (⟨parameter, (directData line ambient cap atCap extent source atSource).fromPart
      ⟨⟨⟨parameter, active⟩, after⟩, rfl⟩⟩ : (directData line ambient cap atCap extent source atSource).glued.At e) := by
  let input := boxInput line ambient cap atCap extent allowed test
  let direct := directData line ambient cap atCap extent source atSource
  let compare := glueComparison line ambient cap atCap extent allowed test source atSource
  let first : input.glueData.Part.At e := ⟨⟨parameter, active⟩, before⟩
  let next : direct.Part.At e := ⟨⟨parameter, active⟩, after⟩
  have same : compare.part.value.apply first = next := by
    refine Sigma.ext ?_ ?_
    · exact (partIdentification line ambient cap atCap extent allowed test source atSource).over first
    · exact (identification_members (reversedInput_upperType line ambient cap atCap extent allowed test source atSource)
        first).trans members
  refine Sigma.ext rfl ?_
  apply heq_of_eq
  apply Data.Value.ext_components
  · exact (compare.forward first).trans (congrArg direct.forward.apply same)
  · intro f sub visible
    exact (compare.part.value.natural first sub).symm.trans
      (congrArg (fun value => direct.Part.restrict value sub) same)

include active in
theorem strictToDirectIso_forward_active
    (before : (boxInput line ambient cap atCap extent allowed test).strictComposeCode.family.fibre parameter)
    (after : (directCode line ambient cap atCap extent allowed test source atSource).family.fibre parameter)
    (agree : HEq before after) :
    (strictToDirectIso line ambient cap atCap extent allowed test source atSource).forward.value.apply ⟨parameter, before⟩ =
      ⟨parameter, after⟩ := by
  let input := boxInput line ambient cap atCap extent allowed test
  let direct := directGlueInput line ambient cap atCap extent allowed test source atSource
  let compare := glueComparison line ambient cap atCap extent allowed test source atSource
  let ordinary := cast (input.strictComposeFibre_active parameter active) before
  let beforePart := cast (input.normalizedGlueFibre_active parameter active) ordinary
  let afterPart := cast (direct.normalizedGlueFibre_active parameter active) after
  have partAgree : HEq beforePart afterPart := (cast_heq _ _).trans
    ((cast_heq _ _).trans (agree.trans (cast_heq _ _).symm))
  have ordinaryExact := input.strictComposeIso_forward_onFace parameter active before
  have exactEncoding : input.strictComposePresentation.encode.value.apply ⟨parameter, before⟩ =
      input.normalizedGlueEncode.apply ⟨parameter, ordinary⟩ := by
    refine (input.normalizedGluePresentation.encode_decode _).symm.trans ?_
    exact congrArg input.normalizedGlueEncode.apply ordinaryExact
  have normalOld : input.normalizedGlueEncode.apply (⟨parameter, ordinary⟩ : input.composeCode.family.total.At e) =
      input.upperRawValue parameter active beforePart :=
    Sigma.ext rfl (heq_of_eq (input.normalizedGlueEncodeAt_active ordinary active))
  have normalNew : direct.normalizedGlueEncode.apply ⟨parameter, after⟩ =
      (⟨parameter, direct.glueData.fromPart ⟨⟨⟨parameter, active⟩, afterPart⟩, rfl⟩⟩ : direct.glueData.glued.At e) :=
    Sigma.ext rfl (heq_of_eq (direct.normalizedGlueEncodeAt_active after active))
  have sameEncoding : (reversedPresentation line ambient cap atCap extent allowed test source atSource).encode.value.apply
      ⟨parameter, before⟩ = direct.normalizedGlueEncode.apply ⟨parameter, after⟩ :=
    (congrArg compare.familyMap.value.apply (exactEncoding.trans normalOld)).trans
      ((raw_upper_map line ambient cap atCap extent allowed test source atSource parameter active beforePart afterPart partAgree).trans
        normalNew.symm)
  exact (strictToDirectIso_forward line ambient cap atCap extent allowed test source atSource ⟨parameter, before⟩).trans
    ((congrArg direct.normalizedGlueDecode.apply sameEncoding).trans (direct.normalizedPresentation.decode_encode ⟨parameter, after⟩))

end Active

theorem directCode_onSide {e : Nat} (sub : CubeSub n e) (active : extent.holds sub) :
    russellUniverse.restrict (directCode line ambient cap atCap extent allowed test source atSource) sub =
      russellUniverse.restrict source sub := by
  let direct := directGlueInput line ambient cap atCap extent allowed test source atSource
  let code := directCode line ambient cap atCap extent allowed test source atSource
  let faceMap := extent.restrictMap sub
  let whole : Map (representable e) (extent.pull sub).asFace.context := {
    apply := fun parameter => ⟨parameter, by
      induction parameter using Quot.ind with
      | mk next => exact extent.stable active next⟩
    natural := fun _ _ => Subtype.ext rfl
  }
  let side := whole.thenMap faceMap
  have named : side.thenMap direct.includeFace = cubeMap sub := Map.equal_of_apply_eq (fun _ => rfl)
  exact (congrArg code.reindex named.symm).trans ((code.reindex_compose direct.includeFace side).symm.trans
    ((congrArg (fun family : Fibrant.{0,u} extent.asFace.context => family.reindex side)
      (direct.normalizedGlueCode_reindex_face (directExtension line ambient cap atCap extent allowed test source atSource))).trans
      ((source.reindex_compose direct.includeFace side).trans (congrArg source.reindex named))))

def strictToDirectPath :
    (pathOfCodes (boxInput line ambient cap atCap extent allowed test).strictComposeCode
      (directCode line ambient cap atCap extent allowed test source atSource)).Member (genericCube n) :=
  IsoPath.path (strictToDirectIso line ambient cap atCap extent allowed test source atSource)

theorem strictToDirectPath_onSide {e : Nat} (sub : CubeSub n e) (active : extent.holds sub) :
    russellUniverse.restrict (strictToDirectPath line ambient cap atCap extent allowed test source atSource).value sub.lift =
      (russellUniverse.restrict source sub).reindex (uaExterior e) := by
  have old := (reversedComposition_onSide line ambient cap atCap extent allowed test sub active).trans
    (congrArg (fun code => russellUniverse.restrict code sub) atSource)
  have next := directCode_onSide line ambient cap atCap extent allowed test source atSource sub active
  refine (IsoPath.code_relative (strictToDirectIso line ambient cap atCap extent allowed test source atSource)
    sub (old.trans next.symm) ?_).trans ?_
  · intro f parameter name known before after agree
    have covered : extent.asFace.holds ((cubeMap sub).apply name) := by
      induction name using Quot.ind with
      | mk following => exact extent.stable active following
    exact strictToDirectIso_forward_active line ambient cap atCap extent allowed test source atSource
      parameter (known ▸ covered) before after agree
  · exact congrArg (fun code : RussellCode.{u} e => code.reindex (uaExterior e)) next


end NatCubical.Glue.Sections.Russell.NaturalTypeLine

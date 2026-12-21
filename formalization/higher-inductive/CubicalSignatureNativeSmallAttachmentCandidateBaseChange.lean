import CubicalSignatureNativeSmallAttachmentInitialPrefix
import CubicalSignatureNativeSmallAttachmentSplitEquivalence
import CubicalSignatureNativeLeftLiftHomotopy
import CubicalSignatureNativeKanLeftFrobenius
import CubicalSignatureNativePrefixExternalBindings
import CubicalSignatureNativeSmallAttachmentProducts

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentCandidateBaseChange

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow Marked category)
open SignatureNativeSmallAttachmentCompletion (candidate candidateMap candidates request raw displayed unitValue unitOver)
open SignatureNativeSmallAttachmentHomotopy (Localized includeMaps equal_of_relative FixesAttachment)
open SignatureNativeSmallAttachmentSplitEquivalence (DisplayAt)
open SignatureNativeKanLeftLifting (Lifts nativeCompletion)
open SignatureNativeKanLeftFrobenius (changeSlice of_iso)
open SignatureNativePrefixRecursiveCellTower (Object Move)
open SignatureNativeRelativeKanBoxBaseChange (pullbackMove)
open SignatureNativePrefixExternalBindings (reindexIso reindexIso_old reindexIso_external)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open SignatureNativeLeftLiftHomotopy (connect)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativePrefixUniverseModels (matchingMap matchingTarget)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open GuardedCarrierReflection
open GuardedDerivedInitiality (Initial)
open RoofLocalization (Inverse)
open CubicalMaps (Iso)

universe u
noncomputable section

variable {B : Context.{u}} {P : Prefix B} {arity : Shape P.paths}
  (attached : Attachment arity)

section Stationary

variable {old : P.models.Obj} {S T : DisplayAt attached old}

private abbrev stationary := @SignatureNativeSmallAttachmentSplitEquivalence.arrow B P arity attached old

private theorem same_of_line
    (first next : FamilyMap S.family.family.projection T.family.family.projection (Map.identityMap _))
    (readsFirst : S.name.value.thenMap first.value = T.name.value)
    (readsNext : S.name.value.thenMap next.value = T.name.value)
    (lifts : Lifts S.name.value) :
    (includeMaps attached).map (stationary attached S T first readsFirst) =
      (includeMaps attached).map (stationary attached S T next readsNext) := by
  let line := connect S.name.value first next (readsFirst.trans readsNext.symm) lifts T.family.kan
  let change := arity.change (P.models.id old)
  let retagged : RelativeMapHomotopy (S.family.family.projection.thenMap change) T.family.family.projection :=
    { line := line.whole.line
      natural := line.whole.natural
      lineAt := fun point => (line.whole.lineAt point).trans
        (congrArg (fun m => (arity.space old).restrict (m.apply (S.family.family.projection.apply point)) CubeSub.weaken)
          (arity.change_id old).symm) }
  have fixed : FixesAttachment attached T.model (source := S.model) (P.models.id old) retagged := by
    intro d probe
    exact (line.stationary probe).trans
      (congrArg (fun m => T.family.family.total.restrict (m.apply probe) CubeSub.weaken)
        ((stationary attached S T first readsFirst).reads))
  exact equal_of_relative attached T.model (P.models.id old) retagged fixed
    (stationary attached S T first readsFirst) (stationary attached S T next readsNext) rfl rfl line.lower line.upper

variable (S T) (forward : FamilyMap S.family.family.projection T.family.family.projection (Map.identityMap _))
  (reads : S.name.value.thenMap forward.value = T.name.value)
  (sourceLifts : Lifts S.name.value) (targetLifts : Lifts T.name.value)

include targetLifts in
private theorem reverse_exists :
    ∃ back : Map T.family.family.total S.family.family.total,
      T.name.value.thenMap back = S.name.value ∧
      back.thenMap S.family.family.projection = T.family.family.projection :=
  targetLifts S.family.family.projection S.family.kan S.name.value T.family.family.projection
    ((Map.equal_of_apply_eq S.name.over).trans (Map.equal_of_apply_eq T.name.over).symm)

private def backward : FamilyMap T.family.family.projection S.family.family.projection (Map.identityMap _) :=
  ⟨Classical.choose (reverse_exists attached S T targetLifts),
    fun point => congrArg (fun m => m.apply point) (Classical.choose_spec (reverse_exists attached S T targetLifts)).2⟩

private theorem backward_reads : T.name.value.thenMap (backward attached S T targetLifts).value = S.name.value :=
  (Classical.choose_spec (reverse_exists attached S T targetLifts)).1

private theorem stationary_identity (S : DisplayAt attached old) :
    stationary attached S S (FamilyMap.identityFamily S.family.family.projection) rfl = Arrow.id S.model :=
  Arrow.ext rfl rfl

private theorem stationary_comp {U : DisplayAt attached old}
    (first : FamilyMap S.family.family.projection T.family.family.projection (Map.identityMap _))
    (second : FamilyMap T.family.family.projection U.family.family.projection (Map.identityMap _))
    (firstReads : S.name.value.thenMap first.value = T.name.value)
    (secondReads : T.name.value.thenMap second.value = U.name.value) :
    (stationary attached S T first firstReads).thenDo (stationary attached T U second secondReads) =
      stationary attached S U (first.thenFamily second)
        ((congrArg (fun m => m.thenMap second.value) firstReads).trans secondReads) :=
  Arrow.ext (P.models.id_then _) rfl

/-- Two left-lifting names have the same ordinary localized
    model type under every strict comparison of their complete names. -/
def verticalInverse : Inverse ((includeMaps attached).map (stationary attached S T forward reads)) := by
  let back := backward attached S T targetLifts
  let backReads := backward_reads attached S T targetLifts
  let Q := includeMaps attached
  let a := stationary attached S T forward reads
  let b := stationary attached T S back backReads
  have left := same_of_line attached (forward.thenFamily back) (FamilyMap.identityFamily S.family.family.projection)
    ((congrArg (fun m => m.thenMap back.value) reads).trans backReads) rfl sourceLifts
  have right := same_of_line attached (back.thenFamily forward) (FamilyMap.identityFamily T.family.family.projection)
    ((congrArg (fun m => m.thenMap forward.value) backReads).trans reads) rfl targetLifts
  refine ⟨Q.map b, ?_, ?_⟩
  · exact (Q.map_comp a b).symm.trans
      ((congrArg Q.map (stationary_comp attached S T forward back reads backReads)).trans
        (left.trans ((congrArg Q.map (stationary_identity attached S)).trans (Q.map_id _))))
  · exact (Q.map_comp b a).symm.trans
      ((congrArg Q.map (stationary_comp attached T S back forward backReads reads)).trans
        (right.trans ((congrArg Q.map (stationary_identity attached T)).trans (Q.map_id _))))

end Stationary

section Pullback

variable {old : P.models.Obj} (target : Model attached) (f : P.models.Hom old target.old)

private abbrev readBack := target.family.family.reindexLift (arity.change f)
private abbrev targetName := request (attached := attached) (Y := target) f

/-- Name the original attachment in the actual reindexed target
    display, using the entire value of the target name. -/
def pulled : DisplayAt attached old where
  family := target.family.reindex (arity.change f)
  name := ⟨liftMap (readBack attached target f) (attached.project old) (targetName attached target f).value
      (targetName attached target f).over,
    fun point => (readBack attached target f).lift_parameter _ _ ((targetName attached target f).over point)⟩

theorem pulled_reads :
    (pulled attached target f).name.value.thenMap
      (SignatureNativePrefixUniverseModels.pullbackArrow (Z := target.display) f).value.value =
      (targetName attached target f).value :=
  Map.equal_of_apply_eq fun point => (readBack attached target f).lift_value _ _ ((targetName attached target f).over point)

/-- The Cartesian projection in the category of named attachments. -/
def project : Arrow (pulled attached target f).model target where
  display := SignatureNativePrefixUniverseModels.pullbackArrow (Z := target.display) f
  reads := pulled_reads attached target f

/-- Its literal relative matching map is an isomorphism. -/
def matchingChart : Iso (pulled attached target f).model.total (matchingTarget (project attached target f).display) where
  forward := matchingMap (project attached target f).display
  backward :=
    liftMap (readBack attached target f)
      ⟨fun point => point.val.2, fun _ _ => rfl⟩
      ((arity.change f).pullbackProjection target.project)
      (fun point => point.property.symm)
  backward_forward point := by
    let request := (matchingMap (project attached target f).display).apply point
    exact (readBack attached target f).ext
      ((readBack attached target f).lift_parameter request.val.2 request.val.1 request.property.symm)
      ((readBack attached target f).lift_value request.val.2 request.val.1 request.property.symm)
  forward_backward point := Subtype.ext (Prod.ext
    ((readBack attached target f).lift_value point.val.2 point.val.1 point.property.symm)
    ((readBack attached target f).lift_parameter point.val.2 point.val.1 point.property.symm))

theorem project_marked (marked : P.Marked f) : Marked attached (project attached target f) := by
  let chart := matchingChart attached target f
  let target := matchingTarget (project attached target f).display
  refine ⟨marked, ⟨UniformFillers.retract (larger := Map.identityMap target) ?_
    (UniformFillers.identity target Cofibrations.original)⟩⟩
  exact {
    intoDomain := chart.forward
    backDomain := chart.backward
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare _ := rfl
    backSquare point := chart.forward_backward point
    domainCancel point := chart.backward_forward point
    baseCancel _ := rfl }

end Pullback

section Candidate

variable (base : ∀ X : P.models.Obj, Small.{u} (arity.space X))
  (size : ∀ X : P.models.Obj, Small.{u} (attached.total X))
  {X Y : P.models.Obj} (f : P.models.Hom X Y)

private abbrev start : DisplayAt attached X := ⟨(candidate base (size X)).family, (candidate base (size X)).name⟩
private abbrev finish : Model attached := candidate base (size Y)
abbrev pulledCandidate := pulled attached (finish attached base size (Y := Y)) f
private abbrev actual := candidateMap base (size X) (size Y) f

private abbrev intoPulled := SignatureNativePrefixUniverseModels.lift f (actual attached base size f).display
  (P.models.id X) (P.models.id_then f)

def comparisonMap : FamilyMap (start attached base size (X := X)).family.family.projection
    (pulledCandidate attached base size f).family.family.projection (Map.identityMap _) where
  value := (intoPulled attached base size f).value.value
  over point := ((intoPulled attached base size f).value.over point).trans
    (congrArg (fun m => m.apply ((start attached base size (X := X)).family.family.projection.apply point))
      (arity.change_id X))

theorem comparison_reads :
    (start attached base size (X := X)).name.value.thenMap (comparisonMap attached base size f).value =
      (pulledCandidate attached base size f).name.value := by
  apply Map.equal_of_apply_eq
  intro d point
  let left := (start attached base size (X := X)).name.value.apply point
  let factor := comparisonMap attached base size f
  let pulled := pulledCandidate attached base size f
  apply (readBack attached (finish attached base size (Y := Y)) f).ext
  · exact (factor.over left).trans
      (((start attached base size (X := X)).name.over point).trans (pulled.name.over point).symm)
  · have projects := SignatureNativePrefixUniverseModels.lift_projection f (actual attached base size f).display
       (P.models.id X) (P.models.id_then f)
    exact (congrArg (fun move => move.value.value.apply left) projects).trans
      ((congrArg (fun map => map.apply point) (actual attached base size f).reads).trans
        (congrArg (fun map => map.apply point) (pulled_reads attached (finish attached base size (Y := Y)) f)).symm)

def comparison : Arrow (candidate base (size X)) (pulledCandidate attached base size f).model :=
  SignatureNativeSmallAttachmentSplitEquivalence.arrow (start attached base size (X := X))
    (pulledCandidate attached base size f) (comparisonMap attached base size f) (comparison_reads attached base size f)

/-- The two legs recover the actual forward completion, with its
    original underlying name map. -/
theorem comparison_project :
    (comparison attached base size f).thenDo (project attached (finish attached base size (Y := Y)) f) =
      (candidates (attached := attached) base size).map f :=
  Arrow.ext (P.models.id_then f)
    (congrArg (fun move => move.value.value)
      (SignatureNativePrefixUniverseModels.lift_projection f (actual attached base size f).display
        (P.models.id X) (P.models.id_then f)))

/-- Invert a varying candidate map by checking left lifting on the
    original attachment named in the pulled-back completed target. -/
def invert_candidate (marked : P.Marked f)
    (pulledLifts : Lifts (pulledCandidate attached base size f).name.value) :
    Inverse ((includeMaps attached).map ((candidates (attached := attached) base size).map f)) := by
  let a := comparison attached base size f
  let b := project attached (finish attached base size (Y := Y)) f
  let vertical := verticalInverse attached (start attached base size (X := X)) (pulledCandidate attached base size f)
    (comparisonMap attached base size f) (comparison_reads attached base size f)
    (nativeCompletion (raw attached X).carrier (base X) (size X)) pulledLifts
  let horizontal := Localization.inverts (D := category attached) (fun {_ _} g => Marked attached g) b
    (project_marked attached (finish attached base size (Y := Y)) f marked)
  have reads := ((includeMaps attached).map_comp a b).symm.trans
    (congrArg (includeMaps attached).map (comparison_project attached base size f))
  exact reads ▸ composeInverse (D := Localized attached) vertical horizontal

/-- Compare the raw source attachment to the literal pullback of the
    raw target attachment. Both the index and the whole cell are named. -/
def rawComparison : Map (attached.total X) ((attached.project Y).pullback (arity.change f)) :=
  TotalPullback.pair (attached.project X) (attached.map f).value
    (Map.equal_of_apply_eq (attached.map f).over).symm

private def rawTargetUnit : Move (raw attached Y).carrier (displayed (finish attached base size (Y := Y))).carrier :=
  ⟨unitValue base (raw attached Y) (size Y), unitOver base (raw attached Y) (size Y)⟩

private abbrev pulledUnit := pullbackMove (arity.change f) (rawTargetUnit attached base size (Y := Y))
private abbrev readPulled := reindexIso (finish attached base size (Y := Y)).family (arity.change f)

theorem pulled_name_reads :
    ((rawComparison attached f).thenMap (pulledUnit attached base size f).val).thenMap
      (readPulled attached base size f).forward =
      (pulledCandidate attached base size f).name.value := by
  apply Map.equal_of_apply_eq
  intro d point
  let pair := (pulledUnit attached base size f).val.apply ((rawComparison attached f).apply point)
  let target := finish attached base size (Y := Y)
  apply (readBack attached target f).ext
  · exact (congrArg (fun m => m.apply pair) (reindexIso_old target.family (arity.change f))).trans
      ((pulledCandidate attached base size f).name.over point).symm
  · exact (congrArg (fun m => m.apply pair) (reindexIso_external target.family (arity.change f))).trans
      (congrArg (fun m => m.apply point) (pulled_reads attached target f)).symm

/-- Along a chosen Kan arity change, original left lifting of the
    raw matching comparison suffices for the completed name. -/
theorem pulled_name_lifts
    (relative : Kan Cofibrations.original (arity.change f)) (rawLifts : Lifts (rawComparison attached f)) :
    Lifts (pulledCandidate attached base size f).name.value := by
  have unitLifts : Lifts (rawTargetUnit attached base size (Y := Y)).val :=
    nativeCompletion (raw attached Y).carrier (base Y) (size Y)
  have changed : Lifts (pulledUnit attached base size f).val :=
    changeSlice (arity.change f) (rawTargetUnit attached base size (Y := Y)) unitLifts relative
  have first : Lifts ((rawComparison attached f).thenMap (pulledUnit attached base size f).val) :=
    SignatureNativeKanLeftLifting.comp rawLifts changed
  have chart : Lifts (readPulled attached base size f).forward := of_iso (readPulled attached base size f)
  have whole : Lifts (((rawComparison attached f).thenMap (pulledUnit attached base size f).val).thenMap
      (readPulled attached base size f).forward) :=
    SignatureNativeKanLeftLifting.comp first chart
  exact no_implicit_lambda% (@Eq.mp _ _
    (congrArg (fun map => Lifts map) (pulled_name_reads attached base size f)) (@whole))

/-- A Cartesian raw square provides the original left-lifting map
    with no additional assumption on its fibres. -/
def rawComparisonIso
    (cartesian : TotalPullback (arity.change f) (attached.project Y) (attached.project X) (attached.map f).value) :
    Iso (attached.total X) ((attached.project Y).pullback (arity.change f)) where
  forward := rawComparison attached f
  backward := cartesian.unpack
  backward_forward := cartesian.unpack_pair
  forward_backward point := Subtype.ext (Prod.ext
    (congrArg (fun m => m.apply point) cartesian.unpack_left)
    (congrArg (fun m => m.apply point) cartesian.unpack_right))

def invert_candidate_of_cartesian (marked : P.Marked f)
    (relative : Kan Cofibrations.original (arity.change f))
    (cartesian : TotalPullback (arity.change f) (attached.project Y) (attached.project X) (attached.map f).value) :
    Inverse ((includeMaps attached).map ((candidates (attached := attached) base size).map f)) :=
  invert_candidate attached base size f marked
    (pulled_name_lifts attached base size f relative (of_iso (rawComparisonIso attached f cartesian)))

end Candidate

variable (base : ∀ X : P.models.Obj, Small.{u} (arity.space X))
  (size : ∀ X : P.models.Obj, Small.{u} (attached.total X))
  (lifts : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f →
    Lifts (pulledCandidate attached base size f).name.value)

private abbrev invert_all {X Y : P.models.Obj} (f : P.models.Hom X Y) (marked : P.Marked f) :=
  invert_candidate attached base size f marked (lifts f marked)

/-- Compose a varying small attachment with an earlier localized
    initial model using exact relative lifting on its candidate maps. -/
def localizedInitial {start : P.models.Obj}
    (prior : Initial (D := Localization.category (D := P.models) P.Marked) start) :
    Initial (D := Localized attached) (candidate base (size start)) :=
  SignatureNativeSmallAttachmentInitialPrefix.localizedInitial attached base size
    (invert_all attached base size lifts) prior

/-- A varying Cartesian attachment extends a localized initial
    prefix when the marked changes of its arity have chosen Kan lifts. -/
def localizedInitial_of_cartesian {start : P.models.Obj}
    (prior : Initial (D := Localization.category (D := P.models) P.Marked) start)
    (relative : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f →
      Kan Cofibrations.original (arity.change f))
    (cartesian : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f →
      TotalPullback (arity.change f) (attached.project Y) (attached.project X) (attached.map f).value) :
    Initial (D := Localized attached) (candidate base (size start)) :=
  SignatureNativeSmallAttachmentInitialPrefix.localizedInitial attached base size
    (fun f mark => invert_candidate_of_cartesian attached base size f mark (relative f mark) (cartesian f mark)) prior

section Product

open SignatureNativeSmallAttachmentProducts (attachment small)

variable (arity) (cell : Context.{u}) {X Y : P.models.Obj} (f : P.models.Hom X Y)

/-- A fixed cell shape over a varying arity has the exact Cartesian
    raw attachment square over every earlier arrow. -/
def productCartesian :
    TotalPullback (arity.change f) ((attachment arity cell).project Y)
      ((attachment arity cell).project X) ((attachment arity cell).map f).value where
  square := rfl
  unpack := ⟨fun point => (point.val.1, point.val.2.2), fun _ _ => rfl⟩
  unpack_left := rfl
  unpack_right := Map.equal_of_apply_eq fun point => Prod.ext point.property.symm rfl
  unpack_pair _ := rfl

variable (base : ∀ X : P.models.Obj, Small.{u} (arity.space X))
  (cellSmall : Small.{u} cell)

/-- Attach any fixed small cell shape over a varying small arity of
    the earlier models, using the actual marked Kan changes of arity. -/
def localizedInitial_product {start : P.models.Obj}
    (prior : Initial (D := Localization.category (D := P.models) P.Marked) start)
    (relative : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f →
      Kan Cofibrations.original (arity.change f)) :
    Initial (D := Localized (attachment arity cell)) (candidate base (small arity cell (base start) cellSmall)) :=
  localizedInitial_of_cartesian (attachment arity cell) base (fun X => small arity cell (base X) cellSmall) prior
    relative (fun f _ => productCartesian arity cell f)

end Product

end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentCandidateBaseChange

import CubicalSignatureNativeCheckedLoopKanCompletion
import CubicalSignatureNativeCheckedLoopHomotopy
import CubicalSignatureNativeRelativeRestrictionHomotopy
import CubicalSignatureNativeSmallKanForward
import CubicalSignatureNativeFullGuardedJSmallness
import CubicalSignatureLocalizedInitialCone

namespace NatCubical.Glue.Sections.SignatureNativeCheckedLoopCompletionCone

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCheckedPointedLoop (AdmitsPoint installed)
open SignatureNativeCheckedLoopDisplays (Models Attached underlying fromDisplay readAttachment read_from
  Commutes fromArrow arrow_reads arrows_ext)
open SignatureNativeCheckedLoopKanCompletion (source raw raw_small)
open SignatureNativePrefixLoopAttachment (attachment projection mapAlong)
open SignatureNativePrefixRecursiveCellTower (Object)
open SignatureNativeRelativeKanSmallness (Small nativeModel nativeSeedUnit nativeSeedUnit_over)
open SignatureNativeFullGuardedJSmallness (displayedSmall)
open SignatureNativeSmallKanForward (forward forward_seed forward_id forward_comp forward_congr)
open SignatureNativeRelativeKanMappingUniform (nativeRestriction nativeContracted)
open SignatureNativePrefixRelativeMapSpaces (SliceMap atZero fromZero restrict_zero)
open SignatureNativeCheckedLoopHomotopy (Localized includeMaps FixesAttachment witness witness_evaluate endpointArrow
  equal_of_relative)
open SignatureNativeRelativeRestrictionHomotopy (toMember toMember_upper toMember_stationary toMember_same_lower)
open BoundSides (CubeSub)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation Inverse)
open GuardedDerivedInitiality (Initial)
open GuardedCarrierReflection
open BrownDenominators (ContractedFibres)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}}
  (site : Site P.paths scope) (host : Host.{u}) (accepted : AdmitsPoint site host)
  (size : ∀ X : P.models.Obj, Small.{u} (site.input.space X))

abbrev modelPrefix := installed site host accepted

private abbrev previous (X : Models site host accepted) := (underlying site host accepted X).old

private abbrev evaluated (X : Models site host accepted) : Object (site.input.space (previous site host accepted X)) :=
  ⟨(underlying site host accepted X).total, (underlying site host accepted X).projection⟩

include size in
private theorem evaluatedSmall (X : Models site host accepted) : Small.{u} (evaluated site host accepted X).total :=
  displayedSmall (underlying site host accepted X).family.family (size (previous site host accepted X))

private abbrev completedDisplay (X : Models site host accepted) : SignatureNativeCheckedPointedDisplays.Underlying site :=
  ⟨previous site host accepted X, nativeModel (evaluated site host accepted X) (size (previous site host accepted X))
    (evaluatedSmall site host accepted size X)⟩

private abbrev unitValue (X : Models site host accepted) := nativeSeedUnit (evaluated site host accepted X)
  (size (previous site host accepted X)) (evaluatedSmall site host accepted size X)

private theorem unitOver (X : Models site host accepted) :
    (unitValue site host accepted size X).thenMap (completedDisplay site host accepted size X).projection =
      (evaluated site host accepted X).project :=
  nativeSeedUnit_over (evaluated site host accepted X) (size (previous site host accepted X)) (evaluatedSmall site host accepted size X)

private def completedAttachment (X : Models site host accepted) : Attached site (completedDisplay site host accepted size X) :=
  ⟨(readAttachment site host accepted X).value.thenMap (unitValue site host accepted size X), fun point =>
    (congrArg (fun map => map.apply ((readAttachment site host accepted X).value.apply point))
      (unitOver site host accepted size X)).trans ((readAttachment site host accepted X).over point)⟩

/-- Complete the selected display of each actual model using its
    complete underlying presheaf as the seed. -/
def completed (X : Models site host accepted) : Models site host accepted :=
  fromDisplay site host accepted (completedDisplay site host accepted size X) (completedAttachment site host accepted size X)

theorem completed_reads (X : Models site host accepted) :
    (readAttachment site host accepted (completed site host accepted size X)).value =
      (readAttachment site host accepted X).value.thenMap (unitValue site host accepted size X) :=
  congrArg FamilyMap.value (read_from site host accepted (completedDisplay site host accepted size X)
    (completedAttachment site host accepted size X))

private abbrev underArrow {X Y : Models site host accepted} (f : (modelPrefix site host accepted).models.Hom X Y) := f.old.old

private def completedUnder {X Y : Models site host accepted} (f : (modelPrefix site host accepted).models.Hom X Y) :
    SignatureNativePrefixUniverseModels.Arrow (completedDisplay site host accepted size X) (completedDisplay site host accepted size Y) :=
  ⟨(underArrow site host accepted f).old,
    forward (size (previous site host accepted X)) (evaluatedSmall site host accepted size X)
      (size (previous site host accepted Y)) (evaluatedSmall site host accepted size Y) (underArrow site host accepted f).value⟩

private theorem completedUnder_seed {X Y : Models site host accepted} (f : (modelPrefix site host accepted).models.Hom X Y) :
    (unitValue site host accepted size X).thenMap (completedUnder site host accepted size f).value.value =
      (underArrow site host accepted f).value.value.thenMap (unitValue site host accepted size Y) :=
  forward_seed (size (previous site host accepted X)) (evaluatedSmall site host accepted size X)
    (size (previous site host accepted Y)) (evaluatedSmall site host accepted size Y) (underArrow site host accepted f).value

private theorem completedPreserves {X Y : Models site host accepted} (f : (modelPrefix site host accepted).models.Hom X Y) :
    Commutes site host accepted (X := completed site host accepted size X) (Y := completed site host accepted size Y)
      (completedUnder site host accepted size f) := by
  unfold Commutes
  rw [completed_reads, completed_reads]
  exact (congrArg (readAttachment site host accepted X).value.thenMap (completedUnder_seed site host accepted size f)).trans
    (congrArg (fun map => map.thenMap (unitValue site host accepted size Y)) (arrow_reads site host accepted f))

def completedMap {X Y : Models site host accepted} (f : (modelPrefix site host accepted).models.Hom X Y) :
    (modelPrefix site host accepted).models.Hom (completed site host accepted size X) (completed site host accepted size Y) :=
  fromArrow site host accepted (completedUnder site host accepted size f) (completedPreserves site host accepted size f)

private def unitUnder (X : Models site host accepted) :
    SignatureNativePrefixUniverseModels.Arrow (underlying site host accepted X) (completedDisplay site host accepted size X) where
  old := P.models.id (previous site host accepted X)
  value := ⟨unitValue site host accepted size X, fun point =>
    (congrArg (fun map => map.apply point) (unitOver site host accepted size X)).trans
      (congrArg (fun map => map.apply ((evaluated site host accepted X).project.apply point))
        (site.input.change_id (previous site host accepted X))).symm⟩

private theorem unitPreserves (X : Models site host accepted) :
    Commutes site host accepted (X := X) (Y := completed site host accepted size X) (unitUnder site host accepted size X) := by
  unfold Commutes
  rw [completed_reads]
  exact (congrArg (fun base => (mapAlong base).value.thenMap
      ((readAttachment site host accepted X).value.thenMap (unitValue site host accepted size X)))
    (site.input.change_id (previous site host accepted X))).symm

def unit (X : Models site host accepted) : (modelPrefix site host accepted).models.Hom X (completed site host accepted size X) :=
  fromArrow site host accepted (unitUnder site host accepted size X) (unitPreserves site host accepted size X)

theorem unit_natural {X Y : Models site host accepted} (f : (modelPrefix site host accepted).models.Hom X Y) :
    (modelPrefix site host accepted).models.thenDo (unit site host accepted size X) (completedMap site host accepted size f) =
      (modelPrefix site host accepted).models.thenDo f (unit site host accepted size Y) := by
  apply arrows_ext site host accepted
  apply SignatureNativePrefixUniverseModels.Arrow.ext
  · exact (P.models.id_then _).trans (P.models.then_id _).symm
  · exact completedUnder_seed site host accepted size f

abbrev ModelCategory := (modelPrefix site host accepted).models

private abbrev baseSize (X : Models site host accepted) := size (previous site host accepted X)
private abbrev totalSize (X : Models site host accepted) := evaluatedSmall site host accepted size X

def completion : Functor (ModelCategory site host accepted) (ModelCategory site host accepted) where
  obj := completed site host accepted size
  map := completedMap site host accepted size
  map_id X := by
    apply arrows_ext site host accepted
    refine SignatureNativePrefixUniverseModels.Arrow.ext ?_ ?_
    · rfl
    let a := baseSize site host accepted size X
    let t := totalSize site host accepted size X
    let first := (underArrow site host accepted ((ModelCategory site host accepted).id X)).value
    have same := forward_congr a t a t first (site.input.change_id (previous site host accepted X))
      (FamilyMap.identityFamily (evaluated site host accepted X).project) rfl
    exact same.trans (congrArg FamilyMap.value (forward_id a t))
  map_comp {X Y Z} f g := by
    apply arrows_ext site host accepted
    refine SignatureNativePrefixUniverseModels.Arrow.ext ?_ ?_
    · rfl
    let a := baseSize site host accepted size X
    let b := baseSize site host accepted size Y
    let c := baseSize site host accepted size Z
    let s := totalSize site host accepted size X
    let t := totalSize site host accepted size Y
    let v := totalSize site host accepted size Z
    let first := (underArrow site host accepted f).value
    let next := (underArrow site host accepted g).value
    let combined := (underArrow site host accepted ((ModelCategory site host accepted).thenDo f g)).value
    have same := forward_congr a s c v combined (site.input.change_comp (underArrow site host accepted f).old
      (underArrow site host accepted g).old) (first.thenFamily next) rfl
    exact same.trans (congrArg FamilyMap.value (forward_comp a s b t first c v next))

def unitTransformation : Transformation
    (RoofNerves.Nerve.identity (ModelCategory site host accepted)) (completion site host accepted size) where
  component := unit site host accepted size
  natural f := (unit_natural site host accepted size f).symm

section Restriction

variable {L T : Models site host accepted} {S : Context.{u}}
  {overS : Map S (site.input.space (previous site host accepted T))}
  {overL : Map (underlying site host accepted L).total (site.input.space (previous site host accepted T))}
  (old : P.models.Hom (previous site host accepted L) (previous site host accepted T))
  (sameBase : (underlying site host accepted L).projection.thenMap (site.input.change old) = overL)
  (inclusion : Map S (underlying site host accepted L).total) (over : inclusion.thenMap overL = overS)
  (contract : ContractedFibres (SignatureNativePrefixRelativeMapSpaces.restrict overS (evaluated site host accepted T).project overL inclusion over))
  (through : Map (attachment (site.input.space (previous site host accepted L))) S)
  (factored : through.thenMap inclusion = (readAttachment site host accepted L).value)

private abbrev packet (f : (ModelCategory site host accepted).Hom L T) (fits : f.old.old.old = old) :
    SliceMap overL (evaluated site host accepted T).project :=
  ⟨f.old.old.value.value, (Map.equal_of_apply_eq f.old.old.value.over).trans
    ((congrArg (fun arrow => (underlying site host accepted L).projection.thenMap (site.input.change arrow)) fits).trans sameBase)⟩

private def line (f : (ModelCategory site host accepted).Hom L T) (fits : f.old.old.old = old) :
    RelativeMapHomotopy ((underlying site host accepted L).projection.thenMap (site.input.change old))
      (evaluated site host accepted T).project where
  line := (toMember inclusion over contract (packet site host accepted old sameBase f fits)).line
  lineAt point := ((toMember inclusion over contract (packet site host accepted old sameBase f fits)).lineAt point).trans
    (congrArg (fun map => (site.input.space (previous site host accepted T)).restrict (map.apply point) CubeSub.weaken) sameBase.symm)
  natural := (toMember inclusion over contract (packet site host accepted old sameBase f fits)).natural

include factored in
private theorem line_fixes (f : (ModelCategory site host accepted).Hom L T) (fits : f.old.old.old = old) :
    FixesAttachment site host accepted T old (line site host accepted old sameBase inclusion over contract f fits) := by
  intro d point
  let raw := through.apply point
  let selected := packet site host accepted old sameBase f fits
  let hom := line site host accepted old sameBase inclusion over contract f fits
  have here : inclusion.apply raw = (readAttachment site host accepted L).value.apply point :=
    congrArg (fun map => map.apply point) factored
  have reads : selected.val.apply ((readAttachment site host accepted L).value.apply point) =
      ((mapAlong (site.input.change old)).value.thenMap (readAttachment site host accepted T).value).apply point :=
    (congrArg (fun map => map.apply point) (arrow_reads site host accepted f)).trans
      (congrArg (fun arrow => ((mapAlong (site.input.change arrow)).value.thenMap (readAttachment site host accepted T).value).apply point) fits)
  exact (congrArg hom.line here.symm).trans ((toMember_stationary inclusion over contract selected raw).trans
    (congrArg (fun value => (underlying site host accepted T).total.restrict value CubeSub.weaken)
      ((congrArg selected.val.apply here).trans reads)))

include sameBase over contract factored in
private theorem equal_of_restriction (first next : (ModelCategory site host accepted).Hom L T)
    (firstOld : first.old.old.old = old) (nextOld : next.old.old.old = old)
    (same : inclusion.thenMap first.old.old.value.value = inclusion.thenMap next.old.old.value.value) :
    (includeMaps site host accepted).map first = (includeMaps site host accepted).map next := by
  let firstLine := line site host accepted old sameBase inclusion over contract first firstOld
  let nextLine := line site host accepted old sameBase inclusion over contract next nextOld
  have firstFixes : FixesAttachment site host accepted T old firstLine :=
    fun point => line_fixes site host accepted old sameBase inclusion over contract through factored first firstOld point
  have nextFixes : FixesAttachment site host accepted T old nextLine :=
    fun point => line_fixes site host accepted old sameBase inclusion over contract through factored next nextOld point
  let middle := (ModelCategory site host accepted).thenDo (witness site host accepted T old firstLine firstFixes)
    (endpointArrow site host accepted T false)
  have middleOld : middle.old.old.old = old := P.models.then_id _
  have firstAt : middle.old.old.value.value = (firstLine.atEnd false).value :=
    witness_evaluate site host accepted T old firstLine false
  have nextAt : (firstLine.atEnd false).value = (nextLine.atEnd false).value :=
    toMember_same_lower inclusion over contract (first := packet site host accepted old sameBase first firstOld)
      (next := packet site host accepted old sameBase next nextOld) same
  have firstUpper : (firstLine.atEnd true).value = first.old.old.value.value :=
    toMember_upper inclusion over contract (packet site host accepted old sameBase first firstOld)
  have nextUpper : (nextLine.atEnd true).value = next.old.old.value.value :=
    toMember_upper inclusion over contract (packet site host accepted old sameBase next nextOld)
  exact (equal_of_relative site host accepted T old firstLine firstFixes middle first middleOld firstOld firstAt.symm firstUpper).symm.trans
    (equal_of_relative site host accepted T old nextLine nextFixes middle next middleOld nextOld
      (firstAt.trans nextAt).symm nextUpper)

end Restriction

section Retraction

variable (X : Models site host accepted)

private abbrev unitContraction := nativeContracted (evaluated site host accepted X) (evaluated site host accepted X)
  (baseSize site host accepted size X) (totalSize site host accepted size X) (underlying site host accepted X).family.kan

private abbrev identityRequest := fromZero (evaluated site host accepted X).project (evaluated site host accepted X).project
  ⟨Map.identityMap _, rfl⟩

private abbrev retractionCube := (unitContraction site host accepted size X).centre.apply (identityRequest site host accepted X)

private def retractionValue : SliceMap (completedDisplay site host accepted size X).projection (evaluated site host accepted X).project :=
  atZero _ _ (retractionCube site host accepted size X)

private theorem retraction_reads : (unitValue site host accepted size X).thenMap (retractionValue site host accepted size X).val =
    Map.identityMap (evaluated site host accepted X).total :=
  (restrict_zero (evaluated site host accepted X).project (evaluated site host accepted X).project
    (completedDisplay site host accepted size X).projection (unitValue site host accepted size X) (unitOver site host accepted size X)
    (retractionCube site host accepted size X)).symm.trans
    (congrArg (fun cube => (atZero (evaluated site host accepted X).project (evaluated site host accepted X).project cube).val)
      ((unitContraction site host accepted size X).sectionAt (identityRequest site host accepted X)))

private def retractionUnder : SignatureNativePrefixUniverseModels.Arrow (completedDisplay site host accepted size X)
    (underlying site host accepted X) where
  old := P.models.id (previous site host accepted X)
  value := ⟨(retractionValue site host accepted size X).val, fun point =>
    (congrArg (fun map => map.apply point) (retractionValue site host accepted size X).property).trans
      (congrArg (fun map => map.apply ((completedDisplay site host accepted size X).projection.apply point))
        (site.input.change_id (previous site host accepted X))).symm⟩

private theorem retractionPreserves : Commutes site host accepted (X := completed site host accepted size X) (Y := X)
    (retractionUnder site host accepted size X) := by
  unfold Commutes
  rw [completed_reads]
  exact (congrArg (readAttachment site host accepted X).value.thenMap (retraction_reads site host accepted size X)).trans
    (congrArg (fun base => (mapAlong base).value.thenMap (readAttachment site host accepted X).value)
      (site.input.change_id (previous site host accepted X))).symm

/-- The original selected CCHM operation retracts the unit, keeping
    the whole original point and loop. -/
def retraction : (ModelCategory site host accepted).Hom (completed site host accepted size X) X :=
  fromArrow site host accepted (retractionUnder site host accepted size X) (retractionPreserves site host accepted size X)

theorem unit_retraction : (ModelCategory site host accepted).thenDo (unit site host accepted size X)
    (retraction site host accepted size X) = (ModelCategory site host accepted).id X := by
  apply arrows_ext site host accepted
  exact SignatureNativePrefixUniverseModels.Arrow.ext (P.models.id_then _) (retraction_reads site host accepted size X)

theorem retraction_unit_localized :
    (includeMaps site host accepted).map ((ModelCategory site host accepted).thenDo
      (retraction site host accepted size X) (unit site host accepted size X)) =
    (includeMaps site host accepted).map ((ModelCategory site host accepted).id (completed site host accepted size X)) := by
  let P₁ := completed site host accepted size X
  let i := unitValue site host accepted size X
  let projection := (completedDisplay site host accepted size X).projection
  let old := P.models.id (previous site host accepted X)
  have base : projection.thenMap (site.input.change old) = projection :=
    congrArg projection.thenMap (site.input.change_id (previous site host accepted X))
  let contract := nativeContracted (evaluated site host accepted X) (evaluated site host accepted P₁)
    (baseSize site host accepted size X) (totalSize site host accepted size X) (underlying site host accepted P₁).family.kan
  let first := (ModelCategory site host accepted).thenDo (retraction site host accepted size X) (unit site host accepted size X)
  let next := (ModelCategory site host accepted).id P₁
  have same : i.thenMap first.old.old.value.value = i.thenMap next.old.old.value.value :=
    congrArg (fun map => map.thenMap i) (retraction_reads site host accepted size X)
  exact equal_of_restriction site host accepted (L := P₁) (T := P₁) old base i (unitOver site host accepted size X) contract
    (readAttachment site host accepted X).value (completed_reads site host accepted size X).symm
    first next (P.models.id_then old) rfl same

def unitInverse : Inverse ((includeMaps site host accepted).map (unit site host accepted size X)) :=
  let Q := includeMaps site host accepted
  ⟨Q.map (retraction site host accepted size X),
    (Q.map_comp _ _).symm.trans ((congrArg Q.map (unit_retraction site host accepted size X)).trans (Q.map_id _)),
    (Q.map_comp _ _).symm.trans ((retraction_unit_localized site host accepted size X).trans (Q.map_id _))⟩

end Retraction

variable {X₀ : P.models.Obj} (initial : Initial (D := P.models) X₀)

abbrev candidate := source site host accepted X₀ (size X₀)

private abbrev baseArrow (X : Models site host accepted) := initial.arrow (previous site host accepted X)

private def request (X : Models site host accepted) :
    FamilyMap (projection (site.input.space X₀)) (evaluated site host accepted X).project
      (site.input.change (baseArrow site host accepted initial X)) :=
  (mapAlong (site.input.change (baseArrow site host accepted initial X))).thenFamily (readAttachment site host accepted X)

private def intoCompleted (X : Models site host accepted) : SignatureNativePrefixUniverseModels.Arrow
    (underlying site host accepted (candidate site host accepted size (X₀ := X₀))) (completedDisplay site host accepted size X) :=
  ⟨baseArrow site host accepted initial X,
    forward (size X₀) (raw_small site X₀ (size X₀)) (baseSize site host accepted size X) (totalSize site host accepted size X)
      (request site host accepted initial X)⟩

private theorem intoCompleted_preserves (X : Models site host accepted) :
    Commutes site host accepted (X := candidate site host accepted size (X₀ := X₀)) (Y := completed site host accepted size X)
      (intoCompleted site host accepted size initial X) := by
  unfold Commutes
  rw [SignatureNativeCheckedLoopKanCompletion.source_reads, completed_reads]
  exact forward_seed (size X₀) (raw_small site X₀ (size X₀)) (baseSize site host accepted size X)
    (totalSize site host accepted size X) (request site host accepted initial X)

def lift (X : Models site host accepted) : (ModelCategory site host accepted).Hom
    (candidate site host accepted size (X₀ := X₀)) (completed site host accepted size X) :=
  fromArrow site host accepted (intoCompleted site host accepted size initial X) (intoCompleted_preserves site host accepted size initial X)

set_option maxHeartbeats 600000 in
theorem lift_natural {X Y : Models site host accepted} (f : (ModelCategory site host accepted).Hom X Y) :
    (ModelCategory site host accepted).thenDo (lift site host accepted size initial X) (completedMap site host accepted size f) =
      lift site host accepted size initial Y := by
  apply arrows_ext site host accepted
  apply SignatureNativePrefixUniverseModels.Arrow.ext
  · exact initial.unique _ _
  · let a := size X₀
    let s := raw_small site X₀ a
    let b := baseSize site host accepted size X
    let t := totalSize site host accepted size X
    let c := baseSize site host accepted size Y
    let v := totalSize site host accepted size Y
    let first := request site host accepted initial X
    let next := (underArrow site host accepted f).value
    let combined := request site host accepted initial Y
    have old := initial.unique _ (P.models.thenDo (baseArrow site host accepted initial X) (underArrow site host accepted f).old)
    have base := (site.input.change_comp (baseArrow site host accepted initial X) (underArrow site host accepted f).old).symm.trans
      (congrArg site.input.change old)
    have read : (first.thenFamily next).value = combined.value := by
      let change := site.input.change (baseArrow site host accepted initial X)
      let finalChange := site.input.change (underArrow site host accepted f).old
      let finalValue := (readAttachment site host accepted Y).value
      calc
        _ = (mapAlong (change.thenMap finalChange)).value.thenMap finalValue :=
          congrArg (mapAlong change).value.thenMap (arrow_reads site host accepted f)
        _ = _ := congrArg (fun (name : Map (site.input.space X₀) (site.input.space (previous site host accepted Y))) =>
          (mapAlong name).value.thenMap finalValue) base
    change (forward a s b t first).value.thenMap (forward b t c v next).value = (forward a s c v combined).value
    calc
      _ = (forward a s c v (first.thenFamily next)).value :=
        (congrArg FamilyMap.value (forward_comp a s b t first c v next)).symm
      _ = _ := forward_congr a s c v (first.thenFamily next) base combined read

set_option maxHeartbeats 900000 in
theorem lift_at_candidate :
    (includeMaps site host accepted).map (lift site host accepted size initial (candidate site host accepted size (X₀ := X₀))) =
      (includeMaps site host accepted).map (unit site host accepted size (candidate site host accepted size (X₀ := X₀))) := by
  let L := candidate site host accepted size (X₀ := X₀)
  let T := completed site host accepted size L
  let i := (SignatureNativeCheckedLoopKanCompletion.unit site X₀ (size X₀)).value
  let projection := (underlying site host accepted L).projection
  let old := P.models.id X₀
  have base : projection.thenMap (site.input.change old) = projection := congrArg projection.thenMap (site.input.change_id X₀)
  have iOver : i.thenMap projection = (raw site X₀).project := nativeSeedUnit_over _ _ _
  let contract := nativeContracted (raw site X₀) (evaluated site host accepted T) (size X₀)
    (raw_small site X₀ (size X₀)) (underlying site host accepted T).family.kan
  let first := lift site host accepted size initial L
  let next := unit site host accepted size L
  have baseArrowId : baseArrow site host accepted initial L = old := (initial.unique X₀ old).symm
  have firstOld : first.old.old.old = old := baseArrowId
  have mapId : site.input.change (baseArrow site host accepted initial L) = Map.identityMap (site.input.space X₀) :=
    (congrArg site.input.change baseArrowId).trans (site.input.change_id X₀)
  have attachReads : (readAttachment site host accepted L).value = i :=
    congrArg FamilyMap.value (SignatureNativeCheckedLoopKanCompletion.source_reads site host accepted X₀ (size X₀))
  have read : (request site host accepted initial L).value = i := by
    apply Map.equal_of_apply_eq
    rintro d ⟨parameter, tick⟩
    let read := (readAttachment site host accepted L).value
    change read.apply ((site.input.change (baseArrow site host accepted initial L)).apply parameter, tick) = _
    have atParameter := congrArg (fun (map : Map (site.input.space X₀) (site.input.space X₀)) => map.apply parameter) mapId
    exact (congrArg (fun site => read.apply (site, tick)) atParameter).trans
      (congrArg (fun map => map.apply (parameter, tick)) attachReads)
  have same : i.thenMap first.old.old.value.value = i.thenMap next.old.old.value.value :=
    (forward_seed (size X₀) (raw_small site X₀ (size X₀)) (baseSize site host accepted size L)
      (totalSize site host accepted size L) (request site host accepted initial L)).trans
        (congrArg (fun map => map.thenMap (unitValue site host accepted size L)) read)
  exact equal_of_restriction site host accepted (L := L) (T := T) old base i iOver contract (Map.identityMap _)
    attachReads.symm
    first next firstOld rfl same

/-- Over an initial earlier prefix and small evaluated arities, the
    actual three-declaration point-loop model is initial in the ordinary
    localization at its original native marks. -/
def localizedInitial : Initial (D := Localized site host accepted) (candidate site host accepted size (X₀ := X₀)) :=
  Localization.initialOfReplacement (fun {_ _} f => (modelPrefix site host accepted).Marked f)
    (completion site host accepted size) (unit site host accepted size) (lift site host accepted size initial)
    (unitInverse site host accepted size) (unit_natural site host accepted size) (lift_natural site host accepted size initial)
    (lift_at_candidate site host accepted size initial)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedLoopCompletionCone

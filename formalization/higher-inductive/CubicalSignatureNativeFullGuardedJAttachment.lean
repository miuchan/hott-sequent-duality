import CubicalSignatureNativeFullGuardedJInstallation
import CubicalSignatureNativeCompiledGuardedAttachments
import CubicalSignatureDegreeProbeFibrations

namespace NatCubical.Glue.Sections.SignatureNativeFullGuardedJAttachment

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativeRawLocalizedElaboration (Checked)
open SignatureNativeLocalizedJReflexivity (CheckedRefl)
open SignatureNativePrefixResolutionDescent (Guard)
open SignatureNativeFullGuardedJReflexivity (rule proofValue proofValue_over presentation
  resolution nameGuard chosenGuard decode original_proof_reads)
open SignatureNativePrefixGuardedCellAttachment (attached base includeGuard guardValue seedOver index oldLeg newLeg fits
  old_meets_new oldLeg_mono)
open SignatureNativePrefixRelativeMapSpaces (Space)
open SignatureNativePrefixCellAttachment (Cocone)
open SignatureNativePrefixCellAttachmentCubes (cubeBoundaries)
open SignatureNativePrefixLoopPairLifting (Mono)
open SignatureNativePrefixCheckedBoundaries (onFace)
open SignatureNativePrefixTermExpressions (nativeObservation)
open SignatureBasedSourceReindex (universeRead)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {domain first motive method last proof : RawTerm} {type : CodeRead host site domain}
  (earlier : Checked (first := first) (motive := motive) (method := method) (last := last) (proof := proof) type)
  (face : Guard scope.base) (X : P.models.Obj)

private abbrev authored := rule earlier face
private abbrev result := ((presentation earlier face).family X).family.total
private abbrev input := (resolution earlier face).arity.space X

/-- The actual free raw constructor attaches the original guard to the
    literal small identity family at the original old model. -/
abbrev carrier := attached (authored earlier face) X
abbrev projection := base (authored earlier face) X
abbrev seed := oldLeg (authored earlier face) X
abbrev cell := newLeg (authored earlier face) X

private abbrev chosen := (proofValue earlier face).map X

private def reflexiveRequest : Cocone (includeGuard (authored earlier face) X) (guardValue (authored earlier face) X)
    (seedOver (entry := (presentation earlier face).endpoint) X) (index (authored earlier face) X)
    (seedOver (entry := (presentation earlier face).endpoint) X) :=
  ⟨Map.identityMap _, chosen earlier face X, rfl, congrArg (fun move => move.map X) (proofValue_over earlier face), rfl⟩

/-- Selecting the actual reflexive section gives a retraction of the
    free seed inclusion in its original result slice. -/
def retraction : FamilyMap (projection earlier face X) (seedOver (entry := (presentation earlier face).endpoint) X) (Map.identityMap _) :=
  SignatureNativeCompiledGuardedAttachments.extend (authored earlier face) X _ (reflexiveRequest earlier face X)

theorem retraction_seed : (seed earlier face X).thenMap (retraction earlier face X).value = Map.identityMap _ := rfl

theorem retraction_cell : (cell earlier face X).thenMap (retraction earlier face X).value = chosen earlier face X := rfl

/-- All relative map cubes out of the raw free carrier are exactly the
    original seed and constructor maps agreeing at every guard probe. -/
def mappingIso {E : Context.{u}} (over : Map E (input earlier face X)) :
    Iso (Space (projection earlier face X) over)
      (cubeBoundaries (includeGuard (authored earlier face) X) (guardValue (authored earlier face) X)
        (seedOver (entry := (presentation earlier face).endpoint) X) (index (authored earlier face) X) over) :=
  SignatureNativeCompiledGuardedAttachments.mappingIso (authored earlier face) X over

/-- The added cell meets the old seed precisely on the original guard,
    where it meets exactly the compiled reflexive proof. -/
theorem cell_eq_seed_iff {d : Nat} (sample : (input earlier face X).At d) (old : (result earlier face X).At d) :
    (cell earlier face X).apply sample = (seed earlier face X).apply old ↔
      face.Holds (((authored earlier face).parameter.map X).apply sample) ∧
        (chosen earlier face X).apply sample = old := by
  constructor
  · intro same
    obtain ⟨named, agrees, reads⟩ := (old_meets_new (authored earlier face) X old sample).mp same.symm
    exact ⟨agrees ▸ named.property, (congrArg (chosen earlier face X).apply agrees).symm.trans reads⟩
  · rintro ⟨active, exactOld⟩
    exact ((old_meets_new (authored earlier face) X old sample).mpr ⟨⟨sample, active⟩, rfl, exactOld⟩).symm

/-- An inactive actual cube names a new cell. Its distinction from
    every prior proof persists under any monic replacement. -/
theorem replacement_cell_ne_seed {R : Context.{u}} (replace : Map (carrier earlier face X) R) (monic : Mono replace)
    {d : Nat} (sample : (input earlier face X).At d)
    (inactive : ¬ face.Holds (((authored earlier face).parameter.map X).apply sample)) (old : (result earlier face X).At d) :
    replace.apply ((cell earlier face X).apply sample) ≠ replace.apply ((seed earlier face X).apply old) := by
  intro same
  exact inactive ((cell_eq_seed_iff earlier face X sample old).mp (monic d same)).1

section Probe

open SignatureDegreeProbeFibrations (labels name observe observe_name)

variable {d : Nat} (sample : (input earlier face X).At d)
  (inactive : ¬ face.Holds (((authored earlier face).parameter.map X).apply sample))

private def colour (probe : (carrier earlier face X).At d) : Bool := by
  classical
  exact if probe = (cell earlier face X).apply sample then true else false

/-- Even a small Kan Boolean probe of the declared slice can observe
    the new cell separately from every retained proof. -/
def probe : SignatureDegreeProbeFibrations.OverMap (input earlier face X) d (projection earlier face X) :=
  name _ _ _ (colour earlier face X sample)

theorem probe_cell :
    observe _ _ _ (probe earlier face X sample) ((cell earlier face X).apply sample) = true := by
  rw [probe, observe_name]
  simp [colour]

include inactive in
theorem probe_seed (old : (result earlier face X).At d) :
    observe _ _ _ (probe earlier face X sample) ((seed earlier face X).apply old) = false := by
  rw [probe, observe_name]
  have different : (seed earlier face X).apply old ≠ (cell earlier face X).apply sample :=
    fun same => inactive ((cell_eq_seed_iff earlier face X sample old).mp same.symm).1
  simp [colour, different]

end Probe

section Crossing

variable (trajectory : (input earlier face X).At 1)

private abbrev atVertex (side : Bool) := (input earlier face X).restrict trajectory (CubeSub.close side)
private abbrev leftBranch := (chosen earlier face X).thenMap (seed earlier face X)
private abbrev branch (side : Bool) :=
  if side then cell earlier face X else leftBranch earlier face X

private theorem branch_over (side : Bool) :
    (branch earlier face X side).thenMap (projection earlier face X) = Map.identityMap _ := by
  cases side
  · exact congrArg (fun move => move.map X) (proofValue_over earlier face)
  · rfl

private theorem branches_agree {d : Nat} (point : (input earlier face X).At d)
    (visible : face.Holds (((authored earlier face).parameter.map X).apply point)) :
    (branch earlier face X true).apply point = (branch earlier face X false).apply point :=
  (cell_eq_seed_iff earlier face X _ _).mpr ⟨visible, rfl⟩

private abbrev zero (e : Nat) : CubeSub 0 e := Fin.elim0

private theorem zero_comp {d e : Nat} (sub : CubeSub d e) :
    (zero d).thenDo sub = zero e := funext fun index => index.elim0

private abbrev repeated (e : Nat) := (input earlier face X).restrict trajectory (zero e).lift

private def wall (side : Bool) : Wall (carrier earlier face X) (Extent.newest 0 side) where
  value {e} _ _ := (branch earlier face X side).apply (repeated earlier face X trajectory e)
  natural {e _f} _ sub _ _ :=
    ((branch earlier face X side).natural (repeated earlier face X trajectory e) sub.lift).trans
      (congrArg (branch earlier face X side).apply
        (((input earlier face X).compose trajectory (zero e).lift sub.lift).trans
          (congrArg ((input earlier face X).restrict trajectory)
            ((CubeSub.lift_compose (zero e) sub).trans (congrArg CubeSub.lift (zero_comp sub))))))
  congruent _ _ _ := rfl

private local instance {e : Nat} (sub : CubeSub 1 e) : Decidable ((Extent.newest 0 false).holds sub) :=
  Classical.propDecidable _

private theorem disjoint {e : Nat} (sub : CubeSub 1 e) (left : (Extent.newest 0 false).holds sub)
    (right : (Extent.newest 0 true).holds sub) :
    (wall earlier face X trajectory false).value sub left = (wall earlier face X trajectory true).value sub right :=
  (Extent.newest_disjoint sub left right).elim

private abbrev walls :=
  (wall earlier face X trajectory false).union (wall earlier face X trajectory true) (disjoint earlier face X trajectory)

private theorem wall_over (side : Bool) {e : Nat} (sub : CubeSub 1 e) (active : (Extent.newest 0 side).holds sub) :
    (projection earlier face X).apply ((wall earlier face X trajectory side).value sub active) =
      (input earlier face X).restrict (repeated earlier face X trajectory 1) sub.lift :=
  (congrArg (fun map => map.apply (repeated earlier face X trajectory e)) (branch_over earlier face X side)).trans
    ((congrArg ((input earlier face X).restrict trajectory)
      ((congrArg CubeSub.lift (zero_comp sub).symm).trans (CubeSub.lift_compose (zero 1) sub).symm)).trans
      ((input earlier face X).compose trajectory (zero 1).lift sub.lift).symm)

private theorem face_restrict {d e : Nat} (sample : (input earlier face X).At d)
    (visible : face.Holds (((authored earlier face).parameter.map X).apply sample)) (sub : CubeSub d e) :
    face.Holds (((authored earlier face).parameter.map X).apply ((input earlier face X).restrict sample sub)) :=
  (congrArg (fun value => face.Holds value) (((authored earlier face).parameter.map X).natural sample sub)).mp
    (face.stable visible sub)

private abbrev cap := (branch earlier face X false).apply
  ((input earlier face X).restrict (atVertex earlier face X trajectory false) (zero 1))

private theorem wall_lower (lower : face.Holds (((authored earlier face).parameter.map X).apply
    (atVertex earlier face X trajectory false))) (side : Bool) {e : Nat}
    (sub : CubeSub 1 e) (active : (Extent.newest 0 side).holds sub) :
    ((wall earlier face X trajectory side).endpoint false).value sub active =
      (carrier earlier face X).restrict (cap earlier face X trajectory) sub := by
  let bottom := atVertex earlier face X trajectory false
  have faces : (input earlier face X).restrict (repeated earlier face X trajectory e) (CubeSub.close false) =
      (input earlier face X).restrict bottom (zero e) :=
    (Box.end_restrict trajectory (zero e) false).symm
  have one := ((branch earlier face X side).natural (repeated earlier face X trajectory e) (CubeSub.close false)).trans
    (congrArg (branch earlier face X side).apply faces)
  have two := ((branch earlier face X false).natural ((input earlier face X).restrict bottom (zero 1)) sub).trans
    (((congrArg (branch earlier face X false).apply ((input earlier face X).compose bottom (zero 1) sub))).trans
      (congrArg (fun move => (branch earlier face X false).apply ((input earlier face X).restrict bottom move)) (zero_comp sub)))
  refine one.trans (?_ : _ = (branch earlier face X false).apply ((input earlier face X).restrict bottom (zero e))) |>.trans two.symm
  cases side
  · rfl
  · exact branches_agree earlier face X _ (face_restrict earlier face X bottom lower (zero e))

/-- Both side walls traverse the same base path. One is a retained
    proof and the other is the added constructor. Their lower faces
    agree precisely because the start is on the written guard. -/
def crossingBox (lower : face.Holds (((authored earlier face).parameter.map X).apply
    (atVertex earlier face X trajectory false))) : Box (projection earlier face X) 1 where
  parameter := repeated earlier face X trajectory 1
  extent := (Extent.newest 0 false).union (Extent.newest 0 true)
  cap := cap earlier face X trajectory
  side := walls earlier face X trajectory
  capAt := (congrArg (fun map => map.apply ((input earlier face X).restrict (atVertex earlier face X trajectory false) (zero 1)))
    (branch_over earlier face X false)).trans (Box.end_restrict trajectory (zero 1) false)
  sideAt sub active := by
    rcases active with first | next
    · exact (congrArg (projection earlier face X).apply (Wall.union_left _ _ (disjoint earlier face X trajectory) sub first)).trans
        (wall_over earlier face X trajectory false sub first)
    · exact (congrArg (projection earlier face X).apply (Wall.union_right _ _ (disjoint earlier face X trajectory) sub next)).trans
        (wall_over earlier face X trajectory true sub next)
  lower sub active := by
    rcases active with first | next
    · exact (congrArg (fun line => (carrier earlier face X).restrict line (CubeSub.close false))
        (Wall.union_left _ _ (disjoint earlier face X trajectory) sub first)).trans
        (wall_lower earlier face X trajectory lower false sub first)
    · exact (congrArg (fun line => (carrier earlier face X).restrict line (CubeSub.close false))
        (Wall.union_right _ _ (disjoint earlier face X trajectory) sub next)).trans
        (wall_lower earlier face X trajectory lower true sub next)

private theorem close_visible (side : Bool) :
    ((Extent.newest 0 false).union (Extent.newest 0 true)).holds (CubeSub.close side) := by
  cases side
  · exact .inl (Extent.newest_close_active 0 false)
  · exact .inr (Extent.newest_close_active 0 true)

private theorem crossing_upper (lower : face.Holds (((authored earlier face).parameter.map X).apply
    (atVertex earlier face X trajectory false))) (side : Bool) :
    ((crossingBox earlier face X trajectory lower).side.endpoint true).value (CubeSub.close side) (close_visible side) =
      (branch earlier face X side).apply (atVertex earlier face X trajectory true) := by
  have noAxes : zero 0 = CubeSub.identity := funext fun index => index.elim0
  have upper (s : Bool) : (carrier earlier face X).restrict
      ((branch earlier face X s).apply (repeated earlier face X trajectory 0)) (CubeSub.close true) =
      (branch earlier face X s).apply (atVertex earlier face X trajectory true) :=
    ((branch earlier face X s).natural (repeated earlier face X trajectory 0) (CubeSub.close true)).trans
      (congrArg (branch earlier face X s).apply
        ((Box.end_restrict trajectory (zero 0) true).symm.trans
          ((congrArg ((input earlier face X).restrict (atVertex earlier face X trajectory true)) noAxes).trans
            ((input earlier face X).identity (atVertex earlier face X trajectory true)))))
  cases side
  · exact (congrArg (fun line => (carrier earlier face X).restrict line (CubeSub.close true))
      (Wall.union_left _ _ (disjoint earlier face X trajectory) _ (Extent.newest_close_active 0 false))).trans (upper false)
  · exact (congrArg (fun line => (carrier earlier face X).restrict line (CubeSub.close true))
      (Wall.union_right _ _ (disjoint earlier face X trajectory) _ (Extent.newest_close_active 0 true))).trans (upper true)

private theorem no_crossing_cube (upper : ¬ face.Holds (((authored earlier face).parameter.map X).apply
    (atVertex earlier face X trajectory true))) (value : (carrier earlier face X).At 1)
    (left : (carrier earlier face X).restrict value (CubeSub.close false) =
      (branch earlier face X false).apply (atVertex earlier face X trajectory true))
    (right : (carrier earlier face X).restrict value (CubeSub.close true) =
      (branch earlier face X true).apply (atVertex earlier face X trajectory true)) : False := by
  induction value using Quot.ind with
  | mk which =>
    cases which with
    | inl old =>
      exact upper ((cell_eq_seed_iff earlier face X (atVertex earlier face X trajectory true)
        ((result earlier face X).restrict old (CubeSub.close true))).mp right.symm).1
    | inr added =>
      have fits : (input earlier face X).restrict added (CubeSub.close false) = atVertex earlier face X trajectory true := by
        have exactBase := congrArg (projection earlier face X).apply left
        exact exactBase.trans (congrArg (fun move => move.apply (atVertex earlier face X trajectory true))
          (branch_over earlier face X false))
      have equality : (cell earlier face X).apply (atVertex earlier face X trajectory true) =
          (seed earlier face X).apply ((chosen earlier face X).apply (atVertex earlier face X trajectory true)) :=
        (congrArg (cell earlier face X).apply fits).symm.trans left
      exact upper ((cell_eq_seed_iff earlier face X _ _).mp equality).1

/-- If the actual guard has a path from an included vertex to an
    excluded one, the literal raw free carrier is not already Kan. -/
theorem not_kan_of_crossing
    (lower : face.Holds (((authored earlier face).parameter.map X).apply
      (atVertex earlier face X trajectory false)))
    (upper : ¬ face.Holds (((authored earlier face).parameter.map X).apply
      (atVertex earlier face X trajectory true))) :
    ¬ Nonempty (Kan Cofibrations.original (projection earlier face X)) := by
  rintro ⟨kan⟩
  let box := crossingBox earlier face X trajectory lower
  let allowed := Cofibrations.original.union (Extent.newest_allowed 0 false) (Extent.newest_allowed 0 true)
  have left := kan.onSide box allowed (CubeSub.close false) (.inl (Extent.newest_close_active 0 false))
  have right := kan.onSide box allowed (CubeSub.close true) (.inr (Extent.newest_close_active 0 true))
  exact no_crossing_cube earlier face X trajectory upper (kan.compose box allowed)
    (left.trans (crossing_upper earlier face X trajectory lower false))
    (right.trans (crossing_upper earlier face X trajectory lower true))

/-- In the crossing case, a fibrant replacement cannot be strictly
    universal even when tested only against all Boolean degree probes. -/
theorem no_strict_probe_reflection
    (lower : face.Holds (((authored earlier face).parameter.map X).apply
      (atVertex earlier face X trajectory false)))
    (upper : ¬ face.Holds (((authored earlier face).parameter.map X).apply
      (atVertex earlier face X trajectory true)))
    (replacement : Fibrant.{u+1,u} (input earlier face X))
    (unit : FamilyMap (projection earlier face X) replacement.family.projection (Map.identityMap _))
    (tests : ∀ rank : Nat, SignatureDegreeProbeFibrations.Bijective
      (SignatureDegreeProbeFibrations.precompose (first := projection earlier face X) (next := replacement.family.projection)
        unit.value (Map.equal_of_apply_eq unit.over) rank)) :
    False :=
  not_kan_of_crossing earlier face X trajectory lower upper
    ⟨SignatureDegreeProbeFibrations.reflectedKan unit.value (Map.equal_of_apply_eq unit.over) tests replacement.kan⟩

end Crossing

variable {annotation : RawTerm} (written : CheckedRefl earlier annotation)

/-- The retracted cell at each original guard cube decodes to the
    exact earlier checker-selected lexical proof. -/
theorem original_guard_replays {d : Nat} (cube : ((onFace site face).input.space X).At d) :
    let named := ((nameGuard earlier face).map X).apply ((chosenGuard earlier face X).apply cube)
    (nativeObservation (P := P) X).apply (((decode earlier face).map X).apply
      ((retraction earlier face X).value.apply ((cell earlier face X).apply ((includeGuard (authored earlier face) X).apply named)))) =
      (universeRead written.code.name).apply
        (((SignatureNativeLocalizedJReflexivity.identity earlier written).proofDecode.apply
          ((SignatureNativeLocalizedJReflexivity.member earlier written).term.name.apply (((onFace site face).chart X).apply cube))).2.value) :=
  original_proof_reads earlier face written X cube

end
end NatCubical.Glue.Sections.SignatureNativeFullGuardedJAttachment

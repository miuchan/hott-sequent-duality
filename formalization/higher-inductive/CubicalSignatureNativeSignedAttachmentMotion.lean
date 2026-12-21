import CubicalSignatureNativeAttachmentCylinderMaps

namespace NatCubical.Glue.Sections.SignatureNativeAttachmentCylinder

open BoundSides (CubeSub Dimension)
open SignatureIdentityCompiler (Context)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativeGuardedCellFilling (faceContext inclusion)
open SignatureNativePrefixRelativeMapSpaces (Product fst snd)
open SignatureNativePathInputRule (Clock clockGuard)
open SignatureNativeClockEndpoints (readSign readSign_end clockGuard_iff)
open RelativeMapHomotopy (endPosition)
open SignatureNativePrefixAttachmentTestMaps (CartesianUnion)
open SignatureNativePrefixTestArities (Tests)
open SignatureNativePrefixSliceTestHomotopies (Laws)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators (ContractedFibres)

universe u

noncomputable section

abbrev toVertex (T : Context.{u}) : Map T onePoint.{u+1} := ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩

private def moveClock (side : Bool) (old : Dimension d) : Dimension (d+1) :=
  if side then .join (old.subst CubeSub.weaken) (.literal 0 false)
  else .meet (old.subst CubeSub.weaken) (.literal 0 true)

private theorem moveClock_congruent (side : Bool) {first next : CubeSub 1 d} (same : CubeEquivalent first next) :
    CubeEquivalent (fun (_ : Fin 1) => moveClock side (first 0)) (fun _ => moveClock side (next 0)) := by
  intro index value
  have agrees := same.after (CubeSub.weaken : CubeSub d (d+1)) 0 value
  cases side
  · exact congrArg (fun old => old && value (0, true)) agrees
  · exact congrArg (fun old => old || value (0, false)) agrees

private def clockLine (side : Bool) (point : Clock.{u}.At d) : Clock.{u}.At (d+1) :=
  ⟨Quot.lift (fun named : CubeSub 1 d => Quot.mk _ (fun _ => moveClock side (named 0)))
    (fun _ _ same => Quot.sound (moveClock_congruent side same)) point.down⟩

private theorem clockLine_lower (side : Bool) (point : Clock.{u}.At d) :
    Clock.restrict (clockLine side point) (CubeSub.close false) = (clockEnd side).apply PUnit.unit := by
  rcases point with ⟨name⟩
  induction name using Quot.inductionOn with
  | _ name =>
    apply congrArg ULift.up
    apply Quot.sound
    intro _ value
    cases side
    · change ((((name 0).subst CubeSub.weaken).subst (CubeSub.close false)).erase.eval value && false) = false
      exact Bool.and_false _
    · change ((((name 0).subst CubeSub.weaken).subst (CubeSub.close false)).erase.eval value || true) = true
      exact Bool.or_true _

private theorem clockLine_upper (side : Bool) (point : Clock.{u}.At d) :
    Clock.restrict (clockLine side point) (CubeSub.close true) = point := by
  rcases point with ⟨name⟩
  induction name using Quot.inductionOn with
  | _ name =>
    apply congrArg ULift.up
    apply Quot.sound
    intro axis value
    have retained : ((name 0).subst CubeSub.weaken).subst (CubeSub.close true) = name 0 := by
      rw [Dimension.subst_compose, weaken_close, Dimension.subst_identity]
    have reads : (name 0).erase.eval value = (name axis).erase.eval value := by rw [show axis = 0 from Subsingleton.elim _ _]
    cases side
    · change ((((name 0).subst CubeSub.weaken).subst (CubeSub.close true)).erase.eval value && true) = _
      rw [retained, Bool.and_true]
      exact reads
    · change ((((name 0).subst CubeSub.weaken).subst (CubeSub.close true)).erase.eval value || false) = _
      rw [retained, Bool.or_false]
      exact reads

private theorem clockLine_natural (side : Bool) (point : Clock.{u}.At d) (sub : CubeSub d e) :
    Clock.restrict (clockLine side point) sub.lift = clockLine side (Clock.restrict point sub) := by
  rcases point with ⟨name⟩
  induction name using Quot.inductionOn with
  | _ name =>
    apply congrArg ULift.up
    apply congrArg (Quot.mk _)
    funext axis
    have reads : ((name 0).subst CubeSub.weaken).subst sub.lift = ((name 0).subst sub).subst CubeSub.weaken := by
      rw [Dimension.subst_compose, weaken_lift, Dimension.subst_compose]
    cases side
    · change Dimension.meet (((name 0).subst CubeSub.weaken).subst sub.lift) (.literal 0 true) =
        Dimension.meet (((name 0).subst sub).subst CubeSub.weaken) (.literal 0 true)
      rw [reads]
    · change Dimension.join (((name 0).subst CubeSub.weaken).subst sub.lift) (.literal 0 false) =
        Dimension.join (((name 0).subst sub).subst CubeSub.weaken) (.literal 0 false)
      rw [reads]

/-- Both signed points are real cubical centres of the interval. -/
def clockContraction (side : Bool) : ContractedFibres (toVertex Clock.{u}) where
  centre := clockEnd side
  sectionAt point := by cases point; rfl
  line := clockLine side
  overLine _ := rfl
  lower := clockLine_lower side
  upper := clockLine_upper side
  natural := clockLine_natural side

theorem clockEnd_weak {test : Tests.{u}} (laws : Laws test) (side : Bool) : test.weak (clockEnd.{u} side) := by
  let contract := clockContraction.{u} side
  let projection := toVertex Clock.{u}
  let line : RelativeMapHomotopy projection projection := ⟨contract.line, contract.overLine, contract.natural⟩
  have start : (line.atEnd false).value = projection.thenMap (clockEnd side) := Map.equal_of_apply_eq contract.lower
  have finish : (line.atEnd true).value = Map.identityMap _ := Map.equal_of_apply_eq contract.upper
  have retraction : (clockEnd side).thenMap projection = Map.identityMap _ := Map.equal_of_apply_eq contract.sectionAt
  exact laws.inverseWeak _ _ (retraction.symm ▸ laws.identity _)
    (start ▸ (laws.sameCylinder line).mpr (finish.symm ▸ laws.identity _))

section OppositeAttachments

abbrev Signed := faceContext clockGuard.{u}

abbrev guardMap : Map Signed.{u} Clock.{u} := inclusion clockGuard

/-- Attach the same whole interval with both ends at a moving vertex
    of the original interval seed. -/
abbrev moveVertex : Map (Product Signed.{u} Clock.{u}) Clock.{u} := snd Signed Clock

theorem opposite_boundaries : endpoint moveVertex.{u} false ≠ endpoint moveVertex.{u} true := by
  intro equal
  let site : Signed.{u}.At 0 := ⟨⟨endPosition false⟩, (clockGuard_iff.{u} _).mpr ⟨false, rfl⟩⟩
  have names : endPosition (e := 0) false = endPosition true := congrArg (fun map => (map.apply site).down) equal
  exact Bool.noConfusion ((readSign_end false).symm.trans ((congrArg readSign names).trans (readSign_end true)))

theorem opposite_attachment_weak {test : Tests.{u}} (homotopy : Laws test)
    (laws : SignatureNativePrefixRecursiveCellAcyclic.Laws test.weak) (cartesian : CartesianUnion test) :
    test.weak (enter guardMap.{u} moveVertex false) ∧ test.weak (enter guardMap.{u} moveVertex true) :=
  ⟨enter_weak guardMap moveVertex false (fun _ _ _ same => Subtype.ext same) laws cartesian (clockEnd_weak homotopy false),
    enter_weak guardMap moveVertex true (fun _ _ _ same => Subtype.ext same) laws cartesian (clockEnd_weak homotopy true)⟩

end OppositeAttachments
end
end NatCubical.Glue.Sections.SignatureNativeAttachmentCylinder

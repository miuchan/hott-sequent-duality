import SyntacticCwFHoTTJudgmentalConvertedDisplayPullback
import SyntacticCwFHoTTJudgmentalIdentityRoofBaseChange

namespace SyntacticCwF.HoTTComprehension.Judgmental.Identities.WrittenPathBaseChange

open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Pullback)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)
open ConvertedDisplayPullback (writtenLift writtenLift_coordinates writtenLift_projection)
open HoTTJudgments (TypeEquality TermEquality HasTerm weaken substitute_projection substitute_identityType)

noncomputable section

local infixr:70 " ≫ " => Judgmental.comp

variable {Γ Δ : TelescopeContext} {A : TypeAt Γ} {B : TypeAt Δ} (u : Hom Δ Γ)
  (same : TypeEquality Δ.written B.val (pullType A u).val)

private theorem weakens {X : TelescopeContext} {first next : TypeAt X} (same : TypeEquality X.written first.val next.val) :
    TypeEquality (extend first).written (weaken first.val) (weaken next.val) := by
  have result := same.substitute (project first).property
  change TypeEquality (extend first).written
    (first.val.substitute (RawBinders.Substitution.projection X.size))
    (next.val.substitute (RawBinders.Substitution.projection X.size)) at result
  simpa only [substitute_projection] using result

/-- Reindex the first actual endpoint coordinate, with the given
    conversion of its carrier. -/
def memberLift : Hom (extend B) (extend A) := writtenLift u same

private theorem endpointTypeCheck :
    TypeEquality (extend B).written (endpointType B).val (pullType (endpointType A) (memberLift u same)).val := by
  have declared := weakens same
  change TypeEquality (extend B).written (weaken B.val) ((weaken A.val).substitute (memberLift u same).val)
  rw [show (memberLift u same).val = u.val.lift from writtenLift_coordinates u same, HoTTRaw.weaken_lift]
  exact declared

/-- Reindex the two original endpoints by two exact lifts of the
    original base tuple. -/
def endpointLift : Hom (endpoints B) (endpoints A) :=
  writtenLift (memberLift u same) (endpointTypeCheck u same)

theorem endpointLift_coordinates : (endpointLift u same).val = u.val.lift.lift :=
  (writtenLift_coordinates _ _).trans (congrArg RawBinders.Substitution.lift (writtenLift_coordinates u same))

theorem endpointLift_left :
    thenDo (endpointLift u same) (leftEndpoint A) = thenDo (leftEndpoint B) (memberLift u same) :=
  writtenLift_projection (memberLift u same) (endpointTypeCheck u same)

theorem endpointLift_right :
    thenDo (endpointLift u same) (rightEndpoint A) = thenDo (rightEndpoint B) (memberLift u same) := by
  apply Subtype.ext
  change (rightEndpoint A).val.thenDo (endpointLift u same).val =
    (memberLift u same).val.thenDo (rightEndpoint B).val
  rw [endpointLift_coordinates, show (memberLift u same).val = u.val.lift from writtenLift_coordinates u same]
  funext i
  refine Fin.cases rfl (fun previous => ?_) i
  change ((u.val previous).rename Fin.succ).rename Fin.succ =
    ((u.val previous).rename Fin.succ).substitute (rightEndpoint B).val
  rw [RawBinders.Expr.substitute_rename]
  exact (RawBinders.Expr.rename_comp Fin.succ Fin.succ (u.val previous)).trans
    (RawBinders.Expr.substitute_variables (fun i => i.succ.succ) (u.val previous)).symm

private theorem pathTypeCheck :
    TypeEquality (endpoints B).written (pathType B).val (pullType (pathType A) (endpointLift u same)).val := by
  have pulled := (weakens same).substitute (project (endpointType B)).property
  have carrier :
      TypeEquality (endpoints B).written (weaken (weaken B.val)) (weaken (weaken (pullType A u).val)) := by
    change TypeEquality (endpoints B).written
      ((weaken B.val).substitute (RawBinders.Substitution.projection (Δ.size+1)))
      ((weaken (pullType A u).val).substitute (RawBinders.Substitution.projection (Δ.size+1))) at pulled
    simpa only [substitute_projection] using pulled
  let first : HoTTRaw.Term (Δ.size+2) := .var (0 : Fin (Δ.size+1)).succ
  let next : HoTTRaw.Term (Δ.size+2) := .var 0
  have checkedFirst : HasTerm (endpoints B).written first (weaken (weaken B.val)) :=
    .var (0 : Fin (Δ.size+1)).succ (endpoints B).formed
  have checkedNext : HasTerm (endpoints B).written next (weaken (weaken B.val)) := .var 0 (endpoints B).formed
  change TypeEquality (endpoints B).written (HoTTJudgments.identityHypothesis B.val)
    ((HoTTJudgments.identityHypothesis A.val).substitute (endpointLift u same).val)
  rw [endpointLift_coordinates]
  unfold HoTTJudgments.identityHypothesis
  rw [substitute_identityType, HoTTRaw.weaken_lift, HoTTRaw.weaken_lift]
  exact .identityCongr carrier (.refl checkedFirst) (.refl checkedNext)

/-- Reindex the actual proof coordinate over the two moved endpoints.
    The term of identity type is transported by judgmental conversion. -/
def pathLift : Hom (pathContext B) (pathContext A) :=
  writtenLift (endpointLift u same) (pathTypeCheck u same)

theorem pathLift_coordinates : (pathLift u same).val = u.val.lift.lift.lift :=
  (writtenLift_coordinates _ _).trans (congrArg RawBinders.Substitution.lift (endpointLift_coordinates u same))

theorem pathLift_ends :
    thenDo (pathLift u same) (project (pathType A)) = thenDo (project (pathType B)) (endpointLift u same) :=
  writtenLift_projection (endpointLift u same) (pathTypeCheck u same)

def memberSquare : Pullback (D := category) (classOf u) (classOf (project A)) :=
  ConvertedDisplayPullback.pullback u same

/-- The original two-endpoint context is a pullback over the base
    along the actual written substitution, with no replacement of
    the original two-coordinate telescope. -/
def endpointSquare : Pullback (D := category) (classOf u) (endpointObject A).projection :=
  pastePullbacks (memberSquare u same) (ConvertedDisplayPullback.pullback (memberLift u same) (endpointTypeCheck u same))

theorem endpointSquare_left : (endpointSquare u same).left = (endpointObject B).projection := rfl

theorem endpointSquare_right : (endpointSquare u same).right = classOf (endpointLift u same) := rfl

/-- The original whole J telescope, including its proof coordinate, is
    the pullback of the original whole path display. -/
def pathSquare : Pullback (D := category) (classOf u) (wholePathObject A).projection :=
  pastePullbacks (endpointSquare u same) (ConvertedDisplayPullback.pullback (endpointLift u same) (pathTypeCheck u same))

theorem pathSquare_left : (pathSquare u same).left = (wholePathObject B).projection := rfl

theorem pathSquare_right : (pathSquare u same).right = classOf (pathLift u same) := rfl

private abbrev fromReflexivity := thenDo (relativePath B).refl (pathLift u same)
private abbrev toReflexivity := thenDo (memberLift u same) (relativePath A).refl

private theorem reflexivityPrefixes :
    thenDo (fromReflexivity u same) (project (pathType A)) =
      thenDo (toReflexivity u same) (project (pathType A)) := by
  let start := (relativePath B).refl
  let oldRefl := (relativePath A).refl
  let p := project (pathType A)
  let q := project (pathType B)
  let t := pathLift u same
  let e := endpointLift u same
  let m := memberLift u same
  have both (left : Hom (endpoints A) (extend A)) (right : Hom (endpoints B) (extend B))
      (l : thenDo e left = thenDo right m)
      (rl : thenDo oldRefl (thenDo p left) = identity (extend A))
      (rr : thenDo start (thenDo q right) = identity (extend B)) :
      thenDo (thenDo (thenDo start t) p) left = thenDo (thenDo (thenDo m oldRefl) p) left := by
    have first : thenDo (thenDo (thenDo start t) p) left = m :=
      (congrArg (fun f => thenDo f left) (contexts.assoc start t p)).trans
        ((congrArg (fun f => thenDo (thenDo start f) left) (pathLift_ends u same)).trans
          ((contexts.assoc start (thenDo q e) left).trans
            ((congrArg (thenDo start) (contexts.assoc q e left)).trans
              ((congrArg (fun f => thenDo start (thenDo q f)) l).trans
                ((congrArg (thenDo start) (contexts.assoc q right m).symm).trans
                  ((contexts.assoc start (thenDo q right) m).symm.trans
                    ((congrArg (fun f => thenDo f m) rr).trans (contexts.id_then m))))))))
    have next : thenDo (thenDo (thenDo m oldRefl) p) left = m :=
      (congrArg (fun f => thenDo f left) (contexts.assoc m oldRefl p)).trans
        ((contexts.assoc m (thenDo oldRefl p) left).trans
          ((congrArg (thenDo m) (contexts.assoc oldRefl p left)).trans
            ((congrArg (thenDo m) rl).trans (contexts.then_id m))))
    exact first.trans next.symm
  exact endpoints_ext A
    (both (leftEndpoint A) (leftEndpoint B) (endpointLift_left u same) (relativePath A).refl_source (relativePath B).refl_source)
    (both (rightEndpoint A) (rightEndpoint B) (endpointLift_right u same) (relativePath A).refl_target (relativePath B).refl_target)

private theorem fromReflexivity_last :
    (member (pathType A) (fromReflexivity u same)).val = HoTTRaw.refl (weaken B.val) (.var 0) := by
  change ((pathLift u same).val.thenDo (relativePath B).refl.val) 0 = _
  rw [pathLift_coordinates]
  rfl

private theorem toReflexivity_last :
    (member (pathType A) (toReflexivity u same)).val = HoTTRaw.refl (weaken (pullType A u).val) (.var 0) := by
  change ((relativePath A).refl.val.thenDo (memberLift u same).val) 0 = _
  rw [show (memberLift u same).val = u.val.lift from writtenLift_coordinates u same]
  change (HoTTRaw.refl (weaken A.val) (.var 0)).substitute u.val.lift = _
  rw [HoTTRaw.substitute_refl, HoTTRaw.weaken_lift]
  rfl

/-- The original reflexive substitution commutes with the reindexed
    whole path display in the judgmental quotient. The newest proof
    uses typed congruence for its possibly changed carrier annotation. -/
theorem pathLift_reflexivity :
    classOf (relativePath B).refl ≫ classOf (pathLift u same) =
      classOf (memberLift u same) ≫ classOf (relativePath A).refl := by
  apply class_eq_iff.mpr
  let old := fromReflexivity u same
  let new := toReflexivity u same
  let p := pathType A
  let first := member p old
  let next := member p new
  have types := reflexivityPrefixes u same
  apply CoordinatesEqual.extension_ext p (types ▸ CoordinatesEqual.refl _)
  have carrier := weakens same
  have checked : HasTerm (extend B).written (.var 0) (weaken B.val) := .var 0 (extend B).formed
  have left : HasTerm (extend B).written (HoTTRaw.refl (weaken B.val) (.var 0)) (pullType p (thenDo old (project p))).val :=
    (fromReflexivity_last u same) ▸ first.property
  have right : HasTerm (extend B).written (HoTTRaw.refl (weaken (pullType A u).val) (.var 0))
      (pullType p (thenDo old (project p))).val :=
    types.symm ▸ (toReflexivity_last u same) ▸ next.property
  exact (fromReflexivity_last u same).symm ▸ (toReflexivity_last u same).symm ▸
    TermEquality.reflexivityCongr carrier (.refl checked) left right

end
end SyntacticCwF.HoTTComprehension.Judgmental.Identities.WrittenPathBaseChange

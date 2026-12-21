import CubicalSignatureNativeGuardedTwoSidedPathRefinements
import CubicalSignatureNativeGuardedRankedRegrouping
import CubicalSignatureNativeUniverseCotensorContraction

namespace NatCubical.Glue.Sections.SignatureNativeGuardedOneClockComparison

open BoundSides (CubeSub Dimension)
open CCHMGeometry (Formula)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixGuardedEndpoints (Rule Model Arrow GuardedRoof category)
open SignatureNativeGuardedChoiceProjection (Strict evaluate includeStrict includeStrict_evaluate)
open SignatureNativeGuardedRankedRules (ruleAt constant constantArrow realize interpret realize_interpret)
open SignatureNativeGuardedRankedRegrouping (constantRoofs includeStrict_realize)
open SignatureNativeGuardedWholeFieldPaths (atEnd exterior_end)
open SignatureNativeGuardedWholeFieldPathMaps (Actions)
open SignatureNativeGuardedTwoSidedPathRefinements (signed_readbacks)
open SignatureNativeSmallAttachmentRoofRealizationComparison (NerveEquivalence)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap)
open SignatureAlgebraMapCubes (forget)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open RoofNerves
open OperationalHypercovers (Cocycle)
open SignatureGraphRoofPostcomparison (render)

universe u

noncomputable section

private def clockMeet {d : Nat} (a b : (representable 1).At d) : (representable 1).At d :=
  (cubeMap (SignatureNativeUniverseCotensorContraction.clock 1)).apply (SignatureNativeTorusSquareCubeChart.fuse b a)

private theorem clockMeet_restrict {d e : Nat} (a b : (representable 1).At d) (sub : CubeSub d e) :
    (representable 1).restrict (clockMeet a b) sub =
      clockMeet ((representable 1).restrict a sub) ((representable 1).restrict b sub) :=
  ((cubeMap (SignatureNativeUniverseCotensorContraction.clock 1)).natural _ sub).trans
    (congrArg (cubeMap (SignatureNativeUniverseCotensorContraction.clock 1)).apply
      (SignatureNativeTorusSquareCubeChart.fuse_restrict b a sub))

private theorem clockMeet_end {d : Nat} (a : (representable 1).At d) (side : Bool) :
    clockMeet a (RelativeMapHomotopy.endPosition side) = if side then a else RelativeMapHomotopy.endPosition false := by
  induction a using Quot.ind with
  | mk a =>
    cases side <;> apply Quot.sound <;> intro axis valuation
    · change (Dimension.meet (a axis) .bottom).erase.eval valuation = Dimension.bottom.erase.eval valuation
      simp [Dimension.erase, Formula.eval]
    · change (Dimension.meet (a axis) .top).erase.eval valuation = (a axis).erase.eval valuation
      simp [Dimension.erase, Formula.eval]

/-- The two exterior clocks meet and the actual arity probe is fixed. -/
def shrink (A : Context.{u}) : Map (Cylinder (Cylinder A)) (Cylinder A) where
  apply point := (point.1.1, clockMeet point.1.2 point.2)
  natural point sub := Prod.ext rfl (clockMeet_restrict point.1.2 point.2 sub)

theorem shrink_lower (A : Context.{u}) : (endpointMap (Cylinder A) false).thenMap (shrink A) =
    (forget A 1).thenMap (endpointMap A false) :=
  Map.equal_of_apply_eq fun p => Prod.ext rfl (clockMeet_end p.2 false)

theorem shrink_upper (A : Context.{u}) : (endpointMap (Cylinder A) true).thenMap (shrink A) = Map.identityMap (Cylinder A) :=
  Map.equal_of_apply_eq fun p => Prod.ext rfl (clockMeet_end p.2 true)

variable {B : Context.{u}} {old : Prefix B} {D : Shape old.paths} {entry : Endpoint D} {motion : Motions entry}
  (rule : Rule entry motion)

/-- The same path action works after adjoining any stationary exterior
    clock block to the input. No extra old models or marks are needed. -/
def clockedActions (rank : Nat) (action : Actions rule) : Actions (ruleAt rule rank) where
  arrow f := ⟨(action.arrow f).value, (action.arrow f).lower, (action.arrow f).upper,
    Map.equal_of_apply_eq fun point => Prod.ext (congrArg (fun map => map.apply point.1) (action.arrow f).arity) rfl,
    (action.arrow f).result⟩
  identity := action.identity
  compose := action.compose
  upperMarked := action.upperMarked

private abbrev One := ruleAt rule 1
private abbrev Two := ruleAt (One rule) 1

private def sweepModel (chosen : Model (One rule)) : Model (Two rule) where
  old := chosen.old
  value := (shrink (rule.input.space chosen.old)).thenMap chosen.value
  over := congrArg (shrink (rule.input.space chosen.old)).thenMap chosen.over
  onBoundary := Map.equal_of_apply_eq fun point =>
    congrArg (fun map => map.apply ⟨(shrink (rule.input.space chosen.old)).apply point.val, point.property⟩) chosen.onBoundary

private def sweepArrow {X Y : Model (One rule)} (arrow : Arrow X Y) : Arrow (sweepModel rule X) (sweepModel rule Y) :=
  ⟨arrow.old, congrArg (shrink (rule.input.space X.old)).thenMap arrow.preserves⟩

private def sweepModels : Functor (category (One rule)) (category (Two rule)) where
  obj := sweepModel rule
  map := sweepArrow rule
  map_id _ := Arrow.ext rfl
  map_comp _ _ := Arrow.ext rfl

variable (source target : Model rule)

private abbrev ClockedStrict := Strict (constant rule 1 source) (constant rule 1 target)
private abbrev ClockedRanked := SignatureNativeGuardedChoiceNerve.category (constant rule 1 source) (constant rule 1 target) 1

private def sweepRoofs : Functor (ClockedStrict rule source target)
    (Strict (constant (One rule) 1 (constant rule 1 source)) (constant (One rule) 1 (constant rule 1 target))) :=
  let mark {X Y : Model (One rule)} (f : Arrow X Y) := old.Marked f.old
  let mark₂ {X Y : Model (Two rule)} (f : Arrow X Y) := old.Marked f.old
  render (sweepModels rule) mark mark₂ (fun _ covered => covered) (constant rule 1 source) (constant rule 1 target)

private def sweep : Functor (ClockedStrict rule source target) (ClockedRanked rule source target) :=
  (sweepRoofs rule source target).comp (interpret (constant rule 1 source) (constant rule 1 target))

private abbrev evaluateAt (side : Bool) := evaluate (constant rule 1 source) (constant rule 1 target) (CubeSub.close side : CubeSub 1 0)
private abbrev originalEnd (side : Bool) := (interpret (rank := 1) source target).comp (evaluate source target (CubeSub.close side : CubeSub 1 0))

private theorem strictRoof_ext {R : Rule entry motion} {X Y : Model R} {a b : GuardedRoof X Y}
    (earlier : a.apex.old = b.apex.old) (value : HEq a.apex.value b.apex.value)
    (first : HEq a.left.old b.left.old) (second : HEq a.right.old b.right.old) : a = b := by
  rcases a with ⟨⟨a, av, ai, ag⟩, ⟨al, alp⟩, ⟨ar, arp⟩, am⟩
  rcases b with ⟨⟨b, bv, bi, bg⟩, ⟨bl, blp⟩, ⟨br, brp⟩, bm⟩
  change a = b at earlier
  cases earlier
  cases eq_of_heq value
  cases eq_of_heq first
  cases eq_of_heq second
  rfl

private theorem strictRef_ext {R : Rule entry motion} {X Y : Model R} {a b c d : GuardedRoof X Y}
    (first : a = c) (last : b = d) {f : (Strict X Y).Hom a b} {g : (Strict X Y).Hom c d}
    (earlier : HEq f.value.old g.value.old) : HEq f g := by
  cases first
  cases last
  exact heq_of_eq (Cocycle.Refinement.ext (D := category R) (fun {_ _} f => old.Marked f.old) (Arrow.ext (eq_of_heq earlier)))

private theorem sweep_apex (roof : (ClockedStrict rule source target).Obj) (side : Bool) :
    ((evaluateAt rule source target side).obj ((sweep rule source target).obj roof)).apex.value =
      ((endpointMap (Cylinder (rule.input.space roof.apex.old)) side).thenMap (shrink (rule.input.space roof.apex.old))).thenMap roof.apex.value :=
  exterior_end ((sweep rule source target).obj roof) side

private theorem sweep_at_upper : (sweep rule source target).comp (evaluateAt rule source target true) =
    Nerve.identity (ClockedStrict rule source target) := by
  have objects (roof : (ClockedStrict rule source target).Obj) :
      (evaluateAt rule source target true).obj ((sweep rule source target).obj roof) = roof :=
    strictRoof_ext rfl (heq_of_eq ((sweep_apex rule source target roof true).trans
      (congrArg (fun map => map.thenMap roof.apex.value) (shrink_upper (rule.input.space roof.apex.old))))) HEq.rfl HEq.rfl
  exact Functor.ext_pointwise objects (fun {a b} _ => strictRef_ext (objects a) (objects b) HEq.rfl)

private theorem sweep_at_lower : (sweep rule source target).comp (evaluateAt rule source target false) =
    (originalEnd rule source target false).comp (constantRoofs rule 1 source target) := by
  have objects (roof : (ClockedStrict rule source target).Obj) :
      (evaluateAt rule source target false).obj ((sweep rule source target).obj roof) =
        (constantRoofs rule 1 source target).obj ((originalEnd rule source target false).obj roof) := by
    have prior : ((originalEnd rule source target false).obj roof).apex.value =
        (endpointMap (rule.input.space roof.apex.old) false).thenMap roof.apex.value :=
      exterior_end ((interpret source target).obj roof) false
    exact strictRoof_ext rfl (heq_of_eq ((sweep_apex rule source target roof false).trans
      ((congrArg (fun map => map.thenMap roof.apex.value) (shrink_lower (rule.input.space roof.apex.old))).trans
        (congrArg (forget (rule.input.space roof.apex.old) 1).thenMap prior).symm))) HEq.rfl HEq.rfl
  exact Functor.ext_pointwise objects (fun {a b} _ => strictRef_ext (objects a) (objects b) HEq.rfl)

variable (names : Naming entry motion) (base : old.Supported D) (support : EndpointSupport old entry) (actions : Actions rule)

/-- The original constant one-clock comparison has a full simplicial
    inverse. The inverse evaluates at the lower vertex. The meet
    contraction is realized by three actual guarded refinements. -/
def constantEquivalence : NerveEquivalence (constantRoofs rule 1 source target) where
  back := originalEnd rule source target false
  before := by
    have reads : (constantRoofs rule 1 source target).comp (originalEnd rule source target false) = Nerve.identity (Strict source target) := by
      rw [← includeStrict_realize]
      change ((includeStrict source target).atRank 1).comp
        (((realize source target).comp (interpret source target)).comp (evaluate source target (CubeSub.close false))) = _
      rw [realize_interpret]
      exact includeStrict_evaluate source target _
    exact reads.symm ▸ .refl _
  after := by
    have comparison := signed_readbacks (constant rule 1 source) (constant rule 1 target) names base support
      (clockedActions rule 1 actions)
    have swept := comparison.whiskerBefore (sweep rule source target)
    exact (sweep_at_upper rule source target) ▸ ((sweep_at_lower rule source target) ▸ swept)

/-- The inclusion of the strict guarded nerve has a simplicial inverse
    in every exterior rank when actual old path actions are available. -/
def allRanks := SignatureNativeGuardedRankedRegrouping.allRanks rule source target
  (constantEquivalence rule source target names base support actions)
  (fun n => constantEquivalence (ruleAt rule (n+1)) (constant rule (n+1) source) (constant rule (n+1) target)
    names base support (clockedActions rule (n+1) actions))

end
end NatCubical.Glue.Sections.SignatureNativeGuardedOneClockComparison

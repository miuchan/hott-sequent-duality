import CubicalLexicalDirectNamedWallErasureJoins
import CubicalLexicalDirectKanResidualAliasPeaks

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open CutBoundary (fullWallTarget upperWallCut)
open SimpleFunctions (ReductionJoin ReductionPath)

variable {host : Host} {context : Presheaf.{0}} {scope : Telescope context n} {decls : VariableDeclarations scope}

abbrev WallRankLt : (Nat × Nat × Nat) → (Nat × Nat × Nat) → Prop :=
  Prod.Lex Nat.lt (Prod.Lex Nat.lt Nat.lt)

private theorem wallRank_cases (first next : Nat × Nat × Nat) :
    WallRankLt next first ↔
      next.1 < first.1 ∨ (next.1 = first.1 ∧
        (next.2.1 < first.2.1 ∨ (next.2.1 = first.2.1 ∧ next.2.2 < first.2.2))) := by
  unfold WallRankLt
  rw [Prod.lex_def, Prod.lex_def]
  exact Iff.rfl

theorem wallRank_trichotomy (first next : Nat × Nat × Nat) :
    WallRankLt first next ∨ first = next ∨ WallRankLt next first := by
  rcases Nat.lt_trichotomy first.1 next.1 with lower | same | higher
  · exact .inl (.left _ _ lower)
  · rcases Nat.lt_trichotomy first.2.1 next.2.1 with lower | sameCost | higher
    · exact .inl (Prod.lex_def.mpr (.inr ⟨same, .left _ _ lower⟩))
    · rcases Nat.lt_trichotomy first.2.2 next.2.2 with lower | sameLabel | higher
      · exact .inl ((wallRank_cases next first).mpr (.inr ⟨same, .inr ⟨sameCost, lower⟩⟩))
      · exact .inr (.inl (Prod.ext same (Prod.ext sameCost sameLabel)))
      · exact .inr (.inr ((wallRank_cases first next).mpr (.inr ⟨same.symm, .inr ⟨sameCost.symm, higher⟩⟩)))
    · exact .inr (.inr (Prod.lex_def.mpr (.inr ⟨same.symm, .left _ _ higher⟩)))
  · exact .inr (.inr (.left _ _ higher))

private theorem wallRank_trans {a b c : Nat × Nat × Nat}
    (first : WallRankLt a b) (next : WallRankLt b c) : WallRankLt a c := by
  have ab := (wallRank_cases b a).mp first
  have bc := (wallRank_cases c b).mp next
  apply (wallRank_cases c a).mpr
  omega

private structure ComparableWallRank where
  value : Nat × Nat × Nat

private instance : LE ComparableWallRank :=
  ⟨fun a b => a.value = b.value ∨ WallRankLt a.value b.value⟩

private instance : DecidableLE ComparableWallRank := fun a b =>
  letI : Decidable (WallRankLt a.value b.value) := decidable_of_iff _ (wallRank_cases b.value a.value).symm
  show Decidable (a.value = b.value ∨ WallRankLt a.value b.value) from inferInstance

private instance : Std.IsLinearPreorder ComparableWallRank where
  le_refl _ := .inl rfl
  le_trans _ _ _ first next := by
    rcases first with same | lower <;> rcases next with again | later
    · exact .inl (same.trans again)
    · exact .inr (same.symm ▸ later)
    · exact .inr (again ▸ lower)
    · exact .inr (wallRank_trans lower later)
  le_total first next := by
    rcases wallRank_trichotomy first.value next.value with prior | equal | later
    · exact .inl (.inr prior)
    · exact .inl (.inl equal)
    · exact .inr (.inr later)

private theorem wallWeight_equal_at {arity : Nat} {before after : Fin arity → Nat} (index : Fin arity)
    (chosen : after index = before index) (unchanged : ∀ j, j ≠ index → before j = after j) :
    wallWeight after = wallWeight before := by
  have same : after = before := by
    funext j
    by_cases atIndex : j = index
    · subst j
      exact chosen
    · exact (unchanged j atIndex).symm
  rw [same]

/-- The existing triple residual order lifts through every actual
term context. A decreased primary counter places no condition on
the subordinate counters. At a Kan wall only the selected row changes. -/
theorem ContextStep.liftWallRank {rule : RootRelation}
    (decreases : ∀ {c : Presheaf.{0}} {k : Nat} {s : Telescope c k} {ds : VariableDeclarations s}
      {a b : CutSource s ds}, rule.moves a b → WallRankLt (fullWallResidualRank b) (fullWallResidualRank a))
    {first next : CutSource scope decls} (step : ContextStep rule first next) :
    WallRankLt (fullWallResidualRank next) (fullWallResidualRank first) := by
  have measured : next.reductionWeight < first.reductionWeight ∨
      (next.reductionWeight = first.reductionWeight ∧
        (ascriptionCost writtenFormationRank next < ascriptionCost writtenFormationRank first ∨
          (ascriptionCost writtenFormationRank next = ascriptionCost writtenFormationRank first ∧
            primitiveLabelSum next < primitiveLabelSum first))) := by
    induction step with
    | root edge => exact (wallRank_cases _ _).mp (decreases edge)
    | @composeWall _ _ _ _ _ _ _ _ before after index _ unchanged ih =>
      have otherWeight j different := congrArg reductionWeight (unchanged j different)
      have otherCost j different := congrArg (ascriptionCost writtenFormationRank) (unchanged j different)
      rcases ih with drop | ⟨same, drop | ⟨sameCost, labels⟩⟩
      · have smaller := wallWeight_lt_at index drop otherWeight
        exact .inl (by simp only [reductionWeight]; omega)
      · have counts := wallWeight_equal_at index same otherWeight
        have smaller := wallWeight_lt_at index drop otherCost
        exact .inr ⟨by simp only [reductionWeight, counts], .inl (by simp only [ascriptionCost]; omega)⟩
      · have counts := wallWeight_equal_at index same otherWeight
        have costs := wallWeight_equal_at index sameCost otherCost
        have smaller := wallWeight_lt_at index labels (fun j different => congrArg primitiveLabelSum (unchanged j different))
        exact .inr ⟨by simp only [reductionWeight, counts],
          .inr ⟨by simp only [ascriptionCost, costs], by simp only [primitiveLabelSum]; omega⟩⟩
    | _ =>
      rename_i ih
      rcases ih with drop | ⟨same, drop | ⟨sameCost, labels⟩⟩
      · exact .inl (by simp only [reductionWeight]; omega)
      · exact .inr ⟨by simp only [reductionWeight]; omega, .inl (by simp only [ascriptionCost]; omega)⟩
      · exact .inr ⟨by simp only [reductionWeight]; omega,
          .inr ⟨by simp only [ascriptionCost]; omega, by simp only [primitiveLabelSum]; omega⟩⟩
  exact (wallRank_cases _ _).mpr measured

/-- Orient a checked full-wall fork by its smaller actual residual
rank. The two bodies need not be names, share a shape, or have the
same raw formation. -/
structure RankedWallMerge (walls : RootRelation) (first next : CutSource scope decls) : Prop where
  fork : FullWallResidualFork walls first next
  drops : WallRankLt (fullWallResidualRank next) (fullWallResidualRank first)

def rankedWallMergeRules (walls : RootRelation) : RootRelation := ⟨RankedWallMerge walls⟩

theorem RankedWallMerge.contextual_rank {walls : RootRelation} {first next : CutSource scope decls}
    (step : ContextStep (rankedWallMergeRules walls) first next) :
    WallRankLt (fullWallResidualRank next) (fullWallResidualRank first) :=
  step.liftWallRank (rule := rankedWallMergeRules walls) (fun root => root.drops)

theorem FullWallResidualFork.join_ranked {walls : RootRelation} {first next : CutSource scope decls}
    (fork : FullWallResidualFork walls first next)
    (ties : fullWallResidualRank first = fullWallResidualRank next → first = next) :
    ReductionJoin (ContextStep (rankedWallMergeRules walls)) first next := by
  rcases wallRank_trichotomy (fullWallResidualRank first) (fullWallResidualRank next) with before | equal | after
  · exact ⟨first, .refl _, .single (.root ⟨fork.reverse, before⟩)⟩
  · cases ties equal
    exact ReductionJoin.refl _ _
  · exact ⟨next, .single (.root ⟨fork, after⟩), .refl _⟩

namespace GuardedKanProfile

variable (profile : GuardedKanProfile host) (least : AscriptionGoalTests host)
variable (graphs : NamedWallGraphs (profile.canonicalRoot least)) (records : ErasureSlideCatalogue (profile.canonicalRoot least))

local notation "Earlier" => profile.selectedWithComponentErasureJoins least graphs records

def selectedWithRankedWallMerges : RootRelation :=
  ⟨fun first next => (Earlier).moves first next ∨ (rankedWallMergeRules (profile.canonicalRoot least)).moves first next⟩

/-- An admitted canonical choice still expands in the earlier
selected phase, regardless of whichever row was actually selected. -/
theorem canonicalRoot_expands_in_components {first next : CutSource scope decls}
    (edge : profile.canonicalMoves least first next) : SourceConversion Earlier first next := by
  have original : SourceConversion (profile.canonicalRules least) first next :=
    .single (.inl (.root (.inl edge)))
  have guarded := (profile.canonicalConversion_iff least first next).mp original
  have selected := (profile.selectedWithIdentityAscriptions_conversion_iff least first next).mpr
    (guarded.map id (fun step => step.weakenRoots Or.inl))
  have components := (profile.selectedWithComponentErasures_conversion_iff least records graphs first next).mpr selected
  exact (profile.postComponentErasure_conversion_iff least graphs records first next).mpr components

theorem rankedWallMerge_expands {first next : CutSource scope decls}
    (step : RankedWallMerge (profile.canonicalRoot least) first next) :
    SourceConversion Earlier first next :=
  step.fork.convert.convert_via_roots (profile.canonicalRoot_expands_in_components least graphs records)

theorem rankedWallMerges_conversion_iff (first next : CutSource scope decls) :
    SourceConversion (profile.selectedWithRankedWallMerges least graphs records) first next ↔
      SourceConversion Earlier first next := by
  constructor
  · intro path
    apply path.convert_via_roots
    intro _ _ _ _ _ _ edge
    rcases edge with original | merged
    · exact .single (.inl (.root original))
    · exact profile.rankedWallMerge_expands least graphs records merged
  · intro path
    exact path.map id (fun step => step.weakenRoots Or.inl)

private theorem components_rank {first next : CutSource scope decls} (step : ContextStep Earlier first next) :
    WallRankLt (fullWallResidualRank next) (fullWallResidualRank first) := by
  rcases ContextStep.splitRootUnion (left := profile.selectedWithComponentErasures least records graphs)
    (right := profile.postComponentErasureRules least graphs records) step with kept | added
  · exact profile.selectedWithComponentErasures_rank least records graphs kept
  · apply added.liftWallRank (rule := profile.postComponentErasureRules least graphs records)
    intro _ _ _ _ _ _ root
    obtain ⟨frame, _, left, right, rfl, rfl, strict, _, _, _⟩ := root
    have weight : (frame.erasedFill right).reductionWeight = (frame.erasedFill left).reductionWeight := by
      cases frame
      rfl
    have smaller : primitiveLabelSum (frame.erasedFill right) < primitiveLabelSum (frame.erasedFill left) := by
      simpa only [NamedWallFrame.erasedFill_labels] using strict
    exact (wallRank_cases _ _).mpr (.inr ⟨weight, .inr ⟨frame.erasedFill_ascriptionCost right left, smaller⟩⟩)

theorem rankedWallMerges_rank {first next : CutSource scope decls}
    (step : ContextStep (profile.selectedWithRankedWallMerges least graphs records) first next) :
    WallRankLt (fullWallResidualRank next) (fullWallResidualRank first) := by
  rcases ContextStep.splitRootUnion (left := Earlier) (right := rankedWallMergeRules (profile.canonicalRoot least)) step
    with old | merged
  · exact profile.components_rank least graphs records old
  · exact RankedWallMerge.contextual_rank merged

theorem rankedWallMerges_stronglyNormalizing :
    WellFounded (fun next first : CutSource scope decls =>
      ContextStep (profile.selectedWithRankedWallMerges least graphs records) first next) :=
  Subrelation.wf (fun step => profile.rankedWallMerges_rank least graphs records step)
    (InvImage.wf fullWallResidualRank (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel)).wf)

theorem rankedWallFork_join {first next : CutSource scope decls}
    (fork : FullWallResidualFork (profile.canonicalRoot least) first next)
    (ties : fullWallResidualRank first = fullWallResidualRank next → first = next) :
    ReductionJoin (ContextStep (profile.selectedWithRankedWallMerges least graphs records)) first next :=
  (fork.join_ranked ties).map id (fun step =>
    step.weakenRoots (nextRule := profile.selectedWithRankedWallMerges least graphs records) Or.inr)

/-- Pick a genuine canonical root by the full triple rank of its
actual residual. This is finite search on the existing root list,
including on open sources with nonnamed wall bodies. -/
def rankedWallTarget (source : CutSource scope decls) :
    Option {target // profile.canonicalMoves least source target} :=
  ((profile.canonicalWallEnumerator least).roots source).minOn?
    (fun row => ComparableWallRank.mk (fullWallResidualRank row.val))

theorem rankedWallTarget_present {source target : CutSource scope decls} (move : profile.canonicalMoves least source target) :
    (profile.rankedWallTarget least source).isSome = true := by
  obtain ⟨_, listed, _⟩ := (profile.canonicalWallEnumerator least).complete move
  exact List.isSome_minOn?_of_mem listed

theorem rankedWallTarget_minimal {source target : CutSource scope decls}
    {selected : {result // profile.canonicalMoves least source result}}
    (choice : profile.rankedWallTarget least source = some selected) (move : profile.canonicalMoves least source target) :
    fullWallResidualRank selected.val = fullWallResidualRank target ∨
      WallRankLt (fullWallResidualRank selected.val) (fullWallResidualRank target) := by
  obtain ⟨candidate, listed, same⟩ := (profile.canonicalWallEnumerator least).complete move
  have smallest := List.minOn_eq_of_minOn?_eq_some choice
  rw [← same, ← smallest]
  exact List.apply_minOn_le_of_mem (β := ComparableWallRank)
    (f := fun row => ⟨fullWallResidualRank row.val⟩) listed

/-- Within the advertised finite roots, a smaller chosen residual is
reachable by actual ranked replay. A tie requires only a literal
equality of the two actual targets. -/
theorem rankedWallTarget_reached {source target : CutSource scope decls}
    {selected : {result // profile.canonicalMoves least source result}}
    (choice : profile.rankedWallTarget least source = some selected) (move : profile.canonicalMoves least source target)
    (ties : fullWallResidualRank selected.val = fullWallResidualRank target → selected.val = target) :
    ContextSteps (rankedWallMergeRules (profile.canonicalRoot least)) target selected.val := by
  rcases profile.rankedWallTarget_minimal least choice move with equal | smaller
  · exact ties equal ▸ .refl _
  · have actual := selected.property
    cases source <;> try exact move.elim
    case compose family guards cap walls =>
      exact .single (.root ⟨⟨⟨_, family, cap, guards, walls, move, actual⟩⟩, smaller⟩)

def RankedTiesResolved (source : CutSource scope decls) : Prop :=
  ∀ first next, profile.canonicalMoves least source first → profile.canonicalMoves least source next →
    fullWallResidualRank first = fullWallResidualRank next → first = next

private abbrev ListedCanonical (source : CutSource scope decls) :=
  {candidate // candidate ∈ ((profile.canonicalWallEnumerator least).roots source)}

/-- Compare literal terms only at this finite list of actual root
outputs. No equality decision on arbitrary checked terms is needed. -/
abbrev RankedTieTests (source : CutSource scope decls) :=
  ∀ (first next : profile.ListedCanonical least source), Decidable (first.val.val = next.val.val)

private def checkRankedPair {source : CutSource scope decls}
    (tests : profile.RankedTieTests least source) (first next : profile.ListedCanonical least source) : Bool :=
  if fullWallResidualRank first.val.val = fullWallResidualRank next.val.val then
    @decide _ (tests first next)
  else true

private theorem checkRankedPair_exact {source : CutSource scope decls} (tests : profile.RankedTieTests least source)
    (first next : profile.ListedCanonical least source) :
    profile.checkRankedPair least tests first next = true ↔
      (fullWallResidualRank first.val.val = fullWallResidualRank next.val.val → first.val.val = next.val.val) := by
  unfold checkRankedPair
  split
  · rename_i tied
    rw [decide_eq_true_eq]
    exact ⟨fun same _ => same, fun same => same tied⟩
  · rename_i different
    exact ⟨fun _ tied => (different tied).elim, fun _ => rfl⟩

def checkRankedTies (source : CutSource scope decls) (tests : profile.RankedTieTests least source) : Bool :=
  let rows := (profile.canonicalWallEnumerator least).roots source
  rows.attach.all (fun first => rows.attach.all (profile.checkRankedPair least tests first))

theorem checkRankedTies_exact (source : CutSource scope decls) (tests : profile.RankedTieTests least source) :
    profile.checkRankedTies least source tests = true ↔ profile.RankedTiesResolved least source := by
  simp only [checkRankedTies, List.all_eq_true]
  constructor
  · intro checked first next left right tied
    obtain ⟨a, aListed, aEq⟩ := (profile.canonicalWallEnumerator least).complete left
    obtain ⟨b, bListed, bEq⟩ := (profile.canonicalWallEnumerator least).complete right
    have pair := checked ⟨a, aListed⟩ (List.mem_attach _ _) ⟨b, bListed⟩ (List.mem_attach _ _)
    have same : a.val = b.val := (profile.checkRankedPair_exact least tests _ _).mp pair
      ((congrArg fullWallResidualRank aEq).trans (tied.trans (congrArg fullWallResidualRank bEq).symm))
    exact aEq.symm.trans (same.trans bEq)
  · intro all first _ next _
    exact (profile.checkRankedPair_exact least tests first next).mpr
      (all _ _ first.val.property next.val.property)

/-- A caller may offer literal tie tests only at known source
positions. Every unsupported case retains all canonical choices. -/
abbrev RankedTiePolicy :=
  ∀ {c : Presheaf.{0}} {k : Nat} {s : Telescope c k} {ds : VariableDeclarations s} (source : CutSource s ds),
    Option (PLift (profile.RankedTiesResolved least source))

def checkedRankedTiePolicy (tests : ∀ {c : Presheaf.{0}} {k : Nat} {s : Telescope c k} {ds : VariableDeclarations s}
    (source : CutSource s ds), Option (profile.RankedTieTests least source)) :
    profile.RankedTiePolicy least := fun source =>
  match tests source with
  | none => none
  | some comparison =>
    if resolved : profile.checkRankedTies least source comparison = true then
      some ⟨(profile.checkRankedTies_exact least source comparison).mp resolved⟩
    else none

variable (policy : profile.RankedTiePolicy least)

def rankFilteredMoves (source target : CutSource scope decls) : Prop :=
  if (policy source).isSome then
    (profile.rankedWallTarget least source).map Subtype.val = some target
  else profile.canonicalMoves least source target

def rankFilteredRoots : RootRelation := ⟨profile.rankFilteredMoves least policy⟩

theorem rankFiltered_canonical {source target : CutSource scope decls} (step : profile.rankFilteredMoves least policy source target) :
    profile.canonicalMoves least source target := by
  by_cases enabled : (policy source).isSome = true
  · obtain ⟨chosen, _, rfl⟩ := Option.map_eq_some_iff.mp (by simpa only [rankFilteredMoves, enabled, ite_true] using step)
    exact chosen.property
  · simpa only [rankFilteredMoves, ite_eq_right enabled] using step

/-- Produce one actual root after a verified finite tie check, and
otherwise enumerate every previous guarded canonical root. -/
def rankFilteredEnumerator : FiniteRootEnumerator (profile.rankFilteredRoots least policy) where
  roots source :=
    if enabled : (policy source).isSome = true then
      (profile.rankedWallTarget least source).attach.toList.map fun selected =>
        ⟨selected.val.val, by
          change profile.rankFilteredMoves least policy source selected.val.val
          simp only [rankFilteredMoves, enabled, ite_true, selected.property, Option.map_some]⟩
    else
      ((profile.canonicalWallEnumerator least).roots source).map fun previous =>
        ⟨previous.val, by
          change profile.rankFilteredMoves least policy source previous.val
          simpa only [rankFilteredMoves, ite_eq_right enabled, canonicalRoot] using previous.property⟩
  complete edge := by
    rename_i source target
    change profile.rankFilteredMoves least policy source target at edge
    by_cases enabled : (policy source).isSome = true
    · obtain ⟨selected, actual, rfl⟩ := Option.map_eq_some_iff.mp
        (by simpa only [rankFilteredMoves, enabled, ite_true] using edge)
      refine ⟨⟨_, edge⟩, ?_, rfl⟩
      simp only [enabled]
      exact List.mem_map.mpr ⟨⟨selected, actual⟩,
        Option.mem_toList.mpr (Option.attach_eq_some _ ⟨selected, actual⟩), rfl⟩
    · have before : profile.canonicalMoves least source target :=
        by simpa only [rankFilteredMoves, ite_eq_right enabled] using edge
      obtain ⟨candidate, listed, rfl⟩ := (profile.canonicalWallEnumerator least).complete before
      refine ⟨⟨_, edge⟩, ?_, rfl⟩
      simp only [enabled]
      exact List.mem_map.mpr ⟨candidate, listed, rfl⟩

def rankFilteredWith (extra : RootRelation) : RootRelation :=
  ⟨fun first next => (profile.rankFilteredMoves least policy first next ∨
    RankedWallMerge (profile.canonicalRoot least) first next) ∨ extra.moves first next⟩

/-- Ranked selection with finite tie checks preserves the literal
conversion of the original canonical roots in any retained phase. -/
theorem rankFiltered_conversion_iff_with (extra : RootRelation) (first next : CutSource scope decls) :
    SourceConversion (profile.rankFilteredWith least policy extra) first next ↔
    SourceConversion ⟨fun a b => profile.canonicalMoves least a b ∨ extra.moves a b⟩ first next := by
  constructor
  · intro path
    apply path.convert_via_roots
    intro _ _ _ _ _ _ edge
    rcases edge with (selected | merge) | kept
    · exact .single (.inl (.root (.inl (profile.rankFiltered_canonical least policy selected))))
    · exact merge.fork.convert.map id (fun move => move.weakenRoots Or.inl)
    · exact .single (.inl (.root (.inr kept)))
  · intro path
    apply path.convert_via_roots
    intro _ _ _ _ source target edge
    rcases edge with canonical | kept
    · cases tested : policy source with
      | none =>
        have permitted : profile.rankFilteredMoves least policy source target := by
          simpa only [rankFilteredMoves, tested, Option.isSome_none, Bool.false_eq_true, ite_false] using canonical
        exact .single (.inl (.root (.inl (.inl permitted))))
      | some resolved =>
        obtain ⟨chosen, found⟩ := Option.isSome_iff_exists.mp (profile.rankedWallTarget_present least canonical)
        have trace := profile.rankedWallTarget_reached least found canonical
          (resolved.down _ _ chosen.property canonical)
        have picked : profile.rankFilteredMoves least policy source chosen.val := by
          simp only [rankFilteredMoves, tested, Option.isSome_some, ite_true, found, Option.map_some]
        have staged : SourceConversion (profile.rankFilteredWith least policy extra) target chosen.val :=
          trace.lift id (fun step => .single (.inl (step.weakenRoots
            (nextRule := profile.rankFilteredWith least policy extra) (fun move => .inl (.inr move)))))
        exact .more (.inl (.root (.inl (.inl picked)))) staged.reverse
    · exact .single (.inl (.root (.inr kept)))

theorem rankFiltered_stronglyNormalizing_with (extra : RootRelation)
    (decreases : ∀ {c : Presheaf.{0}} {k : Nat} {s : Telescope c k} {ds : VariableDeclarations s}
      {a b : CutSource s ds}, extra.moves a b → WallRankLt (fullWallResidualRank b) (fullWallResidualRank a)) :
    WellFounded (fun next first : CutSource scope decls => ContextStep (profile.rankFilteredWith least policy extra) first next) := by
  apply Subrelation.wf _
    (InvImage.wf fullWallResidualRank (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel)).wf)
  intro next first edge
  apply edge.liftWallRank (rule := profile.rankFilteredWith least policy extra)
  intro _ _ _ _ _ _ root
  rcases root with (selected | merged) | retained
  · exact .left _ _ (principalRules_decrease host (profile.canonicalRoot_principal least
      (profile.rankFiltered_canonical least policy selected)))
  · exact merged.drops
  · exact decreases retained

end GuardedKanProfile

private abbrev RawWall (decls : VariableDeclarations scope) (guard : WrittenFace scope) :=
  CutSource (.dimension (.face scope guard.interpret.face)) (decls.faceExtension guard.interpret.face).dimensionExtension

private theorem fullWallTarget_body_eq {guard : WrittenFace scope} (full : CutBoundary.FullWall guard)
    (wall : Expr .formation n (scope.dimensionCount + 1)) (upper : Expr .formation n scope.dimensionCount)
    (first next : RawWall decls guard) :
    fullWallTarget guard full first wall upper = fullWallTarget guard full next wall upper ↔ first = next := by
  constructor
  · intro same
    change CutSource.ascribeBuilt upper (.cut (upperWallCut decls guard full) (.ascribeBuilt wall first)) =
      CutSource.ascribeBuilt upper (.cut (upperWallCut decls guard full) (.ascribeBuilt wall next)) at same
    exact (CutSource.ascribeBuilt.inj (CutSource.cut.inj (CutSource.ascribeBuilt.inj same).2)).2
  · exact congrArg (fun body => fullWallTarget guard full body wall upper)

private theorem fullWallTarget_rank_eq {guard : WrittenFace scope} (full : CutBoundary.FullWall guard)
    (wall : Expr .formation n (scope.dimensionCount + 1)) (upper : Expr .formation n scope.dimensionCount)
    (first next : RawWall decls guard) :
    fullWallResidualRank (fullWallTarget guard full first wall upper) =
      fullWallResidualRank (fullWallTarget guard full next wall upper) ↔
    fullWallResidualRank first = fullWallResidualRank next := by
  constructor
  · intro same
    have sameWeights := congrArg Prod.fst same
    have sameCosts := congrArg (fun pair : Nat × Nat × Nat => pair.2.1) same
    have labels := congrArg (fun pair : Nat × Nat × Nat => pair.2.2) same
    change first.reductionWeight + 3 = next.reductionWeight + 3 at sameWeights
    change ascriptionCost writtenFormationRank first + writtenFormationRank wall + writtenFormationRank upper =
      ascriptionCost writtenFormationRank next + writtenFormationRank wall + writtenFormationRank upper at sameCosts
    exact Prod.ext (Nat.add_right_cancel sameWeights)
      (Prod.ext (Nat.add_right_cancel (Nat.add_right_cancel sameCosts)) labels)
  · intro same
    exact congrArg (fun pair : Nat × Nat × Nat =>
      (pair.1 + 3, pair.2.1 + writtenFormationRank wall + writtenFormationRank upper, pair.2.2)) same

section ActualRows

variable {arity : Nat} {family : Expr .formation n (scope.dimensionCount + 1)} {cap : CutSource scope decls}
variable {guards : Fin arity → WrittenFace scope} {walls : ∀ i, WallSource (decls := decls) guards i}
variable {head : CheckedKanHead host family cap guards walls}
variable {i j : Fin arity} {firstCodes nextCodes : KanAnnotations scope}

/-- Two actual full-wall candidates share a literal canonical outer
frame. Equality of their targets asks only for equality of the two
whole wall terms in the actual common face scope. -/
theorem KanRootCertificate.canonicalTarget_eq_iff_wall
    (first : KanRootCertificate head i firstCodes) (next : KanRootCertificate head j nextCodes)
    (least : AscriptionGoalTests host) :
    (first.canonicalize least).target = (next.canonicalize least).target ↔
      walls i = (fullWall_guards_eq next.full first.full ▸ walls j : RawWall decls (guards i)) := by
  rw [first.canonicalTarget_common_frame next least]
  exact fullWallTarget_body_eq first.full (first.canonicalCodes least).wall (first.canonicalCodes least).upper _ _

theorem KanRootCertificate.canonicalRank_eq_iff_wallRank
    (first : KanRootCertificate head i firstCodes) (next : KanRootCertificate head j nextCodes)
    (least : AscriptionGoalTests host) :
    fullWallResidualRank (first.canonicalize least).target = fullWallResidualRank (next.canonicalize least).target ↔
      fullWallResidualRank (walls i) =
        fullWallResidualRank (fullWall_guards_eq next.full first.full ▸ walls j : RawWall decls (guards i)) := by
  rw [first.canonicalTarget_common_frame next least]
  exact fullWallTarget_rank_eq first.full (first.canonicalCodes least).wall (first.canonicalCodes least).upper _ _

/-- Two different actual nonnamed walls of different rank join by
one retained residual step. For a tied rank the remaining test only
compares the two original wall terms, not their semantic readings. -/
theorem KanRootCertificate.rankedRows_join
    (profile : GuardedKanProfile host) (least : AscriptionGoalTests host)
    (graphs : NamedWallGraphs (profile.canonicalRoot least)) (records : ErasureSlideCatalogue (profile.canonicalRoot least))
    (first : KanRootCertificate head i firstCodes) (next : KanRootCertificate head j nextCodes)
    (leftAvailable : (profile.decideWall (guards i)).isSome = true)
    (rightAvailable : (profile.decideWall (guards j)).isSome = true)
    (leftListed : firstCodes ∈ profile.candidates scope family guards i)
    (rightListed : nextCodes ∈ profile.candidates scope family guards j)
    (ties : fullWallResidualRank (walls i) =
      fullWallResidualRank (fullWall_guards_eq next.full first.full ▸ walls j : RawWall decls (guards i)) →
      walls i = (fullWall_guards_eq next.full first.full ▸ walls j : RawWall decls (guards i))) :
    ReductionJoin (ContextStep (profile.selectedWithRankedWallMerges least graphs records))
      (first.canonicalize least).target (next.canonicalize least).target := by
  apply profile.rankedWallFork_join least graphs records
    ⟨⟨arity, family, cap, guards, walls, ⟨head, i, firstCodes, leftAvailable, leftListed, first, rfl⟩,
      ⟨head, j, nextCodes, rightAvailable, rightListed, next, rfl⟩⟩⟩
  intro same
  exact (first.canonicalTarget_eq_iff_wall next least).mpr (ties ((first.canonicalRank_eq_iff_wallRank next least).mp same))

private theorem fixedCanonicalFrame {nextWalls : ∀ row, WallSource (decls := decls) guards row}
    (schedule : CheckedKanSchedule head cap nextWalls) (cert : KanRootCertificate head i firstCodes)
    (least : AscriptionGoalTests host) :
    ((cert.replayInSchedule schedule).canonicalize least).target =
      fullWallTarget (guards i) cert.full (nextWalls i)
        (cert.canonicalCodes least).wall (cert.canonicalCodes least).upper :=
  congrArg (fun pair : KanAnnotations scope => fullWallTarget (guards i) cert.full (nextWalls i) pair.wall pair.upper)
    (cert.canonicalCodes_replayInSchedule schedule least)

/-- A one-sided whole-wall change needs no matching step in the other
wall. Recheck the actual replaced row and keep the other row fixed;
their two new genuine canonical roots orient a ranked merge whenever
the remaining literal tie test succeeds. -/
theorem RankedWallMerge.join_oneSidedWallPath
    (profile : GuardedKanProfile host) (least : AscriptionGoalTests host)
    (graphs : NamedWallGraphs (profile.canonicalRoot least)) (records : ErasureSlideCatalogue (profile.canonicalRoot least))
    (first : KanRootCertificate head i firstCodes) (next : KanRootCertificate head j nextCodes)
    (leftAvailable : (profile.decideWall (guards i)).isSome = true)
    (rightAvailable : (profile.decideWall (guards j)).isSome = true)
    (leftListed : firstCodes ∈ profile.candidates scope family guards i)
    (rightListed : nextCodes ∈ profile.candidates scope family guards j)
    (merge : RankedWallMerge (profile.canonicalRoot least) (first.canonicalize least).target (next.canonicalize least).target)
    {rule : RootRelation} (sound : RootSound rule host) {changedWall : WallSource (decls := decls) guards i}
    (changed : ContextSteps rule (walls i) changedWall)
    (ties : fullWallResidualRank (fullWallTarget (guards i) first.full changedWall
        (first.canonicalCodes least).wall (first.canonicalCodes least).upper) =
      fullWallResidualRank (next.canonicalize least).target →
      fullWallTarget (guards i) first.full changedWall (first.canonicalCodes least).wall (first.canonicalCodes least).upper =
        (next.canonicalize least).target) :
    ReductionJoin (ContextStep (profile.selectedWithRankedWallMerges least graphs records))
      (fullWallTarget (guards i) first.full changedWall (first.canonicalCodes least).wall (first.canonicalCodes least).upper)
      (next.canonicalize least).target := by
  have separate : i ≠ j := by
    intro same
    subst j
    have targetEq := first.canonicalTarget_sameRow next least least
    have impossible := (wallRank_cases _ _).mp merge.drops
    rw [← targetEq] at impossible
    omega
  let nextWalls := replaceWall guards walls i changedWall
  have atChanged : nextWalls i = changedWall := by simp [nextWalls, replaceWall]
  have atOther : nextWalls j = walls j := by simp [nextWalls, replaceWall, separate.symm]
  have paths : ∀ row, ContextSteps rule (walls row) (nextWalls row) := by
    intro row
    by_cases atRow : row = i
    · subst row
      exact (congrArg (ContextSteps rule (walls i)) atChanged).mpr changed
    · have same : nextWalls row = walls row := by simp [nextWalls, replaceWall, atRow]
      exact (congrArg (ContextSteps rule (walls row)) same).mpr (.refl _)
  obtain ⟨schedule⟩ := head.replay_contextual_paths sound (.refl _) paths
  let firstReplay := (first.replayInSchedule schedule).canonicalize least
  let nextReplay := (next.replayInSchedule schedule).canonicalize least
  have firstEq : firstReplay.target = fullWallTarget (guards i) first.full changedWall
      (first.canonicalCodes least).wall (first.canonicalCodes least).upper :=
    (fixedCanonicalFrame schedule first least).trans (congrArg (fun term =>
      fullWallTarget (guards i) first.full term (first.canonicalCodes least).wall (first.canonicalCodes least).upper) atChanged)
  have nextEq : nextReplay.target = (next.canonicalize least).target :=
    (fixedCanonicalFrame schedule next least).trans (congrArg (fun term =>
      fullWallTarget (guards j) next.full term (next.canonicalCodes least).wall (next.canonicalCodes least).upper) atOther)
  have shared : FullWallResidualFork (profile.canonicalRoot least) firstReplay.target nextReplay.target :=
    ⟨⟨arity, family, cap, guards, nextWalls,
      ⟨schedule.updated, i, firstCodes, leftAvailable, leftListed, first.replayInSchedule schedule, rfl⟩,
      ⟨schedule.updated, j, nextCodes, rightAvailable, rightListed, next.replayInSchedule schedule, rfl⟩⟩⟩
  have join := profile.rankedWallFork_join least graphs records shared (by
    intro same
    rw [firstEq, nextEq] at same ⊢
    exact ties same)
  exact nextEq ▸ firstEq ▸ join

/-- Canonical aliases preserve the generated wrappers, so an actual
competing alias is a one-sided whole-wall path. Ranked replay
replaces the earlier equal-loss mirror requirement here. -/
theorem RankedWallMerge.canonicalAlias_oneSidedPeak
    (profile : GuardedKanProfile host) (least : AscriptionGoalTests host)
    (graphs : NamedWallGraphs (profile.canonicalRoot least)) (records : ErasureSlideCatalogue (profile.canonicalRoot least))
    (first : KanRootCertificate head i firstCodes) (next : KanRootCertificate head j nextCodes)
    (leftAvailable : (profile.decideWall (guards i)).isSome = true)
    (rightAvailable : (profile.decideWall (guards j)).isSome = true)
    (leftListed : firstCodes ∈ profile.candidates scope family guards i)
    (rightListed : nextCodes ∈ profile.candidates scope family guards j)
    (merge : RankedWallMerge (profile.canonicalRoot least) (first.canonicalize least).target (next.canonicalize least).target)
    {changed : CutSource scope decls}
    (alias : ContextStep (canonicalTypeAliasRules host) (first.canonicalize least).target changed)
    (ties : fullWallResidualRank changed = fullWallResidualRank (next.canonicalize least).target →
      changed = (next.canonicalize least).target) :
    ReductionJoin (ContextStep (profile.selectedWithRankedWallMerges least graphs records))
      changed (next.canonicalize least).target := by
  obtain ⟨_, step, rfl⟩ := first.canonical_residual_alias_view least alias
  exact RankedWallMerge.join_oneSidedWallPath profile least graphs records first next
    leftAvailable rightAvailable leftListed rightListed merge (canonicalTypeAlias_sound host) (.single step) ties

end ActualRows

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

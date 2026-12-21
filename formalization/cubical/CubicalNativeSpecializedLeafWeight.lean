import CubicalNativeSpecializedAnnotationWeight

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.NativeJudgement

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open LexicalRussell.Direct.CutSource (wallWeight)
open LexicalRussell.Direct.CutSource.NativeCutProof (SuppliedUnitalStep suppliedUnitalRoots)

/-- Count supplied leaves or sum the sizes of their actual formations. -/
inductive LeafAnnotationMeasure where
  | count | formationSize

private def suppliedWeight (measure : LeafAnnotationMeasure) (specialized : Bool) (size : Nat) : Nat :=
  match measure with
  | .count => 1
  | .formationSize => size + (if specialized then 1 else 0)

/-- Setting `specialized` counts the leaves and formation sizes that the
structural compiler will produce. A variable becomes a supplied leaf,
and exactly one pull is added to each selected leaf formation. -/
def leafAnnotationWeight (measure : LeafAnnotationMeasure) (specialized : Bool) :
    {c : Presheaf.{0}} → {n : Nat} → {s : Telescope c n} → {A : Small c} → {a : Section A} → NativeJudgement mode s a → Nat
  | _, _, _, _, _, .supplied form _ => suppliedWeight measure specialized form.size
  | _, _, _, _, _, .variable scope index => if specialized then suppliedWeight measure true (variableFormation scope index).size else 0
  | _, _, _, _, _, .lambda _ child | _, _, _, _, _, .substitute _ _ child | _, _, _, _, _, .convert _ _ child
  | _, _, _, _, _, .first _ child | _, _, _, _, _, .second _ child | _, _, _, _, _, .path child
  | _, _, _, _, _, .pathApply _ _ child _ | _, _, _, _, _, .unglue _ child => child.leafAnnotationWeight measure specialized
  | _, _, _, _, _, .apply _ left right | _, _, _, _, _, .pair _ left right
  | _, _, _, _, _, .glue _ left right _ | _, _, _, _, _, .russell _ left right =>
      left.leafAnnotationWeight measure specialized + right.leafAnnotationWeight measure specialized
  | _, _, _, _, _, .pathAt ends body _ => (ends false).leafAnnotationWeight measure specialized +
      (ends true).leafAnnotationWeight measure specialized + body.leafAnnotationWeight measure specialized
  | _, _, _, _, _, .kan _ _ cap walls _ => cap.leafAnnotationWeight measure specialized +
      wallWeight (fun i => (walls i).leafAnnotationWeight measure specialized)

theorem leafAnnotationWeight_count {c : Presheaf.{0}} {s : Telescope c n} {A : Small c} {a : Section A}
    (proof : NativeJudgement true s a) : proof.leafAnnotationWeight .count false = proof.identityAnnotationCount .supplied := by
  induction proof
  case kan _ _ _ _ _ capIH wallIH =>
    simp only [leafAnnotationWeight, identityAnnotationCount, capIH, wallIH]
  all_goals simp_all only [leafAnnotationWeight, identityAnnotationCount, suppliedWeight, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

private theorem cast_leafWeight {c : Presheaf.{0}} {s : Telescope c n} {A : Small c} {a b : Section A}
    (same : a = b) (proof : NativeJudgement false s a) (measure : LeafAnnotationMeasure) (computed : Bool) :
    (same ▸ proof : NativeJudgement false s b).allowCuts.leafAnnotationWeight measure computed =
      proof.allowCuts.leafAnnotationWeight measure computed := by
  cases same
  rfl

private theorem atLine_leafWeight {c lineContext : Presheaf.{0}} {s : Telescope c n} {A : Small lineContext}
    {first next : PathLine c A.family.projection} (same : first = next)
    {a : Section (first.fibrant A.kan)} (proof : NativeJudgement false s a) (measure : LeafAnnotationMeasure) (computed : Bool) :
    (atLine same proof).allowCuts.leafAnnotationWeight measure computed = proof.allowCuts.leafAnnotationWeight measure computed := by
  cases same
  rfl

/-- Specialization preserves every selected premise exactly once,
including each actual entry of a dependent Path or Kan table. -/
theorem eliminateAlong_leafAnnotationWeight {c new : Presheaf.{0}} {s : Telescope c n}
    {A : Small c} {a : Section A} (proof : NativeJudgement mode s a) (target : Telescope new m) (change : Map new c)
    (measure : LeafAnnotationMeasure) :
    (proof.eliminateAlong target change).allowCuts.leafAnnotationWeight measure false = proof.leafAnnotationWeight measure true := by
  induction proof generalizing new m with
  | supplied form value => cases measure <;> simp only [eliminateAlong, allowCuts, leafAnnotationWeight, suppliedWeight,
      Derivation.size, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  | «variable» scope index => cases measure <;> simp only [eliminateAlong, allowCuts, leafAnnotationWeight, suppliedWeight,
      Derivation.size, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  | kan faces form cap walls valid capIH wallIH =>
    simp only [eliminateAlong, pullKan, reassembleKan, finish, cast_leafWeight, allowCuts, leafAnnotationWeight, localizeProof]
    have pointwise : (fun i =>
        ((walls i).eliminateAlong (pulledKanWallScope faces target change i) (kanWallChange faces change i))
          |>.allowCuts.leafAnnotationWeight measure false) = fun i => (walls i).leafAnnotationWeight measure true := by
      funext i
      exact wallIH i (pulledKanWallScope faces target change i) (kanWallChange faces change i)
    erw [pointwise, capIH target change]
  | glue formed base part fits baseIH partIH =>
    simp only [eliminateAlong, pullGlue, finish, cast_leafWeight, allowCuts, leafAnnotationWeight]
    erw [baseIH target change, partIH (.face target (formed.input.face.pull change)) (formed.input.face.contextMap change)]
  | path body ih =>
    simp only [eliminateAlong, pullPath, finish, cast_leafWeight, allowCuts, leafAnnotationWeight]
    erw [atLine_leafWeight]
    simp only [allowCuts, leafAnnotationWeight, ih]
  | pathAt endpoints body fits endpointIH bodyIH =>
    simp only [eliminateAlong, pullPathAt, finish, cast_leafWeight, allowCuts, leafAnnotationWeight]
    erw [atLine_leafWeight]
    simp only [allowCuts, leafAnnotationWeight, recoverPremise, localizeProof, endpointIH, bodyIH]
  | unglue formed child ih =>
    simp only [eliminateAlong, pullUnglue, finish]
    erw [cast_leafWeight]
    simp only [allowCuts, leafAnnotationWeight, localizeProof]
    erw [ih target change]
  | _ =>
    simp_all only [eliminateAlong, finish, cast_leafWeight, localizeProof, pullPathApply, pullRussell,
      allowCuts, leafAnnotationWeight]

private theorem wallWeight_shift {arity : Nat} {first next : Fin arity → Nat} (row : Fin arity) {delta : Nat}
    (chosen : first row = next row + delta) (unchanged : ∀ i, i ≠ row → first i = next i) :
    wallWeight first = wallWeight next + delta := by
  induction arity with
  | zero => exact row.elim0
  | succ arity ih =>
    cases row using Fin.cases with
    | zero =>
      have tail : (fun i : Fin arity => first i.succ) = fun i => next i.succ :=
        funext fun i => unchanged i.succ (Fin.succ_ne_zero i)
      simp only [wallWeight, chosen, tail]
      omega
    | succ row =>
      have tail := ih row chosen fun i off => unchanged i.succ (fun same => off (Fin.succ_inj.mp same))
      simp only [wallWeight, tail, unchanged 0 (Ne.symm (Fin.succ_ne_zero row))]
      omega

/-- An actual typed compatible retag affects exactly one supplied leaf.
It preserves the count and strictly decreases the total formation size. -/
theorem CompatibleStep.suppliedRetag_leafAnnotationWeight {c : Presheaf.{0}} {s : Telescope c n}
    {A : Small c} {a : Section A} {first next : NativeJudgement true s a}
    (move : CompatibleStep suppliedUnitalRoots.align first next) (measure : LeafAnnotationMeasure) (computed : Bool) :
    ∃ delta, (match measure with | .count => delta = 0 | .formationSize => 0 < delta) ∧
      first.leafAnnotationWeight measure computed = next.leafAnnotationWeight measure computed + delta := by
  induction move with
  | root edge =>
    have actual : SuppliedUnitalStep _ _ := edge
    cases actual with
    | @retag _ value before after retag =>
      cases measure with
      | count => exact ⟨0, rfl, rfl⟩
      | formationSize =>
        have strict := retag.decreases
        refine ⟨before.size - after.size, by omega, ?_⟩
        simp only [leafAnnotationWeight, suppliedWeight]
        omega
  | pathEndpoint body fit side move others ih =>
    obtain ⟨delta, relation, shifted⟩ := ih
    refine ⟨delta, relation, ?_⟩
    cases side
    · simp only [leafAnnotationWeight, others true (by decide), shifted]; omega
    · simp only [leafAnnotationWeight, others false (by decide), shifted]; omega
  | kanWall faces form base fit row move others ih =>
    obtain ⟨delta, relation, shifted⟩ := ih
    have table := wallWeight_shift row shifted (fun i off => congrArg (leafAnnotationWeight measure computed) (others i off))
    exact ⟨delta, relation, by simp only [leafAnnotationWeight, table]; omega⟩
  | _ =>
    obtain ⟨delta, relation, shifted⟩ := by assumption
    exact ⟨delta, relation, by simp only [leafAnnotationWeight, shifted] <;> omega⟩

theorem allowCuts_leafAnnotationWeight {c : Presheaf.{0}} {s : Telescope c n} {A : Small c} {a : Section A}
    (proof : NativeJudgement false s a) (measure : LeafAnnotationMeasure) (computed : Bool) :
    proof.allowCuts.leafAnnotationWeight measure computed = proof.leafAnnotationWeight measure computed := by
  induction proof with
  | substitute impossible _ _ _ => cases impossible
  | _ => simp_all only [allowCuts, leafAnnotationWeight]

private theorem allowCuts_formation_exact {c : Presheaf.{0}} {s : Telescope c n} {A : Small c} {a : Section A}
    (proof : NativeJudgement false s a) : proof.allowCuts.formation = proof.formation := by
  rw [← proof.allowCuts.eliminate_formation, allowCuts_eliminate]

theorem allowCuts_specializedGoalWeight {c : Presheaf.{0}} {s : Telescope c n} {A : Small c} {a : Section A}
    (proof : NativeJudgement false s a) : proof.allowCuts.specializedGoalWeight = proof.specializedGoalWeight := by
  induction proof with
  | substitute impossible _ _ _ => cases impossible
  | _ => simp_all only [allowCuts, specializedGoalWeight, allowCuts_formation_exact]

private def Rule.extraSpecializationConversions (rule : Rule) (children : Nat) : Nat :=
  match rule with
  | .leaf => 0
  | .lambda | .path | .glue => 1
  | .pathAt => 3
  | .kan => children + 1
  | _ => 2

mutual
  /-- Administrative conversion overhead depends only on the complete
  logical proof tree. Conversion annotations themselves are transparent. -/
  def RuleTree.specializationCost : RuleTree → Nat
    | .node rule children => RuleTree.specializationChildren children + rule.extraSpecializationConversions children.length
  termination_by structural tree => tree

  def RuleTree.specializationChildren : List RuleTree → Nat
    | [] => 0
    | child :: siblings => child.specializationCost + specializationChildren siblings
  termination_by structural children => children
end

private theorem specializationChildren_ofFn {length : Nat} (children : Fin length → RuleTree) :
    RuleTree.specializationChildren (List.ofFn children) = wallWeight (fun i => (children i).specializationCost) := by
  induction length with
  | zero => rfl
  | succ length ih => simp only [List.ofFn_succ, RuleTree.specializationChildren, wallWeight, ih]

theorem specializationOverhead_eq_treeCost {c : Presheaf.{0}} {s : Telescope c n} {A : Small c} {a : Section A}
    (proof : NativeJudgement false s a) : proof.specializationOverhead = proof.tree.specializationCost := by
  induction proof with
  | substitute impossible _ _ _ => cases impossible
  | kan faces form cap walls valid capIH wallIH =>
    simp only [specializationOverhead, tree, RuleTree.specializationCost, RuleTree.specializationChildren,
      Rule.extraSpecializationConversions, specializationChildren_ofFn, List.length_cons, List.length_ofFn, capIH, wallIH]
    omega
  | _ =>
    simp_all only [specializationOverhead, tree, RuleTree.specializationCost, RuleTree.specializationChildren,
      Rule.extraSpecializationConversions, Nat.add_zero] <;> omega

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.NativeJudgement

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

open ScheduledRussellProducts (Small)
open NativeJudgement (leafAnnotationWeight eliminateAlong_leafAnnotationWeight allowCuts_leafAnnotationWeight
  eliminateAlong_conversionGoals allowCuts_specializedGoalWeight specializationOverhead_eq_treeCost)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}

private theorem expose_specialization {old : Presheaf.{0}} {source : Telescope old k} {A : Small old} {value : Section A}
    (proof : NativeJudgement false source value) (target : Telescope c n) (change : Map c old) :
    (packedCutFree proof).structuralSpecialization target change = packedCutFree (proof.eliminateAlong target change) := by
  change NativeCutProof.mk _ _ (proof.allowCuts.normalizeCuts.eliminateAlong target change).allowCuts = _
  rw [NativeJudgement.normalizeCuts_allowCuts]
  rfl

/-- Every actual typed supplied retag, in any cut-free premise frame,
can be transported through structural specialization with a strict rank
improvement. The last coordinate resolves genuine conversion-goal ties. -/
theorem cutFree_suppliedRetag_specialized_rank_parts {old : Presheaf.{0}} {source : Telescope old k}
    {A : Small old} {value : Section A} {before after : NativeJudgement false source value}
    (retag : Compatible suppliedUnitalRoots.align (packedCutFree before) (packedCutFree after))
    (target : Telescope c n) (change : Map c old) :
    let left := ((packedCutFree before).structuralSpecialization target change).proof
    let right := ((packedCutFree after).structuralSpecialization target change).proof
    left.tree = right.tree ∧ left.explicitCuts = right.explicitCuts ∧
      left.conversionCount = right.conversionCount ∧
      left.identityAnnotationCount .supplied = right.identityAnnotationCount .supplied ∧
      right.identityAnnotationCount .conversionGoals ≤ left.identityAnnotationCount .conversionGoals ∧
      right.leafAnnotationWeight .formationSize false < left.leafAnnotationWeight .formationSize false := by
  have typed : NativeJudgement.CompatibleStep suppliedUnitalRoots.align before.allowCuts after.allowCuts := by
    cases retag with
    | atProof edge => exact edge
  obtain ⟨trees, _, counts⟩ := suppliedRetagPath_invariants (.single retag)
  change before.allowCuts.tree = after.allowCuts.tree at trees
  change before.allowCuts.conversionCount = after.allowCuts.conversionCount at counts
  have originals : before.tree = after.tree := by
    rw [← NativeJudgement.eliminate_tree before.allowCuts, ← NativeJudgement.eliminate_tree after.allowCuts] at trees
    simpa only [NativeJudgement.allowCuts_eliminate] using trees
  have overhead : before.specializationOverhead = after.specializationOverhead := by
    rw [specializationOverhead_eq_treeCost, specializationOverhead_eq_treeCost, originals]
  have goals := typed.suppliedRetag_specializedGoalWeight.2
  rw [allowCuts_specializedGoalWeight, allowCuts_specializedGoalWeight] at goals
  obtain ⟨_, rfl, leaves⟩ := typed.suppliedRetag_leafAnnotationWeight .count true
  rw [allowCuts_leafAnnotationWeight, allowCuts_leafAnnotationWeight, Nat.add_zero] at leaves
  obtain ⟨delta, pos, sizes⟩ := typed.suppliedRetag_leafAnnotationWeight .formationSize true
  rw [allowCuts_leafAnnotationWeight, allowCuts_leafAnnotationWeight] at sizes
  dsimp only
  rw [expose_specialization, expose_specialization]
  simp only [packedCutFree]
  refine ⟨?_, (NativeJudgement.allowCuts_count _).trans (NativeJudgement.allowCuts_count _).symm, ?_, ?_, ?_, ?_⟩
  · rw [← NativeJudgement.eliminate_tree (before.eliminateAlong target change).allowCuts,
      ← NativeJudgement.eliminate_tree (after.eliminateAlong target change).allowCuts,
      NativeJudgement.allowCuts_eliminate, NativeJudgement.allowCuts_eliminate,
      NativeJudgement.eliminateAlong_tree, NativeJudgement.eliminateAlong_tree, originals]
  · rw [NativeJudgement.eliminateAlong_conversionCount, NativeJudgement.eliminateAlong_conversionCount, counts, overhead]
  · rw [← NativeJudgement.leafAnnotationWeight_count, ← NativeJudgement.leafAnnotationWeight_count,
      eliminateAlong_leafAnnotationWeight, eliminateAlong_leafAnnotationWeight]
    exact leaves
  · rw [eliminateAlong_conversionGoals, eliminateAlong_conversionGoals]
    exact goals
  · rw [eliminateAlong_leafAnnotationWeight, eliminateAlong_leafAnnotationWeight]
    rw [sizes]
    exact Nat.lt_add_of_pos_right pos

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

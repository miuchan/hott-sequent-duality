import CubicalComposedBoundaryNormalization

namespace NatCubical.Glue.Sections.ComposedKanInference

open BoundSides (CubeSub Dimension)

variable {family first second result : Family}

private def fullAtIdentity (guard : Dimension d) : Bool :=
  (guard.subst CubeSub.identity).erase.holds []

private theorem fullAtIdentity_reindex (guard : Dimension d) (sub : CubeSub d e)
    (full : fullAtIdentity guard = true) : fullAtIdentity (guard.subst sub) = true := by
  have active := (Extent.formula_holds guard CubeSub.identity).mpr full
  have restricted := (Extent.formula guard).stable active sub
  rw [cube_left_identity] at restricted
  have rechecked := (Extent.formula_holds guard sub).mp restricted
  unfold fullAtIdentity
  rw [Dimension.subst_compose, cube_right_identity]
  exact rechecked

/-- A written face covering the source cube covers every signed pullback. -/
theorem Rows.full_reindex : (rows : Rows family d) → (sub : CubeSub d e) →
    rows.hasFull = true → (rows.reindex sub).hasFull = true
  | .nil, _, full => by cases full
  | .cons guard line tail, sub, full => by
    change (fullAtIdentity guard || tail.hasFull) = true at full
    change (fullAtIdentity (guard.subst sub) || (tail.reindex sub).hasFull) = true
    simp only [Bool.or_eq_true] at full ⊢
    rcases full with head | rest
    · exact Or.inl (fullAtIdentity_reindex guard sub head)
    · exact Or.inr (Rows.full_reindex tail sub rest)

private theorem readMember_of_replacements {source target : Term family d}
    (forward : source.Replacement target) (backward : target.Replacement source) :
    source.readMember = target.readMember := by
  cases before : source.infer with
  | none =>
    cases after : target.infer with
    | none => simp [Term.readMember, Term.inferCode_exact, before, after]
    | some field =>
      obtain ⟨candidate, found, _⟩ := backward after
      simp [before] at found
  | some field =>
    obtain ⟨candidate, found, same⟩ := forward before
    rw [Term.readMember_of_infer before, Term.readMember_of_infer found, same]

private theorem replacements_for_code {source : Term family d} {computed expected : family.Code d}
    (accepted : source.inferCode = some computed)
    (same : family.codes.denote computed = family.codes.denote expected) :
    source.Replacement (.given expected) ∧ (Term.given expected).Replacement source := by
  rw [Term.inferCode_exact, Option.map_eq_some_iff] at accepted
  obtain ⟨field, found, rfl⟩ := accepted
  constructor
  · intro chosen inferred
    have equal := Option.some.inj (found.symm.trans inferred)
    subst chosen
    exact ⟨_, rfl, same.symm⟩
  · intro chosen inferred
    cases Option.some.inj inferred
    exact ⟨field, found, same⟩

structure Term.FaceAgreement (source target : Term family d) : Prop where
  forward : source.Replacement target
  backward : target.Replacement source
  normalTree : source.faceTree true = target.faceTree true

structure Rows.FaceAgreement (source target : Rows family d) : Prop where
  forward : source.Replacement target
  backward : target.Replacement source
  exposure : source.hasFull = target.hasFull
  normalTree : source.faceTree true = target.faceTree true

private theorem Term.FaceAgreement.unary (rule : Unary first result)
    {source target : Term first d} (step : source.FaceAgreement target) :
    (Term.unary rule source).FaceAgreement (.unary rule target) :=
  ⟨Term.Replacement.unary rule step.forward, Term.Replacement.unary rule step.backward,
    by simp [Term.faceTree, step.normalTree]⟩

private theorem Term.FaceAgreement.binaryLeft (rule : Binary first second result)
    {source target : Term first d} (step : source.FaceAgreement target) (right : Term second d) :
    (Term.binary rule source right).FaceAgreement (.binary rule target right) :=
  ⟨Term.Replacement.binary rule step.forward (Term.Replacement.refl right),
    Term.Replacement.binary rule step.backward (Term.Replacement.refl right),
    by simp [Term.faceTree, step.normalTree]⟩

private theorem Term.FaceAgreement.binaryRight (rule : Binary first second result)
    (left : Term first d) {source target : Term second d} (step : source.FaceAgreement target) :
    (Term.binary rule left source).FaceAgreement (.binary rule left target) :=
  ⟨Term.Replacement.binary rule (Term.Replacement.refl left) step.forward,
    Term.Replacement.binary rule (Term.Replacement.refl left) step.backward,
    by simp [Term.faceTree, step.normalTree]⟩

private theorem Term.FaceAgreement.compose (base : family.context.Code (d+1))
    {source target : Term family d} {rows newRows : Rows family d}
    (cap : source.FaceAgreement target) (sides : rows.FaceAgreement newRows) :
    (Term.compose base source rows).FaceAgreement (.compose base target newRows) := by
  have forward : (Term.compose base source rows).Replacement (.compose base target newRows) :=
    Term.Replacement.compose base cap.forward sides.forward
  have backward : (Term.compose base target newRows).Replacement (.compose base source rows) :=
    Term.Replacement.compose base cap.backward sides.backward
  exact ⟨forward, backward, by
    simp [Term.faceTree, cap.normalTree, sides.normalTree, sides.exposure,
      readMember_of_replacements forward backward]⟩

private theorem Rows.FaceAgreement.cons (guard : Dimension d)
    {line newLine : Term family (d+1)} {tail newTail : Rows family d}
    (head : line.FaceAgreement newLine) (rest : tail.FaceAgreement newTail) :
    (Rows.cons guard line tail).FaceAgreement (.cons guard newLine newTail) :=
  ⟨Rows.Replacement.cons guard head.forward rest.forward,
    Rows.Replacement.cons guard head.backward rest.backward,
    congrArg (fun full => fullAtIdentity guard || full) rest.exposure,
    by simp [Rows.faceTree, head.normalTree, rest.normalTree]⟩

private theorem Term.FaceAgreement.refl (term : Term family d) : term.FaceAgreement term :=
  ⟨Term.Replacement.refl term, Term.Replacement.refl term, rfl⟩

private theorem Rows.FaceAgreement.refl (rows : Rows family d) : rows.FaceAgreement rows :=
  ⟨Rows.Replacement.refl rows, Rows.Replacement.refl rows, rfl, rfl⟩

mutual

/-- A signed pull of a contextual step preserves successful checking in
both directions and preserves the interpreted normal tree. Its second
normalization may need to contract a newly exposed ancestor. -/
theorem Term.FaceStep.reindex_agreement {family : Family} {d : Nat} {source target : Term family d}
    (step : source.FaceStep target) (sub : CubeSub d e) :
    (source.reindex sub).FaceAgreement (target.reindex sub) :=
  match step with
  | .full base cap sides code active accepted => by
    obtain ⟨computed, pulled, value⟩ := Term.inferCode_reindex _ sub accepted
    have renamed : family.codes.denote computed = family.codes.denote (family.codes.rename code sub) :=
      value.trans (family.codes.rename_denote code sub).symm
    have agreement := replacements_for_code pulled renamed
    refine ⟨agreement.1, agreement.2, ?_⟩
    have exposed := sides.full_reindex sub active
    have ready : (Term.compose (family.context.rename base sub.lift) (cap.reindex sub)
      (sides.reindex sub)).inferCode = some computed := pulled
    simp [Term.reindex, Term.faceTree, Term.readMember, exposed, ready, renamed]
  | .unary rule inside =>
    Term.FaceAgreement.unary rule (inside.reindex_agreement sub)
  | .binaryLeft rule inside right =>
    Term.FaceAgreement.binaryLeft rule (inside.reindex_agreement sub) (right.reindex sub)
  | .binaryRight rule left inside =>
    Term.FaceAgreement.binaryRight rule (left.reindex sub) (inside.reindex_agreement sub)
  | .cap base inside sides =>
    Term.FaceAgreement.compose (family.context.rename base sub.lift) (inside.reindex_agreement sub)
      (Rows.FaceAgreement.refl (sides.reindex sub))
  | .sides base cap inside =>
    Term.FaceAgreement.compose (family.context.rename base sub.lift) (Term.FaceAgreement.refl (cap.reindex sub))
      (inside.reindex_agreement sub)

theorem Rows.FaceStep.reindex_agreement {family : Family} {d : Nat} {source target : Rows family d}
    (step : source.FaceStep target) (sub : CubeSub d e) :
    (source.reindex sub).FaceAgreement (target.reindex sub) :=
  match step with
  | .line guard inside tail =>
    Rows.FaceAgreement.cons (guard.subst sub) (inside.reindex_agreement sub.lift)
      (Rows.FaceAgreement.refl (tail.reindex sub))
  | .tail guard line inside =>
    Rows.FaceAgreement.cons (guard.subst sub) (Term.FaceAgreement.refl (line.reindex sub.lift))
      (inside.reindex_agreement sub)

end

theorem Term.FaceSteps.reindex_tree_eq {source target : Term family d}
    (steps : source.FaceSteps target) (sub : CubeSub d e) :
    (source.reindex sub).faceTree true = (target.reindex sub).faceTree true := by
  induction steps with
  | refl => rfl
  | more move _ ih => exact (move.reindex_agreement sub).normalTree.trans ih

/-- Normalize after substitution, or normalize before substitution and
then normalize again. Both routes have the same interpreted normal tree. -/
theorem Term.faceNormalize_reindex (term : Term family d) (sub : CubeSub d e) :
    (term.reindex sub).faceNormalize.faceTree false =
      (term.faceNormalize.reindex sub).faceNormalize.faceTree false := by
  exact (term.reindex sub).faceNormalize_tree.symm.trans
    ((term.faceNormalize_reaches.reindex_tree_eq sub).trans
      (term.faceNormalize.reindex sub).faceNormalize_tree)

end NatCubical.Glue.Sections.ComposedKanInference

namespace NatCubical.Glue.Sections.ComposedKanInference.BoundaryReindexExample

open BoundSides (CubeSub)
open RecursiveKanJudgements (Codes Kernel)

private abbrev semantic := Example.discreteFamily Nat

private def taggedCodes : Codes semantic.context semantic.type where
  Code _ := Nat × Bool
  denote code := semantic.codes.denote code.1
  rename code _ := code
  rename_denote _ _ := rfl
  equal a b := semantic.codes.equal a.1 b.1
  equal_iff a b := semantic.codes.equal_iff a.1 b.1
  encode code := semantic.codes.encode code.1
  sound code := semantic.codes.sound code.1

private def taggedKernel : Kernel taggedCodes where
  result {d} raw _ := (raw.cap.1, d == 0)
  result_exact _ _ := rfl

private abbrev stamped : Family :=
  ⟨semantic.context, semantic.type, semantic.formation, taggedCodes, taggedKernel⟩

private def box (guard : BoundSides.Dimension 1) : Term stamped 1 :=
  .compose () (.given (7, false)) (.cons guard (.given (7, false)) .nil)

private def endpoint : CubeSub 1 0 := fun _ => .top

private def stamp (term : Term stamped d) : Option Bool :=
  term.inferCode.map Prod.snd

-- Rechecking and renaming can give different literal codes for the same member.
#guard stamp (((box .top).reindex endpoint).faceNormalize) == some true
#guard stamp (((box .top).faceNormalize.reindex endpoint).faceNormalize) == some false

theorem equal_normal_members :
    ((box .top).reindex endpoint).faceNormalize.faceTree false =
      ((box .top).faceNormalize.reindex endpoint).faceNormalize.faceTree false :=
  Term.faceNormalize_reindex (box .top) endpoint

-- Signed specialization can expose a redex after an earlier normalization.
#guard ((box (.literal 0 true)).faceNormalize.reindex endpoint).faceWeight == 1
#guard ((box (.literal 0 true)).faceNormalize.reindex endpoint).faceNormalize.faceWeight == 0

end NatCubical.Glue.Sections.ComposedKanInference.BoundaryReindexExample

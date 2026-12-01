import CubicalNativeUnitalCutPeaks

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.NativeJudgement

open ScheduledRussellProducts (Small)
open LexicalRussell.Direct.CutSource (NativeCutProof)
open LexicalRussell.Direct.CutSource.NativeCutProof (literalNativeUnitalCutPackedRoots LiteralNativeUnitalCut PureNativeUnitalCut
  replacePremise Compatible)
open SimpleFunctions (ReductionPath ReductionJoin)
open FormationCompiler (Derivation)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}

private def constructorTag {A : Small c} {a : Section A} : NativeJudgement true s a → Nat
  | .substitute .. => 0 | .supplied .. => 1 | .variable .. => 2 | .lambda .. => 3 | .apply .. => 4
  | .pair .. => 5 | .first .. => 6 | .second .. => 7 | .convert .. => 8 | .path .. => 9
  | .pathAt .. => 10 | .pathApply .. => 11 | .kan .. => 12 | .glue .. => 13 | .unglue .. => 14 | .russell .. => 15

variable {roots : RootRelation}

private theorem compatible_path_fibre {first next : NativeCutProof s}
    (path : ReductionPath (Compatible roots) first next) :
    ∃ proof : NativeJudgement true s first.member,
      next = ⟨first.type, first.member, proof⟩ ∧ ReductionPath (CompatibleStep roots) first.proof proof := by
  induction path with
  | refl => exact ⟨_, rfl, .refl _⟩
  | more step _ ih =>
    cases step with
    | atProof edge =>
      obtain ⟨proof, fixed, rest⟩ := ih
      exact ⟨proof, fixed, .more edge rest⟩

private theorem unpack_join {A : Small c} {a : Section A} {first next : NativeJudgement true s a}
    (joins : ReductionJoin (Compatible roots) ⟨A, a, first⟩ ⟨A, a, next⟩) :
    ReductionJoin (CompatibleStep roots) first next := by
  obtain ⟨middle, before, after⟩ := joins
  obtain ⟨body, rfl, left⟩ := compatible_path_fibre before
  exact ⟨body, left, Compatible.path_atProof_iff.mp after⟩

private theorem lift_compatible_join {A : Small c} {a : Section A} {first next : NativeJudgement true s a}
    (joins : ReductionJoin (Compatible roots) ⟨A, a, first⟩ ⟨A, a, next⟩)
    {new : Presheaf.{0}} {m : Nat} {target : Telescope new m} {B : Small new} {b : Section B}
    (plug : NativeJudgement true s a → NativeJudgement true target b)
    (under : ∀ {left right}, CompatibleStep roots left right → CompatibleStep roots (plug left) (plug right)) :
    ReductionJoin (Compatible roots) ⟨B, b, plug first⟩ ⟨B, b, plug next⟩ := by
  exact (unpack_join joins).map (NativeCutProof.mk B b ∘ plug) (fun edge => .atProof (under edge))

private inductive TableStep {I : Type} {A : I → Type u} (step : ∀ i, A i → A i → Prop) :
    (∀ i, A i) → (∀ i, A i) → Prop where
  | atIndex {first next : ∀ i, A i} (i : I) (chosen : step i (first i) (next i))
      (unchanged : ∀ j, j ≠ i → first j = next j) : TableStep step first next

private theorem replace_at {I : Type} [DecidableEq I] {A : I → Type u}
    (table : ∀ i, A i) (row : I) (value : A row) : replacePremise table row value row = value := by
  unfold replacePremise
  rw [dite_eq_left (Eq.refl row)]

private theorem replace_rebuild {I : Type} [DecidableEq I] {A : I → Type u}
    {before after : ∀ i, A i} (row : I) (same : ∀ i, i ≠ row → before i = after i) :
    replacePremise before row (after row) = after := by
  funext i
  by_cases chosen : i = row
  · subst i
    exact replace_at before row (after row)
  · rw [replacePremise, dite_eq_right chosen]
    exact same i chosen

private theorem tableStep_peaks {I : Type} [DecidableEq I] {A : I → Type u} {step : ∀ i, A i → A i → Prop}
    {before left right : ∀ i, A i} (i j : I) (leftMove : step i (before i) (left i)) (rightMove : step j (before j) (right j))
    (leftFixed : ∀ k, k ≠ i → before k = left k)
    (rightFixed : ∀ k, k ≠ j → before k = right k)
    (shared : ∀ _equal : i = j, ReductionJoin (step i) (left i) (right i)) :
    ReductionJoin (TableStep step) left right := by
  by_cases same : i = j
  · subst j
    obtain ⟨joined, l, r⟩ := shared rfl
    let replace := replacePremise before i
    have moveFocused {p q} (edge : step i p q) : TableStep step (replace p) (replace q) := by
      apply TableStep.atIndex i
      · simpa only [replace, replace_at] using edge
      · intro k other
        simp only [replace, replacePremise, dite_eq_right other]
    have leftPath := l.lift replace (fun edge => .single (moveFocused edge))
    have rightPath := r.lift replace (fun edge => .single (moveFocused edge))
    rw [show replace (left i) = left from replace_rebuild i leftFixed] at leftPath
    rw [show replace (right i) = right from replace_rebuild i rightFixed] at rightPath
    exact ⟨replace joined, leftPath, rightPath⟩
  · let merged := replacePremise left j (right j)
    have atRight : merged j = right j := replace_at left j (right j)
    have atLeft : merged i = left i := by simp only [merged, replacePremise, dite_eq_right same]
    have fromLeft : TableStep step left merged := by
      apply TableStep.atIndex j
      · rw [atRight, ← leftFixed j (Ne.symm same)]
        exact rightMove
      · intro k other
        simp only [merged, replacePremise, dite_eq_right other]
    have fromRight : TableStep step right merged := by
      apply TableStep.atIndex i
      · rw [atLeft, ← rightFixed i same]
        exact leftMove
      · intro k other
        by_cases atJ : k = j
        · subst k
          exact atRight.symm
        · rw [← rightFixed k atJ, leftFixed k other]
          simp only [merged, replacePremise, dite_eq_right atJ]
    exact ⟨merged, .single fromLeft, .single fromRight⟩


/-- The exact packed peaks with one native move at the root. Both
arms keep the actual result section, so a join can be inserted in
every typed premise. -/
def CompatibleRootPeaks (roots : RootRelation) : Prop :=
  ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {value : Section A}
    {first left : NativeJudgement true s value} {right : NativeCutProof s},
    roots.moves first left → Compatible roots ⟨A, value, first⟩ right →
      ReductionJoin (Compatible roots) ⟨A, value, left⟩ right

theorem contextual_compatible_peaks (peaks : CompatibleRootPeaks roots) {first left : NativeCutProof s}
    (one : (Compatible roots) first left) :
    ∀ {other right : NativeCutProof s}, (Compatible roots) other right → first = other →
      ReductionJoin (Compatible roots) left right := by
  cases one with
  | atProof firstMove =>
    induction firstMove with
    | root root =>
      intro other right two same
      exact peaks root (same.symm ▸ two)
    | underCut code move ih =>
      intro other right two same
      cases two with
      | atProof next =>
        cases next
        case root root =>
          exact (peaks root (same ▸ Compatible.atProof (.underCut code move))).symm
        case underCut actual =>
          have aligned := NativeCutProof.mk.inj same
          refine NativeJudgement.substitute.noConfusion rfl rfl HEq.rfl (heq_of_eq aligned.1) aligned.2.1 aligned.2.2 ?_
          intro sameCount _ sameContext _ sameScope _ sameType sameMember sameMap sameCode sameBody
          cases sameCount
          cases sameContext
          cases sameScope
          cases sameType
          cases sameMember
          cases sameMap
          cases sameCode
          cases sameBody
          exact lift_compatible_join (ih (.atProof (by assumption)) rfl)
            (NativeJudgement.substitute rfl code) (fun edge => .underCut code edge)
        all_goals
          have impossible := congrArg (fun p => constructorTag p.proof) same
          cases impossible
    | lambda form move ih =>
      intro other right two same
      cases two with
      | atProof next =>
        cases next
        case root root =>
          exact (peaks root (same ▸ Compatible.atProof (.lambda form move))).symm
        case lambda actual =>
          have aligned := NativeCutProof.mk.inj same
          refine NativeJudgement.lambda.noConfusion rfl rfl HEq.rfl (heq_of_eq aligned.1) aligned.2.1 aligned.2.2 ?_
          intro _ _ _ sameDomain sameCodomain sameBody sameForm sameProof
          cases sameDomain
          cases sameCodomain
          cases sameBody
          cases sameForm
          cases sameProof
          exact lift_compatible_join (ih (.atProof actual) rfl) (NativeJudgement.lambda form) (fun edge => .lambda form edge)
        all_goals
          have impossible := congrArg (fun p => constructorTag p.proof) same
          cases impossible
    | first form move ih =>
      intro other right two same
      cases two with
      | atProof next =>
        cases next
        case root root =>
          exact (peaks root (same ▸ Compatible.atProof (.first form move))).symm
        case first actual =>
          have aligned := NativeCutProof.mk.inj same
          refine NativeJudgement.first.noConfusion rfl rfl HEq.rfl (heq_of_eq aligned.1) aligned.2.1 aligned.2.2 ?_
          intro _ _ _ sameDomain sameCodomain samePair sameForm sameProof
          cases sameDomain
          cases sameCodomain
          cases samePair
          cases sameForm
          cases sameProof
          exact lift_compatible_join (ih (.atProof actual) rfl) (NativeJudgement.first form) (fun edge => .first form edge)
        all_goals
          have impossible := congrArg (fun p => constructorTag p.proof) same
          cases impossible
    | second form move ih =>
      intro other right two same
      cases two with
      | atProof next =>
        cases next
        case root root =>
          exact (peaks root (same ▸ Compatible.atProof (.second form move))).symm
        case second actual =>
          have aligned := NativeCutProof.mk.inj same
          refine NativeJudgement.second.noConfusion rfl rfl HEq.rfl (heq_of_eq aligned.1) aligned.2.1 aligned.2.2 ?_
          intro _ _ _ sameDomain sameCodomain samePair sameForm sameProof
          cases sameDomain
          cases sameCodomain
          cases samePair
          cases sameForm
          cases sameProof
          exact lift_compatible_join (ih (.atProof actual) rfl) (NativeJudgement.second form) (fun edge => .second form edge)
        all_goals
          have impossible := congrArg (fun p => constructorTag p.proof) same
          cases impossible
    | convert form iso move ih =>
      intro other right two same
      cases two with
      | atProof next =>
        cases next
        case root root =>
          exact (peaks root (same ▸ Compatible.atProof (.convert form iso move))).symm
        case convert actual =>
          have aligned := NativeCutProof.mk.inj same
          refine NativeJudgement.convert.noConfusion rfl rfl HEq.rfl (heq_of_eq aligned.1) aligned.2.1 aligned.2.2 ?_
          intro _ _ _ sameSourceType sameTargetType sameSection sameForm sameIso sameProof
          cases sameSourceType
          cases sameTargetType
          cases sameSection
          cases sameForm
          cases sameIso
          cases sameProof
          exact lift_compatible_join (ih (.atProof (by assumption)) rfl) (NativeJudgement.convert form iso) (fun edge => .convert form iso edge)
        all_goals
          have impossible := congrArg (fun p => constructorTag p.proof) same
          cases impossible
    | path move ih =>
      intro other right two same
      cases two with
      | atProof next =>
        cases next
        case root root =>
          exact (peaks root (same ▸ Compatible.atProof (.path move))).symm
        case path actual =>
          have aligned := NativeCutProof.mk.inj same
          refine NativeJudgement.path.noConfusion rfl rfl HEq.rfl (heq_of_eq aligned.1) aligned.2.1 aligned.2.2 ?_
          intro _ _ _ sameAmbient sameBody sameProof
          cases sameAmbient
          cases sameBody
          cases sameProof
          exact lift_compatible_join (ih (.atProof actual) rfl) NativeJudgement.path (fun edge => .path edge)
        all_goals
          have impossible := congrArg (fun p => constructorTag p.proof) same
          cases impossible
    | pathApply form line position move ih =>
      intro other right two same
      cases two with
      | atProof next =>
        cases next
        case root root =>
          exact (peaks root (same ▸ Compatible.atProof (.pathApply form line position move))).symm
        case pathApply actual =>
          have aligned := NativeCutProof.mk.inj same
          refine NativeJudgement.pathApply.noConfusion rfl rfl HEq.rfl (heq_of_eq aligned.1) aligned.2.1 aligned.2.2 ?_
          intro _ _ sameContext _ sameFamily sameForm sameLine samePath sameProof samePosition
          cases sameContext
          cases sameFamily
          cases sameForm
          cases sameLine
          cases samePath
          cases sameProof
          cases samePosition
          exact lift_compatible_join (ih (.atProof actual) rfl) (fun proof => NativeJudgement.pathApply form line proof position) (fun edge => .pathApply form line position edge)
        all_goals
          have impossible := congrArg (fun p => constructorTag p.proof) same
          cases impossible
    | unglue formed move ih =>
      intro other right two same
      cases two with
      | atProof next =>
        cases next
        case root root =>
          exact (peaks root (same ▸ Compatible.atProof (.unglue formed move))).symm
        case unglue actual =>
          have aligned := NativeCutProof.mk.inj same
          refine NativeJudgement.unglue.noConfusion rfl rfl HEq.rfl (heq_of_eq aligned.1) aligned.2.1 aligned.2.2 ?_
          intro _ _ _ sameFormation sameMember sameProof
          cases sameFormation
          cases sameMember
          cases sameProof
          exact lift_compatible_join (ih (.atProof actual) rfl) (NativeJudgement.unglue formed) (fun edge => .unglue formed edge)
        all_goals
          have impossible := congrArg (fun p => constructorTag p.proof) same
          cases impossible
    | applyFn form argument move ih =>
      intro other right two same
      cases two with
      | atProof next =>
        cases next
        case root root =>
          exact (peaks root (same ▸ Compatible.atProof (.applyFn form argument move))).symm
        case applyFn actual =>
          have aligned := NativeCutProof.mk.inj same
          refine NativeJudgement.apply.noConfusion rfl rfl HEq.rfl (heq_of_eq aligned.1) aligned.2.1 aligned.2.2 ?_
          intro _ _ _ sameDomain sameCodomain sameFn sameArg sameForm sameLeft sameRight
          cases sameDomain
          cases sameCodomain
          cases sameFn
          cases sameArg
          cases sameForm
          cases sameLeft
          cases sameRight
          exact lift_compatible_join (ih (.atProof actual) rfl) (fun proof => NativeJudgement.apply form proof argument) (fun edge => .applyFn form argument edge)
        case applyArg actual =>
          have aligned := NativeCutProof.mk.inj same
          refine NativeJudgement.apply.noConfusion rfl rfl HEq.rfl (heq_of_eq aligned.1) aligned.2.1 aligned.2.2 ?_
          intro _ _ _ sameDomain sameCodomain sameFn sameArg sameForm sameLeft sameRight
          cases sameDomain
          cases sameCodomain
          cases sameFn
          cases sameArg
          cases sameForm
          cases sameLeft
          cases sameRight
          exact ⟨_, .single (.atProof (.applyArg form _ actual)), .single (.atProof (.applyFn form _ move))⟩
        all_goals
          have impossible := congrArg (fun p => constructorTag p.proof) same
          cases impossible
    | applyArg form function move ih =>
      intro other right two same
      cases two with
      | atProof next =>
        cases next
        case root root =>
          exact (peaks root (same ▸ Compatible.atProof (.applyArg form function move))).symm
        case applyArg actual =>
          have aligned := NativeCutProof.mk.inj same
          refine NativeJudgement.apply.noConfusion rfl rfl HEq.rfl (heq_of_eq aligned.1) aligned.2.1 aligned.2.2 ?_
          intro _ _ _ sameDomain sameCodomain sameFn sameArg sameForm sameLeft sameRight
          cases sameDomain
          cases sameCodomain
          cases sameFn
          cases sameArg
          cases sameForm
          cases sameLeft
          cases sameRight
          exact lift_compatible_join (ih (.atProof actual) rfl) (NativeJudgement.apply form function) (fun edge => .applyArg form function edge)
        case applyFn actual =>
          have aligned := NativeCutProof.mk.inj same
          refine NativeJudgement.apply.noConfusion rfl rfl HEq.rfl (heq_of_eq aligned.1) aligned.2.1 aligned.2.2 ?_
          intro _ _ _ sameDomain sameCodomain sameFn sameArg sameForm sameLeft sameRight
          cases sameDomain
          cases sameCodomain
          cases sameFn
          cases sameArg
          cases sameForm
          cases sameLeft
          cases sameRight
          exact ⟨_, .single (.atProof (.applyFn form _ actual)), .single (.atProof (.applyArg form _ move))⟩
        all_goals
          have impossible := congrArg (fun p => constructorTag p.proof) same
          cases impossible
    | pairLeft form tail move ih =>
      intro other right two same
      cases two with
      | atProof next =>
        cases next
        case root root =>
          exact (peaks root (same ▸ Compatible.atProof (.pairLeft form tail move))).symm
        case pairLeft actual =>
          have aligned := NativeCutProof.mk.inj same
          refine NativeJudgement.pair.noConfusion rfl rfl HEq.rfl (heq_of_eq aligned.1) aligned.2.1 aligned.2.2 ?_
          intro _ _ _ sameDomain sameCodomain sameFirst sameSecond sameForm sameLeft sameRight
          cases sameDomain
          cases sameCodomain
          cases sameFirst
          cases sameSecond
          cases sameForm
          cases sameLeft
          cases sameRight
          exact lift_compatible_join (ih (.atProof actual) rfl) (fun proof => NativeJudgement.pair form proof tail) (fun edge => .pairLeft form tail edge)
        case pairRight actual =>
          have aligned := NativeCutProof.mk.inj same
          refine NativeJudgement.pair.noConfusion rfl rfl HEq.rfl (heq_of_eq aligned.1) aligned.2.1 aligned.2.2 ?_
          intro _ _ _ sameDomain sameCodomain sameFirst sameSecond sameForm sameLeft sameRight
          cases sameDomain
          cases sameCodomain
          cases sameFirst
          cases sameSecond
          cases sameForm
          cases sameLeft
          cases sameRight
          exact ⟨_, .single (.atProof (.pairRight form _ actual)), .single (.atProof (.pairLeft form _ move))⟩
        all_goals
          have impossible := congrArg (fun p => constructorTag p.proof) same
          cases impossible
    | pairRight form head move ih =>
      intro other right two same
      cases two with
      | atProof next =>
        cases next
        case root root =>
          exact (peaks root (same ▸ Compatible.atProof (.pairRight form head move))).symm
        case pairRight actual =>
          have aligned := NativeCutProof.mk.inj same
          refine NativeJudgement.pair.noConfusion rfl rfl HEq.rfl (heq_of_eq aligned.1) aligned.2.1 aligned.2.2 ?_
          intro _ _ _ sameDomain sameCodomain sameFirst sameSecond sameForm sameLeft sameRight
          cases sameDomain
          cases sameCodomain
          cases sameFirst
          cases sameSecond
          cases sameForm
          cases sameLeft
          cases sameRight
          exact lift_compatible_join (ih (.atProof actual) rfl) (NativeJudgement.pair form head) (fun edge => .pairRight form head edge)
        case pairLeft actual =>
          have aligned := NativeCutProof.mk.inj same
          refine NativeJudgement.pair.noConfusion rfl rfl HEq.rfl (heq_of_eq aligned.1) aligned.2.1 aligned.2.2 ?_
          intro _ _ _ sameDomain sameCodomain sameFirst sameSecond sameForm sameLeft sameRight
          cases sameDomain
          cases sameCodomain
          cases sameFirst
          cases sameSecond
          cases sameForm
          cases sameLeft
          cases sameRight
          exact ⟨_, .single (.atProof (.pairLeft form _ actual)), .single (.atProof (.pairRight form _ move))⟩
        all_goals
          have impossible := congrArg (fun p => constructorTag p.proof) same
          cases impossible
    | glueBase formed side fit move ih =>
      intro other right two same
      cases two with
      | atProof next =>
        cases next
        case root root =>
          exact (peaks root (same ▸ Compatible.atProof (.glueBase formed side fit move))).symm
        case glueBase actual =>
          have aligned := NativeCutProof.mk.inj same
          refine NativeJudgement.glue.noConfusion rfl rfl HEq.rfl (heq_of_eq aligned.1) aligned.2.1 aligned.2.2 ?_
          intro _ _ _ sameFormation sameBase samePart sameLeft sameRight
          cases sameFormation
          cases sameBase
          cases samePart
          cases sameLeft
          cases sameRight
          exact lift_compatible_join (ih (.atProof actual) rfl) (fun proof => NativeJudgement.glue formed proof side fit) (fun edge => .glueBase formed side fit edge)
        case gluePart actual =>
          have aligned := NativeCutProof.mk.inj same
          refine NativeJudgement.glue.noConfusion rfl rfl HEq.rfl (heq_of_eq aligned.1) aligned.2.1 aligned.2.2 ?_
          intro _ _ _ sameFormation sameBase samePart sameLeft sameRight
          cases sameFormation
          cases sameBase
          cases samePart
          cases sameLeft
          cases sameRight
          exact ⟨_, .single (.atProof (.gluePart formed _ fit actual)), .single (.atProof (.glueBase formed _ fit move))⟩
        all_goals
          have impossible := congrArg (fun p => constructorTag p.proof) same
          cases impossible
    | gluePart formed base fit move ih =>
      intro other right two same
      cases two with
      | atProof next =>
        cases next
        case root root =>
          exact (peaks root (same ▸ Compatible.atProof (.gluePart formed base fit move))).symm
        case gluePart actual =>
          have aligned := NativeCutProof.mk.inj same
          refine NativeJudgement.glue.noConfusion rfl rfl HEq.rfl (heq_of_eq aligned.1) aligned.2.1 aligned.2.2 ?_
          intro _ _ _ sameFormation sameBase samePart sameLeft sameRight
          cases sameFormation
          cases sameBase
          cases samePart
          cases sameLeft
          cases sameRight
          exact lift_compatible_join (ih (.atProof actual) rfl) (fun proof => NativeJudgement.glue formed base proof fit) (fun edge => .gluePart formed base fit edge)
        case glueBase actual =>
          have aligned := NativeCutProof.mk.inj same
          refine NativeJudgement.glue.noConfusion rfl rfl HEq.rfl (heq_of_eq aligned.1) aligned.2.1 aligned.2.2 ?_
          intro _ _ _ sameFormation sameBase samePart sameLeft sameRight
          cases sameFormation
          cases sameBase
          cases samePart
          cases sameLeft
          cases sameRight
          exact ⟨_, .single (.atProof (.glueBase formed _ fit actual)), .single (.atProof (.gluePart formed _ fit move))⟩
        all_goals
          have impossible := congrArg (fun p => constructorTag p.proof) same
          cases impossible
    | russellCode meaning body move ih =>
      intro other right two same
      cases two with
      | atProof next =>
        cases next
        case root root =>
          exact (peaks root (same ▸ Compatible.atProof (.russellCode meaning body move))).symm
        case russellCode actual =>
          have aligned := NativeCutProof.mk.inj same
          refine NativeJudgement.russell.noConfusion rfl rfl HEq.rfl (heq_of_eq aligned.1) aligned.2.1 aligned.2.2 ?_
          intro _ _ _ sameCarrier sameMeaning sameCode sameCodeProof sameValue sameValueProof
          cases sameCarrier
          cases sameMeaning
          cases sameCode
          cases sameCodeProof
          cases sameValue
          cases sameValueProof
          exact lift_compatible_join (ih (.atProof actual) rfl) (fun proof => NativeJudgement.russell meaning proof body) (fun edge => .russellCode meaning body edge)
        case russellValue actual =>
          have aligned := NativeCutProof.mk.inj same
          refine NativeJudgement.russell.noConfusion rfl rfl HEq.rfl (heq_of_eq aligned.1) aligned.2.1 aligned.2.2 ?_
          intro _ _ _ sameCarrier sameMeaning sameCode sameCodeProof sameValue sameValueProof
          cases sameCarrier
          cases sameMeaning
          cases sameCode
          cases sameCodeProof
          cases sameValue
          cases sameValueProof
          exact ⟨_, .single (.atProof (.russellValue meaning _ actual)), .single (.atProof (.russellCode meaning _ move))⟩
        all_goals
          have impossible := congrArg (fun p => constructorTag p.proof) same
          cases impossible
    | russellValue meaning head move ih =>
      intro other right two same
      cases two with
      | atProof next =>
        cases next
        case root root =>
          exact (peaks root (same ▸ Compatible.atProof (.russellValue meaning head move))).symm
        case russellValue actual =>
          have aligned := NativeCutProof.mk.inj same
          refine NativeJudgement.russell.noConfusion rfl rfl HEq.rfl (heq_of_eq aligned.1) aligned.2.1 aligned.2.2 ?_
          intro _ _ _ sameCarrier sameMeaning sameCode sameCodeProof sameValue sameValueProof
          cases sameCarrier
          cases sameMeaning
          cases sameCode
          cases sameCodeProof
          cases sameValue
          cases sameValueProof
          exact lift_compatible_join (ih (.atProof actual) rfl) (NativeJudgement.russell meaning head) (fun edge => .russellValue meaning head edge)
        case russellCode actual =>
          have aligned := NativeCutProof.mk.inj same
          refine NativeJudgement.russell.noConfusion rfl rfl HEq.rfl (heq_of_eq aligned.1) aligned.2.1 aligned.2.2 ?_
          intro _ _ _ sameCarrier sameMeaning sameCode sameCodeProof sameValue sameValueProof
          cases sameCarrier
          cases sameMeaning
          cases sameCode
          cases sameCodeProof
          cases sameValue
          cases sameValueProof
          exact ⟨_, .single (.atProof (.russellCode meaning _ actual)), .single (.atProof (.russellValue meaning _ move))⟩
        all_goals
          have impossible := congrArg (fun p => constructorTag p.proof) same
          cases impossible
    | pathBody boundary fit move ih =>
      intro other right two same
      cases two with
      | atProof next =>
        cases next
        case root root =>
          exact (peaks root (same ▸ Compatible.atProof (.pathBody boundary fit move))).symm
        case pathBody actual =>
          have aligned := NativeCutProof.mk.inj same
          refine NativeJudgement.pathAt.noConfusion rfl rfl HEq.rfl (heq_of_eq aligned.1) aligned.2.1 aligned.2.2 ?_
          intro _ _ _ sameAmbient sameBody sameEnds sameBoundary samePremise
          cases sameAmbient
          cases sameBody
          cases sameEnds
          cases sameBoundary
          cases samePremise
          exact lift_compatible_join (ih (.atProof actual) rfl) (fun proof => .pathAt boundary proof fit)
            (fun edge => .pathBody boundary fit edge)
        case pathEndpoint row _family _member _ends _fit _body _before _after actual siblings =>
          have aligned := NativeCutProof.mk.inj same
          refine NativeJudgement.pathAt.noConfusion rfl rfl HEq.rfl (heq_of_eq aligned.1) aligned.2.1 aligned.2.2 ?_
          intro _ _ _ sameAmbient sameBody sameEnds sameBoundary samePremise
          cases sameAmbient
          cases sameBody
          cases sameEnds
          cases sameBoundary
          cases samePremise
          exact ⟨_, .single (.atProof (.pathEndpoint _ fit row actual siblings)),
            .single (.atProof (.pathBody _ fit move))⟩
        all_goals
          have impossible := congrArg (fun p => constructorTag p.proof) same
          cases impossible
    | pathEndpoint body fit row move siblings ih =>
      intro other right two same
      cases two with
      | atProof next =>
        cases next
        case root root =>
          exact (peaks root (same ▸ Compatible.atProof (.pathEndpoint body fit row move siblings))).symm
        case pathBody actual =>
          have aligned := NativeCutProof.mk.inj same
          refine NativeJudgement.pathAt.noConfusion rfl rfl HEq.rfl (heq_of_eq aligned.1) aligned.2.1 aligned.2.2 ?_
          intro _ _ _ sameAmbient sameBody sameEnds sameBoundary samePremise
          cases sameAmbient
          cases sameBody
          cases sameEnds
          cases sameBoundary
          cases samePremise
          exact ⟨_, .single (.atProof (.pathBody _ fit actual)),
            .single (.atProof (.pathEndpoint _ fit row move siblings))⟩
        case pathEndpoint otherRow _family _member _ends _fit _body _before _after actual otherSiblings =>
          have aligned := NativeCutProof.mk.inj same
          refine NativeJudgement.pathAt.noConfusion rfl rfl HEq.rfl (heq_of_eq aligned.1) aligned.2.1 aligned.2.2 ?_
          intro _ _ _ sameAmbient sameBody sameEnds sameBoundary samePremise
          cases sameAmbient
          cases sameBody
          cases sameEnds
          cases sameBoundary
          cases samePremise
          have rows := tableStep_peaks (step := fun _ => CompatibleStep roots) row otherRow move actual siblings otherSiblings (fun equal => by
            cases equal
            exact unpack_join (ih (.atProof actual) rfl))
          exact rows.map (after := (Compatible roots)) (fun table => (⟨_, _, .pathAt table body fit⟩ : NativeCutProof _)) (fun edge => by
            cases edge with
            | atIndex i rewrites unchanged => exact .atProof (.pathEndpoint body fit i rewrites unchanged))
        all_goals
          have impossible := congrArg (fun p => constructorTag p.proof) same
          cases impossible
    | kanCap faces form walls fit move ih =>
      intro other right two same
      cases two with
      | atProof next =>
        cases next
        case root root =>
          exact (peaks root (same ▸ Compatible.atProof (.kanCap faces form walls fit move))).symm
        case kanCap actual =>
          have aligned := NativeCutProof.mk.inj same
          refine NativeJudgement.kan.noConfusion rfl rfl HEq.rfl (heq_of_eq aligned.1) aligned.2.1 aligned.2.2 ?_
          intro _ _ _ sameArity sameFaces sameAmbient sameForm sameCap sameSides sameBase sameWalls
          cases sameArity
          cases sameFaces
          cases sameAmbient
          cases sameForm
          cases sameCap
          cases sameSides
          cases sameBase
          cases sameWalls
          exact lift_compatible_join (ih (.atProof actual) rfl) (fun proof => .kan faces form proof walls fit)
            (fun edge => .kanCap faces form walls fit edge)
        case kanWall row _faces _ambient _form _cap _sides _fit _body _before _after actual siblings =>
          have aligned := NativeCutProof.mk.inj same
          refine NativeJudgement.kan.noConfusion rfl rfl HEq.rfl (heq_of_eq aligned.1) aligned.2.1 aligned.2.2 ?_
          intro _ _ _ sameArity sameFaces sameAmbient sameForm sameCap sameSides sameBase sameWalls
          cases sameArity
          cases sameFaces
          cases sameAmbient
          cases sameForm
          cases sameCap
          cases sameSides
          cases sameBase
          cases sameWalls
          exact ⟨_, .single (.atProof (.kanWall faces form _ fit row actual siblings)),
            .single (.atProof (.kanCap faces form _ fit move))⟩
        all_goals
          have impossible := congrArg (fun p => constructorTag p.proof) same
          cases impossible
    | kanWall faces form base fit row move siblings ih =>
      intro other right two same
      cases two with
      | atProof next =>
        cases next
        case root root =>
          exact (peaks root (same ▸ Compatible.atProof (.kanWall faces form base fit row move siblings))).symm
        case kanCap actual =>
          have aligned := NativeCutProof.mk.inj same
          refine NativeJudgement.kan.noConfusion rfl rfl HEq.rfl (heq_of_eq aligned.1) aligned.2.1 aligned.2.2 ?_
          intro _ _ _ sameArity sameFaces sameAmbient sameForm sameCap sameSides sameBase sameWalls
          cases sameArity
          cases sameFaces
          cases sameAmbient
          cases sameForm
          cases sameCap
          cases sameSides
          cases sameBase
          cases sameWalls
          exact ⟨_, .single (.atProof (.kanCap faces form _ fit actual)),
            .single (.atProof (.kanWall faces form _ fit row move siblings))⟩
        case kanWall otherRow _faces _ambient _form _cap _sides _fit _body _before _after actual otherSiblings =>
          have aligned := NativeCutProof.mk.inj same
          refine NativeJudgement.kan.noConfusion rfl rfl HEq.rfl (heq_of_eq aligned.1) aligned.2.1 aligned.2.2 ?_
          intro _ _ _ sameArity sameFaces sameAmbient sameForm sameCap sameSides sameBase sameWalls
          cases sameArity
          cases sameFaces
          cases sameAmbient
          cases sameForm
          cases sameCap
          cases sameSides
          cases sameBase
          cases sameWalls
          have rows := tableStep_peaks (step := fun _ => CompatibleStep roots) row otherRow move actual siblings otherSiblings (fun equal => by
            cases equal
            exact unpack_join (ih (.atProof actual) rfl))
          exact rows.map (after := (Compatible roots)) (fun table => (⟨_, _, .kan faces form base table fit⟩ : NativeCutProof _)) (fun edge => by
            cases edge with
            | atIndex i rewrites unchanged => exact .atProof (.kanWall faces form base fit i rewrites unchanged))
        all_goals
          have impossible := congrArg (fun p => constructorTag p.proof) same
          cases impossible

/-- For any strongly normalizing compatible native relation, literal
confluence is equivalent to joining the peaks with one root step. -/
theorem compatible_confluent_iff_rootPeaks {roots : RootRelation}
    (terminates : ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n},
      WellFounded (fun next first : NativeCutProof s => Compatible roots first next)) :
    (∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {first left right : NativeCutProof s},
      ReductionPath (Compatible roots) first left → ReductionPath (Compatible roots) first right →
      ReductionJoin (Compatible roots) left right) ↔ CompatibleRootPeaks roots := by
  constructor
  · intro confluent _ _ _ _ _ _ _ _ root competing
    exact confluent (.single (.atProof (.root root))) (.single competing)
  · intro peaks _ _ _ _ _ _ left right
    exact ReductionPath.newman terminates
      (fun one two => contextual_compatible_peaks peaks one two rfl) left right

/-- The one-step peaks whose first arm erases a literal identity cut or
fuses a pair of literal cuts at the root. -/
def PureCutRootPeaks : Prop :=
  ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {first left right : NativeCutProof s},
    LiteralNativeUnitalCut first left → PureNativeUnitalCut first right →
    ReductionJoin PureNativeUnitalCut left right

/-- Pure native unit erasure and cut fusion are confluent in every compatible
context once its literal root peaks join. -/
theorem pureNativeUnitalCut_confluent_of_rootPeaks (peaks : PureCutRootPeaks)
    {first left right : NativeCutProof s}
    (toLeft : ReductionPath PureNativeUnitalCut first left)
    (toRight : ReductionPath PureNativeUnitalCut first right) :
    ReductionJoin PureNativeUnitalCut left right :=
  (compatible_confluent_iff_rootPeaks
    LexicalRussell.Direct.CutSource.NativeCutProof.pureNativeUnitalCut_stronglyNormalizing).mpr
    (fun edge competing => peaks edge competing) toLeft toRight

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.NativeJudgement

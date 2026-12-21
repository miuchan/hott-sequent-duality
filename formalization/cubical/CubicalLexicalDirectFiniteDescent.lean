import CubicalLexicalDirectMixedSelection
import CubicalLexicalDirectMixedPathConversion

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionPath ReductionJoin)

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}

private def ContainsTarget {A : Type u} {p : A → Prop} (items : List (Subtype p)) (target : A) : Prop :=
  ∃ item ∈ items, item.val = target

private theorem ContainsTarget.left {A : Type u} {p : A → Prop} {items next : List (Subtype p)} {target : A}
    (found : ContainsTarget items target) : ContainsTarget (items ++ next) target := by
  obtain ⟨item, listed, rfl⟩ := found
  exact ⟨item, List.mem_append_left _ listed, rfl⟩

private theorem ContainsTarget.right {A : Type u} {p : A → Prop} {items next : List (Subtype p)} {target : A}
    (found : ContainsTarget next target) : ContainsTarget (items ++ next) target := by
  obtain ⟨item, listed, rfl⟩ := found
  exact ⟨item, List.mem_append_right _ listed, rfl⟩

private def liftTargets {A : Type u} {B : Type v} {p : A → Prop} {q : B → Prop}
    (plug : A → B) (proof : ∀ {child}, p child → q (plug child))
    (items : List (Subtype p)) : List (Subtype q) :=
  items.map fun item => ⟨plug item.val, proof item.property⟩

private theorem liftTargets_contains {A : Type u} {B : Type v} {p : A → Prop} {q : B → Prop}
    (plug : A → B) (proof : ∀ {child}, p child → q (plug child))
    {items : List (Subtype p)} {target : A} (found : ContainsTarget items target) :
    ContainsTarget (liftTargets plug proof items) (plug target) := by
  obtain ⟨item, listed, rfl⟩ := found
  exact ⟨⟨_, proof item.property⟩, List.mem_map.mpr ⟨item, listed, rfl⟩, rfl⟩

/-- List all actual root targets, rather than select one. Duplicate
witnesses may occur. Exhaustiveness refers to the given independent
root relation, with no equality test on raw terms. -/
structure FiniteRootEnumerator (rule : RootRelation) where
  roots :
    ∀ {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} (term : CutSource scope decls),
      List {target : CutSource scope decls // rule.moves term target}
  complete :
    ∀ {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {term target : CutSource scope decls},
      rule.moves term target → ∃ found ∈ roots term, found.val = target

namespace FiniteRootEnumerator

variable {rule : RootRelation}

private def liftMoves {localContext : Presheaf.{0}} {localScope : Telescope localContext localCount}
    {localDecls : VariableDeclarations localScope} {before : CutSource localScope localDecls}
    (plug : CutSource localScope localDecls → CutSource scope decls)
    (lifts : ∀ {left right}, ContextStep rule left right → ContextStep rule (plug left) (plug right))
    (moves : List (ContextReduct rule before)) : List (ContextReduct rule (plug before)) :=
  liftTargets plug lifts moves

private theorem liftMoves_contains {localContext : Presheaf.{0}} {localScope : Telescope localContext localCount}
    {localDecls : VariableDeclarations localScope} {before after : CutSource localScope localDecls}
    (plug : CutSource localScope localDecls → CutSource scope decls)
    (lifts : ∀ {left right}, ContextStep rule left right → ContextStep rule (plug left) (plug right))
    {moves : List (ContextReduct rule before)} (found : ContainsTarget moves after) :
    ContainsTarget (liftMoves plug lifts moves) (plug after) :=
  liftTargets_contains plug lifts found

/-- Inspect every compatible position, including each actual indexed
wall. Each output retains its directed one-step certificate. -/
def children (enumerator : FiniteRootEnumerator rule) :
    {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {decls : VariableDeclarations scope} → (term : CutSource scope decls) → List (ContextReduct rule term)
  | _, _, _, _, term =>
    (enumerator.roots term).map (fun move => ⟨move.val, .root move.property⟩) ++
      match term with
      | .ascribe _ _ | .ascribeCode _ _ | .name _ | .variable _ => []
      | .ascribeBuilt type child =>
        liftMoves (CutSource.ascribeBuilt type) (ContextStep.ascribeBuilt type) (children enumerator child)
      | .ascribeBuiltCode code child =>
        liftMoves (CutSource.ascribeBuiltCode code) (ContextStep.ascribeBuiltCode code) (children enumerator child)
      | .cut ctx child => liftMoves (CutSource.cut ctx) (ContextStep.cut ctx) (children enumerator child)
      | .lambda head body => liftMoves (CutSource.lambda head) (ContextStep.lambda head) (children enumerator body)
      | .apply fn arg =>
        liftMoves (fun child => CutSource.apply child arg) (ContextStep.applyFn arg) (children enumerator fn) ++
        liftMoves (CutSource.apply fn) (ContextStep.applyArg fn) (children enumerator arg)
      | .pair head tail left right =>
        liftMoves (fun child => CutSource.pair head tail child right)
          (ContextStep.pairLeft head tail right) (children enumerator left) ++
        liftMoves (CutSource.pair head tail left) (ContextStep.pairRight head tail left) (children enumerator right)
      | .first child => liftMoves CutSource.first ContextStep.first (children enumerator child)
      | .second child => liftMoves CutSource.second ContextStep.second (children enumerator child)
      | .pathAbstract body => liftMoves CutSource.pathAbstract ContextStep.pathAbstract (children enumerator body)
      | .pathAt family lower upper body =>
        liftMoves (fun child => CutSource.pathAt family child upper body)
          (ContextStep.pathLower family upper body) (children enumerator lower) ++
        (liftMoves (fun child => CutSource.pathAt family lower child body)
          (ContextStep.pathUpper family lower body) (children enumerator upper) ++
        liftMoves (CutSource.pathAt family lower upper) (ContextStep.pathBody family lower upper) (children enumerator body))
      | .pathApply child position =>
        liftMoves (fun term => CutSource.pathApply term position) (ContextStep.pathApply position) (children enumerator child)
      | .glue formed base part =>
        liftMoves (fun child => CutSource.glue formed child part) (ContextStep.glueBase formed part) (children enumerator base) ++
        liftMoves (CutSource.glue formed base) (ContextStep.gluePart formed base) (children enumerator part)
      | .unglue child => liftMoves CutSource.unglue ContextStep.unglue (children enumerator child)
      | .compose family cap guards walls =>
        liftMoves (fun child => CutSource.compose family child guards walls)
          (ContextStep.composeCap family guards walls) (children enumerator cap) ++
        (List.finRange _).flatMap fun i => (children enumerator (walls i)).map fun move =>
          ⟨.compose family cap guards (replaceWall guards walls i move.val),
            ContextStep.composeAtWall family cap guards walls i move.property⟩

private theorem children_contains (enumerator : FiniteRootEnumerator rule) {first next : CutSource scope decls}
    (move : ContextStep rule first next) : ContainsTarget (enumerator.children first) next := by
  induction move with
  | root move =>
    obtain ⟨child, listed, rfl⟩ := enumerator.complete move
    rw [children.eq_def]
    exact ContainsTarget.left ⟨⟨_, .root child.property⟩, List.mem_map.mpr ⟨child, listed, rfl⟩, rfl⟩
  | ascribeBuilt type _ ih =>
    rw [children.eq_def]
    exact ContainsTarget.right (liftMoves_contains _ (ContextStep.ascribeBuilt type) ih)
  | ascribeBuiltCode code _ ih =>
    rw [children.eq_def]
    exact ContainsTarget.right (liftMoves_contains _ (ContextStep.ascribeBuiltCode code) ih)
  | cut ctx _ ih =>
    rw [children.eq_def]
    exact ContainsTarget.right (liftMoves_contains _ (ContextStep.cut ctx) ih)
  | lambda head _ ih =>
    rw [children.eq_def]
    exact ContainsTarget.right (liftMoves_contains _ (ContextStep.lambda head) ih)
  | applyFn arg _ ih =>
    rw [children.eq_def]
    exact ContainsTarget.right (ContainsTarget.left (liftMoves_contains _ (ContextStep.applyFn arg) ih))
  | applyArg fn _ ih =>
    rw [children.eq_def]
    exact ContainsTarget.right (ContainsTarget.right (liftMoves_contains _ (ContextStep.applyArg fn) ih))
  | pairLeft head tail right _ ih =>
    rw [children.eq_def]
    exact ContainsTarget.right (ContainsTarget.left (liftMoves_contains _ (ContextStep.pairLeft head tail right) ih))
  | pairRight head tail left _ ih =>
    rw [children.eq_def]
    exact ContainsTarget.right (ContainsTarget.right (liftMoves_contains _ (ContextStep.pairRight head tail left) ih))
  | first _ ih => rw [children.eq_def]; exact ContainsTarget.right (liftMoves_contains _ ContextStep.first ih)
  | second _ ih => rw [children.eq_def]; exact ContainsTarget.right (liftMoves_contains _ ContextStep.second ih)
  | pathAbstract _ ih => rw [children.eq_def]; exact ContainsTarget.right (liftMoves_contains _ ContextStep.pathAbstract ih)
  | pathLower family upper body _ ih =>
    rw [children.eq_def]
    exact ContainsTarget.right (ContainsTarget.left (liftMoves_contains _ (ContextStep.pathLower family upper body) ih))
  | pathUpper family lower body _ ih =>
    rw [children.eq_def]
    exact ContainsTarget.right (ContainsTarget.right (ContainsTarget.left
      (liftMoves_contains _ (ContextStep.pathUpper family lower body) ih)))
  | pathBody family lower upper _ ih =>
    rw [children.eq_def]
    exact ContainsTarget.right (ContainsTarget.right (ContainsTarget.right
      (liftMoves_contains _ (ContextStep.pathBody family lower upper) ih)))
  | pathApply position _ ih =>
    rw [children.eq_def]
    exact ContainsTarget.right (liftMoves_contains _ (ContextStep.pathApply position) ih)
  | glueBase formed part _ ih =>
    rw [children.eq_def]
    exact ContainsTarget.right (ContainsTarget.left (liftMoves_contains _ (ContextStep.glueBase formed part) ih))
  | gluePart formed base _ ih =>
    rw [children.eq_def]
    exact ContainsTarget.right (ContainsTarget.right (liftMoves_contains _ (ContextStep.gluePart formed base) ih))
  | unglue _ ih => rw [children.eq_def]; exact ContainsTarget.right (liftMoves_contains _ ContextStep.unglue ih)
  | composeCap family guards walls _ ih =>
    rw [children.eq_def]
    exact ContainsTarget.right (ContainsTarget.left (liftMoves_contains _ (ContextStep.composeCap family guards walls) ih))
  | @composeWall _ _ _ _ _ family cap guards before after row _ others ih =>
    obtain ⟨child, listed, accepted⟩ := ih
    rw [children.eq_def]
    apply ContainsTarget.right
    apply ContainsTarget.right
    refine ⟨⟨_, ContextStep.composeAtWall family cap guards before row child.property⟩, ?_, ?_⟩
    · exact List.mem_flatMap.mpr ⟨row, List.mem_finRange _, List.mem_map.mpr ⟨child, listed, rfl⟩⟩
    · change CutSource.compose family cap guards (replaceWall guards before row child.val) =
        CutSource.compose family cap guards after
      rw [accepted, ← eq_replaceWall_of_others guards before after row others]

theorem children_exact (enumerator : FiniteRootEnumerator rule) (first next : CutSource scope decls) :
    (∃ candidate ∈ enumerator.children first, candidate.val = next) ↔ ContextStep rule first next := by
  constructor
  · rintro ⟨candidate, _, rfl⟩
    exact candidate.property
  · exact enumerator.children_contains

section Descent

variable (enumerator : FiniteRootEnumerator rule) {Rank : Type v} [WellFoundedRelation Rank]
variable (rank : CutSource scope decls → Rank)
variable (decreases : ∀ {first next : CutSource scope decls}, ContextStep rule first next →
    WellFoundedRelation.rel (rank next) (rank first))

/-- Enumerate all descendants by the supplied descending rank.
Every list entry carries its actual finite path from the start. -/
def descendants (enumerator : FiniteRootEnumerator rule) {Rank : Type v} [WellFoundedRelation Rank]
    (rank : CutSource scope decls → Rank)
    (decreases : ∀ {first next : CutSource scope decls}, ContextStep rule first next →
      WellFoundedRelation.rel (rank next) (rank first))
    (first : CutSource scope decls) : List {next : CutSource scope decls // ContextSteps rule first next} :=
  ⟨first, .refl first⟩ :: (enumerator.children first).flatMap fun child =>
    (descendants enumerator rank decreases child.val).map fun tail => ⟨tail.val, .more child.property tail.property⟩
termination_by rank first
decreasing_by exact decreases child.property

private theorem descendants_complete {first next : CutSource scope decls} (path : ContextSteps rule first next) :
    ContainsTarget (descendants enumerator rank decreases first) next := by
  induction path with
  | refl term =>
    rw [descendants.eq_def]
    exact ⟨⟨term, .refl term⟩, List.mem_cons_self, rfl⟩
  | @more first middle next move _ ih =>
    obtain ⟨child, atChild, sameChild⟩ := children_contains enumerator move
    have target : child = (⟨middle, move⟩ : ContextReduct rule first) := Subtype.ext sameChild
    subst child
    obtain ⟨last, listed, sameTarget⟩ := ih
    rw [descendants.eq_def]
    refine ⟨⟨last.val, .more move last.property⟩, ?_, sameTarget⟩
    apply List.mem_cons_of_mem
    exact List.mem_flatMap.mpr ⟨⟨middle, move⟩, atChild, List.mem_map.mpr ⟨last, listed, rfl⟩⟩

theorem descendants_exact (first next : CutSource scope decls) :
    (∃ candidate ∈ descendants enumerator rank decreases first, candidate.val = next) ↔
      ContextSteps rule first next := by
  constructor
  · rintro ⟨candidate, _, rfl⟩
    exact candidate.property
  · exact descendants_complete enumerator rank decreases

variable (first next : CutSource scope decls)
variable (tests : ∀ left ∈ descendants enumerator rank decreases first,
  ∀ right ∈ descendants enumerator rank decreases next, Decidable (left.val = right.val))

/-- Try equality only on actual pairs in the two finite descendant
lists. The comparison may use local equality evidence. -/
def joinTest : Bool :=
  (descendants enumerator rank decreases first).attach.any fun left =>
    (descendants enumerator rank decreases next).attach.any fun right =>
      @decide _ (tests left.val left.property right.val right.property)

theorem joinTest_exact : joinTest enumerator rank decreases first next tests = true ↔
    ReductionJoin (ContextStep rule) first next := by
  simp only [joinTest, List.any_eq_true]
  constructor
  · rintro ⟨left, _, right, _, found⟩
    have same := @of_decide_eq_true _ (tests left.val left.property right.val right.property) found
    exact ⟨left.val.val, left.val.property, same.symm ▸ right.val.property⟩
  · rintro ⟨common, fromFirst, fromNext⟩
    obtain ⟨left, leftMem, leftEq⟩ := (descendants_exact enumerator rank decreases first common).mpr fromFirst
    obtain ⟨right, rightMem, rightEq⟩ := (descendants_exact enumerator rank decreases next common).mpr fromNext
    refine ⟨⟨left, leftMem⟩, List.mem_attach _ _, ⟨right, rightMem⟩, List.mem_attach _ _, ?_⟩
    exact @decide_eq_true _ (tests left leftMem right rightMem) (leftEq.trans rightEq.symm)

end Descent

end FiniteRootEnumerator

private theorem join_trans_of_confluence {rule : RootRelation}
    (confluence : ∀ {first left right : CutSource scope decls}, ContextSteps rule first left →
      ContextSteps rule first right → ReductionJoin (ContextStep rule) left right)
    {first middle next : CutSource scope decls}
    (left : ReductionJoin (ContextStep rule) first middle) (right : ReductionJoin (ContextStep rule) middle next) :
    ReductionJoin (ContextStep rule) first next := by
  obtain ⟨leftTarget, firstPath, middleLeft⟩ := left
  obtain ⟨rightTarget, middleRight, nextPath⟩ := right
  obtain ⟨joined, fromLeft, fromRight⟩ := confluence middleLeft middleRight
  exact ⟨joined, firstPath.trans fromLeft, nextPath.trans fromRight⟩

theorem sourceConversion_iff_join_of_confluence {rule : RootRelation}
    (confluence : ∀ {first left right : CutSource scope decls}, ContextSteps rule first left →
      ContextSteps rule first right → ReductionJoin (ContextStep rule) left right)
    {first next : CutSource scope decls} :
    SourceConversion rule first next ↔ ReductionJoin (ContextStep rule) first next := by
  constructor
  · intro converted
    induction converted with
    | refl term => exact .refl _ term
    | more step _ ih =>
      exact join_trans_of_confluence confluence
        (step.elim (fun edge => ⟨_, .single edge, .refl _⟩) (fun edge => ⟨_, .refl _, .single edge⟩)) ih
  · rintro ⟨_, left, right⟩
    have forward : SourceConversion rule _ _ := left.lift id (fun edge => .single (.inl edge))
    have backward : SourceConversion rule _ _ := right.lift id (fun edge => .single (.inl edge))
    exact forward.trans backward.reverse

/-- Once the independently specified root peaks are joined, the
finite descendant comparison decides the whole generated zig-zag
relation. Its completeness uses the actual contextual peak theorem. -/
theorem FiniteRootEnumerator.joinTest_conversion {rule : RootRelation} (enumerator : FiniteRootEnumerator rule)
    {Rank : Type v} [WellFoundedRelation Rank] (rank : CutSource scope decls → Rank)
    (decreases : ∀ {first next}, ContextStep rule first next → WellFoundedRelation.rel (rank next) (rank first))
    (roots : RootContextPeaks rule) (first next : CutSource scope decls)
    (tests : ∀ left ∈ enumerator.descendants rank decreases first,
      ∀ right ∈ enumerator.descendants rank decreases next, Decidable (left.val = right.val)) :
    enumerator.joinTest rank decreases first next tests = true ↔ SourceConversion rule first next := by
  have wellFounded : WellFounded (fun next first : CutSource scope decls => ContextStep rule first next) :=
    Subrelation.wf (fun move => decreases move) (InvImage.wf rank WellFoundedRelation.wf)
  exact (enumerator.joinTest_exact rank decreases first next tests).trans
    (sourceConversion_iff_join_of_confluence (ContextSteps.confluent_of_rootPeaks roots wellFounded)).symm

open UniverseReduction (Step)

private def universeRootMoves :
    {kind : Kind} → {n d : Nat} → (written : Expr kind n d) → List {next : Expr kind n d // Step written next}
  | _, _, _, .decode (.quote inner) => [⟨inner, .decodeQuote inner⟩]
  | _, _, _, .quote (.decode inner) => [⟨inner, .quoteDecode inner⟩]
  | _, _, _, _ => []

/-- All possible local and nested annotation contractions. In
particular a root quote/decode contraction does not mask alternatives
in its operands. -/
def universeMoves :
    {kind : Kind} → {n d : Nat} → (written : Expr kind n d) → List {next : Expr kind n d // Step written next}
  | _, _, _, written => universeRootMoves written ++
    match written with
    | .name _ | .observe _ _ => []
    | .pi head tail =>
      liftTargets (fun type => Expr.pi type tail) (Step.piDomain tail) (universeMoves head) ++
      liftTargets (Expr.pi head) (Step.piCodomain head) (universeMoves tail)
    | .sigma head tail =>
      liftTargets (fun type => Expr.sigma type tail) (Step.sigmaDomain tail) (universeMoves head) ++
      liftTargets (Expr.sigma head) (Step.sigmaCodomain head) (universeMoves tail)
    | .path family lower upper =>
      liftTargets (fun type => Expr.path type lower upper) (Step.pathFamily lower upper) (universeMoves family)
    | .quote child => liftTargets Expr.quote Step.underQuote (universeMoves child)
    | .decode child => liftTargets Expr.decode Step.underDecode (universeMoves child)
    | .glue guard base part forward extension =>
      liftTargets (fun type => Expr.glue guard type part forward extension) (Step.glueBase guard part forward extension)
        (universeMoves base) ++
      liftTargets (fun type => Expr.glue guard base type forward extension) (Step.gluePart guard base forward extension)
        (universeMoves part)

private theorem universeMoves_contains {first next : Expr kind n d} (step : Step first next) :
    ContainsTarget (universeMoves first) next := by
  induction step with
  | decodeQuote type =>
    rw [universeMoves.eq_def]
    exact ContainsTarget.left ⟨⟨type, .decodeQuote type⟩, List.mem_cons_self, rfl⟩
  | quoteDecode code =>
    rw [universeMoves.eq_def]
    exact ContainsTarget.left ⟨⟨code, .quoteDecode code⟩, List.mem_cons_self, rfl⟩
  | piDomain tail _ ih =>
    rw [universeMoves.eq_def]
    exact ContainsTarget.right (ContainsTarget.left (liftTargets_contains _ (Step.piDomain tail) ih))
  | piCodomain head _ ih =>
    rw [universeMoves.eq_def]
    exact ContainsTarget.right (ContainsTarget.right (liftTargets_contains _ (Step.piCodomain head) ih))
  | sigmaDomain tail _ ih =>
    rw [universeMoves.eq_def]
    exact ContainsTarget.right (ContainsTarget.left (liftTargets_contains _ (Step.sigmaDomain tail) ih))
  | sigmaCodomain head _ ih =>
    rw [universeMoves.eq_def]
    exact ContainsTarget.right (ContainsTarget.right (liftTargets_contains _ (Step.sigmaCodomain head) ih))
  | pathFamily lower upper _ ih =>
    rw [universeMoves.eq_def]
    exact ContainsTarget.right (liftTargets_contains _ (Step.pathFamily lower upper) ih)
  | underQuote _ ih => rw [universeMoves.eq_def]; exact ContainsTarget.right (liftTargets_contains _ Step.underQuote ih)
  | underDecode _ ih => rw [universeMoves.eq_def]; exact ContainsTarget.right (liftTargets_contains _ Step.underDecode ih)
  | glueBase guard part forward extension _ ih =>
    rw [universeMoves.eq_def]
    exact ContainsTarget.right (ContainsTarget.left (liftTargets_contains _ (Step.glueBase guard part forward extension) ih))
  | gluePart guard base forward extension _ ih =>
    rw [universeMoves.eq_def]
    exact ContainsTarget.right (ContainsTarget.right (liftTargets_contains _ (Step.gluePart guard base forward extension) ih))

theorem universeMoves_exact (first next : Expr kind n d) :
    (∃ candidate ∈ universeMoves first, candidate.val = next) ↔ Step first next := by
  constructor
  · rintro ⟨candidate, _, rfl⟩
    exact candidate.property
  · exact universeMoves_contains

private def annotationRootMoves (written : CutSource scope decls) :
    List {next : CutSource scope decls // AnnotationRoot written next} :=
  match written with
  | .ascribe type term => liftTargets (fun form => CutSource.ascribe form term) (AnnotationRoot.ascribe term) (universeMoves type)
  | .ascribeCode code term =>
    liftTargets (fun form => CutSource.ascribeCode form term) (AnnotationRoot.ascribeCode term) (universeMoves code)
  | .ascribeBuilt type child =>
    liftTargets (fun form => CutSource.ascribeBuilt form child) (AnnotationRoot.ascribeBuilt child) (universeMoves type)
  | .ascribeBuiltCode code child =>
    liftTargets (fun form => CutSource.ascribeBuiltCode form child) (AnnotationRoot.ascribeBuiltCode child) (universeMoves code)
  | .pathAt family lower upper body =>
    liftTargets (fun form => CutSource.pathAt form lower upper body) (AnnotationRoot.pathAt lower upper body) (universeMoves family)
  | .compose family cap guards walls =>
    liftTargets (fun form => CutSource.compose form cap guards walls) (AnnotationRoot.compose cap guards walls) (universeMoves family)
  | _ => []

def finiteAnnotationEnumerator : FiniteRootEnumerator annotationRules where
  roots := annotationRootMoves
  complete := by
    intro _ _ _ _ _ _ checked
    cases (show AnnotationRoot _ _ from checked) with
    | ascribe term move => exact liftTargets_contains _ (AnnotationRoot.ascribe term) (universeMoves_contains move)
    | ascribeCode term move => exact liftTargets_contains _ (AnnotationRoot.ascribeCode term) (universeMoves_contains move)
    | ascribeBuilt body move => exact liftTargets_contains _ (AnnotationRoot.ascribeBuilt body) (universeMoves_contains move)
    | ascribeBuiltCode body move => exact liftTargets_contains _ (AnnotationRoot.ascribeBuiltCode body) (universeMoves_contains move)
    | pathAt lower upper body move => exact liftTargets_contains _ (AnnotationRoot.pathAt lower upper body) (universeMoves_contains move)
    | compose cap guards walls move => exact liftTargets_contains _ (AnnotationRoot.compose cap guards walls) (universeMoves_contains move)

def FiniteRootEnumerator.withAnnotations {rule : RootRelation} (enumerator : FiniteRootEnumerator rule) :
    FiniteRootEnumerator (mixedSourceRules rule) where
  roots written :=
    (enumerator.roots written).map (fun found => ⟨found.val, .inl found.property⟩) ++
    (finiteAnnotationEnumerator.roots written).map (fun found => ⟨found.val, .inr found.property⟩)
  complete := by
    intro _ _ _ _ _ _ move
    rcases move with core | annotation
    · obtain ⟨found, listed, rfl⟩ := enumerator.complete core
      exact ContainsTarget.left ⟨⟨found.val, .inl found.property⟩, List.mem_map.mpr ⟨found, listed, rfl⟩, rfl⟩
    · obtain ⟨found, listed, rfl⟩ := finiteAnnotationEnumerator.complete annotation
      exact ContainsTarget.right ⟨⟨found.val, .inr found.property⟩, List.mem_map.mpr ⟨found, listed, rfl⟩, rfl⟩

private def computedPathRootMoves (host : Host) (written : CutSource scope decls) :
    List {next : CutSource scope decls // ComputedPathRoot host written next} :=
  match written with
  | .pathApply (.pathAbstract body) position =>
    ((eliminate host body).attach.map fun checked =>
      ⟨.cut (Lexical.SubstitutionContext.singleDimension decls position) body,
        .beta (eliminate_reflects host body checked.val checked.property) position⟩).toList
  | _ => []

private def computedPathEnumerator (host : Host) : FiniteRootEnumerator ⟨ComputedPathRoot host⟩ where
  roots := computedPathRootMoves host
  complete := by
    intro _ _ _ _ _ _ move
    cases (show ComputedPathRoot host _ _ from move) with
    | beta accepted position =>
      simp only [computedPathRootMoves, Option.attach_eq_some _ ⟨_, accepted.accepts⟩, Option.map_some]
      exact ⟨_, List.mem_cons_self, rfl⟩

private theorem computedPath_decreases (host : Host) : RootLexDecreasing ⟨ComputedPathRoot host⟩ := by
  intro _ _ _ _ _ _ move
  exact .inl (principalRules_decrease host (ComputedPathRoot.principal move))

/-- All actual computed-path and written annotation descendants.
This retains alternatives even when a selected schedule would fail
to find a common term. -/
def computedPathAnnotationDescendants (host : Host) (written : CutSource scope decls) :
    List {next : CutSource scope decls // ContextSteps (computedPathAnnotationRules host) written next} :=
  ((computedPathEnumerator host).withAnnotations).descendants mixedSourceRank
    (fun move => move.mixedSource_decreases (computedPath_decreases host)) written

theorem computedPathAnnotationDescendants_exact (host : Host) (first next : CutSource scope decls) :
    (∃ found ∈ computedPathAnnotationDescendants host first, found.val = next) ↔
      ContextSteps (computedPathAnnotationRules host) first next :=
  ((computedPathEnumerator host).withAnnotations).descendants_exact mixedSourceRank
    (fun move => move.mixedSource_decreases (computedPath_decreases host)) first next

private def cutArgumentLabel (term : CutSource scope decls) : Nat :=
  match term with
  | .cut ctx _ =>
    if present : 0 < ctx.n then
      match ctx.written.variable ⟨0, present⟩ with
      | .name label => label
      | _ => 0
    else 0
  | _ => 0

private theorem listed_le_sum {label : Nat} {labels : List Nat} (present : label ∈ labels) :
    label ≤ labels.sum := by
  induction labels with
  | nil => cases present
  | cons head rest ih =>
    rcases List.mem_cons.mp present with rfl | later
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih later) (Nat.le_add_left _ _)

/-- An unrestricted ordinary beta redex has infinitely many literal
successors, even with both operand derivations and the selected
section fixed. Thus the original principal relation cannot have a
finite enumerator in any host admitting this redex. -/
theorem principal_not_finite_at_lambda {host : Host} {domain : ScheduledRussellProducts.Small context}
    {head : FormationCompiler.Derivation context domain}
    {body : CutSource (.term scope domain) (decls.termExtension head)} {argument : CutSource scope decls}
    {bodyRead : SurfaceReading (.term scope domain)} {argRead : SurfaceReading scope} {used : SurfaceAt scope head}
    (bodyChecked : Derives host body bodyRead) (argChecked : Derives host argument argRead)
    (selected : argRead.coerce host.lexical.conversions head = some used) :
    ¬ Nonempty (FiniteRootEnumerator (principalRules host)) := by
  rintro ⟨enumerator⟩
  let labels := (enumerator.roots (CutSource.apply (.lambda head body) argument)).map fun found =>
    cutArgumentLabel found.val
  let oversized := labels.sum + 1
  let chosen := Lexical.SubstitutionContext.singleTerm decls head (.name oversized) used.member
  have move : PrincipalRoot host (CutSource.apply (.lambda head body) argument) (.cut chosen body) :=
    .lambda bodyChecked argChecked selected (.name oversized)
  obtain ⟨candidate, listed, sameTarget⟩ := enumerator.complete move
  have label : cutArgumentLabel (CutSource.cut chosen body) = oversized := by
    simp [cutArgumentLabel, chosen, Lexical.SubstitutionContext.singleTerm, LexicalSubstitution.singleTerm]
    rfl
  have absurd := listed_le_sum (labels := labels) (label := oversized)
    (List.mem_map.mpr ⟨candidate, listed, (congrArg cutArgumentLabel sameTarget).trans label⟩)
  exact Nat.not_succ_le_self _ absurd

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

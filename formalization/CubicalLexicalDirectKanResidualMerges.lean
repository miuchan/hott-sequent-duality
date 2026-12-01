import CubicalLexicalDirectCanonicalGuardedKan
import CubicalLexicalDirectOpaqueKanSelected

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionJoin)
open CutBoundary (FullWall fullWallTarget)

variable {host : Host} {context : Presheaf.{0}} {scope : Telescope context n} {decls : VariableDeclarations scope}

/-- Two checked contractions of the same written Kan composition.
The ambient rule records the two contractions actually admitted. -/
structure FullWallResidualFork (walls : RootRelation) (first next : CutSource scope decls) : Prop where
  shared : ∃ (arity : Nat) (family : Expr .formation n (scope.dimensionCount + 1))
    (cap : CutSource scope decls) (guards : Fin arity → WrittenFace scope)
    (table : ∀ row, WallSource (decls := decls) guards row),
    walls.moves (.compose family cap guards table) first ∧ walls.moves (.compose family cap guards table) next

theorem FullWallResidualFork.reverse {walls : RootRelation} {first next : CutSource scope decls}
    (fork : FullWallResidualFork walls first next) : FullWallResidualFork walls next first := by
  obtain ⟨arity, family, cap, guards, table, left, right⟩ := fork.shared
  exact ⟨⟨arity, family, cap, guards, table, right, left⟩⟩

theorem FullWallResidualFork.convert {walls : RootRelation} {first next : CutSource scope decls}
    (fork : FullWallResidualFork walls first next) : SourceConversion walls first next := by
  obtain ⟨_, _, _, _, _, left, right⟩ := fork.shared
  exact .more (.inr (.root left)) (.single (.inl (.root right)))

/-- Direct a witnessed Kan residual conversion by a strict decrease of
the primitive labels at a fixed constructor word and annotation cost. -/
structure FullWallResidualMerge (walls : RootRelation) (first next : CutSource scope decls) : Prop where
  fork : FullWallResidualFork walls first next
  word : next.preorderWord = first.preorderWord
  annotations : ascriptionCost writtenFormationRank next = ascriptionCost writtenFormationRank first
  labels : primitiveLabelSum next < primitiveLabelSum first

def fullWallResidualMergeRules (walls : RootRelation) : RootRelation := ⟨FullWallResidualMerge walls⟩

theorem ContextStep.preserves_ascriptionCost {rule : RootRelation} {first next : CutSource scope decls}
    (step : ContextStep rule first next)
    (keeps : ∀ {c k} {site : Telescope c k} {variables : VariableDeclarations site} {a b : CutSource site variables},
      rule.moves a b → ascriptionCost writtenFormationRank b = ascriptionCost writtenFormationRank a) :
    ascriptionCost writtenFormationRank next = ascriptionCost writtenFormationRank first := by
  induction step with
  | root edge => exact keeps edge
  | @composeWall _ _ _ _ _ _ _ _ before after index _ unchanged ih =>
    have sameCosts : (fun i => ascriptionCost writtenFormationRank (after i)) =
        fun i => ascriptionCost writtenFormationRank (before i) := by
      funext i
      by_cases selected : i = index
      · subst i
        exact ih
      · exact congrArg (ascriptionCost writtenFormationRank) (unchanged i selected).symm
    simp only [ascriptionCost, sameCosts]
  | _ => simp_all only [ascriptionCost]

theorem FullWallResidualMerge.contextual_rank {walls : RootRelation} {first next : CutSource scope decls}
    (step : ContextStep (fullWallResidualMergeRules walls) first next) :
    next.preorderWord = first.preorderWord ∧
    ascriptionCost writtenFormationRank next = ascriptionCost writtenFormationRank first ∧
      primitiveLabelSum next < primitiveLabelSum first := by
  have structural := AnchoredNames.context_preservesWord_lowersLabels
    (fun edge : (fullWallResidualMergeRules walls).moves _ _ => ⟨edge.word, edge.labels⟩) step
  exact ⟨structural.1, step.preserves_ascriptionCost (fun edge => edge.annotations), structural.2⟩

theorem FullWallResidualFork.join_by_labels {walls : RootRelation} {first next : CutSource scope decls}
    (fork : FullWallResidualFork walls first next) (word : next.preorderWord = first.preorderWord)
    (annotations : ascriptionCost writtenFormationRank next = ascriptionCost writtenFormationRank first)
    (ties : primitiveLabelSum first = primitiveLabelSum next → first = next) :
    ReductionJoin (ContextStep (fullWallResidualMergeRules walls)) first next := by
  rcases Nat.lt_trichotomy (primitiveLabelSum first) (primitiveLabelSum next) with left | equal | right
  · exact ⟨_, .refl _, .single (.root ⟨fork.reverse, word.symm, annotations.symm, left⟩)⟩
  · cases ties equal
    exact ⟨_, .refl _, .refl _⟩
  · exact ⟨_, .single (.root ⟨fork, word, annotations, right⟩), .refl _⟩

theorem FullWallResidualFork.reaches_smaller {walls : RootRelation} {first next : CutSource scope decls}
    (fork : FullWallResidualFork walls first next) (word : next.preorderWord = first.preorderWord)
    (annotations : ascriptionCost writtenFormationRank next = ascriptionCost writtenFormationRank first)
    (bound : primitiveLabelSum next ≤ primitiveLabelSum first)
    (ties : primitiveLabelSum first = primitiveLabelSum next → first = next) :
    ContextSteps (fullWallResidualMergeRules walls) first next := by
  rcases Nat.lt_or_eq_of_le bound with less | same
  · exact .single (.root ⟨fork, word, annotations, less⟩)
  · cases ties same.symm
    exact .refl _

def withFullWallResidualMerges (base walls : RootRelation) : RootRelation :=
  ⟨fun first next => base.moves first next ∨ (fullWallResidualMergeRules walls).moves first next⟩

/-- Every residual shortcut replays as the reverse of one retained
contraction followed by the other, in its actual compatible context. -/
theorem fullWallResidualMerges_conversion_iff {base walls : RootRelation}
    (keep : ∀ {c k} {s : Telescope c k} {ds : VariableDeclarations s} {a b : CutSource s ds},
      walls.moves a b → base.moves a b) (first next : CutSource scope decls) :
    SourceConversion (withFullWallResidualMerges base walls) first next ↔ SourceConversion base first next := by
  constructor
  · intro path
    apply path.convert_via_roots
    intro _ _ _ _ _ _ edge
    rcases edge with prior | merge
    · exact .single (.inl (.root prior))
    · exact merge.fork.convert.map id (fun step => step.weakenRoots keep)
  · intro path
    exact path.map id (fun step => step.weakenRoots Or.inl)

theorem fullWallResidualMerges_sound {base walls : RootRelation} (sound : RootSound base host)
    (keep : ∀ {c k} {s : Telescope c k} {ds : VariableDeclarations s} {a b : CutSource s ds},
      walls.moves a b → base.moves a b) : RootSound (withFullWallResidualMerges base walls) host := by
  intro _ _ _ _ first next step
  exact ((fullWallResidualMerges_conversion_iff keep first next).mp (.single (.inl (.root step)))).toEquality sound

def fullWallResidualRank (term : CutSource scope decls) : Nat × Nat × Nat :=
  (term.reductionWeight, ascriptionCost writtenFormationRank term, primitiveLabelSum term)

theorem GuardedKanProfile.residualMerges_rank (profile : GuardedKanProfile host)
    (least : AscriptionGoalTests host) {first next : CutSource scope decls}
    (step : ContextStep (withFullWallResidualMerges (profile.canonicalRules least) (profile.canonicalRoot least)) first next) :
    Prod.Lex Nat.lt (Prod.Lex Nat.lt Nat.lt) (fullWallResidualRank next) (fullWallResidualRank first) := by
  rcases ContextStep.splitRootUnion (left := profile.canonicalRules least)
    (right := fullWallResidualMergeRules (profile.canonicalRoot least)) step with prior | merge
  · rcases ContextStep.splitRootUnion (left := profile.canonicalRoot least)
      (right := canonicalTypeAliasRules host) prior with wall | alias
    · exact Prod.Lex.left _ _ (wall.decreases (fun edge => principalRules_decrease host (profile.canonicalRoot_principal least edge)))
    · obtain ⟨word, less⟩ := (alias.weakenRoots (nextRule := ascriptionAliasRules host writtenFormationRank)
        CanonicalTypeAliasRoot.as_alias).ascriptionAlias_descends
      have weight := (preorderWord_length next).symm.trans ((congrArg List.length word).trans (preorderWord_length first))
      exact Prod.lex_def.mpr (.inr ⟨weight, Prod.Lex.left _ _ less⟩)
  · obtain ⟨word, same, less⟩ := FullWallResidualMerge.contextual_rank merge
    have weight := (preorderWord_length next).symm.trans ((congrArg List.length word).trans (preorderWord_length first))
    exact Prod.lex_def.mpr (.inr ⟨weight, Prod.lex_def.mpr (.inr ⟨same, less⟩)⟩)

theorem GuardedKanProfile.residualMerges_stronglyNormalizing (profile : GuardedKanProfile host)
    (least : AscriptionGoalTests host) :
    WellFounded (fun next first : CutSource scope decls =>
      ContextStep (withFullWallResidualMerges (profile.canonicalRules least) (profile.canonicalRoot least)) first next) :=
  Subrelation.wf (fun step => profile.residualMerges_rank least step)
    (InvImage.wf fullWallResidualRank (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel)).wf)

theorem GuardedKanProfile.residualMerges_conversion_iff (profile : GuardedKanProfile host)
    (least : AscriptionGoalTests host) (first next : CutSource scope decls) :
    SourceConversion (withFullWallResidualMerges (profile.canonicalRules least) (profile.canonicalRoot least)) first next ↔
      SourceConversion profile.guardedWithAliases first next :=
  (fullWallResidualMerges_conversion_iff Or.inl first next).trans (profile.canonicalConversion_iff least first next)

section CommonWall

variable {arity : Nat} {family : Expr .formation n (scope.dimensionCount + 1)}
variable {cap : CutSource scope decls} {guards : Fin arity → WrittenFace scope}
variable {walls : ∀ row, WallSource (decls := decls) guards row}
variable {head : CheckedKanHead host family cap guards walls}

private abbrev WallAt (decls : VariableDeclarations scope) (guard : WrittenFace scope) :=
  CutSource (.dimension (.face scope guard.interpret.face)) (decls.faceExtension guard.interpret.face).dimensionExtension

private theorem leastSpelling_at_equal_guards {left right : WrittenFace scope} (same : right = left)
    (first : LeastWrittenAnnotation host (decls.faceExtension left.interpret.face).dimensionExtension
      ⟨_, .pull head.ambient.expected.form left.interpret.includeInterval⟩)
    (next : LeastWrittenAnnotation host (decls.faceExtension right.interpret.face).dimensionExtension
      ⟨_, .pull head.ambient.expected.form right.interpret.includeInterval⟩) :
    first.selected.1 = next.selected.1 := by
  cases same
  exact first.same_spelling next

theorem KanRootCertificate.canonicalCodes_fullRows {left right : Fin arity} {firstCodes nextCodes : KanAnnotations scope}
    (first : KanRootCertificate head left firstCodes) (next : KanRootCertificate head right nextCodes)
    (least : AscriptionGoalTests host) : first.canonicalCodes least = next.canonicalCodes least := by
  have wall := leastSpelling_at_equal_guards (head := head) (fullWall_guards_eq next.full first.full)
    (first.leastWall least) (next.leastWall least)
  have upper := (first.leastUpper least).same_spelling (next.leastUpper least)
  change KanAnnotations.mk _ _ = KanAnnotations.mk _ _
  rw [wall, upper]

private theorem fullWallTarget_transport {left right : WrittenFace scope} (same : right = left)
    (leftFull : FullWall left) (rightFull : FullWall right) (term : WallAt decls right)
    (wallCode : Expr .formation n (scope.dimensionCount + 1)) (upperCode : Expr .formation n scope.dimensionCount) :
    fullWallTarget right rightFull term wallCode upperCode = fullWallTarget left leftFull (same ▸ term) wallCode upperCode := by
  cases same
  rfl

/-- Put distinct full-wall results in one literal cut frame. The
common canonical annotations follow from equality of the full guards. -/
theorem KanRootCertificate.canonicalTarget_common_frame {left right : Fin arity}
    {firstCodes nextCodes : KanAnnotations scope}
    (first : KanRootCertificate head left firstCodes) (next : KanRootCertificate head right nextCodes)
    (least : AscriptionGoalTests host) :
    (next.canonicalize least).target = fullWallTarget (guards left) first.full
      (fullWall_guards_eq next.full first.full ▸ walls right)
      (first.canonicalCodes least).wall (first.canonicalCodes least).upper := by
  have codes := first.canonicalCodes_fullRows next least
  have replace := congrArg (fun written : KanAnnotations scope =>
    fullWallTarget (guards right) next.full (walls right) written.wall written.upper) codes.symm
  exact replace.trans (fullWallTarget_transport (fullWall_guards_eq next.full first.full) first.full next.full (walls right) _ _)

private theorem transported_wall_name {left right : WrittenFace scope} (same : right = left) (label : Nat) :
    (same ▸ (.name label : WallAt decls right) : WallAt decls left) = .name label := by
  cases same
  rfl

private theorem named_residual_comparison {left right : Fin arity} {firstCodes nextCodes : KanAnnotations scope}
    (first : KanRootCertificate head left firstCodes) (next : KanRootCertificate head right nextCodes)
    (least : AscriptionGoalTests host)
    {a b : Nat} (leftName : walls left = .name a) (rightName : walls right = .name b) :
    let aTarget := (first.canonicalize least).target
    let bTarget := (next.canonicalize least).target
    bTarget.preorderWord = aTarget.preorderWord ∧
      ascriptionCost writtenFormationRank bTarget = ascriptionCost writtenFormationRank aTarget ∧
      (primitiveLabelSum aTarget = primitiveLabelSum bTarget → aTarget = bTarget) := by
  let wrap := fun (operand : WallAt decls (guards left)) => fullWallTarget (guards left) first.full operand
    (first.canonicalCodes least).wall (first.canonicalCodes least).upper
  have leftTarget : (first.canonicalize least).target = wrap (.name a) := congrArg wrap leftName
  have rightTarget : (next.canonicalize least).target = wrap (.name b) :=
    (first.canonicalTarget_common_frame next least).trans (congrArg wrap (by
      rw [rightName]
      exact transported_wall_name (fullWall_guards_eq next.full first.full) b))
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [leftTarget, rightTarget]
    rfl
  · rw [leftTarget, rightTarget]
    rfl
  · rw [leftTarget, rightTarget]
    intro labels
    change a = b at labels
    cases labels
    rfl

/-- When both checked primitives are names, the common cut frame
retains their two checked coercions. No comparison of their raw
formations is required. -/
theorem KanRootCertificate.canonical_named_residuals_join {left right : Fin arity} {firstCodes nextCodes : KanAnnotations scope}
    (first : KanRootCertificate head left firstCodes) (next : KanRootCertificate head right nextCodes)
    (least : AscriptionGoalTests host) {profile : GuardedKanProfile host}
    (leftGuard : (profile.decideWall (guards left)).isSome = true)
    (rightGuard : (profile.decideWall (guards right)).isSome = true)
    (leftListed : firstCodes ∈ profile.candidates scope family guards left)
    (rightListed : nextCodes ∈ profile.candidates scope family guards right)
    {a b : Nat} (leftName : walls left = .name a) (rightName : walls right = .name b) :
    ReductionJoin (ContextStep (fullWallResidualMergeRules (profile.canonicalRoot least)))
      (first.canonicalize least).target (next.canonicalize least).target := by
  have origins : FullWallResidualFork (profile.canonicalRoot least)
      (first.canonicalize least).target (next.canonicalize least).target :=
    ⟨⟨arity, family, cap, guards, walls, ⟨head, left, firstCodes, leftGuard, leftListed, first, rfl⟩,
      ⟨head, right, nextCodes, rightGuard, rightListed, next, rfl⟩⟩⟩
  obtain ⟨word, annotations, ties⟩ := named_residual_comparison first next least leftName rightName
  exact origins.join_by_labels word annotations ties

end CommonWall

namespace GuardedKanProfile

variable (profile : GuardedKanProfile host) (least : AscriptionGoalTests host)

/-- Choose a genuine checked contraction by minimizing the primitive
labels of all admitted canonical wall targets. -/
def leastWallTarget (source : CutSource scope decls) :
    Option {target // profile.canonicalMoves least source target} :=
  ((profile.canonicalWallEnumerator least).roots source).minOn? (fun result => primitiveLabelSum result.val)

theorem leastWallTarget_present {source target : CutSource scope decls} (move : profile.canonicalMoves least source target) :
    (profile.leastWallTarget least source).isSome = true := by
  obtain ⟨candidate, listed, _⟩ := (profile.canonicalWallEnumerator least).complete move
  exact List.isSome_minOn?_of_mem listed

theorem leastWallTarget_minimal {source target : CutSource scope decls}
    {picked : {result // profile.canonicalMoves least source result}}
    (choice : profile.leastWallTarget least source = some picked) (move : profile.canonicalMoves least source target) :
    primitiveLabelSum picked.val ≤ primitiveLabelSum target := by
  obtain ⟨candidate, listed, same⟩ := (profile.canonicalWallEnumerator least).complete move
  have smallest := List.minOn_eq_of_minOn?_eq_some choice
  rw [← same, ← smallest]
  exact List.apply_minOn_le_of_mem (β := Nat) (f := fun row => primitiveLabelSum row.val) listed

/-- Every admitted residual of a named-wall source reaches the
computed minimum directly, with equality as the case of tied labels. -/
theorem leastWallTarget_reached {arity : Nat} {family : Expr .formation n (scope.dimensionCount + 1)}
    {cap : CutSource scope decls} {guards : Fin arity → WrittenFace scope}
    {walls : ∀ row, WallSource (decls := decls) guards row} {target : CutSource scope decls}
    {picked : {result // profile.canonicalMoves least (.compose family cap guards walls) result}}
    (choice : profile.leastWallTarget least (.compose family cap guards walls) = some picked)
    (move : profile.canonicalMoves least (.compose family cap guards walls) target)
    (named : ∀ {head : CheckedKanHead host family cap guards walls} {row : Fin arity} {codes},
      KanRootCertificate head row codes → (profile.decideWall (guards row)).isSome = true →
      codes ∈ profile.candidates scope family guards row → ∃ name, walls row = .name name) :
    ContextSteps (fullWallResidualMergeRules (profile.canonicalRoot least)) target picked.val := by
  have bound := profile.leastWallTarget_minimal least choice move
  have origin : FullWallResidualFork (profile.canonicalRoot least) target picked.val :=
    ⟨⟨arity, family, cap, guards, walls, move, picked.property⟩⟩
  obtain ⟨head, row, codes, available, listed, first, targetAt⟩ := move
  obtain ⟨nextHead, nextRow, nextCodes, nextAvailable, nextListed, next, pickedAt⟩ := picked.property
  have agreed := Option.some.inj ((checkKanHead_complete head).symm.trans (checkKanHead_complete nextHead))
  subst nextHead
  obtain ⟨_, left⟩ := named first available listed
  obtain ⟨_, right⟩ := named next nextAvailable nextListed
  have comparison := named_residual_comparison first next least left right
  rw [targetAt, pickedAt] at bound origin ⊢
  exact origin.reaches_smaller comparison.1 comparison.2.1 bound comparison.2.2

private def readName : (term : CutSource scope decls) → Option {label : Nat // term = .name label}
  | .name label => some ⟨label, rfl⟩
  | _ => none

private def namedResidual : CutSource scope decls → Bool
  | .ascribeBuilt _ (.cut _ (.ascribeBuilt _ body)) => (readName body).isSome
  | _ => false

/-- Decide whether every actually admitted wall contracts to an
upper-cut residual around a primitive name. -/
def onlyNamedWallTargets (source : CutSource scope decls) : Bool :=
  ((profile.canonicalWallEnumerator least).roots source).all (fun row => namedResidual row.val)

theorem named_of_all {arity : Nat} {family : Expr .formation n (scope.dimensionCount + 1)}
    {cap : CutSource scope decls} {guards : Fin arity → WrittenFace scope}
    {walls : ∀ row, WallSource (decls := decls) guards row}
    (allNamed : profile.onlyNamedWallTargets least (.compose family cap guards walls) = true)
    {head : CheckedKanHead host family cap guards walls} {row : Fin arity} {codes : KanAnnotations scope}
    (cert : KanRootCertificate head row codes) (available : (profile.decideWall (guards row)).isSome = true)
    (listed : codes ∈ profile.candidates scope family guards row) : ∃ label, walls row = .name label := by
  have step : (profile.canonicalRoot least).moves (.compose family cap guards walls) (cert.canonicalize least).target :=
    ⟨head, row, codes, available, listed, cert, rfl⟩
  obtain ⟨entry, member, targetEq⟩ := (profile.canonicalWallEnumerator least).complete step
  have hasName : namedResidual (cert.canonicalize least).target = true :=
    (congrArg namedResidual targetEq).symm.trans (List.all_eq_true.mp allNamed entry member)
  change (readName (walls row)).isSome = true at hasName
  obtain ⟨label, _⟩ := Option.isSome_iff_exists.mp hasName
  exact ⟨label.val, label.property⟩

theorem onlyNamed_of_all {arity : Nat} {family : Expr .formation n (scope.dimensionCount + 1)}
    {cap : CutSource scope decls} {guards : Fin arity → WrittenFace scope}
    {walls : ∀ row, WallSource (decls := decls) guards row}
    (named : ∀ {head : CheckedKanHead host family cap guards walls} {row : Fin arity} {codes},
      KanRootCertificate head row codes → (profile.decideWall (guards row)).isSome = true →
      codes ∈ profile.candidates scope family guards row → ∃ label, walls row = .name label) :
    profile.onlyNamedWallTargets least (.compose family cap guards walls) = true := by
  apply List.all_eq_true.mpr
  intro entry _
  obtain ⟨_, row, _, available, listed, cert, targetEq⟩ := entry.property
  obtain ⟨label, written⟩ := named cert available listed
  rw [targetEq]
  change (readName (walls row)).isSome = true
  rw [written]
  rfl

/-- Select the least named residual when this can be certified by
the actual finite root list. Keep the complete wall relation otherwise. -/
def selectedWallMoves (source target : CutSource scope decls) : Prop :=
  if profile.onlyNamedWallTargets least source then
    (profile.leastWallTarget least source).map Subtype.val = some target
  else profile.canonicalMoves least source target

theorem selected_namedWall_unique {source first next : CutSource scope decls}
    (named : profile.onlyNamedWallTargets least source = true)
    (left : profile.selectedWallMoves least source first) (right : profile.selectedWallMoves least source next) :
    first = next := by
  have leftAt : (profile.leastWallTarget least source).map Subtype.val = some first := by
    simpa only [selectedWallMoves, named, ite_true] using left
  have nextAt : (profile.leastWallTarget least source).map Subtype.val = some next := by
    simpa only [selectedWallMoves, named, ite_true] using right
  exact Option.some.inj (leftAt.symm.trans nextAt)

theorem selected_canonical {source target : CutSource scope decls}
    (edge : profile.selectedWallMoves least source target) : profile.canonicalMoves least source target := by
  by_cases named : profile.onlyNamedWallTargets least source = true
  · obtain ⟨chosen, _, rfl⟩ := Option.map_eq_some_iff.mp (by simpa only [selectedWallMoves, named, ite_true] using edge)
    exact chosen.property
  · simpa only [selectedWallMoves, ite_eq_right named] using edge

private theorem allNamed_of_targets {source next : CutSource scope decls}
    (same : ∀ target, profile.canonicalMoves least source target ↔ profile.canonicalMoves least next target)
    (named : profile.onlyNamedWallTargets least source = true) : profile.onlyNamedWallTargets least next = true := by
  apply List.all_eq_true.mpr
  intro entry _
  have old : (profile.canonicalRoot least).moves source entry.val := (same entry.val).mpr entry.property
  obtain ⟨witness, listed, sameTarget⟩ := (profile.canonicalWallEnumerator least).complete old
  exact (congrArg namedResidual sameTarget).symm ▸ List.all_eq_true.mp named witness listed

private theorem canonical_named_target_eq {source first next : CutSource scope decls}
    (named : profile.onlyNamedWallTargets least source = true)
    (left : profile.canonicalMoves least source first) (right : profile.canonicalMoves least source next)
    (rank : primitiveLabelSum first = primitiveLabelSum next) : first = next := by
  cases source <;> try exact left.elim
  case compose family guards cap walls =>
    obtain ⟨leftHead, _, _, available, listed, firstCert, rfl⟩ := left
    obtain ⟨rightHead, _, _, nextAvailable, nextListed, nextCert, rfl⟩ := right
    have headEq := Option.some.inj ((checkKanHead_complete leftHead).symm.trans (checkKanHead_complete rightHead))
    subst rightHead
    obtain ⟨_, leftName⟩ := profile.named_of_all least named firstCert available listed
    obtain ⟨_, rightName⟩ := profile.named_of_all least named nextCert nextAvailable nextListed
    exact (named_residual_comparison firstCert nextCert least leftName rightName).2.2 rank

/-- Selection depends only on the actual canonical targets when all
admitted operands are names. The target is independent of list order. -/
theorem selected_named_of_same_targets {source next target : CutSource scope decls}
    (same : ∀ normal, profile.canonicalMoves least source normal ↔ profile.canonicalMoves least next normal)
    (named : profile.onlyNamedWallTargets least source = true)
    (selected : profile.selectedWallMoves least source target) : profile.selectedWallMoves least next target := by
  have pickedAt : (profile.leastWallTarget least source).map Subtype.val = some target := by
    simpa only [selectedWallMoves, named, ite_true] using selected
  obtain ⟨picked, atSource, rfl⟩ := Option.map_eq_some_iff.mp pickedAt
  have nextPresent := profile.leastWallTarget_present least ((same picked.val).mp picked.property)
  obtain ⟨chosen, atNext⟩ := Option.isSome_iff_exists.mp nextPresent
  have nextRank := profile.leastWallTarget_minimal least atNext ((same picked.val).mp picked.property)
  have oldRank := profile.leastWallTarget_minimal least atSource ((same chosen.val).mpr chosen.property)
  have eq := profile.canonical_named_target_eq least named ((same chosen.val).mpr chosen.property) picked.property
    (Nat.le_antisymm nextRank oldRank)
  simp only [selectedWallMoves, profile.allNamed_of_targets least same named, ite_true, atNext, Option.map_some, eq]

def selectedWithResidualMerges : RootRelation :=
  ⟨fun source target => (profile.selectedWallMoves least source target ∨ (canonicalTypeAliasRules host).moves source target) ∨
    (fullWallResidualMergeRules (profile.canonicalRoot least)).moves source target⟩

theorem selected_in_full {source target : CutSource scope decls}
    (edge : (profile.selectedWithResidualMerges least).moves source target) :
    (withFullWallResidualMerges (profile.canonicalRules least) (profile.canonicalRoot least)).moves source target :=
  edge.imp (fun retained => retained.imp (profile.selected_canonical least) id) id

theorem selectedWithResidualMerges_stronglyNormalizing :
    WellFounded (fun next first : CutSource scope decls => ContextStep (profile.selectedWithResidualMerges least) first next) :=
  Subrelation.wf (fun step => step.weakenRoots (profile.selected_in_full least)) (profile.residualMerges_stronglyNormalizing least)

private theorem replay_canonical {source target : CutSource scope decls}
    (move : profile.canonicalMoves least source target) : SourceConversion (profile.selectedWithResidualMerges least) source target := by
  by_cases names : profile.onlyNamedWallTargets least source = true
  · cases chosenAt : profile.leastWallTarget least source with
    | none =>
      have present := profile.leastWallTarget_present least move
      rw [chosenAt] at present
      cases present
    | some chosen =>
      have picked : profile.selectedWallMoves least source chosen.val := by
        simp only [selectedWallMoves, names, ite_true, chosenAt, Option.map_some]
      have selected : SourceConversion (profile.selectedWithResidualMerges least) source chosen.val :=
        .single (.inl (.root (.inl (.inl picked))))
      cases source <;> try exact move.elim
      case compose =>
        have merge := profile.leastWallTarget_reached least chosenAt move (profile.named_of_all least names)
        have route : SourceConversion (profile.selectedWithResidualMerges least) target chosen.val :=
          merge.lift id (fun step => .single (.inl (step.weakenRoots Or.inr)))
        exact selected.trans route.reverse
  · have picked : profile.selectedWallMoves least source target := by simpa only [selectedWallMoves, ite_eq_right names] using move
    exact .single (.inl (.root (.inl (.inl picked))))

/-- Checked selection with residual merges retains exactly the full
guarded conversion, even when some sites keep several original rows. -/
theorem selectedWithResidualMerges_conversion_iff (first next : CutSource scope decls) :
    SourceConversion (profile.selectedWithResidualMerges least) first next ↔ SourceConversion profile.guardedWithAliases first next := by
  rw [← profile.residualMerges_conversion_iff least]
  constructor
  · intro path
    exact path.map id (fun step => step.weakenRoots (profile.selected_in_full least))
  · intro path
    apply path.convert_via_roots
    intro _ _ _ _ _ _ edge
    rcases edge with (wall | alias) | merge
    · exact profile.replay_canonical least wall
    · exact .single (.inl (.root (.inl (.inr alias))))
    · exact .single (.inl (.root (.inr merge)))

end GuardedKanProfile

/-- The actual heterogeneous-wall example is joined by replay of
the whole common Kan source, including both original coercions. -/
theorem heterogeneous_wall_residuals_join_with_replay :
    ∃ (host : Host) (decls : VariableDeclarations (Telescope.empty PresheafNat.terminal))
      (source first next : CutSource (Telescope.empty PresheafNat.terminal) decls),
      (∃ reading, Derives host source reading) ∧ PrincipalRoot host source first ∧ PrincipalRoot host source next ∧
      observe host first = observe host next ∧
      ContextStep (fullWallResidualMergeRules (principalRules host)) next first := by
  obtain ⟨host, first, next, reads, _, _⟩ := OpaqueKanExample.heterogeneous_wall_peak
  obtain ⟨checked⟩ := first.exact
  refine ⟨host, _, _, _, _, ⟨_, checked.sourceAt⟩, first, next, reads, .root ?_⟩
  exact ⟨⟨⟨_, _, _, _, _, next, first⟩⟩, rfl, rfl, by decide⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

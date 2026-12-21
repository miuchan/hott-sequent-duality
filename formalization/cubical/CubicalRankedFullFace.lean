import CubicalRankedNativeBeta
import CubicalVertexLabelPiKernel

namespace NatCubical.RankedFullFace

open BoundSides (CubeSub Dimension)
open SimpleFunctions (Ty Var Renaming)
open RankedNativeBeta (Slot Term Operands Environment)
open NatCubical.Glue.Sections

variable {rank : Ty}

abbrev capSlot (rank : Ty) : Slot := ⟨[], 0, rank⟩
abbrev wallSlot (rank : Ty) : Slot := ⟨[], 1, rank⟩

/-- A native box with a single written whole wall. The wall binds its
composition axis, and both fields have exactly the ambient type rank. -/
abbrev signature (rank : Ty) : RankedNativeBeta.Signature where
  constants := [.arrow rank (.arrow rank rank)]
  Rule := Unit
  result _ := rank
  slots _ := [capSlot rank, wallSlot rank]
  rigid _ := .here
  Data _ d := Dimension d
  restrict guard sub := guard.subst sub
  restrict_comp guard first next := guard.subst_compose first next

abbrev Expr (rank : Ty) (Γ : List Ty) (d : Nat) (A : Ty) := Term (signature rank) Γ d A

def box (guard : Dimension d) (cap : Expr rank Γ d rank) (wall : Expr rank Γ (d+1) rank) :
    Expr rank Γ d rank :=
  .native () guard (.cons cap (.cons wall .nil))

private def projectWall : SimpleFunctions.Term Γ 0 (.arrow rank (.arrow rank rank)) :=
  .lam (.lam (.var .here))

/-- The native head is interpreted by a typed projection for the
termination proof. At a partial extent it stays neutral in the source. -/
def _root_.NatCubical.RankedNativeBeta.Term.projectedErase : Expr rank Γ d A → SimpleFunctions.Term Γ 0 A
  | .var name => .var name
  | .lam body => .lam body.projectedErase
  | .app fn arg => .app fn.projectedErase arg.projectedErase
  | .cut arg body => .app (.lam body.projectedErase) arg.projectedErase
  | .native () _ (.cons cap (.cons wall .nil)) =>
      .app (.app projectWall cap.projectedErase) wall.projectedErase

theorem translate_box (guard : Dimension d) (cap : Expr rank Γ d rank) (wall : Expr rank Γ (d+1) rank) :
    (box guard cap wall).projectedErase = .app (.app projectWall cap.projectedErase) wall.projectedErase := rfl

/-- Cube coordinates do not affect the ordinary compilation rank. -/
theorem _root_.NatCubical.RankedNativeBeta.Term.projectedErase_reindex (sub : CubeSub d e) :
    (term : Expr rank Γ d A) → (term.reindex sub).projectedErase = term.projectedErase
  | .var _ => rfl
  | .lam body => congrArg SimpleFunctions.Term.lam (body.projectedErase_reindex sub)
  | .app fn arg => by simp only [Term.reindex, Term.projectedErase, fn.projectedErase_reindex sub, arg.projectedErase_reindex sub]
  | .cut arg body => by
    simp only [Term.reindex, Term.projectedErase, arg.projectedErase_reindex sub, body.projectedErase_reindex sub]
  | .native () _ (.cons cap (.cons wall .nil)) => by
    change SimpleFunctions.Term.app (.app projectWall (cap.reindex sub).projectedErase) (wall.reindex sub.lift).projectedErase = _
    rw [cap.projectedErase_reindex sub, wall.projectedErase_reindex sub.lift]
    rfl

theorem _root_.NatCubical.RankedNativeBeta.Term.projectedErase_rename (names : Renaming Γ Δ) :
    (term : Expr rank Γ d A) → (term.rename names).projectedErase = term.projectedErase.rename names
  | .var _ => rfl
  | .lam body => congrArg SimpleFunctions.Term.lam (body.projectedErase_rename names.lift)
  | .app fn arg => by simp only [Term.rename, Term.projectedErase, SimpleFunctions.Term.rename,
      fn.projectedErase_rename names, arg.projectedErase_rename names]
  | .cut arg body => by simp only [Term.rename, Term.projectedErase, SimpleFunctions.Term.rename,
      arg.projectedErase_rename names, body.projectedErase_rename names.lift]
  | .native () _ (.cons cap (.cons wall .nil)) => by
    change SimpleFunctions.Term.app (.app projectWall (cap.rename names).projectedErase) (wall.rename names).projectedErase = _
    rw [cap.projectedErase_rename names, wall.projectedErase_rename names]
    rfl

private def environmentTranslation (env : Environment (signature rank) Γ Δ d) :
    SimpleFunctions.Environment Γ Δ 0 :=
  fun {_} name => (env name).projectedErase

private theorem environment_lift (env : Environment (signature rank) Γ Δ d) :
    (environmentTranslation (Environment.lift (A := A) env) : SimpleFunctions.Environment (A :: Γ) (A :: Δ) 0) =
      (SimpleFunctions.Environment.lift (environmentTranslation env) : SimpleFunctions.Environment (A :: Γ) (A :: Δ) 0) := by
  funext T name
  cases name with
  | here => rfl
  | there old => exact (env old).projectedErase_rename Var.there

private theorem environment_cap (env : Environment (signature rank) Γ Δ d) :
    (environmentTranslation (env.forSlot (capSlot rank)) : SimpleFunctions.Environment Γ Δ 0) =
      (environmentTranslation env : SimpleFunctions.Environment Γ Δ 0) := by
  funext T name
  exact (env name).projectedErase_reindex CubeSub.identity

private theorem environment_wall (env : Environment (signature rank) Γ Δ d) :
    (environmentTranslation (env.forSlot (wallSlot rank)) : SimpleFunctions.Environment Γ Δ 0) =
      (environmentTranslation env : SimpleFunctions.Environment Γ Δ 0) := by
  funext T name
  exact (env name).projectedErase_reindex (RankedNativeBeta.weakenCube d 1)

theorem _root_.NatCubical.RankedNativeBeta.Term.projectedErase_subst (env : Environment (signature rank) Γ Δ d) :
    (term : Expr rank Γ d A) →
      (term.subst env).projectedErase = term.projectedErase.subst (environmentTranslation env)
  | .var _ => rfl
  | .lam body => by
    simp only [Term.subst, Term.projectedErase, SimpleFunctions.Term.subst, body.projectedErase_subst, environment_lift]
  | .app fn arg => by simp only [Term.subst, Term.projectedErase, SimpleFunctions.Term.subst,
      fn.projectedErase_subst env, arg.projectedErase_subst env]
  | .cut arg body => by simp only [Term.subst, Term.projectedErase, SimpleFunctions.Term.subst,
      arg.projectedErase_subst env, body.projectedErase_subst, environment_lift]
  | .native () _ (.cons cap (.cons wall .nil)) => by
    change SimpleFunctions.Term.app (.app projectWall (cap.subst (env.forSlot (capSlot rank))).projectedErase)
      (wall.subst (env.forSlot (wallSlot rank))).projectedErase = _
    rw [cap.projectedErase_subst, wall.projectedErase_subst, environment_cap, environment_wall]
    rfl

private theorem translate_beta (argument : Expr rank Γ d A) (body : Expr rank (A :: Γ) d B) :
    (body.subst (Environment.single argument)).projectedErase =
      SimpleFunctions.beta body.projectedErase argument.projectedErase := by
  rw [body.projectedErase_subst]
  apply congrArg (fun env : SimpleFunctions.Environment (A :: Γ) Γ 0 => body.projectedErase.subst env)
  funext T name
  cases name <;> rfl

private inductive Progress : SimpleFunctions.Term Γ 0 A → SimpleFunctions.Term Γ 0 A → Prop
  | one : SimpleFunctions.BetaStep first next → Progress first next
  | more : SimpleFunctions.BetaStep first next → Progress next last → Progress first last

namespace Progress

private theorem map (context : SimpleFunctions.Term Γ 0 A → SimpleFunctions.Term Δ 0 B)
    (lift : ∀ {first next}, SimpleFunctions.BetaStep first next →
      SimpleFunctions.BetaStep (context first) (context next)) {first next}
    (path : Progress first next) : Progress (context first) (context next) := by
  induction path with
  | one move => exact .one (lift move)
  | more move _ rest => exact .more (lift move) rest

private theorem decreases {first next : SimpleFunctions.Term Γ 0 A} (path : Progress first next) :
    SimpleFunctions.betaMeasure next < SimpleFunctions.betaMeasure first := by
  induction path with
  | one move => exact move.measure_decreases
  | more move _ ih => exact Nat.lt_trans ih move.measure_decreases

end Progress

/-- Ordinary ranked beta and native full-wall contraction share the
same contextual reduction, including underneath native side binders. -/
inductive Step (rank : Ty) : {Γ : List Ty} → {d : Nat} → {A : Ty} →
    Expr rank Γ d A → Expr rank Γ d A → Prop
  | beta (arg : Expr rank Γ d A) (body : Expr rank (A :: Γ) d B) :
      Step rank (.app (.lam body) arg) (body.subst (Environment.single arg))
  | principal (arg : Expr rank Γ d A) (body : Expr rank (A :: Γ) d B) :
      Step rank (.cut arg body) (body.subst (Environment.single arg))
  | lam {first next : Expr rank (A :: Γ) d B} : Step rank first next → Step rank (.lam first) (.lam next)
  | fn (arg : Expr rank Γ d A) {first next : Expr rank Γ d (.arrow A B)} :
      Step rank first next → Step rank (.app first arg) (.app next arg)
  | arg (fn : Expr rank Γ d (.arrow A B)) {first next : Expr rank Γ d A} :
      Step rank first next → Step rank (.app fn first) (.app fn next)
  | cutArg (body : Expr rank (A :: Γ) d B) {first next : Expr rank Γ d A} :
      Step rank first next → Step rank (.cut first body) (.cut next body)
  | cutBody (arg : Expr rank Γ d A) {first next : Expr rank (A :: Γ) d B} :
      Step rank first next → Step rank (.cut arg first) (.cut arg next)
  | full (guard : Dimension d) (cap : Expr rank Γ d rank) (wall : Expr rank Γ (d+1) rank) :
      (Extent.formula guard).holds CubeSub.identity →
      Step rank (box guard cap wall) (wall.reindex (CubeSub.close true))
  | cap (guard : Dimension d) (wall : Expr rank Γ (d+1) rank) {first next : Expr rank Γ d rank} :
      Step rank first next → Step rank (box guard first wall) (box guard next wall)
  | wall (guard : Dimension d) (cap : Expr rank Γ d rank) {first next : Expr rank Γ (d+1) rank} :
      Step rank first next → Step rank (box guard cap first) (box guard cap next)

private theorem Step.simulate {first next : Expr rank Γ d A} (move : Step rank first next) :
    Progress first.projectedErase next.projectedErase := by
  induction move with
  | beta arg body => exact .one (translate_beta arg body ▸ SimpleFunctions.BetaStep.head _ _)
  | principal arg body => exact .one (translate_beta arg body ▸ SimpleFunctions.BetaStep.head _ _)
  | lam _ ih => exact ih.map SimpleFunctions.Term.lam SimpleFunctions.BetaStep.lam
  | fn arg _ ih => exact ih.map (SimpleFunctions.Term.app · arg.projectedErase) SimpleFunctions.BetaStep.appFun
  | arg fn _ ih => exact ih.map (SimpleFunctions.Term.app fn.projectedErase ·) SimpleFunctions.BetaStep.appArg
  | cutArg body _ ih =>
    exact ih.map (SimpleFunctions.Term.app (.lam body.projectedErase) ·) SimpleFunctions.BetaStep.appArg
  | cutBody arg _ ih =>
    exact ih.map (fun body => SimpleFunctions.Term.app (.lam body) arg.projectedErase)
      (fun step => .appFun (.lam step))
  | full guard cap wall active =>
    rw [_root_.NatCubical.RankedNativeBeta.Term.projectedErase_reindex, translate_box]
    exact .more (.appFun (.head (.lam (.var .here)) cap.projectedErase)) (.one (.head (.var .here) wall.projectedErase))
  | cap guard wall move ih =>
    simp only [translate_box]
    exact ih.map (fun cap => SimpleFunctions.Term.app (.app projectWall cap) wall.projectedErase)
      (fun step => .appFun (.appArg step))
  | wall guard cap move ih =>
    simp only [translate_box]
    exact ih.map (SimpleFunctions.Term.app (.app projectWall cap.projectedErase) ·) SimpleFunctions.BetaStep.appArg

def _root_.NatCubical.RankedNativeBeta.Term.projectionMeasure (term : Expr rank Γ d A) : Nat :=
  SimpleFunctions.betaMeasure term.projectedErase

theorem Step.decreases {first next : Expr rank Γ d A} (move : Step rank first next) :
    next.projectionMeasure < first.projectionMeasure :=
  move.simulate.decreases

theorem stronglyNormalizing (rank : Ty) (Γ : List Ty) (d : Nat) (A : Ty) :
    WellFounded (fun (next first : Expr rank Γ d A) => Step rank first next) :=
  Subrelation.wf (fun move => Step.decreases move) (measure Term.projectionMeasure).wf

private theorem active_restrict (guard : Dimension d) (sub : CubeSub d e)
    (active : (Extent.formula guard).holds CubeSub.identity) :
    (Extent.formula (guard.subst sub)).holds CubeSub.identity := by
  rw [← Extent.formula_pull]
  change (Extent.formula guard).holds (sub.thenDo CubeSub.identity)
  rw [cube_right_identity, ← cube_left_identity sub]
  exact (Extent.formula guard).stable active sub

private theorem single_restrict (arg : Expr rank Γ d A) (sub : CubeSub d e) :
    (Environment.reindex (Environment.single arg) sub : Environment (signature rank) (A :: Γ) Γ e) =
      (Environment.single (arg.reindex sub) : Environment (signature rank) (A :: Γ) Γ e) := by
  funext T name
  cases name <;> rfl

theorem Step.reindex (sub : CubeSub d e) {first next : Expr rank Γ d A} (move : Step rank first next) :
    Step rank (first.reindex sub) (next.reindex sub) := by
  induction move generalizing e with
  | beta arg body =>
    rw [Term.reindex_subst, single_restrict]
    exact .beta (arg.reindex sub) (body.reindex sub)
  | principal arg body =>
    rw [Term.reindex_subst, single_restrict]
    exact .principal (arg.reindex sub) (body.reindex sub)
  | lam _ ih => exact .lam (ih sub)
  | fn arg _ ih => exact .fn (arg.reindex sub) (ih sub)
  | arg fn _ ih => exact .arg (fn.reindex sub) (ih sub)
  | cutArg body _ ih => exact .cutArg (body.reindex sub) (ih sub)
  | cutBody arg _ ih => exact .cutBody (arg.reindex sub) (ih sub)
  | full guard cap wall active =>
    change Step rank (box (guard.subst sub) (cap.reindex sub) (wall.reindex sub.lift))
      ((wall.reindex (CubeSub.close true)).reindex sub)
    rw [Term.reindex_comp, ← CubeSub.lift_close, ← Term.reindex_comp]
    exact .full _ _ _ (active_restrict guard sub active)
  | cap guard wall _ ih => exact .cap (guard.subst sub) (wall.reindex sub.lift) (ih sub)
  | wall guard cap _ ih => exact .wall (guard.subst sub) (cap.reindex sub) (ih sub.lift)

/-- Every ordinary step of the original ranked calculus is available in
the joint relation, including steps inside the dimension-bound wall. -/
theorem Step.ofRanked {first next : Expr rank Γ d A} :
    RankedNativeBeta.Step (signature rank) first next → Step rank first next
  | .beta operand body => .beta operand body
  | .principal operand body => .principal operand body
  | .lam move => .lam (Step.ofRanked move)
  | .fn operand move => .fn operand (Step.ofRanked move)
  | .arg function move => .arg function (Step.ofRanked move)
  | .cutArg body move => .cutArg body (Step.ofRanked move)
  | .cutBody operand move => .cutBody operand (Step.ofRanked move)
  | .native () guard (.first (.cons writtenWall .nil) move) => .cap guard writtenWall (Step.ofRanked move)
  | .native () guard (.rest bottom (.first .nil move)) => .wall guard bottom (Step.ofRanked move)

abbrev Reduct (term : Expr rank Γ d A) := {reduct : Expr rank Γ d A // Step rank term reduct}

private def appHead (arg : Expr rank Γ d A) :
    (fn : Expr rank Γ d (.arrow A B)) → Option (Reduct (.app fn arg))
  | .lam body => some ⟨_, .beta arg body⟩
  | _ => none

/-- Search the root computation before evaluating either native field.
Remaining partial boxes still permit ordinary reductions in both fields. -/
def _root_.NatCubical.RankedNativeBeta.Term.nextFullFace :
    (term : Expr rank Γ d A) → Option (Reduct term)
  | .var _ => none
  | .lam body => body.nextFullFace.map (fun move => ⟨.lam move.val, .lam move.property⟩)
  | .app fn arg => (appHead arg fn).orElse (fun _ =>
      (fn.nextFullFace.map (fun move => ⟨.app move.val arg, .fn arg move.property⟩)).orElse
        (fun _ => arg.nextFullFace.map (fun move => ⟨.app fn move.val, .arg fn move.property⟩)))
  | .cut arg body => some ⟨_, .principal arg body⟩
  | .native () guard (.cons cap (.cons wall .nil)) =>
    if active : (GeneratedGuard.face guard).check CubeSub.identity = true then
      some ⟨_, .full guard cap wall ((GeneratedGuard.check_iff (.face guard) _).mp active)⟩
    else
      (cap.nextFullFace.map (fun move => ⟨box guard move.val wall, .cap guard wall move.property⟩)).orElse
        (fun _ => wall.nextFullFace.map (fun move => ⟨box guard cap move.val, .wall guard cap move.property⟩))

@[simp] theorem Step.next_isSome {first next : Expr rank Γ d A} (move : Step rank first next) :
    first.nextFullFace.isSome = true := by
  induction move with
  | beta _ _ | principal _ _ | cutArg _ _ _ | cutBody _ _ _ => rfl
  | lam _ ih => simpa only [Term.nextFullFace, Option.isSome_map] using ih
  | @fn Γ d A B arg first next move ih =>
    cases atHead : appHead arg first <;> simp [Term.nextFullFace, atHead, ih]
  | @arg Γ d A B fn first next move ih =>
    cases atHead : appHead first fn <;> simp [Term.nextFullFace, atHead, ih]
  | full guard cap wall active =>
    have detected := (GeneratedGuard.check_iff (.face guard) _).mpr active
    simp [box, Term.nextFullFace, detected]
  | cap guard wall move ih =>
    unfold box
    simp only [Term.nextFullFace]
    split <;> simp [ih]
  | wall guard cap move ih =>
    unfold box
    simp only [Term.nextFullFace]
    split <;> simp [ih]

structure Normalization (term : Expr rank Γ d A) where
  normal : Expr rank Γ d A
  path : SimpleFunctions.ReductionPath (Step rank) term normal
  terminal : ∀ next, ¬ Step rank normal next

def _root_.NatCubical.RankedNativeBeta.Term.normalizeFullFace (term : Expr rank Γ d A) : Normalization term :=
  match selected : term.nextFullFace with
  | none => ⟨term, .refl term, by
    intro _ move
    have existsMove := move.next_isSome
    rw [selected] at existsMove
    cases existsMove⟩
  | some move =>
    let rest := move.val.normalizeFullFace
    ⟨rest.normal, .more move.property rest.path, rest.terminal⟩
termination_by term.projectionMeasure
decreasing_by exact move.property.decreases

theorem normalized_cutFree (term : Expr rank Γ d A) : term.normalizeFullFace.normal.cutFree :=
  term.normalizeFullFace.normal.terminal_cutFree
    (fun next beta => term.normalizeFullFace.terminal next (Step.ofRanked beta))

theorem normalized_no_full_root (term : Expr rank Γ d rank)
    {guard : Dimension d} {cap : Expr rank Γ d rank} {wall : Expr rank Γ (d+1) rank}
    (root : term.normalizeFullFace.normal = box guard cap wall) :
    ¬ (Extent.formula guard).holds CubeSub.identity := by
  intro active
  exact term.normalizeFullFace.terminal _ (root.symm ▸ Step.full guard cap wall active)

theorem reindexPath {first next : Expr rank Γ d A} (sub : CubeSub d e)
    (path : SimpleFunctions.ReductionPath (Step rank) first next) :
    SimpleFunctions.ReductionPath (Step rank) (first.reindex sub) (next.reindex sub) := by
  induction path with
  | refl _ => exact .refl _
  | more step _ ih => exact .more (Step.reindex sub step) ih

/-- Rechecking can expose a previously partial wall. The pulled
normalization is resumed at the target cube with a certified path. -/
def normalizeAfterRestriction (term : Expr rank Γ d A) (sub : CubeSub d e) :
    Normalization (term.reindex sub) :=
  let restricted := term.normalizeFullFace.normal.reindex sub
  let normal := restricted.normalizeFullFace
  ⟨normal.normal, (reindexPath sub term.normalizeFullFace.path).trans normal.path, normal.terminal⟩

section ActualKan

open AnnotatedJudgementCheck (RawBox)
open ComposedKanInference (Family)

variable {family : Family}

def writtenBox (line : family.context.Code (d+1)) (cap : family.Code d)
    (guard : Dimension d) (wall : family.Code (d+1)) :
    RawBox family.codes.language family.context d :=
  ⟨line, cap, [⟨guard, wall⟩]⟩

theorem writtenBox_onFace (line : family.context.Code (d+1)) (cap : family.Code d)
    (guard : Dimension d) (wall : family.Code (d+1))
    (valid : (writtenBox line cap guard wall).Valid family.codes.projection)
    (sub : CubeSub d e) (active : (Extent.formula guard).holds sub) :
    family.restrict (family.codes.denote (family.kernel.result (writtenBox line cap guard wall) valid)) sub =
      family.restrict (family.restrict (family.codes.denote wall) sub.lift) (CubeSub.close true) := by
  let raw := writtenBox line cap guard wall
  let checked := raw.certify family.codes.projection ((raw.check_iff _).mpr valid)
  have present := (checked.extent_exact sub).mpr ⟨⟨guard, wall⟩, by simp [raw, writtenBox], active⟩
  have exactWall := checked.row_exact sub present ⟨guard, wall⟩ (by simp [raw, writtenBox]) active
  have side := family.type.kan.onSide checked.box checked.allowed sub present
  change family.restrict (family.type.kan.compose checked.box checked.allowed) sub =
    family.restrict (checked.box.side.value sub present) (CubeSub.close true) at side
  exact (congrArg (fun member => family.restrict member sub) (family.kernel.result_exact raw valid)).trans
    (side.trans (congrArg (fun member => family.restrict member (CubeSub.close true)) exactWall))

/-- Full-face reduction of the ranked head is the native CCHM boundary
equation on the checked finite box, including for a product family. -/
theorem writtenBox_beta (line : family.context.Code (d+1)) (cap : family.Code d)
    (guard : Dimension d) (wall : family.Code (d+1))
    (valid : (writtenBox line cap guard wall).Valid family.codes.projection)
    (active : (Extent.formula guard).holds CubeSub.identity) :
    family.codes.denote (family.kernel.result (writtenBox line cap guard wall) valid) =
      family.restrict (family.codes.denote wall) (CubeSub.close true) := by
  let raw := writtenBox line cap guard wall
  let checked := raw.certify family.codes.projection ((raw.check_iff _).mpr valid)
  have present := (checked.extent_exact CubeSub.identity).mpr ⟨⟨guard, wall⟩, by simp [raw, writtenBox], active⟩
  have composed := (family.kernel.result_exact raw valid).trans (family.type.kan.full checked.box checked.allowed present)
  change _ = family.restrict (checked.box.side.value CubeSub.identity present) (CubeSub.close true) at composed
  have exactLine := checked.row_exact CubeSub.identity present ⟨guard, wall⟩ (by simp [raw, writtenBox]) active
  change checked.box.side.value CubeSub.identity present =
    family.restrict (family.codes.denote wall) CubeSub.identity.lift at exactLine
  rw [cube_lift_identity] at exactLine
  exact composed.trans (congrArg (fun member => family.restrict member (CubeSub.close true))
    (exactLine.trans (family.type.family.total.identity _)))

end ActualKan

namespace ProductExample

open ComposedKanInference (PiPresentation)
open VertexLabelPiKernel (FunctionTable domainFamily presentation finiteFunctionBEq finiteFunctionLawful)

private instance : BEq (Bool → Bool) := finiteFunctionBEq [false, true] (fun _ => inferInstance)
private instance : LawfulBEq (Bool → Bool) :=
  finiteFunctionLawful [false, true] (fun flag => by cases flag <;> simp) _ (fun _ => inferInstance)

private noncomputable abbrev product := presentation (fun (_ : Bool) => false)
private def lower : FunctionTable (fun (_ : Bool) => Bool) 0 := fun _ a => !a
private def side : FunctionTable (fun (_ : Bool) => Bool) 1 := fun v a => if v 0 then a else !a

private noncomputable def written := writtenBox (family := product.functionFamily) () lower .top side
private theorem ready : written.Valid product.functions.projection :=
  (written.check_iff _).mp (by rfl)

private noncomputable def result := product.functionKernel.result written ready

/-- The selected wall is an actual dependent-function member. Applying
it to either grade computes the top table rather than the cap table. -/
theorem full_product_application (grade : Bool) :
    DependentProduct.evaluate (product.functions.denote result)
      ((domainFamily Bool).codes.denote (fun _ => grade)) (Unit.ext _ _) =
      product.outputs.denote (fun _ => ⟨grade, grade⟩) := by
  have same := writtenBox_beta (family := product.functionFamily) () lower .top side ready (by rfl)
  have renamed := product.functions.rename_denote side (CubeSub.close true)
  have exactCode : product.functions.denote result =
      product.functions.denote (fun _ a => a) := same.trans renamed.symm
  exact (DependentProduct.evaluate_eq exactCode rfl _ (Unit.ext _ _)).trans
    (product.application_sound (fun _ a => a) (fun _ => grade) (Unit.ext _ _)).symm

end ProductExample

namespace ArrowExample

private abbrev functionRank := Ty.arrow .nat .nat

private def cap : Expr functionRank [.nat] d functionRank := .lam (.var .here)
private def wall : Expr functionRank [.nat] d functionRank := .lam (.cut (.var .here) (.var .here))
private def source : Expr functionRank [.nat] 1 .nat :=
  .app (box (.literal 0 true) cap wall) (.var .here)

private def high : CubeSub 1 0 := fun _ => .top
private def low : CubeSub 1 0 := fun _ => .bottom
private def reverse : CubeSub 1 1 := fun name => .literal name false

theorem full_wall_then_beta :
    (source.reindex high).normalizeFullFace.normal = (.var .here : Expr functionRank [.nat] 0 .nat) := by
  rw [Term.normalizeFullFace]
  change (Term.app wall (.var .here) : Expr functionRank [.nat] 0 .nat).normalizeFullFace.normal = _
  rw [Term.normalizeFullFace]
  change (Term.cut (.var .here) (.var .here) : Expr functionRank [.nat] 0 .nat).normalizeFullFace.normal = _
  rw [Term.normalizeFullFace]
  change (Term.var .here : Expr functionRank [.nat] 0 .nat).normalizeFullFace.normal = _
  rw [Term.normalizeFullFace]
  rfl

theorem reversed_wall_is_partial :
    ((source.reindex reverse).reindex high).normalizeFullFace.normal =
      .app (box (.bottom : Dimension 0) cap (.lam (.var .here))) (.var .here) := by
  rw [Term.reindex_comp, show reverse.thenDo high = low from rfl]
  rw [Term.normalizeFullFace]
  change (Term.app (box (.bottom : Dimension 0) cap (.lam (.var .here))) (.var .here) :
    Expr functionRank [.nat] 0 .nat).normalizeFullFace.normal = _
  rw [Term.normalizeFullFace]
  rfl

end ArrowExample

end NatCubical.RankedFullFace

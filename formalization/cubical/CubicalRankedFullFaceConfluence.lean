import CubicalRankedFullFace
import CubicalRankedNativeConfluence

namespace NatCubical.RankedFullFace

open BoundSides (CubeSub Dimension)
open SimpleFunctions (Ty Var Renaming ReductionPath)
open RankedNativeBeta (Term Environment beta_rename beta_subst beta_reindex contractDeveloped)
open NatCubical.Glue.Sections

variable {rank : Ty}

abbrev Steps {Γ : List Ty} {d : Nat} {A : Ty} :
    Expr rank Γ d A → Expr rank Γ d A → Prop := ReductionPath (Step rank)

/-- A round may develop both operands of a box or contract its
already full wall after developing the wall under its fresh axis. -/
inductive Parallel (rank : Ty) : {Γ : List Ty} → {d : Nat} → {A : Ty} →
    Expr rank Γ d A → Expr rank Γ d A → Prop
  | var (name : Var Γ A) : Parallel rank (.var name : Expr rank Γ d A) (.var name)
  | lam {left right : Expr rank (A :: Γ) d B} :
      Parallel rank left right → Parallel rank (.lam left) (.lam right)
  | app {fn nextFn : Expr rank Γ d (.arrow A B)} {arg nextArg : Expr rank Γ d A} :
      Parallel rank fn nextFn → Parallel rank arg nextArg → Parallel rank (.app fn arg) (.app nextFn nextArg)
  | head {left right : Expr rank (A :: Γ) d B} {arg nextArg : Expr rank Γ d A} :
      Parallel rank left right → Parallel rank arg nextArg →
      Parallel rank (.app (.lam left) arg) (right.subst (Environment.single nextArg))
  | cut {left right : Expr rank (A :: Γ) d B} {arg nextArg : Expr rank Γ d A} :
      Parallel rank arg nextArg → Parallel rank left right →
      Parallel rank (.cut arg left) (.cut nextArg right)
  | principal {left right : Expr rank (A :: Γ) d B} {arg nextArg : Expr rank Γ d A} :
      Parallel rank arg nextArg → Parallel rank left right →
      Parallel rank (.cut arg left) (right.subst (Environment.single nextArg))
  | box (guard : Dimension d) {cap nextCap : Expr rank Γ d rank}
      {wall nextWall : Expr rank Γ (d+1) rank} :
      Parallel rank cap nextCap → Parallel rank wall nextWall →
      Parallel rank (RankedFullFace.box guard cap wall) (RankedFullFace.box guard nextCap nextWall)
  | full (guard : Dimension d) (cap : Expr rank Γ d rank)
      (active : (Extent.formula guard).holds CubeSub.identity) {wall nextWall : Expr rank Γ (d+1) rank} :
      Parallel rank wall nextWall →
      Parallel rank (RankedFullFace.box guard cap wall) (nextWall.reindex (CubeSub.close true))

theorem Parallel.refl : (term : Expr rank Γ d A) → Parallel rank term term
  | .var name => .var name
  | .lam body => .lam (Parallel.refl body)
  | .app fn arg => .app (Parallel.refl fn) (Parallel.refl arg)
  | .cut arg body => .cut (Parallel.refl arg) (Parallel.refl body)
  | .native () guard (.cons cap (.cons wall .nil)) => .box guard (Parallel.refl cap) (Parallel.refl wall)

theorem Parallel.rename (names : Renaming Γ Δ) : {left right : Expr rank Γ d A} →
    Parallel rank left right → Parallel rank (left.rename names) (right.rename names)
  | _, _, .var name => .var (names name)
  | _, _, .lam body => .lam (Parallel.rename names.lift body)
  | _, _, .app fn arg => .app (Parallel.rename names fn) (Parallel.rename names arg)
  | _, _, .head body arg => by
    rw [beta_rename]
    exact .head (Parallel.rename names.lift body) (Parallel.rename names arg)
  | _, _, .cut arg body => .cut (Parallel.rename names arg) (Parallel.rename names.lift body)
  | _, _, .principal arg body => by
    rw [beta_rename]
    exact .principal (Parallel.rename names arg) (Parallel.rename names.lift body)
  | _, _, .box guard cap wall => .box guard (Parallel.rename names cap) (Parallel.rename names wall)
  | _, _, .full guard cap active wall => by
    rw [← Term.reindex_rename]
    exact .full guard (cap.rename names) active (Parallel.rename names wall)

private theorem stays_full (guard : Dimension d) (sub : CubeSub d e)
    (active : (Extent.formula guard).holds CubeSub.identity) :
    (Extent.formula (guard.subst sub)).holds CubeSub.identity := by
  rw [← Extent.formula_pull]
  change (Extent.formula guard).holds (sub.thenDo CubeSub.identity)
  rw [cube_right_identity, ← cube_left_identity sub]
  exact (Extent.formula guard).stable active sub

theorem Parallel.reindex (sub : CubeSub d e) : {left right : Expr rank Γ d A} →
    Parallel rank left right → Parallel rank (left.reindex sub) (right.reindex sub)
  | _, _, .var name => .var name
  | _, _, .lam body => .lam (Parallel.reindex sub body)
  | _, _, .app fn arg => .app (Parallel.reindex sub fn) (Parallel.reindex sub arg)
  | _, _, .head body arg => by
    rw [beta_reindex]
    exact .head (Parallel.reindex sub body) (Parallel.reindex sub arg)
  | _, _, .cut arg body => .cut (Parallel.reindex sub arg) (Parallel.reindex sub body)
  | _, _, .principal arg body => by
    rw [beta_reindex]
    exact .principal (Parallel.reindex sub arg) (Parallel.reindex sub body)
  | _, _, .box guard cap wall => .box (guard.subst sub) (Parallel.reindex sub cap) (Parallel.reindex sub.lift wall)
  | _, _, .full guard cap active wall => by
    rw [Term.reindex_comp, ← CubeSub.lift_close, ← Term.reindex_comp]
    exact .full (guard.subst sub) (cap.reindex sub) (stays_full guard sub active) (Parallel.reindex sub.lift wall)

private theorem reindex_identity : (term : Expr rank Γ d A) → term.reindex CubeSub.identity = term
  | .var _ => rfl
  | .lam body => congrArg Term.lam (reindex_identity body)
  | .app fn arg => by simp only [Term.reindex, reindex_identity fn, reindex_identity arg]
  | .cut arg body => by simp only [Term.reindex, reindex_identity arg, reindex_identity body]
  | .native () guard (.cons cap (.cons wall .nil)) => by
    change box (guard.subst CubeSub.identity) (cap.reindex CubeSub.identity) (wall.reindex CubeSub.identity.lift) = _
    rw [Dimension.subst_identity, reindex_identity cap, cube_lift_identity, reindex_identity wall]
    rfl

private theorem weakened_upper (d : Nat) :
    (RankedNativeBeta.weakenCube d 1).thenDo (CubeSub.close true) = CubeSub.identity := by
  rw [RankedNativeBeta.weakenCube, RankedNativeBeta.weakenCube, cube_left_identity]
  rfl

/-- Substituting ordinary variables into the restricted result is the
same as first weakening those replacements under the wall binder. -/
theorem wall_endpoint_subst (wall : Expr rank Γ (d+1) rank)
    (env : Environment (signature rank) Γ Δ d) :
    (wall.reindex (CubeSub.close true)).subst env =
      (wall.subst (env.forSlot (wallSlot rank))).reindex (CubeSub.close true) := by
  rw [Term.reindex_subst]
  apply congrArg (fun bindings : Environment (signature rank) Γ Δ d =>
    (wall.reindex (CubeSub.close true)).subst bindings)
  funext T name
  change env name = ((env name).reindex (RankedNativeBeta.weakenCube d 1)).reindex (CubeSub.close true)
  rw [Term.reindex_comp, weakened_upper, reindex_identity]

def RelatedEnvironment (left right : Environment (signature rank) Γ Δ d) : Prop :=
  ∀ {A} (name : Var Γ A), Parallel rank (left name) (right name)

private theorem RelatedEnvironment.lift {left right : Environment (signature rank) Γ Δ d}
    (move : RelatedEnvironment left right) :
    RelatedEnvironment (Environment.lift (A := A) left) (Environment.lift (A := A) right) := by
  intro T name
  cases name with
  | here => exact .var .here
  | there old => exact (move old).rename Var.there

private theorem RelatedEnvironment.cap {left right : Environment (signature rank) Γ Δ d}
    (move : RelatedEnvironment left right) :
    RelatedEnvironment (left.forSlot (capSlot rank)) (right.forSlot (capSlot rank)) :=
  fun name => (move name).reindex CubeSub.identity

private theorem RelatedEnvironment.wall {left right : Environment (signature rank) Γ Δ d}
    (move : RelatedEnvironment left right) :
    RelatedEnvironment (left.forSlot (wallSlot rank)) (right.forSlot (wallSlot rank)) :=
  fun name => (move name).reindex (RankedNativeBeta.weakenCube d 1)

private theorem RelatedEnvironment.single {left right : Expr rank Γ d A}
    (move : Parallel rank left right) :
    RelatedEnvironment (Environment.single left) (Environment.single right) := by
  intro T name
  cases name with
  | here => exact move
  | there other => exact .var other

theorem Parallel.subst (first next : Environment (signature rank) Γ Δ d)
    (assignments : RelatedEnvironment first next) :
    {left right : Expr rank Γ d A} → Parallel rank left right → Parallel rank (left.subst first) (right.subst next)
  | _, _, .var name => assignments name
  | _, _, .lam body => .lam (Parallel.subst first.lift next.lift assignments.lift body)
  | _, _, .app fn arg => .app (Parallel.subst first next assignments fn) (Parallel.subst first next assignments arg)
  | _, _, .head body arg => by
    rw [beta_subst]
    exact .head (Parallel.subst first.lift next.lift assignments.lift body) (Parallel.subst first next assignments arg)
  | _, _, .cut arg body => .cut (Parallel.subst first next assignments arg)
    (Parallel.subst first.lift next.lift assignments.lift body)
  | _, _, .principal arg body => by
    rw [beta_subst]
    exact .principal (Parallel.subst first next assignments arg) (Parallel.subst first.lift next.lift assignments.lift body)
  | _, _, .box guard bottom side => .box guard
    (Parallel.subst (first.forSlot (capSlot rank)) (next.forSlot (capSlot rank)) assignments.cap bottom)
    (Parallel.subst (first.forSlot (wallSlot rank)) (next.forSlot (wallSlot rank)) assignments.wall side)
  | _, _, .full guard bottom active side => by
    rw [wall_endpoint_subst]
    exact .full guard (bottom.subst (first.forSlot (capSlot rank))) active
      (Parallel.subst (first.forSlot (wallSlot rank)) (next.forSlot (wallSlot rank)) assignments.wall side)

/-- Develop exactly the beta, cut and full-wall heads present in the
source. Rechecking later can activate further written guards. -/
def _root_.NatCubical.RankedNativeBeta.Term.developFullFace : Expr rank Γ d A → Expr rank Γ d A
  | .var name => .var name
  | .lam body => .lam body.developFullFace
  | .app fn arg => if fn.lamTag then contractDeveloped fn.developFullFace arg.developFullFace
      else .app fn.developFullFace arg.developFullFace
  | .cut arg body => body.developFullFace.subst (Environment.single arg.developFullFace)
  | .native () guard (.cons bottom (.cons side .nil)) =>
    if (GeneratedGuard.face guard).check CubeSub.identity then side.developFullFace.reindex (CubeSub.close true)
    else box guard bottom.developFullFace side.developFullFace

private theorem develop_app_no_head (fn : Expr rank Γ d (.arrow A B)) (arg : Expr rank Γ d A)
    (neutral : ¬ ∃ body, fn = .lam body) :
    (Term.app fn arg).developFullFace = .app fn.developFullFace arg.developFullFace := by
  have absent : ¬ fn.lamTag = true := fun active => neutral (fn.lam_of_tag active)
  simp only [Term.developFullFace, ite_eq_right absent]

private theorem develop_full (guard : Dimension d) (cap : Expr rank Γ d rank) (wall : Expr rank Γ (d+1) rank)
    (active : (Extent.formula guard).holds CubeSub.identity) :
    (box guard cap wall).developFullFace = wall.developFullFace.reindex (CubeSub.close true) := by
  have present := (GeneratedGuard.check_iff (.face guard) _).mpr active
  simp [box, Term.developFullFace, present]

private theorem develop_partial (guard : Dimension d) (cap : Expr rank Γ d rank) (wall : Expr rank Γ (d+1) rank)
    (inactive : ¬ (Extent.formula guard).holds CubeSub.identity) :
    (box guard cap wall).developFullFace = box guard cap.developFullFace wall.developFullFace := by
  have missing : ¬ (GeneratedGuard.face guard).check CubeSub.identity = true :=
    fun check => inactive ((GeneratedGuard.check_iff (.face guard) _).mp check)
  change (if (GeneratedGuard.face guard).check CubeSub.identity then _ else _) = _
  rw [ite_eq_right missing]

private abbrev Packed (rank : Ty) (Γ : List Ty) (d : Nat) := Σ A, Expr rank Γ d A

private theorem Parallel.lam_inv_packed {left right : Expr rank Γ d C} (move : Parallel rank left right) :
    ∀ {A B} (body : Expr rank (A :: Γ) d B),
      (⟨C, left⟩ : Packed rank Γ d) = ⟨.arrow A B, .lam body⟩ →
      ∃ result : Expr rank (A :: Γ) d B,
        (⟨C, right⟩ : Packed rank Γ d) = ⟨.arrow A B, .lam result⟩ ∧ Parallel rank body result := by
  cases move with
  | lam step =>
    intro A B body written
    obtain ⟨rfl, rfl⟩ := Ty.arrow.inj (congrArg Sigma.fst written)
    have same := eq_of_heq (Sigma.mk.inj written).2
    obtain rfl := Term.lam.inj same
    exact ⟨_, rfl, step⟩
  | _ =>
    intro A B body impossible
    exact Bool.noConfusion (congrArg (fun term : Packed rank Γ d => term.2.lamTag) impossible)

private theorem Parallel.lam_inv {body : Expr rank (A :: Γ) d B} {result : Expr rank Γ d (.arrow A B)}
    (move : Parallel rank (.lam body) result) :
    ∃ developed, result = .lam developed ∧ Parallel rank body developed := by
  obtain ⟨developed, shape, inner⟩ := move.lam_inv_packed body rfl
  exact ⟨developed, eq_of_heq (Sigma.mk.inj shape).2, inner⟩

private theorem box_size (guard : Dimension d) (cap : Expr rank Γ d rank)
    (wall : Expr rank Γ (d+1) rank) :
    sizeOf cap < sizeOf (box guard cap wall) ∧ sizeOf wall < sizeOf (box guard cap wall) := by
  let trailing : RankedNativeBeta.Operands (signature rank) Γ d [wallSlot rank] :=
    .cons (slot := wallSlot rank) wall .nil
  let operands : RankedNativeBeta.Operands (signature rank) Γ d [capSlot rank, wallSlot rank] :=
    .cons (slot := capSlot rank) cap trailing
  have top := @Term.native.sizeOf_spec (signature rank) d Γ () guard operands
  have first := @RankedNativeBeta.Operands.cons.sizeOf_spec (signature rank) Γ d
    [wallSlot rank] (capSlot rank) cap trailing
  have next := @RankedNativeBeta.Operands.cons.sizeOf_spec (signature rank) Γ d
    [] (wallSlot rank) wall .nil
  change sizeOf (box guard cap wall) = _ at top
  change sizeOf operands = _ at first
  change sizeOf trailing = _ at next
  rw [top, first, next]
  constructor <;> omega

theorem Parallel.to_development : {source result : Expr rank Γ d A} → Parallel rank source result →
    Parallel rank result source.developFullFace
  | _, _, .var name => .var name
  | _, _, .lam body => .lam (Parallel.to_development body)
  | _, _, .app (fn := fn) (arg := arg) first next => by
    by_cases head : ∃ body, fn = .lam body
    · obtain ⟨body, rfl⟩ := head
      obtain ⟨developed, rfl, move⟩ := first.lam_inv
      exact .head (Parallel.to_development move) (Parallel.to_development next)
    · rw [develop_app_no_head fn arg head]
      exact .app (Parallel.to_development first) (Parallel.to_development next)
  | _, _, .head body arg =>
    Parallel.subst _ _ (RelatedEnvironment.single (Parallel.to_development arg)) (Parallel.to_development body)
  | _, _, .cut arg body => .principal (Parallel.to_development arg) (Parallel.to_development body)
  | _, _, .principal arg body =>
    Parallel.subst _ _ (RelatedEnvironment.single (Parallel.to_development arg)) (Parallel.to_development body)
  | _, _, .box guard (cap := cap) (wall := wall) bottom side => by
    by_cases active : (Extent.formula guard).holds CubeSub.identity
    · rw [develop_full guard cap wall active]
      exact .full guard _ active (Parallel.to_development side)
    · rw [develop_partial guard cap wall active]
      exact .box guard (Parallel.to_development bottom) (Parallel.to_development side)
  | _, _, .full guard cap (wall := wall) active side => by
    rw [develop_full guard cap wall active]
    exact (Parallel.to_development side).reindex (CubeSub.close true)
termination_by source => sizeOf source
decreasing_by
  all_goals simp_wf
  all_goals subst_vars
  all_goals simp_wf
  all_goals first | exact (box_size _ _ _).1 | exact (box_size _ _ _).2 | omega

theorem Parallel.diamond {source left right : Expr rank Γ d A} (toLeft : Parallel rank source left)
    (toRight : Parallel rank source right) :
    ∃ joined, Parallel rank left joined ∧ Parallel rank right joined :=
  ⟨source.developFullFace, toLeft.to_development, toRight.to_development⟩

theorem Step.parallel : {left right : Expr rank Γ d A} → Step rank left right → Parallel rank left right
  | _, _, .beta operand body => .head (Parallel.refl body) (Parallel.refl operand)
  | _, _, .principal operand body => .principal (Parallel.refl operand) (Parallel.refl body)
  | _, _, .lam step => .lam (Step.parallel step)
  | _, _, .fn operand step => .app (Step.parallel step) (Parallel.refl operand)
  | _, _, .arg function step => .app (Parallel.refl function) (Step.parallel step)
  | _, _, .cutArg body step => .cut (Step.parallel step) (Parallel.refl body)
  | _, _, .cutBody operand step => .cut (Parallel.refl operand) (Step.parallel step)
  | _, _, .full guard bottom side active => .full guard bottom active (Parallel.refl side)
  | _, _, .cap guard side step => .box guard (Step.parallel step) (Parallel.refl side)
  | _, _, .wall guard bottom step => .box guard (Parallel.refl bottom) (Step.parallel step)

private theorem Steps.lam {left right : Expr rank (A :: Γ) d B} (steps : Steps left right) :
    Steps (.lam left) (.lam right) := steps.lift Term.lam (fun move => .single (.lam move))

private theorem Steps.app {fn nextFn : Expr rank Γ d (.arrow A B)} {arg nextArg : Expr rank Γ d A}
    (functions : Steps fn nextFn) (arguments : Steps arg nextArg) :
    Steps (.app fn arg) (.app nextFn nextArg) :=
  (functions.lift (fun term => Term.app term arg) (fun move => .single (.fn arg move))).trans
    (arguments.lift (Term.app nextFn) (fun move => .single (.arg nextFn move)))

private theorem Steps.cut {arg nextArg : Expr rank Γ d A} {left right : Expr rank (A :: Γ) d B}
    (arguments : Steps arg nextArg) (bodies : Steps left right) :
    Steps (.cut arg left) (.cut nextArg right) :=
  (arguments.lift (fun term => Term.cut term left) (fun move => .single (.cutArg left move))).trans
    (bodies.lift (Term.cut nextArg) (fun move => .single (.cutBody nextArg move)))

theorem Parallel.steps : {left right : Expr rank Γ d A} → Parallel rank left right → Steps left right
  | _, _, .var _ => .refl _
  | _, _, .lam body => (Parallel.steps body).lam
  | _, _, .app fn arg => (Parallel.steps fn).app (Parallel.steps arg)
  | _, _, .head body arg =>
    ((Parallel.steps body).lam.app (Parallel.steps arg)).trans (.single (.beta _ _))
  | _, _, .cut arg body => (Parallel.steps arg).cut (Parallel.steps body)
  | _, _, .principal arg body => ((Parallel.steps arg).cut (Parallel.steps body)).trans (.single (.principal _ _))
  | _, _, .box guard (cap := cap) (nextCap := nextCap) (wall := wall) bottom side =>
    ((Parallel.steps bottom).lift (fun term => RankedFullFace.box guard term wall) (fun move => .single (.cap guard wall move))).trans
      ((Parallel.steps side).lift (RankedFullFace.box guard nextCap) (fun move => .single (.wall guard nextCap move)))
  | _, _, .full guard cap active side =>
    ((Parallel.steps side).lift (RankedFullFace.box guard cap) (fun move => .single (.wall guard cap move))).trans
      (.single (.full guard cap _ active))

theorem Steps.confluent {source left right : Expr rank Γ d A}
    (toLeft : Steps source left) (toRight : Steps source right) :
    ∃ joined, Steps left joined ∧ Steps right joined := by
  have first := toLeft.lift id (fun move => ReductionPath.single (Step.parallel move))
  have next := toRight.lift id (fun move => ReductionPath.single (Step.parallel move))
  obtain ⟨joined, leftPath, rightPath⟩ := ReductionPath.confluent Parallel.diamond first next
  exact ⟨joined, leftPath.lift id Parallel.steps, rightPath.lift id Parallel.steps⟩

private theorem Steps.from_terminal {left right : Expr rank Γ d A} (steps : Steps left right)
    (terminal : ∀ out, ¬ Step rank left out) : left = right := by
  cases steps with
  | refl => rfl
  | more move _ => exact (terminal _ move).elim

theorem normal_unique {term normal : Expr rank Γ d A} (steps : Steps term normal)
    (terminal : ∀ out, ¬ Step rank normal out) : normal = term.normalizeFullFace.normal := by
  obtain ⟨_, one, next⟩ := steps.confluent term.normalizeFullFace.path
  exact (one.from_terminal terminal).trans (next.from_terminal term.normalizeFullFace.terminal).symm

theorem joinable_iff_normal_eq (left right : Expr rank Γ d A) :
    (∃ joined, Steps left joined ∧ Steps right joined) ↔
      left.normalizeFullFace.normal = right.normalizeFullFace.normal := by
  constructor
  · rintro ⟨joined, first, next⟩
    exact (normal_unique (first.trans joined.normalizeFullFace.path) joined.normalizeFullFace.terminal).symm.trans
      (normal_unique (next.trans joined.normalizeFullFace.path) joined.normalizeFullFace.terminal)
  · intro same
    exact ⟨left.normalizeFullFace.normal, left.normalizeFullFace.path, same.symm ▸ right.normalizeFullFace.path⟩

theorem normalizeAfterRestriction_eq (term : Expr rank Γ d A) (sub : CubeSub d e) :
    (normalizeAfterRestriction term sub).normal = (term.reindex sub).normalizeFullFace.normal :=
  normal_unique (normalizeAfterRestriction term sub).path (normalizeAfterRestriction term sub).terminal

end NatCubical.RankedFullFace

import CubicalOpenPathHereditary
import CubicalGeneratedGuardComparison

namespace NatCubical.HigherRecursion.Guarded.MaskedPath

open BoundSides (CubeSub Dimension)
open Glue.Sections (Extent GeneratedGuard)

abbrev Holds (mask : Dimension d) (sub : CubeSub d e) := (Extent.formula mask).holds sub

abbrev Agreement (mask : Dimension d) (left right : Program Γ d A) :=
  ∀ {e} (sub : CubeSub d e), Holds mask sub →
    ExtensionalConversion (left.read sub) (right.read sub)

theorem checkAgreement (mask : Dimension d) (left right : Program Γ d A) :
    Program.check mask left right = true ↔ Agreement mask left right :=
  Program.check_iff _ _ _

private theorem holds_meet (mask guard : Dimension d) (sub : CubeSub d e) :
    Holds (.meet mask guard) sub ↔ Holds mask sub ∧ Holds guard sub := by
  unfold Holds
  rw [← Extent.formula_intersection]

private theorem holds_pull (mask : Dimension d) (sub : CubeSub d e) (later : CubeSub e f) :
    Holds (mask.subst sub) later ↔ Holds mask (sub.thenDo later) := by
  unfold Holds
  rw [← Extent.formula_pull]

private def defaultTerm (Γ : List Ty) (d : Nat) : (A : Ty) → Term Γ d A
  | .nat => .zero
  | .arrow A B => .lam (defaultTerm (A :: Γ) d B)
  | .product A B => .pair (defaultTerm Γ d A) (defaultTerm Γ d B)

private theorem defaultTerm_reindex (A : Ty) (sub : CubeSub d e) :
    (defaultTerm Γ d A).reindex sub = defaultTerm Γ e A := by
  induction A generalizing Γ with
  | nat => rfl
  | arrow _ _ _ h => simp only [defaultTerm, Term.reindex, h]
  | product _ _ a b => simp only [defaultTerm, Term.reindex, a, b]

abbrev Row (Γ : List Ty) (d : Nat) (A : Ty) := Dimension d × Program Γ d A

namespace System

/-- The fallback is used only away from a checked system's ambient face. -/
def assemble : List (Row Γ d A) → Program Γ d A
  | [] => .pure (defaultTerm Γ d A)
  | (guard, value) :: rest => .choose (.face guard) value (assemble rest)

def cover : List (Row Γ d A) → GeneratedGuard d
  | [] => .face .bottom
  | (guard, _) :: rest => .join (.face guard) (cover rest)

theorem cover_iff (rows : List (Row Γ d A)) (sub : CubeSub d e) :
    (cover rows).extent.holds sub ↔ ∃ row ∈ rows, Holds row.1 sub := by
  induction rows with
  | nil =>
    constructor
    · intro impossible
      exact False.elim (Bool.noConfusion impossible)
    · rintro ⟨_, absent, _⟩
      cases absent
  | cons row rest ih =>
    change (Holds row.1 sub ∨ (cover rest).extent.holds sub) ↔ _
    rw [ih]
    constructor
    · rintro (here | ⟨other, someRow, there⟩)
      · exact ⟨row, List.mem_cons_self, here⟩
      · exact ⟨other, List.mem_cons_of_mem _ someRow, there⟩
    · rintro ⟨other, member, active⟩
      rcases List.mem_cons.mp member with rfl | there
      · exact .inl active
      · exact .inr ⟨other, there, active⟩

abbrev Covers (mask : Dimension d) (rows : List (Row Γ d A)) :=
  ∀ {e} (sub : CubeSub d e), Holds mask sub → ∃ row ∈ rows, Holds row.1 sub

abbrev Overlap (mask : Dimension d) (left right : Row Γ d A) :=
  Agreement (.meet mask (.meet left.1 right.1)) left.2 right.2

abbrev Valid (mask : Dimension d) (rows : List (Row Γ d A)) :=
  Covers mask rows ∧ rows.Pairwise (Overlap mask)

def overlapCheck (mask : Dimension d) : List (Row Γ d A) → Bool
  | [] => true
  | first :: rest =>
    rest.all (fun row => Program.check (.meet mask (.meet first.1 row.1)) first.2 row.2) &&
      overlapCheck mask rest

theorem overlapCheck_iff (mask : Dimension d) (rows : List (Row Γ d A)) :
    overlapCheck mask rows = true ↔ rows.Pairwise (Overlap mask) := by
  induction rows with
  | nil => simp [overlapCheck]
  | cons first rest ih =>
    simp only [overlapCheck, Bool.and_eq_true, List.all_eq_true,
      checkAgreement, ih, List.pairwise_cons, Overlap]

def check (mask : Dimension d) (rows : List (Row Γ d A)) : Bool :=
  GeneratedGuard.checkInclusion (.face mask) (cover rows) && overlapCheck mask rows

theorem check_iff (mask : Dimension d) (rows : List (Row Γ d A)) :
    check mask rows = true ↔ Valid mask rows := by
  rw [check, Bool.and_eq_true, GeneratedGuard.checkInclusion_iff, overlapCheck_iff]
  simp only [GeneratedGuard.includedIn, GeneratedGuard.extent, cover_iff]

private theorem assemble_cons_here (first : Row Γ d A) (rest : List (Row Γ d A))
    (sub : CubeSub d e) (active : Holds first.1 sub) :
    (assemble (first :: rest)).read sub = first.2.read sub := by
  have ready : (GeneratedGuard.face first.1).check sub = true :=
    (GeneratedGuard.check_iff _ _).mpr active
  simp [assemble, Program.read, Program.pick, ready]

private theorem assemble_cons_there (first : Row Γ d A) (rest : List (Row Γ d A))
    (sub : CubeSub d e) (inactive : ¬ Holds first.1 sub) :
    (assemble (first :: rest)).read sub = (assemble rest).read sub := by
  have absent : (GeneratedGuard.face first.1).check sub = false := by
    cases check : (GeneratedGuard.face first.1).check sub with
    | false => rfl
    | true => exact (inactive ((GeneratedGuard.check_iff _ _).mp check)).elim
  simp [assemble, Program.read, Program.pick, absent]

theorem assemble_selects (rows : List (Row Γ d A)) (sub : CubeSub d e)
    (covered : ∃ row ∈ rows, Holds row.1 sub) :
    ∃ row ∈ rows, Holds row.1 sub ∧ (assemble rows).read sub = row.2.read sub := by
  induction rows with
  | nil => obtain ⟨_, absent, _⟩ := covered; cases absent
  | cons first rest ih =>
    classical
    by_cases here : Holds first.1 sub
    · exact ⟨first, List.mem_cons_self, here, assemble_cons_here _ _ _ here⟩
    · obtain ⟨candidate, present, active⟩ := covered
      rcases List.mem_cons.mp present with rfl | inTail
      · exact (here active).elim
      · obtain ⟨row, member, exposed, reading⟩ := ih ⟨candidate, inTail, active⟩
        exact ⟨row, List.mem_cons_of_mem _ member, exposed,
          (assemble_cons_there first rest sub here).trans reading⟩

private theorem overlap_symm {left right : Row Γ d A} {mask : Dimension d}
    (same : Overlap mask left right) : Overlap mask right left := by
  intro e sub active
  obtain ⟨onMask, both⟩ := (holds_meet _ _ sub).mp active
  obtain ⟨onRight, onLeft⟩ := (holds_meet _ _ sub).mp both
  exact .symm (same sub ((holds_meet _ _ sub).mpr ⟨onMask, (holds_meet _ _ sub).mpr ⟨onLeft, onRight⟩⟩))

theorem overlap_of_members {rows : List (Row Γ d A)} {mask : Dimension d}
    (coherent : rows.Pairwise (Overlap mask)) {left right : Row Γ d A}
    (inLeft : left ∈ rows) (inRight : right ∈ rows) : Overlap mask left right := by
  have reverse : rows.Pairwise (fun left right => Overlap mask right left) :=
    coherent.imp (fun {left right} same => @overlap_symm _ _ _ left right mask same)
  have diagonal : ∀ row ∈ rows, Overlap mask row row := by
    intro row member e sub active
    exact .refl _
  intro e sub active
  exact @List.Pairwise.forall_of_forall_of_flip _ rows (Overlap mask) diagonal coherent reverse
    left inLeft right inRight e sub active

/-- At every cube in the ambient face, every active row gives the same
typed extensional reading, independently of its place in the written system. -/
theorem assemble_onRow {mask : Dimension d} {rows : List (Row Γ d A)}
    (valid : Valid mask rows) {row : Row Γ d A} (written : row ∈ rows)
    (sub : CubeSub d e) (onMask : Holds mask sub) (onRow : Holds row.1 sub) :
    ExtensionalConversion ((assemble rows).read sub) (row.2.read sub) := by
  obtain ⟨selected, listed, active, reading⟩ := assemble_selects rows sub (valid.1 sub onMask)
  rw [reading]
  exact overlap_of_members valid.2 listed written sub
    ((holds_meet _ _ sub).mpr ⟨onMask, (holds_meet _ _ sub).mpr ⟨active, onRow⟩⟩)

end System

mutual

/-- A local system can occur under an ordinary binder or cut, and may
supply either the body or a written endpoint of a path application. -/
inductive Expression : List Ty → Nat → Ty → Type where
  | leaf : Program Γ d A → Expression Γ d A
  | lambda : Expression (A :: Γ) d B → Expression Γ d (.arrow A B)
  | apply : Expression Γ d (.arrow A B) → Expression Γ d A → Expression Γ d B
  | cut : Expression (A :: Γ) d B → Expression Γ d A → Expression Γ d B
  | pair : Expression Γ d A → Expression Γ d B → Expression Γ d (.product A B)
  | first : Expression Γ d (.product A B) → Expression Γ d A
  | second : Expression Γ d (.product A B) → Expression Γ d B
  | eliminate : Expression Γ d .nat → Expression Γ d A →
      Expression Γ d (.arrow .nat (.arrow A A)) → Expression Γ d A
  | pathAt : Expression Γ (d+1) A → Expression Γ d A → Expression Γ d A →
      Dimension d → Expression Γ d A
  | system : Rows Γ d A → Expression Γ d A

inductive Rows : List Ty → Nat → Ty → Type where
  | nil : Rows Γ d A
  | cons : Dimension d → Expression Γ d A → Rows Γ d A → Rows Γ d A

end

mutual

def Expression.readback : Expression Γ d A → Program Γ d A
  | .leaf value => value
  | .lambda body => body.readback.lam
  | .apply function argument => function.readback.app argument.readback
  | .cut body argument => body.readback.cut argument.readback
  | .pair left right => left.readback.pair right.readback
  | .first value => value.readback.first
  | .second value => value.readback.second
  | .eliminate input zero step => input.readback.eliminate zero.readback step.readback
  | .pathAt line _ _ position => line.readback.pathBeta position
  | .system rows => System.assemble rows.readbacks

def Rows.readbacks : Rows Γ d A → List (Row Γ d A)
  | .nil => []
  | .cons face body tail => (face, body.readback) :: tail.readbacks

end

namespace Expression

abbrev Boundary (mask : Dimension d) (line : Program Γ (d+1) A)
    (lower upper : Program Γ d A) :=
  Agreement mask (line.reindex (CubeSub.close false)) lower ∧
    Agreement mask (line.reindex (CubeSub.close true)) upper

def checkBoundary (mask : Dimension d) (line : Program Γ (d+1) A)
    (lower upper : Program Γ d A) : Bool :=
  Program.check mask (line.reindex (CubeSub.close false)) lower &&
    Program.check mask (line.reindex (CubeSub.close true)) upper

theorem checkBoundary_iff (mask : Dimension d) (line : Program Γ (d+1) A)
    (lower upper : Program Γ d A) :
    checkBoundary mask line lower upper = true ↔ Boundary mask line lower upper := by
  simp only [checkBoundary, Boundary, Bool.and_eq_true, checkAgreement]

end Expression

mutual

def Expression.Valid (mask : Dimension d) : Expression Γ d A → Prop
  | .leaf _ => True
  | .lambda body => body.Valid mask
  | .apply f a => f.Valid mask ∧ a.Valid mask
  | .cut body argument => body.Valid mask ∧ argument.Valid mask
  | .pair left right => left.Valid mask ∧ right.Valid mask
  | .first value => value.Valid mask
  | .second value => value.Valid mask
  | .eliminate input zero step => input.Valid mask ∧ zero.Valid mask ∧ step.Valid mask
  | .pathAt line lower upper _ =>
    line.Valid (mask.subst CubeSub.weaken) ∧ lower.Valid mask ∧ upper.Valid mask ∧
      Expression.Boundary mask line.readback lower.readback upper.readback
  | .system rows => rows.Valid mask ∧ System.Valid mask rows.readbacks

def Rows.Valid (mask : Dimension d) : Rows Γ d A → Prop
  | .nil => True
  | .cons face body tail => body.Valid (.meet mask face) ∧ tail.Valid mask

end

mutual

def Expression.check (mask : Dimension d) : Expression Γ d A → Bool
  | .leaf _ => true
  | .lambda body => body.check mask
  | .apply f a => f.check mask && a.check mask
  | .cut body argument => body.check mask && argument.check mask
  | .pair left right => left.check mask && right.check mask
  | .first value => value.check mask
  | .second value => value.check mask
  | .eliminate input zero step => input.check mask && (zero.check mask && step.check mask)
  | .pathAt line lower upper _ =>
    line.check (mask.subst CubeSub.weaken) && (lower.check mask && (upper.check mask &&
      Expression.checkBoundary mask line.readback lower.readback upper.readback))
  | .system rows => rows.check mask && System.check mask rows.readbacks

def Rows.check (mask : Dimension d) : Rows Γ d A → Bool
  | .nil => true
  | .cons face body tail => body.check (.meet mask face) && tail.check mask

end

mutual

theorem Expression.check_iff : (term : Expression Γ d A) → (mask : Dimension d) →
    term.check mask = true ↔ term.Valid mask
  | .leaf _, _ => by simp [Expression.check, Expression.Valid]
  | .lambda body, mask => body.check_iff mask
  | .apply f a, mask => by simp [Expression.check, Expression.Valid, f.check_iff mask, a.check_iff mask]
  | .cut body arg, mask => by
    simp [Expression.check, Expression.Valid, body.check_iff mask, arg.check_iff mask]
  | .pair left right, mask => by
    simp [Expression.check, Expression.Valid, left.check_iff mask, right.check_iff mask]
  | .first value, mask => value.check_iff mask
  | .second value, mask => value.check_iff mask
  | .eliminate input zero step, mask => by
    simp [Expression.check, Expression.Valid, input.check_iff mask, zero.check_iff mask, step.check_iff mask]
  | .pathAt line lower upper _, mask => by
    simp only [Expression.check, Expression.Valid, Bool.and_eq_true,
      line.check_iff (mask.subst CubeSub.weaken), lower.check_iff mask, upper.check_iff mask, Expression.checkBoundary_iff]
  | .system rows, mask => by
    simp only [Expression.check, Expression.Valid, Bool.and_eq_true, rows.check_iff mask, System.check_iff]

theorem Rows.check_iff : (rows : Rows Γ d A) → (mask : Dimension d) →
    rows.check mask = true ↔ rows.Valid mask
  | .nil, _ => by simp [Rows.check, Rows.Valid]
  | .cons face body tail, mask => by
    simp only [Rows.check, Rows.Valid, Bool.and_eq_true, body.check_iff (.meet mask face), tail.check_iff mask]

end

namespace Expression

def compile (term : Expression Γ d A) (mask : Dimension d) : Option (Program Γ d A) :=
  if term.check mask then some term.readback else none

theorem compile_accepted (term : Expression Γ d A) (mask : Dimension d) :
    (term.compile mask).isSome = true ↔ term.Valid mask := by
  by_cases ready : term.check mask = true <;> simp [compile, ready, ← term.check_iff]

theorem compile_result (term : Expression Γ d A) (mask : Dimension d) (valid : term.Valid mask) :
    term.compile mask = some term.readback := by
  rw [compile, (term.check_iff mask).mpr valid]
  rfl

def compare (mask : Dimension d) (left right : Expression Γ d A) : Bool :=
  left.check mask && (right.check mask && Program.check mask left.readback right.readback)

theorem compare_iff (mask : Dimension d) (left right : Expression Γ d A) :
    compare mask left right = true ↔
      left.Valid mask ∧ right.Valid mask ∧ Agreement mask left.readback right.readback := by
  simp only [compare, Bool.and_eq_true, check_iff, checkAgreement]

/-- Endpoint choice reads the same checked ordinary term even when the
line or its written ends have themselves been assembled from local systems. -/
theorem pathAt_endpoint (line : Expression Γ (d+1) A) (lower upper : Expression Γ d A)
    (position : Dimension d) {mask : Dimension d} (valid : (Expression.pathAt line lower upper position).Valid mask)
    (side : Bool) (sub : CubeSub d e) (onMask : Holds mask sub)
    (atSide : (Glue.Sections.GuardedReadback.endpointGuard position side).extent.holds sub) :
    ExtensionalConversion ((Expression.pathAt line lower upper position).readback.read sub)
      ((if side then upper.readback else lower.readback).read sub) := by
  have endpoint : ExtensionalConversion (((line.readback).reindex (CubeSub.close side)).read sub)
      ((if side then upper.readback else lower.readback).read sub) := by
    cases side
    · exact valid.2.2.2.1 sub onMask
    · exact valid.2.2.2.2 sub onMask
  have betaAt := Program.pathBeta_onEndpoint line.readback (line.readback.reindex (CubeSub.close side))
    side (by
      apply (Program.check_iff _ _ _).mpr
      intro e probe _
      exact .refl _) position sub atSide
  exact .trans betaAt endpoint

theorem system_onRow (rows : Rows Γ d A) {mask : Dimension d}
    (valid : (Expression.system rows).Valid mask)
    {row : Row Γ d A} (written : row ∈ rows.readbacks) (sub : CubeSub d e)
    (onMask : Holds mask sub) (onRow : Holds row.1 sub) :
    ExtensionalConversion ((Expression.system rows).readback.read sub) (row.2.read sub) :=
  System.assemble_onRow valid.2 written sub onMask onRow

end Expression

private inductive Corresponds (R : α → β → Prop) : List α → List β → Prop
  | nil : Corresponds R [] []
  | cons : R left right → Corresponds R ls rs → Corresponds R (left :: ls) (right :: rs)

private theorem Corresponds.forth {R : α → β → Prop} {left : List α} {right : List β}
    (aligned : Corresponds R left right) {value : α} (listed : value ∈ left) :
    ∃ target ∈ right, R value target := by
  induction aligned with
  | nil => cases listed
  | cons here tail ih =>
    rcases List.mem_cons.mp listed with rfl | later
    · exact ⟨_, List.mem_cons_self, here⟩
    · obtain ⟨target, found, related⟩ := ih later
      exact ⟨target, List.mem_cons_of_mem _ found, related⟩

private theorem Corresponds.back {R : α → β → Prop} {left : List α} {right : List β}
    (aligned : Corresponds R left right) {value : β} (listed : value ∈ right) :
    ∃ source ∈ left, R source value := by
  induction aligned with
  | nil => cases listed
  | cons here tail ih =>
    rcases List.mem_cons.mp listed with rfl | later
    · exact ⟨_, List.mem_cons_self, here⟩
    · obtain ⟨source, found, related⟩ := ih later
      exact ⟨source, List.mem_cons_of_mem _ found, related⟩

private theorem Corresponds.pairwise {R : α → β → Prop} {P : α → α → Prop} {Q : β → β → Prop}
    {left : List α} {right : List β} (aligned : Corresponds R left right) (given : left.Pairwise P)
    (transport : ∀ {x y z w}, R x z → R y w → P x y → Q z w) : right.Pairwise Q := by
  induction aligned with
  | nil => exact List.Pairwise.nil
  | cons first rest ih =>
    obtain ⟨front, later⟩ := List.pairwise_cons.mp given
    apply List.pairwise_cons.mpr
    refine ⟨?_, ih later⟩
    intro next listed
    obtain ⟨source, found, aligned⟩ := rest.back listed
    exact transport first aligned (front source found)

private abbrev PulledRow (sub : CubeSub d e) (first : Row Γ d A) (next : Row Γ e A) :=
  next.1 = first.1.subst sub ∧
    ∀ {f} (later : CubeSub e f), next.2.read later = first.2.read (sub.thenDo later)

namespace System

private theorem assemble_pull (sub : CubeSub d e) {left : List (Row Γ d A)} {right : List (Row Γ e A)}
    (aligned : Corresponds (PulledRow sub) left right) (later : CubeSub e f) :
    (assemble right).read later = (assemble left).read (sub.thenDo later) := by
  induction aligned with
  | nil => exact (defaultTerm_reindex _ later).trans (defaultTerm_reindex _ (sub.thenDo later)).symm
  | @cons first next rest pulled agreed remaining ih =>
    have selects : Holds next.1 later ↔ Holds first.1 (sub.thenDo later) :=
      agreed.1.symm ▸ holds_pull first.1 sub later
    classical
    by_cases active : Holds next.1 later
    · rw [assemble_cons_here next _ later active,
        assemble_cons_here first _ (sub.thenDo later) (selects.mp active)]
      exact agreed.2 later
    · rw [assemble_cons_there next _ later active,
        assemble_cons_there first _ (sub.thenDo later) (fun h => active (selects.mpr h))]
      exact ih

private theorem valid_pull (mask : Dimension d) (sub : CubeSub d e)
    {left : List (Row Γ d A)} {right : List (Row Γ e A)}
    (aligned : Corresponds (PulledRow sub) left right) (ready : Valid mask left) :
    Valid (mask.subst sub) right := by
  constructor
  · intro f later inside
    obtain ⟨old, listed, active⟩ := ready.1 (sub.thenDo later) ((holds_pull mask sub later).mp inside)
    obtain ⟨new, included, face, _⟩ := aligned.forth listed
    exact ⟨new, included, face.symm ▸ (holds_pull old.1 sub later).mpr active⟩
  · apply aligned.pairwise ready.2
    intro oldFirst oldNext newFirst newNext first next same f later inside
    obtain ⟨onMask, both⟩ := (holds_meet _ _ later).mp inside
    obtain ⟨activeFirst, activeNext⟩ := (holds_meet _ _ later).mp both
    rw [first.2 later, next.2 later]
    apply same
    refine (holds_meet _ _ (sub.thenDo later)).mpr ⟨(holds_pull mask sub later).mp onMask, ?_⟩
    exact (holds_meet _ _ (sub.thenDo later)).mpr
      ⟨(holds_pull oldFirst.1 sub later).mp (first.1 ▸ activeFirst),
       (holds_pull oldNext.1 sub later).mp (next.1 ▸ activeNext)⟩

end System

mutual

def Expression.reindex (sub : CubeSub d e) : Expression Γ d A → Expression Γ e A
  | .leaf input => .leaf (input.reindex sub)
  | .lambda body => .lambda (body.reindex sub)
  | .apply f a => .apply (f.reindex sub) (a.reindex sub)
  | .cut body arg => .cut (body.reindex sub) (arg.reindex sub)
  | .pair left right => .pair (left.reindex sub) (right.reindex sub)
  | .first value => .first (value.reindex sub)
  | .second value => .second (value.reindex sub)
  | .eliminate input zero step => .eliminate (input.reindex sub) (zero.reindex sub) (step.reindex sub)
  | .pathAt line lower upper position =>
    .pathAt (line.reindex sub.lift) (lower.reindex sub) (upper.reindex sub) (position.subst sub)
  | .system rows => .system (rows.reindex sub)

def Rows.reindex (sub : CubeSub d e) : Rows Γ d A → Rows Γ e A
  | .nil => .nil
  | .cons guard value tail => .cons (guard.subst sub) (value.reindex sub) (tail.reindex sub)

end

mutual

theorem Expression.readback_reindex : (term : Expression Γ d A) →
    (sub : CubeSub d e) → (later : CubeSub e f) →
    (term.reindex sub).readback.read later = term.readback.read (sub.thenDo later)
  | .leaf p, sub, later => p.read_reindex_exact sub later
  | .lambda body, sub, later => by
    simp only [Expression.reindex, Expression.readback, Program.read_lam, body.readback_reindex sub later]
  | .apply f a, sub, later => by
    simp only [Expression.reindex, Expression.readback, Program.read_app, f.readback_reindex sub later, a.readback_reindex sub later]
  | .cut body arg, sub, later => by
    simp only [Expression.reindex, Expression.readback, Program.read_cut, body.readback_reindex sub later, arg.readback_reindex sub later]
  | .pair left right, sub, later => by
    simp only [Expression.reindex, Expression.readback, Program.read_pair, left.readback_reindex sub later, right.readback_reindex sub later]
  | .first value, sub, later => by
    simp only [Expression.reindex, Expression.readback, Program.read_first, value.readback_reindex sub later]
  | .second value, sub, later => by
    simp only [Expression.reindex, Expression.readback, Program.read_second, value.readback_reindex sub later]
  | .eliminate input zero step, sub, later => by
    simp only [Expression.reindex, Expression.readback, Program.read_eliminate,
      input.readback_reindex sub later, zero.readback_reindex sub later, step.readback_reindex sub later]
  | .pathAt line _ _ position, sub, later => by
    simp only [Expression.reindex, Expression.readback, Program.pathBeta, Program.read_reindex_exact, line.readback_reindex sub.lift]
    rw [← Glue.Sections.cube_compose, ← Glue.Sections.PathLine.Member.specialize_restrict,
      Glue.Sections.cube_compose]
  | .system rows, sub, later => System.assemble_pull sub (rows.readbacks_reindex sub) later

private theorem Rows.readbacks_reindex : (rows : Rows Γ d A) → (sub : CubeSub d e) →
    Corresponds (PulledRow sub) rows.readbacks (rows.reindex sub).readbacks
  | .nil, _ => .nil
  | .cons _ body rest, sub => .cons ⟨rfl, body.readback_reindex sub⟩ (rest.readbacks_reindex sub)

end

mutual

theorem Expression.valid_reindex : (term : Expression Γ d A) → (mask : Dimension d) → (sub : CubeSub d e) →
    term.Valid mask → (term.reindex sub).Valid (mask.subst sub)
  | .leaf _, _, _, _ => True.intro
  | .lambda body, mask, sub, valid => body.valid_reindex mask sub valid
  | .apply f a, mask, sub, valid => ⟨f.valid_reindex mask sub valid.1, a.valid_reindex mask sub valid.2⟩
  | .cut body arg, mask, sub, valid => ⟨body.valid_reindex mask sub valid.1, arg.valid_reindex mask sub valid.2⟩
  | .pair left right, mask, sub, valid =>
    ⟨left.valid_reindex mask sub valid.1, right.valid_reindex mask sub valid.2⟩
  | .first value, mask, sub, valid => value.valid_reindex mask sub valid
  | .second value, mask, sub, valid => value.valid_reindex mask sub valid
  | .eliminate input zero step, mask, sub, valid =>
    ⟨input.valid_reindex mask sub valid.1, zero.valid_reindex mask sub valid.2.1,
      step.valid_reindex mask sub valid.2.2⟩
  | .pathAt line lower upper position, mask, sub, valid => by
    have weak : (mask.subst CubeSub.weaken).subst sub.lift = (mask.subst sub).subst CubeSub.weaken := by
      rw [Dimension.subst_compose, Glue.Sections.weaken_lift, Dimension.subst_compose]
    have lineValid := line.valid_reindex (mask.subst CubeSub.weaken) sub.lift valid.1
    rw [weak] at lineValid
    refine ⟨lineValid, lower.valid_reindex mask sub valid.2.1, upper.valid_reindex mask sub valid.2.2.1, ?_⟩
    have atSide (side : Bool) (endpoint : Expression Γ d A)
        (original : Agreement mask (line.readback.reindex (CubeSub.close side)) endpoint.readback) :
        Agreement (mask.subst sub) ((line.reindex sub.lift).readback.reindex (CubeSub.close side))
          (endpoint.reindex sub).readback := by
      intro f later inside
      have same := original (sub.thenDo later) ((holds_pull mask sub later).mp inside)
      rw [Program.read_reindex_exact, line.readback_reindex, endpoint.readback_reindex]
      rw [← Glue.Sections.cube_compose, CubeSub.lift_close, Glue.Sections.cube_compose]
      simpa only [Program.read_reindex_exact] using same
    exact ⟨atSide false lower valid.2.2.2.1, atSide true upper valid.2.2.2.2⟩
  | .system rows, mask, sub, valid =>
    ⟨rows.valid_reindex mask sub valid.1, System.valid_pull mask sub (rows.readbacks_reindex sub) valid.2⟩

theorem Rows.valid_reindex : (rows : Rows Γ d A) → (mask : Dimension d) → (sub : CubeSub d e) →
    rows.Valid mask → (rows.reindex sub).Valid (mask.subst sub)
  | .nil, _, _, _ => True.intro
  | .cons guard value tail, mask, sub, valid =>
    ⟨value.valid_reindex (.meet mask guard) sub valid.1, tail.valid_reindex mask sub valid.2⟩

end

namespace Expression

theorem compile_reindex (term : Expression Γ d A) (mask : Dimension d) (sub : CubeSub d e)
    (valid : term.Valid mask) :
    ∃ code, (term.reindex sub).compile (mask.subst sub) = some code ∧
      ∀ {f} (later : CubeSub e f), code.read later = term.readback.read (sub.thenDo later) :=
  ⟨_, (term.reindex sub).compile_result _ (term.valid_reindex mask sub valid), term.readback_reindex sub⟩

theorem compare_reindex (mask : Dimension d) (left right : Expression Γ d A)
    (same : compare mask left right = true) (sub : CubeSub d e) :
    compare (mask.subst sub) (left.reindex sub) (right.reindex sub) = true := by
  obtain ⟨leftValid, rightValid, agree⟩ := (compare_iff ..).mp same
  apply (compare_iff ..).mpr
  refine ⟨left.valid_reindex mask sub leftValid, right.valid_reindex mask sub rightValid, ?_⟩
  intro f later onMask
  rw [left.readback_reindex, right.readback_reindex]
  exact agree (sub.thenDo later) ((holds_pull mask sub later).mp onMask)

theorem ordinaryBeta (mask : Dimension d) (body : Expression (A :: Γ) d B)
    (argument : Expression Γ d A) (valid : (Expression.apply (.lambda body) argument).Valid mask) :
    compare mask (.apply (.lambda body) argument) (.cut body argument) = true :=
  (compare_iff ..).mpr ⟨valid, valid,
    (checkAgreement _ _ _).mp (Program.check_ordinaryBeta body.readback argument.readback mask)⟩

end Expression
private theorem defaultTerm_subst (type : Ty) (env : Environment Γ Δ d) :
    (defaultTerm Γ d type).subst env = defaultTerm Δ d type := by
  induction type generalizing Γ Δ with
  | nat => rfl
  | arrow _ _ _ h => simp only [defaultTerm, Term.subst, h]
  | product _ _ l r => simp only [defaultTerm, Term.subst, l, r]

private abbrev SubstitutedRow (env : ProgramEnvironment Γ Δ d) (left : Row Γ d A) (right : Row Δ d A) :=
  right.1 = left.1 ∧
    ∀ {e} (sub : CubeSub d e), right.2.read sub = (left.2.read sub).subst (env.read sub)

namespace System

private theorem assemble_subst (env : ProgramEnvironment Γ Δ d)
    {left : List (Row Γ d A)} {right : List (Row Δ d A)}
    (aligned : Corresponds (SubstitutedRow env) left right) (sub : CubeSub d e) :
    (assemble right).read sub = ((assemble left).read sub).subst (env.read sub) := by
  induction aligned with
  | nil => simp [assemble, Program.read, Program.pick, defaultTerm_reindex, defaultTerm_subst]
  | @cons first next rest other agreed _ ih =>
    have selects : Holds next.1 sub ↔ Holds first.1 sub := agreed.1.symm ▸ Iff.rfl
    classical
    by_cases active : Holds next.1 sub
    · rw [assemble_cons_here next _ sub active, assemble_cons_here first _ sub (selects.mp active)]
      exact agreed.2 sub
    · rw [assemble_cons_there next _ sub active,
        assemble_cons_there first _ sub (fun h => active (selects.mpr h))]
      exact ih

private theorem valid_subst (mask : Dimension d) (env : ProgramEnvironment Γ Δ d)
    {left : List (Row Γ d A)} {right : List (Row Δ d A)}
    (aligned : Corresponds (SubstitutedRow env) left right) (ready : Valid mask left) :
    Valid mask right := by
  constructor
  · intro e sub inside
    obtain ⟨old, listed, active⟩ := ready.1 sub inside
    obtain ⟨new, included, face, _⟩ := aligned.forth listed
    exact ⟨new, included, face.symm ▸ active⟩
  · apply aligned.pairwise ready.2
    intro oldFirst oldNext newFirst newNext first next same e sub inside
    rw [first.2 sub, next.2 sub]
    exact .subst _ (same sub (first.1 ▸ next.1 ▸ inside))

end System

mutual

def Expression.substPrograms (env : ProgramEnvironment Γ Δ d) : Expression Γ d A → Expression Δ d A
  | .leaf p => .leaf (p.substPrograms env)
  | .lambda body => .lambda (body.substPrograms env.lift)
  | .apply f a => .apply (f.substPrograms env) (a.substPrograms env)
  | .cut body arg => .cut (body.substPrograms env.lift) (arg.substPrograms env)
  | .pair l r => .pair (l.substPrograms env) (r.substPrograms env)
  | .first value => .first (value.substPrograms env)
  | .second value => .second (value.substPrograms env)
  | .eliminate input zero step =>
    .eliminate (input.substPrograms env) (zero.substPrograms env) (step.substPrograms env)
  | .pathAt line lower upper position =>
    .pathAt (line.substPrograms (env.reindex CubeSub.weaken))
      (lower.substPrograms env) (upper.substPrograms env) position
  | .system rows => .system (rows.substPrograms env)

def Rows.substPrograms (env : ProgramEnvironment Γ Δ d) : Rows Γ d A → Rows Δ d A
  | .nil => .nil
  | .cons face body rest => .cons face (body.substPrograms env) (rest.substPrograms env)

end

mutual

theorem Expression.readback_substPrograms : (term : Expression Γ d A) →
    (env : ProgramEnvironment Γ Δ d) → (sub : CubeSub d e) →
    (term.substPrograms env).readback.read sub = (term.readback.read sub).subst (env.read sub)
  | .leaf p, env, sub => p.read_substPrograms env sub
  | .lambda body, env, sub => by
    simp only [Expression.substPrograms, Expression.readback, Program.read_lam, Term.subst,
      body.readback_substPrograms env.lift sub, ProgramEnvironment.lift_read]
  | .apply f a, env, sub => by
    simp only [Expression.substPrograms, Expression.readback, Program.read_app, Term.subst,
      f.readback_substPrograms env sub, a.readback_substPrograms env sub]
  | .cut body arg, env, sub => by
    simp only [Expression.substPrograms, Expression.readback, Program.read_cut,
      body.readback_substPrograms env.lift sub, arg.readback_substPrograms env sub,
      ProgramEnvironment.lift_read, beta_subst]
  | .pair l r, env, sub => by
    simp only [Expression.substPrograms, Expression.readback, Program.read_pair, Term.subst,
      l.readback_substPrograms env sub, r.readback_substPrograms env sub]
  | .first value, env, sub => by
    simp only [Expression.substPrograms, Expression.readback, Program.read_first, Term.subst,
      value.readback_substPrograms env sub]
  | .second value, env, sub => by
    simp only [Expression.substPrograms, Expression.readback, Program.read_second, Term.subst,
      value.readback_substPrograms env sub]
  | .eliminate input zero step, env, sub => by
    simp only [Expression.substPrograms, Expression.readback, Program.read_eliminate, Term.subst,
      input.readback_substPrograms env sub, zero.readback_substPrograms env sub, step.readback_substPrograms env sub]
  | .pathAt line _ _ position, env, sub => by
    simp only [Expression.substPrograms, Expression.readback, Program.pathBeta, Program.read_reindex_exact,
      line.readback_substPrograms (env.reindex CubeSub.weaken), ProgramEnvironment.read_reindex]
    rw [← Glue.Sections.cube_compose, Glue.Sections.FibreAxes.weaken_specialize, Glue.Sections.cube_left_identity]
  | .system rows, env, sub => System.assemble_subst env (rows.readbacks_substPrograms env) sub

private theorem Rows.readbacks_substPrograms : (rows : Rows Γ d A) → (env : ProgramEnvironment Γ Δ d) →
    Corresponds (SubstitutedRow env) rows.readbacks (rows.substPrograms env).readbacks
  | .nil, _ => .nil
  | .cons _ body rest, env => .cons ⟨rfl, body.readback_substPrograms env⟩ (rest.readbacks_substPrograms env)

end

mutual

theorem Expression.valid_substPrograms : (term : Expression Γ d A) → (mask : Dimension d) →
    (env : ProgramEnvironment Γ Δ d) → term.Valid mask → (term.substPrograms env).Valid mask
  | .leaf _, _, _, _ => True.intro
  | .lambda body, mask, env, ready => body.valid_substPrograms mask env.lift ready
  | .apply f a, mask, env, ready =>
    ⟨f.valid_substPrograms mask env ready.1, a.valid_substPrograms mask env ready.2⟩
  | .cut body arg, mask, env, ready =>
    ⟨body.valid_substPrograms mask env.lift ready.1, arg.valid_substPrograms mask env ready.2⟩
  | .pair l r, mask, env, ready =>
    ⟨l.valid_substPrograms mask env ready.1, r.valid_substPrograms mask env ready.2⟩
  | .first value, mask, env, ready => value.valid_substPrograms mask env ready
  | .second value, mask, env, ready => value.valid_substPrograms mask env ready
  | .eliminate input zero step, mask, env, ready =>
    ⟨input.valid_substPrograms mask env ready.1, zero.valid_substPrograms mask env ready.2.1,
      step.valid_substPrograms mask env ready.2.2⟩
  | .pathAt line lower upper position, mask, env, ready => by
    refine ⟨line.valid_substPrograms (mask.subst CubeSub.weaken) (env.reindex CubeSub.weaken) ready.1,
      lower.valid_substPrograms mask env ready.2.1, upper.valid_substPrograms mask env ready.2.2.1, ?_⟩
    have atSide (side : Bool) (endpoint : Expression Γ d A)
        (agrees : Agreement mask (line.readback.reindex (CubeSub.close side)) endpoint.readback) :
        Agreement mask ((line.substPrograms (env.reindex CubeSub.weaken)).readback.reindex (CubeSub.close side))
          (endpoint.substPrograms env).readback := by
      intro e sub inMask
      have same := agrees sub inMask
      rw [Program.read_reindex_exact] at same
      rw [Program.read_reindex_exact, line.readback_substPrograms, endpoint.readback_substPrograms,
        ProgramEnvironment.read_reindex, ← Glue.Sections.cube_compose, Glue.Sections.weaken_close,
        Glue.Sections.cube_left_identity]
      exact .subst _ same
    exact ⟨atSide false lower ready.2.2.2.1, atSide true upper ready.2.2.2.2⟩
  | .system rows, mask, env, ready =>
    ⟨rows.valid_substPrograms mask env ready.1,
      System.valid_subst mask env (rows.readbacks_substPrograms env) ready.2⟩

theorem Rows.valid_substPrograms : (rows : Rows Γ d A) → (mask : Dimension d) →
    (env : ProgramEnvironment Γ Δ d) → rows.Valid mask → (rows.substPrograms env).Valid mask
  | .nil, _, _, _ => True.intro
  | .cons guard body rest, mask, env, ready =>
    ⟨body.valid_substPrograms (.meet mask guard) env ready.1, rest.valid_substPrograms mask env ready.2⟩

end

namespace Expression

/-- An accepted masked term stays accepted after substituting arbitrary
guarded ordinary values, with an exact equation at every cube. -/
theorem compile_substPrograms (term : Expression Γ d A) (mask : Dimension d)
    (env : ProgramEnvironment Γ Δ d) (ready : term.Valid mask) :
    ∃ code, (term.substPrograms env).compile mask = some code ∧
      ∀ {e} (sub : CubeSub d e), code.read sub = (term.readback.read sub).subst (env.read sub) :=
  ⟨_, (term.substPrograms env).compile_result mask (term.valid_substPrograms mask env ready),
    term.readback_substPrograms env⟩

end Expression

namespace Examples

private def numeral (n : Nat) : Expression [] d .nat :=
  .leaf (.pure ((Term.zero : Term [] d .nat).addOffset n))

private def atZero : Dimension 1 := .literal 0 false
private def atOne : Dimension 1 := .literal 0 true
private def boundary : Dimension 1 := .join atZero atOne

private def localPath : Expression [] 1 .nat :=
  .pathAt (.system (.cons (atOne.subst CubeSub.weaken) (numeral 2) .nil))
    (numeral 2) (numeral 2) .top

private def rows : Rows [] 1 .nat :=
  .cons atOne localPath (.cons atZero (numeral 3) .nil)

private def sectionTerm : Expression [] 1 .nat := .system rows

private def point (value : Dimension 0) : CubeSub 1 0 := fun _ => value

#guard !localPath.check .top
#guard localPath.check atOne
#guard sectionTerm.check boundary
#guard !sectionTerm.check .top
#guard !(Expression.system (.cons atOne (numeral 3) rows)).check boundary

#guard checkConversionWithEta (sectionTerm.readback.read (point .bottom)) (Term.zero.addOffset 3)
#guard checkConversionWithEta (sectionTerm.readback.read (point .top)) (Term.zero.addOffset 2)

end Examples
end NatCubical.HigherRecursion.Guarded.MaskedPath

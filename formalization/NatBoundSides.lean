import CCHMGeometry

namespace NatCubical
namespace BoundSides

/-- Dimension names are indices into the declared outer dimension context. -/
abbrev Profile (dimensions : Nat) := List (Fin dimensions × Bool)

inductive Image (dimensions : Nat) where
  | name (index : Fin dimensions)
  | endpoint (value : Bool)
  deriving DecidableEq

abbrev Sub (source target : Nat) := Fin source → Image target

def Image.raise : Image d → Image (d+1)
  | .name k => .name k.succ
  | .endpoint e => .endpoint e

def Image.apply (after : Sub d e) : Image d → Image e
  | .name k => after k
  | .endpoint i => .endpoint i

def Sub.thenDo (first : Sub d e) (next : Sub e f) : Sub d f :=
  fun k => (first k).apply next

/-- The newly bound composition dimension is 0. Only the old outer names
    are substituted, and their new names are shifted under the binder. -/
def Sub.lift (sub : Sub d e) : Sub (d+1) (e+1) :=
  Fin.cases (.name 0) (fun k => (sub k).raise)

def Sub.close (value : Bool) : Sub (d+1) d :=
  Fin.cases (.endpoint value) Image.name

theorem Sub.lift_compose (first : Sub d e) (next : Sub e f) :
    first.lift.thenDo next.lift = (first.thenDo next).lift := by
  funext k
  refine Fin.cases ?_ (fun old => ?_) k
  · simp [Sub.thenDo, Sub.lift, Image.apply]
  · simp [Sub.thenDo, Sub.lift]
    cases first old <;> simp [Image.apply, Image.raise, Sub.lift]

theorem Sub.lift_close (sub : Sub d e) (value : Bool) :
    sub.lift.thenDo (Sub.close value) = (Sub.close value).thenDo sub := by
  funext k
  refine Fin.cases ?_ (fun old => ?_) k
  · simp [Sub.thenDo, Sub.lift, Sub.close, Image.apply]
  · simp [Sub.thenDo, Sub.lift, Sub.close, Image.apply]
    cases sub old <;> simp [Image.raise]

/-- The pullback of a conjunction is absent when a fixed endpoint makes
    that conjunction empty. -/
def pull (sub : Sub d e) : Profile d → Option (Profile e)
  | [] => some []
  | (name, value) :: rest =>
    match sub name with
    | .endpoint i => if i = value then pull sub rest else none
    | .name renamed => (pull sub rest).map (fun p => (renamed, value) :: p)

theorem pull_compose (first : Sub d e) (next : Sub e f) (face : Profile d) :
    (pull first face).bind (pull next) = pull (first.thenDo next) face := by
  induction face with
  | nil => rfl
  | cons literal rest ih =>
    rcases literal with ⟨k, value⟩
    cases field : first k with
    | endpoint i =>
      by_cases accepted : i = value <;> simp [pull, Sub.thenDo, field, Image.apply, accepted, ih]
    | name new =>
      cases tail : pull first rest <;> cases atNext : next new with
      | endpoint => simp [pull, Sub.thenDo, field, atNext, Image.apply, tail, ← ih]
      | name => simp [pull, Sub.thenDo, field, atNext, Image.apply, tail, ← ih]

theorem pull_append (sub : Sub d e) (left right : Profile d) :
    pull sub (left ++ right) = (do
      let a ← pull sub left
      let b ← pull sub right
      pure (a ++ b)) := by
  induction left with
  | nil => simp [pull]
  | cons literal tail ih =>
    rcases literal with ⟨index, expected⟩
    cases hit : sub index with
    | name actual =>
      cases lt : pull sub tail <;> cases rt : pull sub right <;>
        simp [pull, hit, ih, lt, rt]
    | endpoint actual =>
      by_cases accepts : actual = expected <;> simp [pull, hit, accepts, ih]

mutual
  /-- Natural-number syntax. An inner side can contain any expression of
      the same language, with one additional dimension name. -/
  inductive Expr (variables : Nat) : Nat → Type
    | zero : Expr variables dimensions
    | var (index : Fin variables) : Expr variables dimensions
    | succ : Expr variables dimensions → Expr variables dimensions
    | pred : Expr variables dimensions → Expr variables dimensions
    | box : Expr variables dimensions → System variables dimensions → Expr variables dimensions

  inductive System (variables : Nat) : Nat → Type
    | empty : System variables dimensions
    | cons : Profile dimensions → Expr variables (dimensions+1) → System variables dimensions →
        System variables dimensions
end

mutual
  def substitute (sub : Sub d e) : Expr v d → Expr v e
    | .zero => .zero
    | .var index => .var index
    | .succ t => .succ (substitute sub t)
    | .pred t => .pred (substitute sub t)
    | .box cap side => .box (substitute sub cap) (substituteSide sub side)

  def substituteSide (sub : Sub d e) : System v d → System v e
    | .empty => .empty
    | .cons face line tail =>
      let remaining := substituteSide sub tail
      match pull sub face with
      | none => remaining
      | some p => .cons p (substitute sub.lift line) remaining
end

theorem substitute_compose (t : Expr v d) (first : Sub d e) (next : Sub e f) :
    substitute next (substitute first t) = substitute (first.thenDo next) t := by
  refine Expr.rec
    (motive_1 := fun d t => ∀ {e f} (first : Sub d e) (next : Sub e f),
      substitute next (substitute first t) = substitute (first.thenDo next) t)
    (motive_2 := fun d side => ∀ {e f} (first : Sub d e) (next : Sub e f),
      substituteSide next (substituteSide first side) = substituteSide (first.thenDo next) side)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ t first next
  · intros; rfl
  · intros; rfl
  · intro _ _ ih _ _ first next
    simp only [substitute, ih first next]
  · intro _ _ ih _ _ first next
    simp only [substitute, ih first next]
  · intro _ cap side capIH sideIH e f first next
    simp only [substitute, capIH first next, sideIH first next]
  · intros; rfl
  · intro _ face line tail lineIH tailIH _ _ first next
    have faceEq := pull_compose first next face
    cases firstHit : pull first face with
    | none =>
      have absent : pull (first.thenDo next) face = none := by simpa [firstHit] using faceEq.symm
      simp only [substituteSide, firstHit, absent, tailIH first next]
    | some middle =>
      have imageEq : pull (first.thenDo next) face = pull next middle := by
        simpa [firstHit] using faceEq.symm
      simp only [substituteSide, firstHit, imageEq]
      cases pull next middle with
      | none => exact tailIH first next
      | some finalFace =>
        rw [lineIH first.lift next.lift, Sub.lift_compose, tailIH first next]

def closeAt (value : Bool) (line : Expr v (d+1)) : Expr v d :=
  substitute (Sub.close value) line

/-- Endpoint evaluation commutes with substitution in the outer context.
    In particular a closure does not change a deeper bound name. -/
theorem closeAt_lift (sub : Sub d e) (value : Bool) (line : Expr v (d+1)) :
    closeAt value (substitute sub.lift line) = substitute sub (closeAt value line) := by
  simp only [closeAt, substitute_compose, Sub.lift_close]

def liftProfile (profile : Profile d) : Profile (d+1) :=
  profile.map (fun l => (l.1.succ, l.2))

theorem pull_liftProfile (sub : Sub d e) (profile : Profile d) :
    pull sub.lift (liftProfile profile) = (pull sub profile).map liftProfile := by
  induction profile with
  | nil => rfl
  | cons literal rest ih =>
    rcases literal with ⟨index, expected⟩
    simp only [liftProfile] at ih
    cases l : sub index with
    | name renamed =>
      simp [pull, liftProfile, Sub.lift, l, Image.raise, ih, Option.map_map, Function.comp_def]
    | endpoint actual =>
      by_cases agrees : actual = expected <;>
        simp [pull, liftProfile, Sub.lift, l, Image.raise, agrees, ih]

def Covers (outer face : Profile d) : Prop := ∀ literal ∈ face, literal ∈ outer

theorem covers_empty (outer : Profile d) : Covers outer [] := by simp [Covers]

theorem Covers.lift {outer inner : Profile d} (covers : Covers outer inner) :
    Covers (liftProfile outer) (liftProfile inner) := by
  intro literal member
  obtain ⟨old, inInner, rfl⟩ := List.mem_map.mp member
  exact List.mem_map.mpr ⟨old, covers old inInner, rfl⟩

theorem covers_append_left (left right : Profile d) : Covers (left ++ right) left :=
  fun _ member => List.mem_append_left _ member

theorem covers_append_right (left right : Profile d) : Covers (left ++ right) right :=
  fun _ member => List.mem_append_right _ member

theorem Covers.trans {a b c : Profile d} (ab : Covers a b) (bc : Covers b c) : Covers a c :=
  fun literal member => ab literal (bc literal member)

theorem Covers.append {a b c d : Profile dimensions} (ab : Covers a b) (cd : Covers c d) :
    Covers (a ++ c) (b ++ d) := by
  intro literal member
  rcases List.mem_append.mp member with onLeft | onRight
  · exact List.mem_append_left _ (ab literal onLeft)
  · exact List.mem_append_right _ (cd literal onRight)

def System.entries : System v d → List (Profile d × Expr v (d+1))
  | .empty => []
  | .cons face line rest => (face, line) :: rest.entries

private def substituteEntry (sub : Sub d e) (branch : Profile d × Expr v (d+1)) :
    Option (Profile e × Expr v (e+1)) :=
  (pull sub branch.1).map (fun p => (p, substitute sub.lift branch.2))

theorem substituteSide_entries (side : System v d) (sub : Sub d e) :
    (substituteSide sub side).entries = side.entries.filterMap (substituteEntry sub) := by
  refine System.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun d s => ∀ {e} (sub : Sub d e),
      (substituteSide sub s).entries = s.entries.filterMap (substituteEntry sub))
    trivial (fun _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ _ _ _ => trivial) ?_ ?_ side sub
  · intros; rfl
  · intro _ face _ _ _ ih _ next
    cases hit : pull next face <;>
      simp [substituteSide, System.entries, substituteEntry, hit, ih next]

theorem substituteSide_origin {side : System v d} {sub : Sub d e}
    {branch : Profile e × Expr v (e+1)} (member : branch ∈ (substituteSide sub side).entries) :
    ∃ old ∈ side.entries, pull sub old.1 = some branch.1 ∧
      substitute sub.lift old.2 = branch.2 := by
  rw [substituteSide_entries] at member
  obtain ⟨old, oldMember, data⟩ := List.mem_filterMap.mp member
  cases hit : pull sub old.1 with
  | none => simp [substituteEntry, hit] at data
  | some profile =>
    have eq : (profile, substitute sub.lift old.2) = branch :=
      Option.some.inj (by simpa [substituteEntry, hit] using data)
    exact ⟨old, oldMember, hit.trans (congrArg (Option.some ∘ Prod.fst) eq), congrArg Prod.snd eq⟩

def System.full : System v d → Option (Expr v (d+1))
  | .empty => none
  | .cons face line rest => if face.isEmpty then some line else rest.full

theorem System.full_member {side : System v d} {line : Expr v (d+1)}
    (found : side.full = some line) : ([], line) ∈ side.entries := by
  refine System.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun d s => ∀ {line : Expr v (d+1)}, s.full = some line → ([], line) ∈ s.entries)
    trivial (fun _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ _ _ _ => trivial) ?_ ?_ side found
  · intro _ _ impossible
    simp [System.full] at impossible
  · intro _ face self rest _ restIH line found
    cases face with
    | nil =>
      have equal : self = line := Option.some.inj found
      subst line
      exact List.mem_cons_self
    | cons k ks =>
      exact List.mem_cons_of_mem _ (restIH (by simpa [System.full] using found))

mutual
  def Expr.nodes : Expr v d → Nat
    | .zero | .var _ => 1
    | .succ body | .pred body => body.nodes + 1
    | .box cap side => cap.nodes + side.nodes + 1

  def System.nodes : System v d → Nat
    | .empty => 0
    | .cons _ line tail => line.nodes + tail.nodes + 1
end

theorem System.nodes_of_member {side : System v d}
    {face : Profile d} {line : Expr v (d+1)} (member : (face, line) ∈ side.entries) :
    line.nodes < side.nodes := by
  refine System.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun d s => ∀ {face : Profile d} {line : Expr v (d+1)},
      (face, line) ∈ s.entries → line.nodes < s.nodes)
    trivial (fun _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ _ _ _ => trivial) ?_ ?_ side member
  · intro _ _ _ impossible
    simp [System.entries] at impossible
  · intro _ outer head tail _ ih face line member
    rcases List.mem_cons.mp member with chosen | next
    · have same := congrArg Prod.snd chosen
      change line = head at same
      change line.nodes < head.nodes + tail.nodes + 1
      rw [same]
      omega
    · have smaller := ih next
      change line.nodes < head.nodes + tail.nodes + 1
      omega

theorem substitute_nodes (t : Expr v d) (sub : Sub d e) :
    (substitute sub t).nodes ≤ t.nodes := by
  refine Expr.rec (motive_1 := fun d t => ∀ {e} (sub : Sub d e), (substitute sub t).nodes ≤ t.nodes)
    (motive_2 := fun d side => ∀ {e} (sub : Sub d e),
      (substituteSide sub side).nodes ≤ side.nodes) ?_ ?_ ?_ ?_ ?_ ?_ ?_ t sub
  · intros; exact Nat.le_refl _
  · intros; exact Nat.le_refl _
  · intro _ _ ih _ s
    simpa only [substitute, Expr.nodes] using Nat.add_le_add_right (ih s) 1
  · intro _ _ ih _ s
    simpa only [substitute, Expr.nodes] using Nat.add_le_add_right (ih s) 1
  · intro _ _ _ capIH sideIH _ s
    simp only [substitute, Expr.nodes]
    exact Nat.add_le_add_right (Nat.add_le_add (capIH s) (sideIH s)) 1
  · intros; exact Nat.le_refl _
  · intro _ face line tail lineIH tailIH _ s
    cases hit : pull s face with
    | none =>
      simp only [substituteSide, hit, System.nodes]
      have small := tailIH s
      omega
    | some p =>
      simp only [substituteSide, hit, System.nodes]
      exact Nat.add_le_add_right (Nat.add_le_add (lineIH s.lift) (tailIH s)) 1

def System.mapLines (operation : Expr v (d+1) → Expr v (d+1)) :
    System v d → System v d
  | .empty => .empty
  | .cons face line tail => .cons face (operation line) (tail.mapLines operation)

theorem System.map_entries (side : System v d) (operation : Expr v (d+1) → Expr v (d+1)) :
    (side.mapLines operation).entries = side.entries.map (fun branch => (branch.1, operation branch.2)) := by
  refine System.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun d s => ∀ operation : Expr v (d+1) → Expr v (d+1),
      (s.mapLines operation).entries = s.entries.map (fun b => (b.1, operation b.2)))
    trivial (fun _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ _ _ _ => trivial) ?_ ?_ side operation
  · intros; rfl
  · intro _ _ _ tail _ ih op
    simp only [System.mapLines, System.entries, ih op, List.map_cons]

def System.mapWithMem (side : System v d)
    (operation : ∀ branch ∈ side.entries, Expr v (d+1)) : System v d :=
  match side with
  | .empty => .empty
  | .cons face line tail =>
    .cons face (operation (face, line) List.mem_cons_self)
      (tail.mapWithMem (fun branch inTail => operation branch (List.mem_cons_of_mem _ inTail)))

theorem System.mapWithMem_eq_mapLines (side : System v d)
    (operation : Expr v (d+1) → Expr v (d+1)) :
    side.mapWithMem (fun branch _ => operation branch.2) = side.mapLines operation := by
  refine System.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun d s => ∀ op : Expr v (d+1) → Expr v (d+1),
      s.mapWithMem (fun branch _ => op branch.2) = s.mapLines op)
    trivial (fun _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ _ _ _ => trivial) ?_ ?_ side operation
  · intros; rfl
  · intro _ _ _ _ _ ih op
    simp only [System.mapWithMem, System.mapLines, ih op]

theorem System.full_mapLines (side : System v d) (operation : Expr v (d+1) → Expr v (d+1)) :
    (side.mapLines operation).full = side.full.map operation := by
  refine System.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun d side => ∀ op : Expr v (d+1) → Expr v (d+1),
      (side.mapLines op).full = side.full.map op)
    trivial (fun _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ _ _ _ => trivial) ?_ ?_ side operation
  · intros; rfl
  · intro _ face _ _ _ ih op
    by_cases h : face.isEmpty = true <;> simp [System.mapLines, System.full, h, ih op]

def System.predecessors : System v d → Option (System v d)
  | .empty => some .empty
  | .cons face (.succ line) tail => tail.predecessors.map (.cons face line)
  | .cons _ _ _ => none

theorem System.predecessors_sound {side before : System v d}
    (found : side.predecessors = some before) : side = before.mapLines Expr.succ := by
  refine System.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun d s => ∀ {before : System v d},
      s.predecessors = some before → s = before.mapLines Expr.succ)
    trivial (fun _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ _ _ _ => trivial) ?_ ?_ side found
  · intro _ before tested
    cases tested
    rfl
  · intro _ face line tail _ ih before tested
    cases line
    case succ body =>
      cases prior : tail.predecessors with
      | none => simp [System.predecessors, prior] at tested
      | some past =>
        have shape : .cons face body past = before := by
          simpa only [System.predecessors, prior, Option.map_some, Option.some.injEq] using tested
        subst before
        simp only [System.mapLines, ← ih prior]
    all_goals simp [System.predecessors] at tested

private def isZero : Expr v d → Bool
  | .zero => true
  | _ => false

def System.allZero (side : System v d) : Bool :=
  side.entries.all (fun b => isZero b.2)

theorem System.allZero_iff (side : System v d) :
    side.allZero = true ↔ ∀ branch ∈ side.entries, branch.2 = .zero := by
  simp only [System.allZero, List.all_eq_true]
  have same (term : Expr v (d+1)) : isZero term = true ↔ term = .zero := by
    cases term <;> simp [isZero]
  simp only [same]

def signed (profile : Profile d) : CCHMGeometry.Clause :=
  profile.map (fun l => (l.1.val, l.2))

/-- A corresponding row of a side system with a specified exterior chart. -/
structure RowMatch (side : System v d) (profile : Profile d) where
  line : Expr v (d+1)
  member : (profile, line) ∈ side.entries

/-- A side row whose exterior face contains the required chart. -/
structure CoveredRow (side : System v d) (profile : Profile d) where
  face : Profile d
  line : Expr v (d+1)
  member : (face, line) ∈ side.entries
  covers : Covers profile face

def RowMatch.covered {side : System v d} {profile : Profile d} (matchRow : RowMatch side profile) :
    CoveredRow side profile :=
  ⟨profile, matchRow.line, matchRow.member, fun _ member => member⟩

/- Certificates attach proofs to each entire open side, its actual closed
   endpoints, its lower equation in its chart, and all overlaps. In this
   presentation each line and each endpoint also has a global typing
   proof. Equations may use a smaller chart than that typing context. -/
mutual
  inductive Typed {v : Nat} : {d : Nat} → Expr v d → Prop
    | zero : Typed (.zero : Expr v d)
    | var (name : Fin v) : Typed (.var name : Expr v d)
    | succ : Typed t → Typed (.succ t)
    | pred : Typed t → Typed (.pred t)
    | box {cap : Expr v d} {side : System v d} :
        Typed cap →
        (∀ b ∈ side.entries, Typed b.2) →
        (∀ b ∈ side.entries, Typed (closeAt false b.2)) →
        (∀ b ∈ side.entries, Typed (closeAt true b.2)) →
        (∀ b ∈ side.entries, Eqn b.1 cap (closeAt false b.2)) →
        (∀ b ∈ side.entries, ∀ a ∈ side.entries, Eqn (liftProfile (b.1 ++ a.1)) b.2 a.2) →
        Typed (.box cap side)

  inductive Eqn {v : Nat} : {d : Nat} → Profile d → Expr v d → Expr v d → Prop
    | refl : Typed t → Eqn profile t t
    | symm : Eqn profile a b → Eqn profile b a
    | trans : Eqn profile a b → Eqn profile b c → Eqn profile a c
    | restrict : Covers outer inner → Eqn inner a b → Eqn outer a b
    | empty : ¬CCHMGeometry.Consistent (signed profile) → Typed a → Typed b → Eqn profile a b
    | succ : Eqn profile a b → Eqn profile (.succ a) (.succ b)
    | pred : Eqn profile a b → Eqn profile (.pred a) (.pred b)
    | predZero {profile : Profile d} : Eqn profile (.pred (.zero : Expr v d)) .zero
    | predSucc : Typed t → Eqn profile (.pred (.succ t)) t
    | boxCap :
        Typed (.box a side) → Typed (.box b side) → Eqn profile a b →
        Eqn profile (.box a side) (.box b side)
    | full :
        Typed (.box cap side) → branch ∈ side.entries → Covers profile branch.1 →
        Eqn profile (.box cap side) (closeAt true branch.2)
    | zero :
        Typed (.box .zero side) → (∀ branch ∈ side.entries, branch.2 = .zero) →
        Eqn profile (.box .zero side) .zero
    | successor :
        Typed (.box (.succ cap) (side.mapLines Expr.succ)) → Typed (.box cap side) →
        Eqn profile (.box (.succ cap) (side.mapLines Expr.succ)) (.succ (.box cap side))
    | substitution (sub : Sub d e) :
        Eqn profile a b → pull sub profile = some restricted →
        Typed (substitute sub a) → Typed (substitute sub b) →
        Eqn restricted (substitute sub a) (substitute sub b)
    /-- On the current chart, each nonempty row is covered by a row of the
        other system in both directions. The caps agree on the current chart,
        and the whole open lines agree on the originating restricted row. -/
    | boxRows {leftCap rightCap : Expr v d} {left right : System v d} {profile : Profile d} :
        Typed (.box leftCap left) → Typed (.box rightCap right) → Eqn profile leftCap rightCap →
        (forward : ∀ branch ∈ left.entries,
          CCHMGeometry.Consistent (signed (profile ++ branch.1)) →
            CoveredRow right (profile ++ branch.1)) →
        (backward : ∀ branch ∈ right.entries,
          CCHMGeometry.Consistent (signed (profile ++ branch.1)) →
            CoveredRow left (profile ++ branch.1)) →
        (∀ branch (member : branch ∈ left.entries)
          (valid : CCHMGeometry.Consistent (signed (profile ++ branch.1))),
          Eqn (liftProfile (profile ++ branch.1)) branch.2 (forward branch member valid).line) →
        (∀ branch (member : branch ∈ right.entries)
          (valid : CCHMGeometry.Consistent (signed (profile ++ branch.1))),
          Eqn (liftProfile (profile ++ branch.1)) (backward branch member valid).line branch.2) →
        Eqn profile (.box leftCap left) (.box rightCap right)
end

theorem Typed.unSucc {t : Expr v d} (typed : Typed (.succ t)) : Typed t := by
  cases typed; assumption

theorem Typed.cap {cap : Expr v d} {side : System v d} (typed : Typed (.box cap side)) :
    Typed cap := by
  cases typed; assumption

theorem Typed.upper {cap : Expr v d} {side : System v d} (typed : Typed (.box cap side))
    (branch : Profile d × Expr v (d+1)) (member : branch ∈ side.entries) :
    Typed (closeAt true branch.2) := by
  cases typed with
  | box _ _ _ upper _ _ => exact upper branch member

theorem Eqn.typed {a b : Expr v d} {profile : Profile d} (eq : Eqn profile a b) : Typed a ∧ Typed b := by
  refine Eqn.rec (motive_1 := fun {_} _ _ => True)
    (motive_2 := fun {_} _ a b _ => Typed a ∧ Typed b)
    trivial (fun _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ eq
  · exact fun typed _ => ⟨typed, typed⟩
  · exact fun _ ih => ⟨ih.right, ih.left⟩
  · exact fun _ _ left right => ⟨left.left, right.right⟩
  · exact fun _ _ ih => ih
  · exact fun _ a b _ _ => ⟨a, b⟩
  · exact fun _ ih => ⟨.succ ih.left, .succ ih.right⟩
  · exact fun _ ih => ⟨.pred ih.left, .pred ih.right⟩
  · exact ⟨.pred .zero, .zero⟩
  · exact fun typed _ => ⟨.pred (.succ typed), typed⟩
  · exact fun a b _ _ _ _ => ⟨a, b⟩
  · exact fun typed member _ _ => ⟨typed, typed.upper _ member⟩
  · exact fun typed _ _ => ⟨typed, .zero⟩
  · exact fun typed before _ _ => ⟨typed, .succ before⟩
  · exact fun _ _ _ left right _ _ _ => ⟨left, right⟩
  · intros
    exact ⟨by assumption, by assumption⟩

theorem Eqn.boxScopedRows_of_matches {leftCap rightCap : Expr v d}
    {left right : System v d} {profile : Profile d}
    (leftTyped : Typed (.box leftCap left)) (rightTyped : Typed (.box rightCap right))
    (caps : Eqn profile leftCap rightCap)
    (forward : ∀ branch ∈ left.entries, CCHMGeometry.Consistent (signed (profile ++ branch.1)) →
      ∃ row : CoveredRow right (profile ++ branch.1),
        Eqn (liftProfile (profile ++ branch.1)) branch.2 row.line)
    (backward : ∀ branch ∈ right.entries, CCHMGeometry.Consistent (signed (profile ++ branch.1)) →
      ∃ row : CoveredRow left (profile ++ branch.1),
        Eqn (liftProfile (profile ++ branch.1)) row.line branch.2) :
    Eqn profile (.box leftCap left) (.box rightCap right) :=
  .boxRows leftTyped rightTyped caps
    (fun branch member valid => Classical.choose (forward branch member valid))
    (fun branch member valid => Classical.choose (backward branch member valid))
    (fun branch member valid => Classical.choose_spec (forward branch member valid))
    (fun branch member valid => Classical.choose_spec (backward branch member valid))

theorem Covers.consistent {outer inner : Profile d} (included : Covers outer inner)
    (valid : CCHMGeometry.Consistent (signed outer)) : CCHMGeometry.Consistent (signed inner) := by
  have signedIncluded : ∀ l ∈ signed inner, l ∈ signed outer := by
    intro literal member
    obtain ⟨row, inInner, rfl⟩ := List.mem_map.mp member
    exact List.mem_map.mpr ⟨row, included row inInner, rfl⟩
  exact fun literal here opposite => valid literal (signedIncluded _ here) (signedIncluded _ opposite)

theorem Eqn.boxCoveredRows_of_matches {cap : Expr v d} {left right : System v d} {profile : Profile d}
    (leftTyped : Typed (.box cap left)) (rightTyped : Typed (.box cap right))
    (forward : ∀ branch ∈ left.entries, CCHMGeometry.Consistent (signed branch.1) →
      ∃ row : CoveredRow right branch.1, Eqn (liftProfile branch.1) branch.2 row.line)
    (backward : ∀ branch ∈ right.entries, CCHMGeometry.Consistent (signed branch.1) →
      ∃ row : CoveredRow left branch.1, Eqn (liftProfile branch.1) row.line branch.2) :
    Eqn profile (.box cap left) (.box cap right) := by
  refine .boxScopedRows_of_matches leftTyped rightTyped (.refl leftTyped.cap) ?_ ?_
  · intro branch member valid
    have covered := covers_append_right profile branch.1
    obtain ⟨row, agrees⟩ := forward branch member (covered.consistent valid)
    exact ⟨⟨row.face, row.line, row.member, covered.trans row.covers⟩, agrees.restrict covered.lift⟩
  · intro branch member valid
    have covered := covers_append_right profile branch.1
    obtain ⟨row, agrees⟩ := backward branch member (covered.consistent valid)
    exact ⟨⟨row.face, row.line, row.member, covered.trans row.covers⟩, agrees.restrict covered.lift⟩

theorem Eqn.boxLiveRows_of_matches {cap : Expr v d} {left right : System v d} {profile : Profile d}
    (leftTyped : Typed (.box cap left)) (rightTyped : Typed (.box cap right))
    (forward : ∀ branch ∈ left.entries, CCHMGeometry.Consistent (signed branch.1) →
      ∃ line, (branch.1, line) ∈ right.entries ∧ Eqn (liftProfile branch.1) branch.2 line)
    (backward : ∀ branch ∈ right.entries, CCHMGeometry.Consistent (signed branch.1) →
      ∃ line, (branch.1, line) ∈ left.entries ∧ Eqn (liftProfile branch.1) line branch.2) :
    Eqn profile (.box cap left) (.box cap right) := by
  refine .boxCoveredRows_of_matches leftTyped rightTyped ?_ ?_
  · intro branch member valid
    obtain ⟨line, inRight, agrees⟩ := forward branch member valid
    exact ⟨⟨branch.1, line, inRight, fun _ h => h⟩, agrees⟩
  · intro branch member valid
    obtain ⟨line, inLeft, agrees⟩ := backward branch member valid
    exact ⟨⟨branch.1, line, inLeft, fun _ h => h⟩, agrees⟩

theorem Eqn.boxRows_of_matches {cap : Expr v d} {left right : System v d} {profile : Profile d}
    (leftTyped : Typed (.box cap left)) (rightTyped : Typed (.box cap right))
    (forward : ∀ branch ∈ left.entries, ∃ line, (branch.1, line) ∈ right.entries ∧
      Eqn (liftProfile branch.1) branch.2 line)
    (backward : ∀ branch ∈ right.entries, ∃ line, (branch.1, line) ∈ left.entries ∧
      Eqn (liftProfile branch.1) line branch.2) :
    Eqn profile (.box cap left) (.box cap right) :=
  .boxLiveRows_of_matches leftTyped rightTyped
    (fun branch member _ => forward branch member) (fun branch member _ => backward branch member)

private theorem zipped_self_eq {values : List α} {left right : α}
    (paired : (left, right) ∈ values.zip values) : left = right := by
  induction values with
  | nil => cases paired
  | cons head tail ih =>
    change (left, right) ∈ (head, head) :: tail.zip tail at paired
    rcases List.mem_cons.mp paired with atHead | atTail
    · exact (congrArg Prod.fst atHead).trans (congrArg Prod.snd atHead).symm
    · exact ih atTail

theorem zipped_profile_eq {left right : System v d}
    (profiles : left.entries.map Prod.fst = right.entries.map Prod.fst)
    {row : (Profile d × Expr v (d+1)) × (Profile d × Expr v (d+1))}
    (paired : row ∈ left.entries.zip right.entries) : row.1.1 = row.2.1 := by
  have origins : (row.1.1, row.2.1) ∈
      (left.entries.map Prod.fst).zip (right.entries.map Prod.fst) := by
    rw [List.zip_map]
    exact List.mem_map.mpr ⟨row, paired, rfl⟩
  rw [← profiles] at origins
  exact zipped_self_eq origins

theorem Eqn.boxLines {cap : Expr v d} {left right : System v d} {profile : Profile d}
    (leftTyped : Typed (.box cap left)) (rightTyped : Typed (.box cap right))
    (profiles : left.entries.map Prod.fst = right.entries.map Prod.fst)
    (equals : ∀ pair ∈ left.entries.zip right.entries,
      Eqn (liftProfile pair.1.1) pair.1.2 pair.2.2) :
    Eqn profile (.box cap left) (.box cap right) := by
  have lengths : left.entries.length = right.entries.length := by
    simpa only [List.length_map] using congrArg List.length profiles
  apply boxRows_of_matches leftTyped rightTyped
  · intro branch member
    have inZip : branch ∈ (left.entries.zip right.entries).map Prod.fst := by
      rwa [List.map_fst_zip (Nat.le_of_eq lengths)]
    obtain ⟨⟨leftBranch, rightBranch⟩, paired, leftEq⟩ := List.mem_map.mp inZip
    change leftBranch = branch at leftEq
    subst leftBranch
    have rightIn := (List.of_mem_zip paired).right
    have profileEq := zipped_profile_eq profiles paired
    change branch.1 = rightBranch.1 at profileEq
    refine ⟨rightBranch.2, ?_, equals _ paired⟩
    rw [profileEq]
    exact rightIn
  · intro branch member
    have inZip : branch ∈ (left.entries.zip right.entries).map Prod.snd := by
      rwa [List.map_snd_zip (Nat.le_of_eq lengths.symm)]
    obtain ⟨⟨leftBranch, rightBranch⟩, paired, rightEq⟩ := List.mem_map.mp inZip
    change rightBranch = branch at rightEq
    subst rightBranch
    have leftIn := (List.of_mem_zip paired).left
    have profileEq := zipped_profile_eq profiles paired
    change leftBranch.1 = branch.1 at profileEq
    refine ⟨leftBranch.2, ?_, ?_⟩
    · rw [← profileEq]
      exact leftIn
    · rw [← profileEq]
      exact equals _ paired

theorem Eqn.mapLines {cap : Expr v d} {side : System v d} {profile : Profile d}
    (rewrite : Expr v (d+1) → Expr v (d+1))
    (left : Typed (.box cap side)) (right : Typed (.box cap (side.mapLines rewrite)))
    (equals : ∀ branch ∈ side.entries, Eqn (liftProfile branch.1) branch.2 (rewrite branch.2)) :
    Eqn profile (.box cap side) (.box cap (side.mapLines rewrite)) := by
  refine .boxLines left right ?_ ?_
  · rw [System.map_entries, List.map_map]
    rfl
  · intro pair member
    rw [System.map_entries, List.zip_map_right] at member
    obtain ⟨⟨a, b⟩, inZip, rfl⟩ := List.mem_map.mp member
    have same := zipped_self_eq inZip
    subst b
    exact equals a (List.of_mem_zip inZip).left

theorem Typed.substitute {t : Expr v d} (typed : Typed t) (sub : Sub d e) :
    Typed (BoundSides.substitute sub t) := by
  refine Typed.rec (motive_1 := fun {d} t _ => ∀ {e} (sub : Sub d e),
      Typed (BoundSides.substitute sub t))
    (motive_2 := fun {_} _ _ _ _ => True)
    ?_ ?_ ?_ ?_ ?_
    (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun _ _ => trivial) (fun _ _ => trivial) trivial (fun _ _ => trivial)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ => trivial) (by intros; trivial)
    typed sub
  · intros
    exact .zero
  · intro _ name _ _
    exact .var name
  · intro _ _ _ ih _ next
    exact .succ (ih next)
  · intro _ _ _ ih _ next
    exact .pred (ih next)
  · intro _ _ _ _ _ _ _ lower overlap capIH lineIH lowerIH upperIH _ _ _ next
    refine .box (capIH next) ?_ ?_ ?_ ?_ ?_
    · intro branch member
      obtain ⟨old, inSide, _, lineEq⟩ := substituteSide_origin member
      rw [← lineEq]
      exact lineIH old inSide next.lift
    · intro branch member
      obtain ⟨old, inSide, _, lineEq⟩ := substituteSide_origin member
      rw [← lineEq, closeAt_lift]
      exact lowerIH old inSide next
    · intro branch member
      obtain ⟨old, inSide, _, lineEq⟩ := substituteSide_origin member
      rw [← lineEq, closeAt_lift]
      exact upperIH old inSide next
    · intro branch member
      obtain ⟨old, inSide, hit, lineEq⟩ := substituteSide_origin member
      rw [← lineEq, closeAt_lift]
      exact .substitution next (lower old inSide) hit (capIH next) (lowerIH old inSide next)
    · intro left leftMember right rightMember
      obtain ⟨oldL, inLeft, hitL, lineEqL⟩ := substituteSide_origin leftMember
      obtain ⟨oldR, inRight, hitR, lineEqR⟩ := substituteSide_origin rightMember
      rw [← lineEqL, ← lineEqR]
      have expected : pull next.lift (liftProfile (oldL.1 ++ oldR.1)) =
          some (liftProfile (left.1 ++ right.1)) := by
        rw [pull_liftProfile, pull_append, hitL, hitR]
        rfl
      exact .substitution next.lift (overlap oldL inLeft oldR inRight)
        expected (lineIH oldL inLeft next.lift) (lineIH oldR inRight next.lift)

theorem pull_close_liftProfile (i : Bool) (profile : Profile d) :
    pull (Sub.close i) (liftProfile profile) = some profile := by
  induction profile with
  | nil => rfl
  | cons line rest ih =>
    rcases line with ⟨name, value⟩
    change (pull (Sub.close i) ((name.succ, value) :: liftProfile rest)) =
      some ((name, value) :: rest)
    rw [pull, Sub.close, Fin.cases_succ, ih]
    rfl

theorem Eqn.closeAt (i : Bool) {profile : Profile d} {a b : Expr v (d+1)}
    (eq : Eqn (liftProfile profile) a b) : Eqn profile (BoundSides.closeAt i a) (BoundSides.closeAt i b) :=
  .substitution (Sub.close i) eq (pull_close_liftProfile i profile)
    (eq.typed.left.substitute _) (eq.typed.right.substitute _)

theorem Eqn.succ_injective {a b : Expr v d} {profile : Profile d}
    (eq : Eqn profile (.succ a) (.succ b)) : Eqn profile a b :=
  (Eqn.predSucc eq.typed.left.unSucc).symm.trans
    ((Eqn.pred eq).trans (.predSucc eq.typed.right.unSucc))

theorem Typed.replaceCap {cap next : Expr v d} {side : System v d}
    (typed : Typed (.box cap side)) (capEq : Eqn [] cap next) : Typed (.box next side) := by
  cases typed with
  | box _ lines lowerTyped upperTyped lower overlap =>
    refine .box capEq.typed.right lines lowerTyped upperTyped ?_ overlap
    intro branch member
    exact (capEq.restrict (covers_empty branch.1)).symm.trans (lower branch member)

private theorem covers_open_left (left right : Profile d) :
    Covers (liftProfile (left ++ right)) (liftProfile left) := by
  intro literal member
  simpa only [liftProfile, List.map_append] using List.mem_append_left (liftProfile right) member

private theorem covers_open_right (left right : Profile d) :
    Covers (liftProfile (left ++ right)) (liftProfile right) := by
  intro literal member
  simpa only [liftProfile, List.map_append] using List.mem_append_right (liftProfile left) member

def System.exterior (side : System v d) : CCHMGeometry.Formula :=
  CCHMGeometry.fromClauses (side.entries.map (fun branch => signed branch.1))

private theorem rows_exterior_included {left right : System v d} {chart : Profile d}
    (forward : ∀ branch ∈ left.entries, CCHMGeometry.Consistent (signed (chart ++ branch.1)) →
      CoveredRow right (chart ++ branch.1))
    (profile : CCHMGeometry.Clause) (valid : CCHMGeometry.Consistent profile)
    (hasChart : (CCHMGeometry.clauseFormula (signed chart)).holds profile = true)
    (inside : left.exterior.holds profile = true) :
    right.exterior.holds profile = true := by
  unfold System.exterior CCHMGeometry.Formula.holds at *
  rw [CCHMGeometry.eval_fromClauses] at inside ⊢
  obtain ⟨clause, member, covered⟩ := inside
  obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
  have chartHeld := (CCHMGeometry.eval_clauseFormula _ _).mp hasChart
  have combined : ∀ literal ∈ signed (chart ++ old.1), profile.contains literal = true := by
    intro literal inside
    rw [signed, List.map_append] at inside
    rcases List.mem_append.mp inside with onChart | onRow
    · exact chartHeld literal onChart
    · exact covered literal onRow
  have contained : ∀ literal ∈ signed (chart ++ old.1), literal ∈ profile := by
    simpa using combined
  have consistent : CCHMGeometry.Consistent (signed (chart ++ old.1)) :=
    fun literal here opposite => valid literal (contained literal here) (contained _ opposite)
  let next := forward old oldMember consistent
  refine ⟨signed next.face, List.mem_map.mpr ⟨(next.face, next.line), next.member, rfl⟩, ?_⟩
  intro literal inNext
  obtain ⟨raw, rawInNext, rfl⟩ := List.mem_map.mp inNext
  exact combined _ (List.mem_map.mpr ⟨raw, next.covers raw rawInNext, rfl⟩)

/-- Scoped covering witnesses identify the two exterior faces on the current
    chart, including when an entire row becomes empty after restriction. -/
theorem boxScopedRows_same_exterior {left right : System v d} (chart : Profile d)
    (forward : ∀ branch ∈ left.entries, CCHMGeometry.Consistent (signed (chart ++ branch.1)) →
      CoveredRow right (chart ++ branch.1))
    (backward : ∀ branch ∈ right.entries, CCHMGeometry.Consistent (signed (chart ++ branch.1)) →
      CoveredRow left (chart ++ branch.1)) :
    CCHMGeometry.faceEqual (CCHMGeometry.Formula.meet (CCHMGeometry.clauseFormula (signed chart)) left.exterior)
      (CCHMGeometry.Formula.meet (CCHMGeometry.clauseFormula (signed chart)) right.exterior) = true := by
  apply (CCHMGeometry.faceEqual_iff _ _).mpr
  intro profile valid
  let extent := CCHMGeometry.clauseFormula (signed chart)
  change (extent.holds profile && left.exterior.holds profile) =
    (extent.holds profile && right.exterior.holds profile)
  cases hasChart : extent.holds profile with
  | false => rfl
  | true =>
    simp only [Bool.true_and]
    have toRight := rows_exterior_included forward profile valid hasChart
    have toLeft := rows_exterior_included backward profile valid hasChart
    cases a : left.exterior.holds profile <;> cases b : right.exterior.holds profile <;> simp_all

/-- The matching-row premises of box congruence give the same full side
    extent in the CCHM face lattice. Inconsistent clauses are empty. -/
theorem boxCoveredRows_same_exterior {left right : System v d}
    (forward : ∀ branch ∈ left.entries, CCHMGeometry.Consistent (signed branch.1) → CoveredRow right branch.1)
    (backward : ∀ branch ∈ right.entries, CCHMGeometry.Consistent (signed branch.1) → CoveredRow left branch.1) :
    CCHMGeometry.faceEqual left.exterior right.exterior = true := by
  apply (CCHMGeometry.faceEqual_iff _ _).mpr
  intro profile valid
  have toRight := rows_exterior_included (chart := []) forward profile valid rfl
  have toLeft := rows_exterior_included (chart := []) backward profile valid rfl
  cases a : left.exterior.holds profile <;> cases b : right.exterior.holds profile <;> simp_all

theorem boxLiveRows_same_exterior {left right : System v d}
    (forward : ∀ branch ∈ left.entries, CCHMGeometry.Consistent (signed branch.1) → RowMatch right branch.1)
    (backward : ∀ branch ∈ right.entries, CCHMGeometry.Consistent (signed branch.1) → RowMatch left branch.1) :
    CCHMGeometry.faceEqual left.exterior right.exterior = true :=
  boxCoveredRows_same_exterior (fun branch member valid => (forward branch member valid).covered)
    (fun branch member valid => (backward branch member valid).covered)

theorem boxRows_same_exterior {left right : System v d}
    (forward : ∀ branch ∈ left.entries, RowMatch right branch.1)
    (backward : ∀ branch ∈ right.entries, RowMatch left branch.1) :
    CCHMGeometry.faceEqual left.exterior right.exterior = true :=
  boxLiveRows_same_exterior (fun branch member _ => forward branch member)
    (fun branch member _ => backward branch member)

private theorem matched_cross_overlap {cap : Expr v d} {right : System v d}
    (rightTyped : Typed (.box cap right)) (chart : Profile d)
    (a b : Profile d × Expr v (d+1)) (hb : b ∈ right.entries)
    (matched : CoveredRow right (chart ++ a.1))
    (agrees : Eqn (liftProfile (chart ++ a.1)) a.2 matched.line) :
    Eqn (liftProfile ((chart ++ a.1) ++ b.1)) a.2 b.2 := by
  have included := matched.covers.append (fun _ h => h : Covers b.1 b.1)
  have withinRight : Eqn (liftProfile ((chart ++ a.1) ++ b.1)) matched.line b.2 := by
    cases rightTyped with
    | box _ _ _ _ _ overlap =>
      exact (overlap (matched.face, matched.line) matched.member b hb).restrict included.lift
  exact (agrees.restrict (covers_open_left (chart ++ a.1) b.1)).trans withinRight

/-- A matched row yields agreement with every row of the other system
    on the entire open composition dimension above their intersection. -/
theorem boxRows_cross_overlap {cap : Expr v d} {left right : System v d}
    (rightTyped : Typed (.box cap right))
    (forward : ∀ branch ∈ left.entries, RowMatch right branch.1)
    (agrees : ∀ branch member,
      Eqn (liftProfile branch.1) branch.2 (forward branch member).line)
    (a : Profile d × Expr v (d+1)) (ha : a ∈ left.entries)
    (b : Profile d × Expr v (d+1)) (hb : b ∈ right.entries) :
    Eqn (liftProfile (a.1 ++ b.1)) a.2 b.2 :=
  matched_cross_overlap rightTyped [] a b hb (forward a ha).covered (agrees a ha)

/-- Every cross-overlap is still coherent when empty clauses may be
    unmatched. An overlap contained in an empty clause is itself empty. -/
theorem boxScopedRows_cross_overlap {leftCap rightCap : Expr v d} {left right : System v d}
    (leftTyped : Typed (.box leftCap left)) (rightTyped : Typed (.box rightCap right)) (chart : Profile d)
    (forward : ∀ branch ∈ left.entries, CCHMGeometry.Consistent (signed (chart ++ branch.1)) → CoveredRow right (chart ++ branch.1))
    (agrees : ∀ branch member valid,
      Eqn (liftProfile (chart ++ branch.1)) branch.2 (forward branch member valid).line)
    (a : Profile d × Expr v (d+1)) (ha : a ∈ left.entries)
    (b : Profile d × Expr v (d+1)) (hb : b ∈ right.entries) :
    Eqn (liftProfile ((chart ++ a.1) ++ b.1)) a.2 b.2 := by
  by_cases valid : CCHMGeometry.Consistent (signed (chart ++ a.1))
  · exact matched_cross_overlap rightTyped chart a b hb (forward a ha valid) (agrees a ha valid)
  · apply Eqn.empty
    · intro overlapValid
      apply valid
      have shifted : ∀ l ∈ signed (chart ++ a.1), (l.1 + 1, l.2) ∈ signed (liftProfile ((chart ++ a.1) ++ b.1)) := by
        intro l member
        obtain ⟨row, inLeft, rfl⟩ := List.mem_map.mp member
        exact List.mem_map.mpr ⟨(row.1.succ, row.2),
          List.mem_map.mpr ⟨row, List.mem_append_left _ inLeft, rfl⟩, rfl⟩
      exact fun l member opposite => overlapValid _ (shifted l member) (shifted _ opposite)
    · cases leftTyped with
      | box _ lines _ _ _ _ => exact lines a ha
    · cases rightTyped with
      | box _ lines _ _ _ _ => exact lines b hb

theorem boxCoveredRows_cross_overlap {cap : Expr v d} {left right : System v d}
    (leftTyped : Typed (.box cap left)) (rightTyped : Typed (.box cap right))
    (forward : ∀ branch ∈ left.entries, CCHMGeometry.Consistent (signed branch.1) → CoveredRow right branch.1)
    (agrees : ∀ branch member valid,
      Eqn (liftProfile branch.1) branch.2 (forward branch member valid).line)
    (a : Profile d × Expr v (d+1)) (ha : a ∈ left.entries)
    (b : Profile d × Expr v (d+1)) (hb : b ∈ right.entries) :
    Eqn (liftProfile (a.1 ++ b.1)) a.2 b.2 :=
  boxScopedRows_cross_overlap leftTyped rightTyped [] forward agrees a ha b hb

theorem boxLiveRows_cross_overlap {cap : Expr v d} {left right : System v d}
    (leftTyped : Typed (.box cap left)) (rightTyped : Typed (.box cap right))
    (forward : ∀ branch ∈ left.entries, CCHMGeometry.Consistent (signed branch.1) → RowMatch right branch.1)
    (agrees : ∀ branch member valid,
      Eqn (liftProfile branch.1) branch.2 (forward branch member valid).line)
    (a : Profile d × Expr v (d+1)) (ha : a ∈ left.entries)
    (b : Profile d × Expr v (d+1)) (hb : b ∈ right.entries) :
    Eqn (liftProfile (a.1 ++ b.1)) a.2 b.2 :=
  boxCoveredRows_cross_overlap leftTyped rightTyped
    (fun branch member valid => (forward branch member valid).covered) agrees a ha b hb

/-- Changing whole open lines preserves both closed endpoint formations,
    the cap equation on each branch and the equations on its overlaps. -/
theorem Typed.replaceLines {cap : Expr v d} {side : System v d}
    (typed : Typed (.box cap side)) (operation : Expr v (d+1) → Expr v (d+1))
    (equals : ∀ branch ∈ side.entries, Eqn (liftProfile branch.1) branch.2 (operation branch.2)) :
    Typed (.box cap (side.mapLines operation)) := by
  cases typed with
  | box capTyped oldLines oldLower oldUpper lower overlaps =>
    refine .box capTyped ?_ ?_ ?_ ?_ ?_
    · intro branch member
      rw [System.map_entries] at member
      obtain ⟨origin, oldMember, rfl⟩ := List.mem_map.mp member
      exact (equals origin oldMember).typed.right
    · intro branch member
      rw [System.map_entries] at member
      obtain ⟨origin, oldMember, rfl⟩ := List.mem_map.mp member
      exact ((equals origin oldMember).closeAt false).typed.right
    · intro branch member
      rw [System.map_entries] at member
      obtain ⟨origin, oldMember, rfl⟩ := List.mem_map.mp member
      exact ((equals origin oldMember).closeAt true).typed.right
    · intro branch member
      rw [System.map_entries] at member
      obtain ⟨origin, oldMember, rfl⟩ := List.mem_map.mp member
      exact (lower origin oldMember).trans ((equals origin oldMember).closeAt false)
    · intro a ha b hb
      rw [System.map_entries] at ha hb
      obtain ⟨originA, memberA, rfl⟩ := List.mem_map.mp ha
      obtain ⟨originB, memberB, rfl⟩ := List.mem_map.mp hb
      have aBack := ((equals originA memberA).restrict
        (covers_open_left originA.1 originB.1)).symm
      have bForward := (equals originB memberB).restrict
        (covers_open_right originA.1 originB.1)
      exact aBack.trans ((overlaps originA memberA originB memberB).trans bForward)

private theorem entry_succ {side : System v d} (branch : Profile d × Expr v (d+1))
    (member : branch ∈ side.entries) :
    (branch.1, Expr.succ branch.2) ∈ (side.mapLines Expr.succ).entries := by
  rw [System.map_entries]
  exact List.mem_map.mpr ⟨branch, member, rfl⟩

/-- Recursive successor boxes inherit both endpoint formations, the
    lower equation, and the open-line overlap equations. -/
theorem Typed.predecessorBox {cap : Expr v d} {side : System v d}
    (typed : Typed (.box (.succ cap) (side.mapLines Expr.succ))) : Typed (.box cap side) := by
  cases typed with
  | box capTyped lines lowerTyped upperTyped lower overlap =>
    refine .box capTyped.unSucc ?_ ?_ ?_ ?_ ?_
    · intro branch member
      exact (lines _ (entry_succ branch member)).unSucc
    · intro branch member
      exact (lowerTyped _ (entry_succ branch member)).unSucc
    · intro branch member
      exact (upperTyped _ (entry_succ branch member)).unSucc
    · intro branch member
      exact (lower _ (entry_succ branch member)).succ_injective
    · intro branch member other otherMember
      exact (overlap _ (entry_succ branch member) _ (entry_succ other otherMember)).succ_injective

def dispatch (cap : Expr v d) (side : System v d) : Expr v d :=
  match cap with
  | .zero => if side.allZero then .zero else .box cap side
  | .succ previous =>
    match side.predecessors with
    | some earlier => .succ (dispatch previous earlier)
    | none => .box cap side
  | _ => .box cap side
termination_by structural cap

theorem dispatch_sound (cap : Expr v d) (side : System v d)
    (typed : Typed (.box cap side)) (profile : Profile d) :
    Eqn profile (.box cap side) (dispatch cap side) := by
  refine Expr.rec
    (motive_1 := fun d cap => ∀ (side : System v d) (typed : Typed (.box cap side)) (profile : Profile d),
      Eqn profile (.box cap side) (dispatch cap side))
    (motive_2 := fun _ _ => True) ?_ ?_ ?_ ?_ ?_ trivial (fun _ _ _ _ _ => trivial)
    cap side typed profile
  · intro d side typed profile
    rw [dispatch.eq_def]
    by_cases allZero : side.allZero = true
    · simpa only [allZero, ite_true] using Eqn.zero (profile := profile) typed
        ((System.allZero_iff side).mp allZero)
    · simpa only [allZero, ite_false, Bool.false_eq_true] using Eqn.refl (profile := profile) typed
  · exact fun _ _ typed _ => .refl typed
  · intro d predecessor ih side typed profile
    rw [dispatch.eq_def]
    cases stripped : side.predecessors with
    | none => exact .refl typed
    | some earlier =>
      have allSucc := System.predecessors_sound stripped
      have original : Typed (.box (.succ predecessor) (earlier.mapLines Expr.succ)) := allSucc ▸ typed
      have before := original.predecessorBox
      exact allSucc.symm ▸
        (Eqn.successor original before).trans (.succ (ih earlier before profile))
  · exact fun _ _ _ typed _ => .refl typed
  · exact fun _ _ _ _ _ typed _ => .refl typed

def applyPred : Expr v d → Expr v d
  | .zero => .zero
  | .succ previous => previous
  | next => .pred next

theorem applyPred_sound (profile : Profile d) {t : Expr v d} (typed : Typed t) :
    Eqn profile (.pred t) (applyPred t) := by
  cases t
  all_goals first | exact .predZero | exact .predSucc typed.unSucc | exact .refl (.pred typed)

/-- Evaluate recursive caps and whole open lines. A full side instead
    selects its actual upper endpoint. An active successor then recurs
    on the smaller predecessor box. -/
def evaluate (t : Expr v d) : Expr v d :=
  match t with
  | .zero => .zero
  | .var n => .var n
  | .succ body => .succ (evaluate body)
  | .pred body => applyPred (evaluate body)
  | .box cap side =>
    match _found : side.full with
    | some line => evaluate (closeAt true line)
    | none =>
      let prepared := side.mapWithMem (fun branch _member => evaluate branch.2)
      dispatch (evaluate cap) prepared
termination_by t.nodes
decreasing_by
  · simp [Expr.nodes]
  · simp [Expr.nodes]
  · have inSide := System.nodes_of_member (System.full_member _found)
    have closed := substitute_nodes line (Sub.close true)
    change (substitute (Sub.close true) line).nodes < cap.nodes + side.nodes + 1
    omega
  · have small := System.nodes_of_member _member
    change branch.2.nodes < cap.nodes + side.nodes + 1
    omega
  · simp only [Expr.nodes]
    omega

theorem evaluate_full (cap : Expr v d) (side : System v d) {line : Expr v (d+1)}
    (found : side.full = some line) :
    evaluate (.box cap side) = evaluate (closeAt true line) := by
  rw [evaluate.eq_def]
  dsimp only
  split
  · rename_i selected equality
    have same := Option.some.inj (equality.symm.trans found)
    subst selected
    rfl
  · rename_i absent
    rw [found] at absent
    cases absent

theorem evaluate_no_full (cap : Expr v d) (side : System v d) (notFull : side.full = none) :
    evaluate (.box cap side) = dispatch (evaluate cap) (side.mapLines evaluate) := by
  rw [evaluate.eq_def]
  dsimp only
  split
  · rename_i _ equality
    rw [notFull] at equality
    cases equality
  · rw [System.mapWithMem_eq_mapLines]

/-- Every completed evaluation of a certified input is equal to it in the
    source rules, at any outer profile. Recursive side closures are used
    directly, so selection does not assume that a line is core syntax. -/
theorem evaluate_sound (t : Expr v d) (typed : Typed t) (profile : Profile d) :
    Eqn profile t (evaluate t) := by
  have proofBySize (size : Nat) : ∀ {d} (t : Expr v d), t.nodes = size → Typed t →
      ∀ profile : Profile d, Eqn profile t (evaluate t) := by
    induction size using Nat.strongRecOn with
    | ind size smaller =>
      intro d term counted evidence scope
      cases term with
      | zero =>
        rw [evaluate.eq_def]
        exact .refl .zero
      | var index =>
        rw [evaluate.eq_def]
        exact .refl (.var index)
      | succ body =>
        have child : body.nodes < size := by rw [← counted]; simp [Expr.nodes]
        rw [evaluate.eq_def]
        exact .succ (smaller _ child body rfl evidence.unSucc scope)
      | pred body =>
        have child : body.nodes < size := by rw [← counted]; simp [Expr.nodes]
        rw [evaluate.eq_def]
        cases evidence with
        | pred bodyTyped =>
          have computed := smaller _ child body rfl bodyTyped scope
          exact (Eqn.pred computed).trans (applyPred_sound _ computed.typed.right)
      | box cap side =>
        cases found : side.full with
        | some line =>
          rw [evaluate_full cap side found]
          have member := System.full_member found
          have inSide := System.nodes_of_member member
          have upper := evidence.upper ([], line) member
          have closed := substitute_nodes line (Sub.close true)
          have child : (closeAt true line).nodes < size := by
            rw [← counted]
            change (substitute (Sub.close true) line).nodes < cap.nodes + side.nodes + 1
            omega
          exact (Eqn.full evidence member (covers_empty scope)).trans
            (smaller _ child _ rfl upper scope)
        | none =>
          rw [evaluate_no_full cap side found]
          have child : cap.nodes < size := by
            rw [← counted]
            simp only [Expr.nodes]
            omega
          have capEq := smaller _ child cap rfl evidence.cap []
          have next := evidence.replaceCap capEq
          have lineEq : ∀ branch ∈ side.entries,
              Eqn (liftProfile branch.1) branch.2 (evaluate branch.2) := by
            intro branch member
            have lineSmall := System.nodes_of_member member
            have less : branch.2.nodes < size := by
              rw [← counted]
              simp only [Expr.nodes]
              omega
            have typedLine : Typed branch.2 := by
              cases evidence with
              | box _ lines _ _ _ _ => exact lines branch member
            exact smaller _ less _ rfl typedLine (liftProfile branch.1)
          have prepared := next.replaceLines evaluate lineEq
          exact (Eqn.boxCap evidence next (capEq.restrict (covers_empty scope))).trans
            ((Eqn.mapLines evaluate next prepared lineEq).trans (dispatch_sound _ _ prepared scope))
  exact proofBySize t.nodes t rfl typed profile

def PredBlocked : Expr v d → Prop
  | .zero | .succ _ => False
  | _ => True

def BoxBlocked (cap : Expr v d) (side : System v d) : Prop :=
  match cap with
  | .zero => side.allZero = false
  | .succ _ => side.predecessors = none
  | _ => True

/-- Normal boxes have no enabled root rule, and their entire open sides
    satisfy the same normal form invariant in the extended context. -/
inductive Normal {v : Nat} : {d : Nat} → Expr v d → Prop
  | zero : Normal (.zero : Expr v d)
  | var (index : Fin v) : Normal (.var index : Expr v d)
  | succ : Normal t → Normal (.succ t)
  | pred : Normal t → PredBlocked t → Normal (.pred t)
  | box {cap : Expr v d} {side : System v d} :
    Normal cap → (∀ branch ∈ side.entries, Normal branch.2) →
      side.full = none → BoxBlocked cap side → Normal (.box cap side)

theorem Normal.unSucc {t : Expr v d} (normal : Normal (.succ t)) : Normal t := by
  cases normal; assumption

theorem applyPred_normal {t : Expr v d} (normal : Normal t) : Normal (applyPred t) := by
  cases t
  all_goals first | exact .zero | exact normal.unSucc | exact .pred normal trivial

theorem dispatch_normal (cap : Expr v d) (side : System v d) (capNormal : Normal cap)
    (sideNormal : ∀ branch ∈ side.entries, Normal branch.2)
    (notFull : side.full = none) : Normal (dispatch cap side) := by
  refine Expr.rec (motive_1 := fun d cap => ∀ (side : System v d), Normal cap →
      (∀ branch ∈ side.entries, Normal branch.2) → side.full = none →
        Normal (dispatch cap side))
    (motive_2 := fun _ _ => True) ?_ ?_ ?_ ?_ ?_ trivial (fun _ _ _ _ _ => trivial)
    cap side capNormal sideNormal notFull
  · intro d side capNormal lineNormal notFull
    rw [dispatch.eq_def]
    cases tested : side.allZero
    · simpa only [tested, Bool.false_eq_true, ite_false] using
        Normal.box capNormal lineNormal notFull tested
    · simpa only [tested, ite_true] using (Normal.zero : Normal (.zero : Expr v d))
  · exact fun _ _ capNormal lines notFull => .box capNormal lines notFull trivial
  · intro _ previous ih side capNormal lines notFull
    rw [dispatch.eq_def]
    cases stripped : side.predecessors with
    | none => exact .box capNormal lines notFull stripped
    | some earlier =>
      have allSucc := System.predecessors_sound stripped
      rw [allSucc, System.full_mapLines] at notFull
      have earlierNotFull : earlier.full = none := by
        cases h : earlier.full with
        | none => rfl
        | some line => simp [h] at notFull
      have earlierLines : ∀ branch ∈ earlier.entries, Normal branch.2 := by
        intro branch member
        rw [allSucc] at lines
        exact (lines _ (entry_succ branch member)).unSucc
      exact .succ (ih earlier capNormal.unSucc earlierLines earlierNotFull)
  · exact fun _ _ _ capNormal lines notFull => .box capNormal lines notFull trivial
  · exact fun _ _ _ _ _ capNormal lines notFull => .box capNormal lines notFull trivial

theorem evaluate_normal (term : Expr v d) : Normal (evaluate term) := by
  have proofBySize (size : Nat) : ∀ {d} (t : Expr v d), t.nodes = size → Normal (evaluate t) := by
    induction size using Nat.strongRecOn with
    | ind size smaller =>
      intro d t counted
      cases t with
      | zero => rw [evaluate.eq_def]; exact .zero
      | var i => rw [evaluate.eq_def]; exact .var i
      | succ body =>
        have child : body.nodes < size := by rw [← counted]; simp [Expr.nodes]
        rw [evaluate.eq_def]
        exact .succ (smaller _ child body rfl)
      | pred body =>
        have child : body.nodes < size := by rw [← counted]; simp [Expr.nodes]
        rw [evaluate.eq_def]
        exact applyPred_normal (smaller _ child body rfl)
      | box cap side =>
        cases found : side.full with
        | some line =>
          rw [evaluate_full _ _ found]
          have inSide := System.nodes_of_member (System.full_member found)
          have closed := substitute_nodes line (Sub.close true)
          have child : (closeAt true line).nodes < size := by
            rw [← counted]
            change (substitute (Sub.close true) line).nodes < cap.nodes + side.nodes + 1
            omega
          exact smaller _ child _ rfl
        | none =>
          rw [evaluate_no_full _ _ found]
          have capSmall : cap.nodes < size := by rw [← counted]; simp only [Expr.nodes]; omega
          apply dispatch_normal _ _ (smaller _ capSmall _ rfl)
          · intro branch member
            rw [System.map_entries] at member
            obtain ⟨old, inSide, rfl⟩ := List.mem_map.mp member
            have lineInSide := System.nodes_of_member inSide
            have child : old.2.nodes < size := by rw [← counted]; simp only [Expr.nodes]; omega
            exact smaller _ child _ rfl
          · rw [System.full_mapLines, found]
            rfl
  exact proofBySize term.nodes term rfl

theorem Typed.singletonBox (face : Profile d) {cap : Expr v d} {line : Expr v (d+1)}
    (capTyped : Typed cap) (lineTyped : Typed line)
    (lowerTyped : Typed (closeAt false line)) (upperTyped : Typed (closeAt true line))
    (lower : Eqn face cap (closeAt false line)) :
    Typed (.box cap (.cons face line .empty)) := by
  refine .box capTyped ?_ ?_ ?_ ?_ ?_
  · intro branch h
    have same : branch = (face, line) := List.mem_singleton.mp h
    subst branch
    exact lineTyped
  · intro branch h
    have same : branch = (face, line) := List.mem_singleton.mp h
    subst branch
    exact lowerTyped
  · intro branch h
    have same : branch = (face, line) := List.mem_singleton.mp h
    subst branch
    exact upperTyped
  · intro branch h
    have same : branch = (face, line) := List.mem_singleton.mp h
    subst branch
    exact lower
  · intro left hl right hr
    have sameLeft : left = (face, line) := List.mem_singleton.mp hl
    have sameRight : right = (face, line) := List.mem_singleton.mp hr
    subst left right
    exact .refl lineTyped

section Examples

private def sampleVar (d : Nat) : Expr 1 d := .var 0

private def movingLine : Expr 1 1 :=
  .box (sampleVar 1) (.cons [(0, true)] (sampleVar 2) .empty)

private theorem moving_line_typing : Typed movingLine :=
  Typed.singletonBox [(0, true)] (.var 0) (.var 0) (.var 0) (.var 0) (.refl (.var 0))

private theorem moving_lower : closeAt false movingLine = .box (sampleVar 0) .empty := rfl

private theorem moving_upper :
    closeAt true movingLine = .box (sampleVar 0) (.cons [] (sampleVar 1) .empty) :=
  rfl

private theorem moving_lower_typing : Typed (closeAt false movingLine) := by
  rw [moving_lower]
  refine .box (.var 0) ?_ ?_ ?_ ?_ ?_ <;> intro _ absent <;> cases absent

private theorem moving_upper_typing : Typed (closeAt true movingLine) := by
  rw [moving_upper]
  exact Typed.singletonBox [] (.var 0) (.var 0) (.var 0) (.var 0) (.refl (.var 0))

private def outerBox : Expr 1 0 :=
  .box (closeAt false movingLine) (.cons [] movingLine .empty)

private theorem typed_outer : Typed outerBox :=
  Typed.singletonBox [] moving_lower_typing moving_line_typing moving_lower_typing
    moving_upper_typing (.refl moving_lower_typing)

-- The actual recursive side closes to a new full box, which is itself
-- evaluated using that box's independently bound composition dimension.
theorem moving_side_computes : evaluate outerBox = sampleVar 0 := by
  change evaluate (.box (closeAt false movingLine) (.cons [] movingLine .empty)) = _
  rw [evaluate_full _ _ (show (System.cons [] movingLine .empty).full = some movingLine from rfl),
      moving_upper]
  rw [evaluate_full _ _ (show (System.cons [] (sampleVar 1) .empty).full = some (sampleVar 1) from rfl),
      evaluate.eq_def]
  rfl

example : Eqn [] outerBox (sampleVar 0) := by
  rw [← moving_side_computes]
  exact evaluate_sound _ typed_outer _

-- Closing the outer name leaves a reference to the inner bound name 0.
example :
    closeAt true (.box (sampleVar 1) (.cons [(0, true)]
      (.box (sampleVar 2) (.cons [(0, false)] (sampleVar 3) .empty)) .empty)) =
      .box (sampleVar 0) (.cons []
        (.box (sampleVar 1) (.cons [(0, false)] (sampleVar 2) .empty)) .empty) :=
  rfl

end Examples

end BoundSides
end NatCubical

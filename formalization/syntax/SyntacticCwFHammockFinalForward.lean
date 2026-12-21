import SyntacticCwFHammockMappingSpaces
import SyntacticCwFHammockWeakInverses

namespace SyntacticCwF.Hammock.Word.FinalForward

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.SimpleFunctions (ReductionPath)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves

universe u v

variable {C : SortCategory.{u,v}} {M : Marking C} {X Y Z : C.Obj}

def lastSign : {X Y : C.Obj} → Word M X Y → Option Direction
  | _, _, .nil _ => none
  | _, _, .cons sign _ tail => (lastSign tail).orElse (fun _ => some sign)

abbrev forwardEdge (f : C.Hom X Y) : Word M X Y := .cons .forward f (.nil Y)

/-- The final forward column has a unique prefix with no trailing
    forward edge. If the column was absent, use the literal identity. -/
structure Frame (M : Marking C) (X Y : C.Obj) where
  tip : C.Obj
  before : Word M X tip
  exit : C.Hom tip Y

namespace Frame

def extend (d : Direction) (f : Edge M d X Y) (r : Frame M Y Z) : Frame M X Z :=
  ⟨r.tip, .cons d f r.before, r.exit⟩

def post (r : Frame M X Y) (f : C.Hom Y Z) : Frame M X Z :=
  ⟨r.tip, r.before, C.thenDo r.exit f⟩

abbrev word (r : Frame M X Y) := r.before.append (forwardEdge r.exit)

end Frame

/-- Read the final forward column of the actual finite word. -/
def read : {X Y : C.Obj} → Word M X Y → Frame M X Y
  | _, _, .nil Y => ⟨Y, .nil Y, C.id Y⟩
  | X, _, .cons d f tail =>
    match tail with
    | .nil Y => match d with
      | .forward => ⟨X, .nil X, f⟩
      | .backward => ⟨Y, .cons .backward f (.nil Y), C.id Y⟩
    | .cons e g tail => (read (.cons e g tail)).extend d f

private theorem lastSign_cons {X Y Z : C.Obj} (d : Direction) (f : Edge M d X Y) (w : Word M Y Z) :
    lastSign (.cons d f w) ≠ none := by
  change (lastSign w).orElse (fun _ => some d) ≠ none
  cases lastSign w <;> simp

private theorem lastSign_prepend {X Y Z V : C.Obj} (d e : Direction) (f : Edge M d X Y) (g : Edge M e Y Z)
    (w : Word M Z V) : lastSign (.cons d f (.cons e g w)) = lastSign (.cons e g w) := by
  change (lastSign (.cons e g w)).orElse (fun _ => some d) = lastSign (.cons e g w)
  cases side : lastSign (.cons e g w) with
  | none => exact False.elim (lastSign_cons e g w side)
  | some side => rfl

private theorem append_forward_last {X Y Z : C.Obj} (w : Word M X Y) (f : C.Hom Y Z) :
    lastSign (w.append (forwardEdge f)) = some .forward := by
  induction w with
  | nil => rfl
  | cons _ _ tail ih => change (lastSign (tail.append (forwardEdge f))).orElse _ = _; rw [ih]; rfl

private theorem word_read_forward {X Y : C.Obj} (w : Word M X Y) (last : lastSign w = some .forward) : (read w).word = w := by
  induction w with
  | nil => cases last
  | cons d f tail ih =>
    cases tail with
    | nil => cases d with
      | forward => rfl
      | backward => cases last
    | cons e g inner =>
      have tailLast := (lastSign_prepend d e f g inner).symm.trans last
      exact congrArg (Word.cons d f) (ih tailLast)

private theorem read_other {X Y : C.Obj} (w : Word M X Y) (last : lastSign w ≠ some .forward) :
    read w = ⟨Y, w, C.id Y⟩ := by
  induction w with
  | nil => rfl
  | cons d f tail ih =>
    cases tail with
    | nil => cases d with
      | forward => exact (last rfl).elim
      | backward => rfl
    | cons e g inner =>
      have tailLast : lastSign (.cons e g inner) ≠ some .forward := fun same => last ((lastSign_prepend d e f g inner).trans same)
      exact congrArg (Frame.extend d f) (ih tailLast)

private theorem read_append {X Y Z : C.Obj} (w : Word M X Y) (f : C.Hom Y Z) :
    read (w.append (forwardEdge f)) = ⟨Y, w, f⟩ := by
  induction w with
  | nil => rfl
  | cons d a w ih =>
    have positive : 0 < (w.append (forwardEdge f)).length := by
      cases w <;> simp [Word.append, forwardEdge, Word.length]
    cases names : w.append (forwardEdge f) with
    | nil => simp [names, Word.length] at positive
    | cons e b tail =>
      change read (.cons d a (w.append (forwardEdge f))) = _
      rw [names]
      exact congrArg (Frame.extend d a) ((congrArg read names).symm.trans (ih f))

private theorem fuse_if_last_forward {X Y Z : C.Obj} (w : Word M X Y) (f : C.Hom Y Z)
    (last : lastSign w = some .forward) : ∃ next, Step (w.append (forwardEdge f)) next := by
  induction w with
  | nil => cases last
  | cons d a tail ih =>
    cases tail with
    | nil =>
      cases d with
      | backward => cases last
      | forward => exact ⟨_, .fuse a f (.nil Z)⟩
    | cons e b middle =>
      have tailLast := (lastSign_prepend d e a b middle).symm.trans last
      obtain ⟨next, joins⟩ := ih f tailLast
      exact ⟨_, .inside a joins⟩

private theorem read_guard {X Y : C.Obj} (w : Reduced (M := M) X Y) :
    lastSign (read w.val).before ≠ some .forward := by
  by_cases last : lastSign w.val = some .forward
  · intro invalid
    obtain ⟨shorter, step⟩ := fuse_if_last_forward (read w.val).before (read w.val).exit invalid
    exact w.property shorter ((word_read_forward w.val last) ▸ step)
  · rw [read_other w.val last]
    exact last

private theorem read_reduced {X Y : C.Obj} (w : Reduced (M := M) X Y) : (read w.val).before.IsReduced := by
  by_cases last : lastSign w.val = some .forward
  · intro short removes
    have preceded := removes.append_right (forwardEdge (read w.val).exit)
    change Step (read w.val).word _ at preceded
    rw [word_read_forward w.val last] at preceded
    exact w.property _ preceded
  · rw [read_other w.val last]
    exact w.property

private theorem append_reduced {X Y Z : C.Obj} (w : Word M X Y) (original : w.IsReduced)
    (last : lastSign w ≠ some .forward) (f : C.Hom Y Z) (nonunit : ¬ Edge.IsUnit (M := M) (d := .forward) f) :
    (w.append (forwardEdge f)).IsReduced := by
  induction w with
  | nil => exact (cons_reduced (d := .forward) f (.nil Z)).mpr ⟨nonunit, True.intro, nil_reduced Z⟩
  | cons d a tail ih =>
    obtain ⟨unitHead, starts, tailReduced⟩ := (cons_reduced a tail).mp original
    cases tail with
    | nil =>
      exact (cons_reduced a (forwardEdge f)).mpr ⟨unitHead, fun same => last (congrArg some same),
        (cons_reduced (d := .forward) f (.nil Z)).mpr ⟨nonunit, True.intro, nil_reduced Z⟩⟩
    | cons e b inner =>
      have tailLast := fun same => last ((lastSign_prepend d e a b inner).trans same)
      exact (cons_reduced a ((Word.cons e b inner).append (forwardEdge f))).mpr
        ⟨unitHead, starts, ih tailReduced tailLast f nonunit⟩

/-- Actual reduced prefixes whose last edge is backward, with the
    empty prefix allowed. -/
def Prefix (M : Marking C) (X : C.Obj) := Σ tip : C.Obj,
  {before : Reduced (M := M) X tip // lastSign before.val ≠ some .forward}

abbrev tip (g : Prefix M X) := g.1
abbrev before (g : Prefix M X) := g.2.val.val

def decompose (w : Reduced (M := M) X Y) : Σ g : Prefix M X, C.Hom (tip g) Y :=
  let r := read w.val
  ⟨⟨r.tip, ⟨⟨r.before, read_reduced w⟩, read_guard w⟩⟩, r.exit⟩

/-- Assemble the prefix with the original forward arrow, using the
    literal deletion when that arrow is the identity. -/
noncomputable def assemble (point : Σ g : Prefix M X, C.Hom (tip g) Y) : Reduced (M := M) X Y :=
  reduce ((before point.1).append (forwardEdge point.2))

theorem assemble_decompose (w : Reduced (M := M) X Y) : assemble (decompose w) = w := by
  by_cases last : lastSign w.val = some .forward
  · exact (congrArg reduce (word_read_forward w.val last)).trans (reduce_reduced w)
  · change reduce (read w.val).word = w
    rw [read_other w.val last]
    exact (reduce_eq_of_steps (.single (Step.append_left w.val (.drop .forward (.nil Y))))).trans
      ((congrArg reduce (append_nil w.val)).trans (reduce_reduced w))

private theorem decompose_read {w : Reduced (M := M) X Y} (q : Prefix M X) (f : C.Hom (tip q) Y)
    (reads : read w.val = ⟨tip q, before q, f⟩) : decompose w = ⟨q, f⟩ := by
  obtain ⟨q, ⟨⟨wq, normal⟩, sign⟩⟩ := q
  change read w.val = ⟨q, wq, f⟩ at reads
  let decorate (d : Frame M X Y) (norm : d.before.IsReduced) (guard : lastSign d.before ≠ some .forward) :
      Σ q : Prefix M X, C.Hom (tip q) Y := ⟨⟨d.tip, ⟨⟨d.before, norm⟩, guard⟩⟩, d.exit⟩
  change decorate (read w.val) _ _ = decorate ⟨q, wq, f⟩ normal sign
  have same (a b : Frame M X Y) (eq : a = b) (na nb) (sa sb) : decorate a na sa = decorate b nb sb := by
    cases eq
    rfl
  exact same _ _ reads _ _ _ _

/-- Recovery includes the last original forward arrow and the entire
    reduced prefix, without taking components. -/
theorem decompose_assemble (point : Σ g : Prefix M X, C.Hom (tip g) Y) :
    decompose (assemble point) = point := by
  obtain ⟨⟨tip, ⟨⟨before, good⟩, last⟩⟩, f⟩ := point
  let q : Prefix M X := ⟨tip, ⟨⟨before, good⟩, last⟩⟩
  by_cases idle : Edge.IsUnit (M := M) (d := .forward) f
  · obtain ⟨equal, reads⟩ := idle
    change tip = Y at equal
    subst tip
    have reads : f = C.id Y := eq_of_heq reads
    subst f
    have named : (assemble ⟨q, C.id Y⟩).val = before := congrArg Subtype.val
      ((reduce_eq_of_steps (.single (Step.append_left before (.drop .forward (.nil Y))))).trans
        ((congrArg reduce (append_nil before)).trans (reduce_reduced ⟨before, good⟩)))
    exact decompose_read q (C.id Y) ((congrArg read named).trans (read_other before last))
  · have goodAppend := append_reduced before good last f idle
    have named : (assemble ⟨q, f⟩).val = before.append (forwardEdge f) := congrArg Subtype.val
      (reduce_reduced ⟨before.append (forwardEdge f), goodAppend⟩)
    exact decompose_read q f ((congrArg read named).trans (read_append before f))

/-- In this chart a forward target change only postcomposes the
    displayed right leg. -/
theorem assemble_post (point : Σ g : Prefix M X, C.Hom (tip g) Y) (f : C.Hom Y Z) :
    reduce ((assemble point).val.append (forwardEdge f)) =
      assemble ⟨point.1, C.thenDo point.2 f⟩ := by
  exact (reduce_append_left ((before point.1).append (forwardEdge point.2)) (forwardEdge f)).trans
    ((congrArg reduce (append_assoc _ _ _)).trans
        (reduce_eq_of_steps (.single (Step.append_left _ (.fuse (direction := .forward) point.2 f (.nil Z))))))

end SyntacticCwF.Hammock.Word.FinalForward

import SyntacticCwFHammockAlternatingBackwardBoundary

namespace SyntacticCwF.Hammock.AlternatingRawNames

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open RoofNerves
open Word.FinalForward (before lastSign)
open SignatureSimplicialRepresentableBar (Simplex)
open AlternatingColumnIndices
open AlternatingBackwardBoundary (iterate_snoc draw_snoc signed_signs)

universe u
noncomputable section

section Words

variable {C : SortCategory.{u,u}} {M : Marking C} {A B D : C.Obj}

private def single {d : Direction} (f : Edge M d A B) : Word M A B :=
  .cons d f (.nil B)

private theorem empty_word (word : Word M A B) (empty : FixedShapes.wordSigns word = []) :
    (⟨B, word⟩ : Σ tip, Word M A tip) = ⟨A, .nil _⟩ := by
  cases word with
  | nil => rfl
  | cons _ _ _ => cases empty

private theorem split_snoc (word : Word M A D) (signs : List Direction) (d : Direction)
    (has : FixedShapes.wordSigns word = signs ++ [d]) :
    ∃ (B : C.Obj) (left : Word M A B) (last : Edge M d B D),
      FixedShapes.wordSigns left = signs ∧ word = left.append (single last) := by
  induction signs generalizing A with
  | nil =>
    cases word with
    | nil => cases has
    | cons e f tail =>
      have reads : e = d ∧ FixedShapes.wordSigns tail = [] := List.cons.inj has
      obtain ⟨rfl, empty⟩ := reads
      cases tail with
      | nil => exact ⟨_, .nil _, f, rfl, rfl⟩
      | cons _ _ _ => cases empty
  | cons e signs ih =>
    cases word with
    | nil => cases has
    | cons f arrow tail =>
      have reads : f = e ∧ FixedShapes.wordSigns tail = signs ++ [d] := List.cons.inj has
      obtain ⟨rfl, tailSigns⟩ := reads
      obtain ⟨B, left, last, leftSigns, rfl⟩ := ih tail tailSigns
      exact ⟨B, .cons f arrow left, last, congrArg (List.cons f) leftSigns, rfl⟩

/-- Appending a single edge makes that edge the last written sign. -/
private theorem lastSign_snoc {d : Direction} (left : Word M A B) (right : Edge M d B D) :
    lastSign (left.append (single right)) = some d := by
  induction left with
  | nil => rfl
  | cons _ _ _ ih =>
    change (lastSign (_ : Word M _ _)).orElse _ = some d
    rw [ih right]
    rfl

private theorem snoc_injective {d : Direction} {B' : C.Obj}
    {left : Word M A B} {next : Word M A B'} {f : Edge M d B D} {g : Edge M d B' D}
    (lengths : left.length = next.length) (equal : left.append (single f) = next.append (single g)) :
    B = B' ∧ HEq left next ∧ HEq f g := by
  induction left generalizing B' with
  | nil =>
    cases next with
    | nil =>
      have reads := Word.cons.inj equal
      exact ⟨rfl, HEq.rfl, reads.2.2.1⟩
    | cons _ _ _ => exact False.elim (Nat.noConfusion lengths)
  | cons e arrow tail ih =>
    cases next with
    | nil => exact False.elim (Nat.noConfusion lengths)
    | cons k other rest =>
      have reads := Word.cons.inj equal
      obtain ⟨rfl, rfl, sameEdge, sameTail⟩ := reads
      cases eq_of_heq sameEdge
      obtain ⟨rfl, samePrefix, sameLast⟩ := ih (Nat.succ.inj lengths) (eq_of_heq sameTail)
      cases eq_of_heq samePrefix
      exact ⟨rfl, HEq.rfl, sameLast⟩

private theorem snoc_name_injective {d : Direction} {B' D' : C.Obj}
    {left : Word M A B} {next : Word M A B'} {f : Edge M d B D} {g : Edge M d B' D'}
    (lengths : left.length = next.length)
    (equal : (⟨D, left.append (single f)⟩ : Σ endAt, Word M A endAt) = ⟨D', next.append (single g)⟩) :
    B = B' ∧ D = D' ∧ HEq left next ∧ HEq f g := by
  have ends := congrArg Sigma.fst equal
  cases ends
  have read := Sigma.mk.inj equal
  obtain ⟨sameMid, samePrefix, sameEdge⟩ := snoc_injective lengths (eq_of_heq read.2)
  exact ⟨sameMid, rfl, samePrefix, sameEdge⟩

end Words

section Indices

variable {C : SortCategory.{u,u}} (M : Marking C) {P : Index M} {n : Nat}

private theorem forward_move_eq {a b : MovingForward.Forward P.domains} {u v : MovingForward.Move M P.domains a b}
    (old : u.earlier = v.earlier) (target : u.target = v.target) : u = v := by
  cases u
  cases v
  cases old
  cases target
  rfl

private theorem backward_move_eq {a b : MarkedTail.Tail M P.domains} {u v : MarkedTail.Move M P.domains a b}
    (old : u.earlier = v.earlier) (apex : u.apex = v.apex) : u = v := by
  cases u
  cases v
  cases old
  cases apex
  rfl

/-- Adjoining a literal column extends every vertex and original
    vertical arrow of the given index simplex by its prescribed
    endpoint and square. -/
def attach (q : Nerve.Simplex P.sorts n) (B : Column M n) :
    (d : Direction) → Edge (Column.marking M n) d (column M P q) B →
      Nerve.Simplex (extend M P d).sorts n
  | .forward, f => {
    obj i := ⟨q.obj i, B.diagram.obj i, f.component i⟩
    map a := ⟨q.map a, B.diagram.map a, B.marked a, (f.natural a).symm⟩
    map_id i := forward_move_eq M (q.map_id i) (B.diagram.map_id i)
    map_comp f g := forward_move_eq M (q.map_comp f g) (B.diagram.map_comp f g) }
  | .backward, f => {
    obj i := ⟨q.obj i, B.diagram.obj i, f.val.component i, f.property i⟩
    map a := ⟨q.map a, B.diagram.map a, B.marked a, (f.val.natural a).symm⟩
    map_id i := backward_move_eq M (q.map_id i) (B.diagram.map_id i)
    map_comp f g := backward_move_eq M (q.map_comp f g) (B.diagram.map_comp f g) }

theorem attached_previous (q : Nerve.Simplex P.sorts n) (B : Column M n) (d : Direction)
    (f : Edge (Column.marking M n) d (column M P q) B) :
    (attach M q B d f).comp (previous M P d) = q := by cases d <;> rfl

theorem attached_column (q : Nerve.Simplex P.sorts n) (B : Column M n) (d : Direction)
    (f : Edge (Column.marking M n) d (column M P q) B) :
    column M (extend M P d) (attach M q B d f) = B := by cases d <;> rfl

theorem reattach (d : Direction) (q : Nerve.Simplex (extend M P d).sorts n) :
    attach M (q.comp (previous M P d)) (column M (extend M P d) q) d (edge M P d q) = q := by
  cases d <;> rfl

/-- Two extensions with the same earlier simplex, terminal column
    and horizontal edge are literally equal. -/
theorem extension_injective (d : Direction) {q r : Nerve.Simplex (extend M P d).sorts n}
    (previousEq : q.comp (previous M P d) = r.comp (previous M P d))
    (endEq : column M (extend M P d) q = column M (extend M P d) r)
    (arrowEq : HEq (edge M P d q) (edge M P d r)) : q = r := by
  have congruence {x y : Nerve.Simplex P.sorts n} {A B : Column M n}
      {f : Edge (Column.marking M n) d (column M P x) A}
      {g : Edge (Column.marking M n) d (column M P y) B}
      (old : x = y) (last : A = B) (square : HEq f g) : attach M x A d f = attach M y B d g := by
    cases old
    cases last
    cases eq_of_heq square
    rfl
  exact (reattach M d q).symm.trans ((congruence previousEq endEq arrowEq).trans (reattach M d r))

end Indices

section Drawn

variable {C : SortCategory.{u,u}} (M : Marking C) (X : C.Obj) {P : Index M} {n : Nat}

abbrev RawName := Σ endAt : Column M n, Word (Column.marking M n) (Column.constant M n X) endAt

/-- Take the entire word together with its actual terminal column. -/
def draw (D : Drawing M P X) (q : Nerve.Simplex P.sorts n) : RawName (n := n) M X :=
  ⟨column M P q, D.word q⟩

theorem draw_attach (D : Drawing M P X) (q : Nerve.Simplex P.sorts n) (B : Column M n)
    (d : Direction) (f : Edge (Column.marking M n) d (column M P q) B) :
    draw M X (extendDrawing M P X D d) (attach M q B d f) = ⟨B, (D.word q).append (single f)⟩ := by
  cases d <;> rfl

private theorem drawn_injective_snoc (D : Drawing M P X) (d : Direction) (k : Nat)
    (prefixLength : ∀ q : Nerve.Simplex P.sorts n, (D.word q).length = k)
    (injective : Function.Injective (draw (n := n) M X D)) :
    Function.Injective (draw (n := n) M X (extendDrawing M P X D d)) := by
  intro q r same
  obtain ⟨middle, endEq, prefixWord, edgeEq⟩ := snoc_name_injective
    (f := edge M P d q) (g := edge M P d r)
    ((prefixLength _).trans (prefixLength _).symm) same
  exact extension_injective M d (injective (Sigma.ext middle prefixWord)) endEq edgeEq

private theorem drawn_surjective_snoc (D : Drawing M P X) (signs : List Direction) (d : Direction)
    (onto : ∀ u : RawName (n := n) M X, FixedShapes.wordSigns u.2 = signs →
      ∃ q, draw M X D q = u) (u : RawName (n := n) M X)
    (reads : FixedShapes.wordSigns u.2 = signs ++ [d]) :
    ∃ q, draw M X (extendDrawing M P X D d) q = u := by
  obtain ⟨B, raw⟩ := u
  obtain ⟨A, left, last, leftSigns, rfl⟩ := split_snoc raw signs d reads
  obtain ⟨q, known⟩ := onto ⟨A, left⟩ leftSigns
  change (⟨column M P q, D.word q⟩ : RawName M X) = ⟨A, left⟩ at known
  obtain ⟨a, read⟩ := Sigma.mk.inj known
  subst A
  cases eq_of_heq read
  exact ⟨attach M q B d last, draw_attach M X D q B d last⟩

private theorem transfer {A B : Index M} {D₁ : Drawing M A X} {D₂ : Drawing M B X}
    (same : A = B) (words : HEq D₁ D₂) (signs : List Direction) :
    (Function.Injective (draw (n := n) M X D₁) ∧
      (∀ u : RawName (n := n) M X, FixedShapes.wordSigns u.2 = signs → ∃ q, draw M X D₁ q = u)) ↔
    (Function.Injective (draw (n := n) M X D₂) ∧
      (∀ u : RawName (n := n) M X, FixedShapes.wordSigns u.2 = signs → ∃ q, draw M X D₂ q = u)) := by
  cases same
  cases words
  exact Iff.rfl

private theorem backwards_induction {goal : List Direction → Prop}
    (empty : goal []) (step : ∀ ds d, goal ds → goal (ds ++ [d])) (signs : List Direction) : goal signs := by
  have rev (xs : List Direction) : goal xs.reverse := by
    induction xs with
    | nil => exact empty
    | cons d ds ih => exact List.reverse_cons.symm ▸ step ds.reverse d ih
  exact List.reverse_reverse signs ▸ rev signs.reverse

private theorem origin_unique (q r : Nerve.Simplex (origin M X).sorts n) : q = r :=
  Functor.ext_pointwise
    (fun i => (Subsingleton.elim (show PUnit from q.obj i) (show PUnit from r.obj i)))
    (fun f => heq_of_eq (Subsingleton.elim (show PUnit from q.map f) (show PUnit from r.map f)))

private theorem signed_bijective (signs : List Direction) :
    Function.Injective (draw (n := n) M X (signedDrawing M X signs)) ∧
      ∀ u : RawName (n := n) M X, FixedShapes.wordSigns u.2 = signs →
        ∃ q, draw M X (signedDrawing M X signs) q = u := by
  apply backwards_induction (goal := fun ds => Function.Injective (draw (n := n) M X (signedDrawing M X ds)) ∧
    ∀ u : RawName (n := n) M X, FixedShapes.wordSigns u.2 = ds → ∃ q, draw M X (signedDrawing M X ds) q = u)
  · refine ⟨fun {_ _} _ => origin_unique M X _ _, ?_⟩
    intro raw reads
    let q : Nerve.Simplex (origin M X).sorts n :=
      SignatureCocycleNerveInitiality.constant _ _ PUnit.unit
    exact ⟨q, (empty_word raw.2 reads).symm⟩
  · intro ds d ih
    have length (q : Nerve.Simplex (signedIndex M X ds).sorts n) :
        ((signedDrawing M X ds).word q).length = ds.length :=
      (FixedShapes.wordSigns_length _).symm.trans (congrArg List.length (signed_signs M X ds q))
    apply (transfer M X (iterate_snoc M (origin M X) ds d)
      (draw_snoc M (originDrawing M X) ds d) (ds ++ [d])).mpr
    exact ⟨drawn_injective_snoc M X (signedDrawing M X ds) d ds.length length ih.1,
      drawn_surjective_snoc M X (signedDrawing M X ds) ds d ih.2⟩

/-- The signed-index simplex is uniquely determined by the complete
    raw word and its actual terminal column. -/
theorem signed_injective (signs : List Direction) :
    Function.Injective (draw (n := n) M X (signedDrawing M X signs)) :=
  (signed_bijective M X signs).1

/-- Every word with these actual signs and any terminal column
    comes from an original signed-index simplex. -/
theorem signed_onto (signs : List Direction) (u : RawName (n := n) M X)
    (reads : FixedShapes.wordSigns u.2 = signs) :
    ∃ q, draw M X (signedDrawing M X signs) q = u :=
  (signed_bijective M X signs).2 u reads

end Drawn

section Ambient

variable {C : SortCategory.{u,u}} (M : Marking C) (X : C.Obj) {n : Nat}
  (signs : List Direction)

abbrev SignedSimplex (Y : C.Obj) := Simplex (signedIndex M X signs).domains Y n

abbrev drawnWord (q : Nerve.Simplex (signedIndex M X signs).sorts n) :=
  (signedDrawing M X signs).word q

def generator (q : Nerve.Simplex (signedIndex M X signs).sorts n)
    (reduced : (drawnWord M X signs q).IsReduced)
    (last : lastSign (drawnWord M X signs q) ≠ some .forward) : RepresentableDegrees.Generator M X n :=
  ⟨column M (signedIndex M X signs) q, ⟨⟨drawnWord M X signs q, reduced⟩, last⟩⟩

/-- The ambient read retains the complete genuine prefix and the
    original return arrow, even when the return is the identity. -/
theorem ambient_read {Y : C.Obj} (x : SignedSimplex (n := n) M X signs Y)
    (reduced : (drawnWord M X signs x.1).IsReduced)
    (last : lastSign (drawnWord M X signs x.1) ≠ some .forward) :
    RepresentableDegrees.read M X (((renderSigned M X signs).component Y).apply x) =
      ⟨generator M X signs x.1 reduced last, x.2⟩ :=
  RepresentableDegrees.read_write M X ⟨generator M X signs x.1 reduced last, x.2⟩

/-- Equality in the original reduced hammock recovers both entire
    names on any genuine chart with the same signed prefix. -/
theorem ambient_injective_of_reduced {Y : C.Obj}
    {a b : SignedSimplex (n := n) M X signs Y}
    (aReduced : (drawnWord M X signs a.1).IsReduced) (bReduced : (drawnWord M X signs b.1).IsReduced)
    (aLast : lastSign (drawnWord M X signs a.1) ≠ some .forward)
    (bLast : lastSign (drawnWord M X signs b.1) ≠ some .forward)
    (same : ((renderSigned M X signs).component Y).apply a = ((renderSigned M X signs).component Y).apply b) :
    a = b := by
  have names := (ambient_read M X signs a aReduced aLast).symm.trans
    ((congrArg (RepresentableDegrees.read M X) same).trans (ambient_read M X signs b bReduced bLast))
  have drawSame : draw M X (signedDrawing M X signs) a.1 = draw M X (signedDrawing M X signs) b.1 :=
    congrArg (fun g : RepresentableDegrees.Generator M X n =>
      (⟨g.1, before g⟩ : RawName M X)) (congrArg Sigma.fst names)
  exact Sigma.ext (signed_injective M X signs drawSame) (Sigma.mk.inj names).2

private def decorate (raw : RawName (n := n) M X)
    (normal : raw.2.IsReduced) (ends : lastSign raw.2 ≠ some .forward) :
    RepresentableDegrees.Generator M X n :=
  ⟨raw.1, ⟨⟨raw.2, normal⟩, ends⟩⟩

private theorem decorate_eq {a b : RawName (n := n) M X} (same : a = b)
    (aNormal : a.2.IsReduced) (aEnds : lastSign a.2 ≠ some .forward)
    (bNormal : b.2.IsReduced) (bEnds : lastSign b.2 ≠ some .forward) :
    decorate M X a aNormal aEnds = decorate M X b bNormal bEnds := by
  cases same
  rfl

/-- Every original reduced hammock with the given genuine prefix
    signs has an exact signed-bar name; that name already has a
    reduced drawn prefix. -/
theorem ambient_onto {Y : C.Obj} (w : Grade M n X Y)
    (reads : FixedShapes.wordSigns (before (RepresentableDegrees.read M X w).1) = signs) :
    ∃ x : SignedSimplex M X signs Y, (drawnWord M X signs x.1).IsReduced ∧
      lastSign (drawnWord M X signs x.1) ≠ some .forward ∧ ((renderSigned M X signs).component Y).apply x = w := by
  let named := RepresentableDegrees.read M X w
  let original : RawName M X := ⟨named.1.1, before named.1⟩
  obtain ⟨q, reconstructed⟩ := signed_onto M X signs original reads
  let good (v : RawName (n := n) M X) := v.2.IsReduced ∧ lastSign v.2 ≠ some .forward
  obtain ⟨normal, ends⟩ := Eq.mpr (congrArg good reconstructed)
    (show good original from ⟨named.1.2.val.property, named.1.2.property⟩)
  have prefixEq : generator M X signs q normal ends = named.1 :=
    decorate_eq M X reconstructed normal ends named.1.2.val.property named.1.2.property
  let pick (g : RepresentableDegrees.Generator M X n) := C.Hom (RepresentableDegrees.domain M X g) Y
  let tail := cast (congrArg pick prefixEq.symm) named.2
  let x : SignedSimplex M X signs Y := ⟨q, tail⟩
  have namedEq : (⟨generator M X signs q normal ends, tail⟩ : RepresentableDegrees.Names M X Y n) = named :=
    Sigma.ext prefixEq (cast_heq _ _)
  refine ⟨x, normal, ends, ?_⟩
  exact (RepresentableDegrees.write_read M X (((renderSigned M X signs).component Y).apply x)).symm.trans
    ((congrArg (RepresentableDegrees.write M X) ((ambient_read M X signs x normal ends).trans namedEq)).trans
      (RepresentableDegrees.write_read M X w))

private theorem reduced_of_length {E : SortCategory.{u,u}} {N : Marking E} {A B : E.Obj}
    (w : Word N A B) (keeps : (Word.reduce w).val.length = w.length) : w.IsReduced := by
  intro next lower
  have shorter := (AlternatingBackwardBoundary.length_lt_iff_step w).mpr ⟨next, lower⟩
  exact (Nat.ne_of_lt shorter) keeps

theorem backward_last {n : Nat} (q : Nerve.Simplex (signedIndex M X (signs ++ [Direction.backward])).sorts n) :
    lastSign (drawnWord M X (signs ++ [Direction.backward]) q) = some .backward := by
  have reads := signed_signs M X (signs ++ [Direction.backward]) q
  obtain ⟨B, left, last, _, named⟩ := split_snoc (drawnWord M X (signs ++ [Direction.backward]) q) signs .backward reads
  exact (congrArg lastSign named).trans (lastSign_snoc left last)

/-- On a backward-ending chart, preservation of the length of the
    prefix suffices for injectivity of the actual renderer. The
    terminal return is allowed to be an identity. -/
theorem backward_render_injective {Y : C.Obj}
    {a b : SignedSimplex (n := n) M X (signs ++ [Direction.backward]) Y}
    (aKeeps : (Word.reduce (drawnWord M X (signs ++ [Direction.backward]) a.1)).val.length = (drawnWord M X (signs ++ [Direction.backward]) a.1).length)
    (bKeeps : (Word.reduce (drawnWord M X (signs ++ [Direction.backward]) b.1)).val.length = (drawnWord M X (signs ++ [Direction.backward]) b.1).length)
    (same : ((renderSigned M X (signs ++ [Direction.backward])).component Y).apply a =
      ((renderSigned M X (signs ++ [Direction.backward])).component Y).apply b) : a = b := by
  apply ambient_injective_of_reduced M X (signs ++ [Direction.backward])
    (reduced_of_length _ aKeeps) (reduced_of_length _ bKeeps) (a := a) (b := b)
  · rw [backward_last M X signs a.1]
    decide
  · rw [backward_last M X signs b.1]
    decide
  · exact same

end Ambient

end
end SyntacticCwF.Hammock.AlternatingRawNames

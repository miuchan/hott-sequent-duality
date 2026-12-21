import SyntacticCwFHammockAlternatingColumnIndices
import SyntacticCwFHammockMarkedTailRelative
import SyntacticCwFHammockFixedShapeWordInjection

namespace SyntacticCwF.Hammock.AlternatingBackwardBoundary

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open RoofNerves
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialBoundaryProduct (Subobject)
open SignatureSimplicialRepresentableBar (Simplex)
open SignatureSimplicialDiagramMapping (Diagram)
open AlternatingColumnIndices

universe u
noncomputable section

section Words

variable {C : SortCategory.{u,u}} {M : Marking C} {A B D : C.Obj}

/-- The units of a concatenation are precisely those of its two parts. -/
theorem hasUnit_append (first : Word M A B) (next : Word M B D) :
    (first.append next).HasUnit ↔ first.HasUnit ∨ next.HasUnit := by
  induction first with
  | nil => exact (false_or _).symm.to_iff
  | cons d f rest ih =>
    change f.IsUnit ∨ (rest.append next).HasUnit ↔ (f.IsUnit ∨ rest.HasUnit) ∨ next.HasUnit
    rw [ih, or_assoc]

private theorem unit_map {E : SortCategory.{u,u}} (N : Marking E) (F : Functor C E)
    (marked : ∀ {A B} (f : C.Hom A B), M.weak f → N.weak (F.map f))
    {d : Direction} {f : Edge M d A B} (unit : f.IsUnit) :
    (Edge.map M N F marked f).IsUnit := by
  obtain ⟨same, identity⟩ := unit
  cases same
  have read := eq_of_heq identity
  cases read
  exact ⟨rfl, heq_of_eq (Edge.map_identity M N F marked d A)⟩

private theorem hasUnit_map {E : SortCategory.{u,u}} (N : Marking E) (F : Functor C E)
    (marked : ∀ {A B} (f : C.Hom A B), M.weak f → N.weak (F.map f))
    (word : Word M A B) (unit : word.HasUnit) :
    (word.map N F marked).HasUnit := by
  induction word with
  | nil => exact False.elim unit
  | cons _ _ _ ih => exact unit.imp (unit_map N F marked) ih

private theorem signs_append (first : Word M A B) (next : Word M B D) :
    FixedShapes.wordSigns (first.append next) = FixedShapes.wordSigns first ++ FixedShapes.wordSigns next := by
  induction first with
  | nil => rfl
  | cons d _ _ ih => exact congrArg (List.cons d) (ih next)

theorem length_lt_iff_step (word : Word M A B) :
    (Word.reduce word).val.length < word.length ↔ ∃ next, Word.Step word next := by
  constructor
  · intro shorter
    apply Classical.byContradiction
    intro noStep
    have reduced : word.IsReduced := fun next step => noStep ⟨next, step⟩
    have same := congrArg (fun q : Word.Reduced (M := M) A B => q.val.length)
      (Word.reduce_reduced ⟨word, reduced⟩)
    exact (Nat.ne_of_lt shorter) same
  · rintro ⟨next, step⟩
    have same := congrArg (fun q : Word.Reduced (M := M) A B => q.val.length)
      (Word.reduce_eq_of_steps (.single step))
    exact same.symm ▸ Nat.lt_of_le_of_lt (Word.length_reduce_le next) step.decreases

/-- On a word with alternating signs the reduced length drops
    exactly on the literal unit boundary. -/
theorem length_lt_iff_hasUnit (word : Word M A B) (alternates : word.Alternating) :
    (Word.reduce word).val.length < word.length ↔ word.HasUnit :=
  (length_lt_iff_step word).trans (Word.alternating_reducible word alternates)

/-- Adjacent written signs alternate in the original list. -/
def SignsAlternate : List Direction → Prop
  | [] => True
  | [_] => True
  | d :: e :: tail => d ≠ e ∧ SignsAlternate (e :: tail)

theorem alternating_iff_signs (word : Word M A B) :
    word.Alternating ↔ SignsAlternate (FixedShapes.wordSigns word) := by
  induction word with
  | nil => exact Iff.rfl
  | cons d _ rest ih =>
    cases rest with
    | nil => exact ⟨fun _ => True.intro, fun _ => ⟨True.intro, True.intro⟩⟩
    | cons e _ tail => exact and_congr Iff.rfl ih

end Words

section Tail

variable {C : SortCategory.{u,u}} (M : Marking C) {P : Index M} {X : C.Obj}
  (D : Drawing M P X)

abbrev backwardIndex := extend M P .backward
abbrev backwards := extendDrawing M P X D .backward

abbrev readPrefix {n : Nat} (q : Nerve.Simplex (backwardIndex (P := P) M).sorts n) :=
  q.comp (MarkedTail.forget M P.domains)

abbrev identityShape {n : Nat} (q : Nerve.Simplex P.sorts n) :=
  q.comp (MarkedTail.identityTail M P.domains P.marked)

abbrev move {n : Nat} (q : Nerve.Simplex (backwardIndex (P := P) M).sorts n) (time : Nerve.OrdinalMap n 1) :=
  Nerve.homotopy (MarkedTail.toIdentity M P.domains P.marked) q time

/-- Projection retains all earlier vertices and arrows, including
    during a mixed-time motion of the last backward column. -/
theorem prefix_move {n : Nat} (q : Nerve.Simplex (backwardIndex (P := P) M).sorts n)
    (time : Nerve.OrdinalMap n 1) : readPrefix M (move M q time) = readPrefix M q :=
  MarkedTail.projected M P.domains P.marked n q time

/-- Every earlier literal column, as well as its sign, is unchanged. -/
theorem word_move {n : Nat} (q : Nerve.Simplex (backwardIndex (P := P) M).sorts n)
    (time : Nerve.OrdinalMap n 1) :
    HEq (D.word (readPrefix M (move M q time))) (D.word (readPrefix M q)) := by
  have read {first next : Nerve.Simplex P.sorts n} (same : first = next) :
      HEq (D.word first) (D.word next) := by cases same; rfl
  exact read (prefix_move M q time)

/-- The motion fixes an entire identity-tail chain at every time,
    including every original vertical component. -/
theorem move_identityShape {n : Nat} (q : Nerve.Simplex P.sorts n) (time : Nerve.OrdinalMap n 1) :
    move M (identityShape M q) time = identityShape M q := by
  exact Nerve.transformationHomotopy_fixed (MarkedTail.identityTail M P.domains P.marked)
    (MarkedTail.identityTail M P.domains P.marked) (MarkedTail.toIdentity M P.domains P.marked)
    rfl rfl (fun _ => HEq.rfl) q time

private theorem backward_unit_components {n : Nat} {A B : Column M n}
    {f : Edge (Column.marking M n) .backward A B} (unit : f.IsUnit) :
    (∀ i, A.diagram.obj i = B.diagram.obj i) ∧
      ∀ i, HEq (f.val.component i) (C.id (A.diagram.obj i)) := by
  obtain ⟨same, read⟩ := unit
  cases same
  have actual := eq_of_heq read
  cases actual
  exact ⟨fun _ => rfl, fun _ => HEq.rfl⟩

private theorem tail_of_unit (a : MarkedTail.Tail M P.domains)
    (endpoints : P.domains.obj a.earlier = a.apex)
    (value : HEq a.back (C.id (P.domains.obj a.earlier))) :
    a = (MarkedTail.identityTail M P.domains P.marked).obj a.earlier := by
  obtain ⟨old, apex, back, mark⟩ := a
  change P.domains.obj old = apex at endpoints
  cases endpoints
  have same : back = C.id (P.domains.obj old) := eq_of_heq value
  cases same
  rfl

private theorem move_of_units {a b : MarkedTail.Tail M P.domains} (f : MarkedTail.Move M P.domains a b)
    {a' b' : P.sorts.Obj}
    (first : a = (MarkedTail.identityTail M P.domains P.marked).obj a')
    (next : b = (MarkedTail.identityTail M P.domains P.marked).obj b')
    (g : P.sorts.Hom a' b') (read : HEq f.earlier g) :
    HEq f ((MarkedTail.identityTail M P.domains P.marked).map g) := by
  cases first
  cases next
  have same : f.earlier = g := eq_of_heq read
  cases same
  have apex : f.apex = P.domains.map f.earlier :=
    (C.then_id _).symm.trans (f.square.symm.trans (C.id_then _))
  obtain ⟨given, actual, marked, square⟩ := f
  change actual = P.domains.map given at apex
  cases apex
  rfl

/-- A literal last backward unit is exactly the image of the strict
    identity insertion, with all the earlier arrows retained. -/
theorem unit_edge_iff_identityShape {n : Nat} (q : Nerve.Simplex (backwardIndex (P := P) M).sorts n) :
    (edge M P .backward q).IsUnit ↔ q = identityShape M (readPrefix M q) := by
  constructor
  · intro unit
    have reads := backward_unit_components M unit
    have obj (i : Fin (n+1)) := tail_of_unit M (q.obj i) (reads.1 i) (reads.2 i)
    refine Functor.ext_pointwise (first := q) (next := identityShape M (readPrefix M q)) obj ?_
    intro i j arrow
    exact move_of_units M (q.map arrow) (obj i) (obj j) (q.map arrow).earlier HEq.rfl
  · intro same
    have inserted : (edge M P .backward (identityShape M (readPrefix M q))).IsUnit := ⟨rfl, HEq.rfl⟩
    exact Eq.mpr (congrArg (fun z => (edge M P .backward z).IsUnit) same) inserted


private theorem carry_name {n : Nat} {a b : Nerve.Simplex C n} (same : a = b) {Y : C.Obj}
    (f : C.Hom (b.obj (Fin.last n)) Y) :
    HEq (Eq.rec (motive := fun t _ => C.Hom (t.obj (Fin.last n)) Y) f same.symm) f := by
  cases same
  rfl

/-- The whole retained bar name, including its final represented
    arrow, is stationary on the literal identity-tail chart. -/
theorem motion_keeps_unit_name {n : Nat} {Y : C.Obj}
    (x : Simplex (MarkedTail.retained M P.domains) Y n)
    (unit : (edge M P .backward x.1).IsUnit) (time : Nerve.OrdinalMap n 1) :
    ((MarkedTail.motion M P.domains P.marked).component Y).apply (x, ⟨time⟩) = x := by
  have identity := (unit_edge_iff_identityShape M x.1).mp unit
  have fixed : move M x.1 time = x.1 :=
    (congrArg (fun z => move M z time) identity).trans
      ((move_identityShape M (readPrefix M x.1) time).trans identity.symm)
  exact Sigma.ext fixed (carry_name (MarkedTail.motion_fixed M P.domains P.marked x.1 time) x.2)

/-- The full unit boundary of an actual backward extension. -/
def unitBoundary : Subobject (Simplicial.nerve (backwardIndex (P := P) M).sorts) where
  holds q := ((backwards M D).word q).HasUnit
  restrict a q unit := by
    change ((backwards M D).word (Nerve.restrict q a)).HasUnit
    rw [← (backwards M D).restrict a q]
    exact hasUnit_map _ _ _ _ unit

/-- Either an earlier literal column is a unit or the final backward
    column is the unit inserted by the strict identity section. -/
theorem unitBoundary_iff {n : Nat} (q : Nerve.Simplex (backwardIndex (P := P) M).sorts n) :
    (unitBoundary M D).holds q ↔
      (D.word (readPrefix M q)).HasUnit ∨ q = identityShape M (readPrefix M q) := by
  unfold unitBoundary
  change ((D.word (readPrefix M q)).append
    (.cons .backward (edge M P .backward q) (.nil _))).HasUnit ↔ _
  exact (hasUnit_append _ _).trans ((or_congr Iff.rfl ((or_false _).to_iff.trans (unit_edge_iff_identityShape M q))))

/-- The whole identity-tail subchart is part of the attaching boundary. -/
theorem containsIdentity :
    MarkedTailRelative.ContainsIdentity M P.domains P.marked (unitBoundary M D) :=
  fun q => (unitBoundary_iff M D (identityShape M q)).mpr (.inr rfl)

/-- All the unit boundary remains in place as a subobject under
    MarkedTail's actual mixed-time motion. The last-unit chart is fixed
    pointwise, and earlier units remain in the unchanged prefix. -/
theorem stable : MarkedTailRelative.Stable M P.domains P.marked (unitBoundary M D) := by
  intro n q time holds
  rcases (unitBoundary_iff M D q).mp holds with earlier | tail
  · apply (unitBoundary_iff M D _).mpr
    exact .inl ((prefix_move M q time).symm ▸ earlier)
  · have fixed : move M q time = q := by
      calc
        move M q time = move M (identityShape M (readPrefix M q)) time :=
          congrArg (fun z => move M z time) tail
        _ = identityShape M (readPrefix M q) := move_identityShape M (readPrefix M q) time
        _ = q := tail.symm
    exact Eq.mpr (congrArg (fun z => (unitBoundary M D).holds z) fixed) holds

/-- The restriction to the actual unit boundary is a trivial
    extension into local pointwise Kan diagrams. -/
def boundaryRestrictionTrivial (H : Diagram.{u,u} C)
    (kan : ∀ Y, SignatureSimplicialHorn.Kan (Simplicial.point (H.obj Y)))
    (locality : ∀ {Y Z} (f : C.Hom Y Z), M.weak f →
      RoofLocalization.Inverse (SignatureSimplicialFibrantReduction.nativeRealization.functor.map (H.map f))) :
    SignatureSimplicialTrivialExtension.Trivial (SignatureSimplicialDiagramMapping.pre (G := H)
      (MarkedTailRelative.inclusion M P.domains (unitBoundary M D))) :=
  MarkedTailRelative.restrictionTrivial M P.domains P.marked (unitBoundary M D)
    (containsIdentity M D) (stable M D) H kan locality

end Tail

section Signed

variable {C : SortCategory.{u,u}} (M : Marking C) {X : C.Obj}

private theorem iterate_signs {P : Index M} (D : Drawing M P X) (initial signs : List Direction)
    (base : ∀ {n : Nat} (q : Nerve.Simplex P.sorts n), FixedShapes.wordSigns (D.word q) = initial)
    {n : Nat} (q : Nerve.Simplex (iterate M P signs).sorts n) :
    FixedShapes.wordSigns ((iterateDrawing M X D signs).word q) = initial ++ signs := by
  induction signs generalizing P initial with
  | nil => exact (base q).trans (List.append_nil initial).symm
  | cons d signs ih =>
    refine (ih (extendDrawing M P X D d) (initial ++ [d]) ?_ q).trans (List.append_assoc _ _ _)
    intro m s
    exact (signs_append _ _).trans (congrArg (fun xs => xs ++ [d]) (base (s.comp (previous M P d))))

/-- The actual drawn word reads exactly the supplied original signs. -/
theorem signed_signs (X : C.Obj) (signs : List Direction) {n : Nat}
    (q : Nerve.Simplex (signedIndex M X signs).sorts n) :
    FixedShapes.wordSigns ((signedDrawing M X signs).word q) = signs :=
  iterate_signs M (originDrawing M X) [] signs (fun _ => rfl) q

theorem iterate_snoc (P : Index M) (signs : List Direction) (d : Direction) :
    iterate M P (signs ++ [d]) = extend M (iterate M P signs) d := by
  induction signs generalizing P with
  | nil => rfl
  | cons first tail ih => exact ih (extend M P first)

/-- Adding the last slot at the end of the raw sign list is the same
    drawing as extending the already constructed prefix. -/
theorem draw_snoc {P : Index M} (D : Drawing M P X) (signs : List Direction) (d : Direction) :
    HEq (iterateDrawing M X D (signs ++ [d]))
      (extendDrawing M (iterate M P signs) X (iterateDrawing M X D signs) d) := by
  induction signs generalizing P with
  | nil => rfl
  | cons first tail ih => exact ih (extendDrawing M P X D first)

variable (X : C.Obj) (signs : List Direction)

abbrev signedBoundary := unitBoundary M (signedDrawing M X signs)

theorem backward_signs {n : Nat} (q : Nerve.Simplex (extend M (signedIndex M X signs) .backward).sorts n) :
    FixedShapes.wordSigns ((backwards M (signedDrawing M X signs)).word q) = signs ++ [.backward] :=
  (signs_append _ _).trans (congrArg (fun ds => ds ++ [Direction.backward]) (signed_signs M X signs (readPrefix M q)))

theorem backward_length {n : Nat} (q : Nerve.Simplex (extend M (signedIndex M X signs) .backward).sorts n) :
    ((backwards M (signedDrawing M X signs)).word q).length = signs.length + 1 :=
  (FixedShapes.wordSigns_length _).symm.trans ((congrArg List.length (backward_signs M X signs q)).trans List.length_append)

/-- For an alternating last-backward list, its exact attaching boundary
    is precisely the strict decrease of reduced length. -/
theorem signedBoundary_iff_length {n : Nat}
    (q : Nerve.Simplex (extend M (signedIndex M X signs) .backward).sorts n)
    (alternates : SignsAlternate (signs ++ [.backward])) :
    (signedBoundary M X signs).holds q ↔
      (Word.reduce ((backwards M (signedDrawing M X signs)).word q)).val.length ≤ signs.length := by
  let word := (backwards M (signedDrawing M X signs)).word q
  have alternating : word.Alternating := (alternating_iff_signs word).mpr ((backward_signs M X signs q).symm ▸ alternates)
  change word.HasUnit ↔ _
  rw [← length_lt_iff_hasUnit word alternating, backward_length M X signs q]
  exact Nat.lt_succ_iff

end Signed

end
end SyntacticCwF.Hammock.AlternatingBackwardBoundary

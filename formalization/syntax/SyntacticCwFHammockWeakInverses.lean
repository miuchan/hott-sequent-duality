import SyntacticCwFHammockMappingSpaces

namespace SyntacticCwF.Hammock

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.SimpleFunctions (ReductionPath)

universe u

variable {C : SortCategory.{u,u}} (M : Marking C) {X Y Z : C.Obj}

private theorem row_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  have bounded := i.isLt
  have cases : i.val = 0 ∨ i.val = 1 := by omega
  exact cases.imp (fun h => Fin.ext h) (fun h => Fin.ext h)

private def rowObject (X Y : C.Obj) : Fin 2 → C.Obj := Fin.cases X (fun _ => Y)

private def rowArrow (f : C.Hom X Y) {i j : Fin 2} :
    (Nerve.ordinal 1).Hom i j → C.Hom (rowObject X Y i) (rowObject X Y j) :=
  (Fin.cases (motive := fun i => ∀ j, (Nerve.ordinal 1).Hom i j → C.Hom (rowObject X Y i) (rowObject X Y j))
    (Fin.cases (fun _ => C.id X) (fun _ _ => f))
    (fun i => Fin.cases (fun step => False.elim (Nat.not_succ_le_zero i.val step.down)) (fun _ _ => C.id Y))) i j

private theorem rowArrow_marked (f : C.Hom X Y) (weak : M.weak f) {i j : Fin 2}
    (step : (Nerve.ordinal 1).Hom i j) : M.weak (rowArrow f step) := by
  rcases row_cases i with rfl | rfl <;> rcases row_cases j with rfl | rfl
  · exact M.identity X
  · exact weak
  · exact (Nat.not_succ_le_zero 0 step.down).elim
  · exact M.identity Y

/-- The original marked arrow, drawn vertically between the two rows. -/
def markedArrowColumn (f : C.Hom X Y) (weak : M.weak f) : Column M 1 where
  diagram := {
    obj := rowObject X Y
    map := rowArrow f
    map_id := fun i => by rcases row_cases i with rfl | rfl <;> rfl
    map_comp := fun {i j k} first next => by
      rcases row_cases i with rfl | rfl <;> rcases row_cases j with rfl | rfl <;> rcases row_cases k with rfl | rfl
      all_goals first
        | exact (Nat.not_succ_le_zero 0 first.down).elim
        | exact (Nat.not_succ_le_zero 0 next.down).elim
        | exact (C.id_then _).symm
        | exact (C.then_id _).symm }
  marked := rowArrow_marked M f weak

private def enter (f : C.Hom X Y) (weak : M.weak f) :
    Column.Hom (Column.constant M 1 X) (markedArrowColumn M f weak) where
  component := Fin.cases (C.id X) (fun _ => f)
  natural := fun {i j} step => by
    rcases row_cases i with rfl | rfl <;> rcases row_cases j with rfl | rfl
    · rfl
    · rfl
    · exact (Nat.not_succ_le_zero 0 step.down).elim
    · exact (C.id_then f).trans (C.then_id f).symm

private def leave (f : C.Hom X Y) (weak : M.weak f) :
    Column.Hom (markedArrowColumn M f weak) (Column.constant M 1 Y) where
  component := Fin.cases f (fun _ => C.id Y)
  natural := fun {i j} step => by
    rcases row_cases i with rfl | rfl <;> rcases row_cases j with rfl | rfl
    · exact (C.id_then f).trans (C.then_id f).symm
    · rfl
    · exact (Nat.not_succ_le_zero 0 step.down).elim
    · rfl

private theorem enter_marked (f : C.Hom X Y) (weak : M.weak f) :
    (Column.marking M 1).weak (enter M f weak) := fun i =>
  Fin.cases (motive := fun i => M.weak ((enter M f weak).component i)) (M.identity X) (fun _ => weak) i

private theorem leave_marked (f : C.Hom X Y) (weak : M.weak f) :
    (Column.marking M 1).weak (leave M f weak) := fun i =>
  Fin.cases (motive := fun i => M.weak ((leave M f weak).component i)) weak (fun _ => M.identity Y) i

private def leftWord (f : C.Hom X Y) (weak : M.weak f) :
    Word (Column.marking M 1) (Column.constant M 1 X) (Column.constant M 1 X) :=
  .cons .forward (enter M f weak) (.cons .backward ⟨enter M f weak, enter_marked M f weak⟩ (.nil _))

private def rightWord (f : C.Hom X Y) (weak : M.weak f) :
    Word (Column.marking M 1) (Column.constant M 1 Y) (Column.constant M 1 Y) :=
  .cons .backward ⟨leave M f weak, leave_marked M f weak⟩ (.cons .forward (leave M f weak) (.nil _))

/-- The two endpoints enter and leave the literal marked column
    used in the original inverse homotopies. -/
abbrev enterMarkedColumn (f : C.Hom X Y) (weak : M.weak f) := enter M f weak
abbrev leaveMarkedColumn (f : C.Hom X Y) (weak : M.weak f) := leave M f weak

abbrev forwardBackwardWord (f : C.Hom X Y) (weak : M.weak f) := leftWord M f weak
abbrev backwardForwardWord (f : C.Hom X Y) (weak : M.weak f) := rightWord M f weak

/-- Composition of two specified points in the hammock mapping spaces. -/
noncomputable def composePoints (left : Simplicial.Map Simplicial.Point (mappingSpace M X Y))
    (right : Simplicial.Map Simplicial.Point (mappingSpace M Y Z)) :
    Simplicial.Map Simplicial.Point (mappingSpace M X Z) where
  apply point := (composition M X Y Z).apply (left.apply point, right.apply point)
  natural shape point := by
    change (composition M X Y Z).apply
      (left.apply ((Simplicial.Point).restrict shape point), right.apply ((Simplicial.Point).restrict shape point)) = _
    rw [left.natural, right.natural]
    exact (composition M X Y Z).natural shape (left.apply point, right.apply point)

private theorem reduce_two_units {n : Nat} (source : Column M n) (first next : Direction) :
    Word.reduce (.cons first (Edge.identity (Column.marking M n) first source)
      (.cons next (Edge.identity (Column.marking M n) next source) (Word.nil (M := Column.marking M n) source))) =
      Word.Reduced.identity (M := Column.marking M n) source :=
  (Word.reduce_eq_of_steps (.more (.drop first _) (.single (.drop next _)))).trans
    (Word.reduce_reduced (Word.Reduced.identity (M := Column.marking M n) source))

/-- The forward column followed by the backward column is connected
    to the length-zero hammock by the original weak arrow as an interior
    vertical column. -/
noncomputable def forwardBackward (f : C.Hom X Y) (weak : M.weak f) :
    Simplicial.Homotopy (unit M X) (composePoints M (forward M f) (backward M f weak)) where
  value _ time := (restriction M time).map (Word.reduce (leftWord M f weak))
  zero {_} _ := (restrict_word M _ (leftWord M f weak)).trans (reduce_two_units M _ .forward .backward)
  one {n} _ := (restrict_word M _ (leftWord M f weak)).trans
    (Word.reduce_append (forwardWord M n f) (backwardWord M n f weak)).symm
  natural shape _ time := (restriction_comp M shape time (Word.reduce (leftWord M f weak))).symm

/-- The other composite has a homotopy to the other length-zero
    hammock, using the same vertical arrow with its original direction. -/
noncomputable def backwardForward (f : C.Hom X Y) (weak : M.weak f) :
    Simplicial.Homotopy (composePoints M (backward M f weak) (forward M f)) (unit M Y) where
  value _ time := (restriction M time).map (Word.reduce (rightWord M f weak))
  zero {n} _ := (restrict_word M _ (rightWord M f weak)).trans
    (Word.reduce_append (backwardWord M n f weak) (forwardWord M n f)).symm
  one {_} _ := (restrict_word M _ (rightWord M f weak)).trans (reduce_two_units M _ .backward .forward)
  natural shape _ time := (restriction_comp M shape time (Word.reduce (rightWord M f weak))).symm

variable (V : C.Obj)

/-- Postcompose an arbitrary degree of the mapping space with a
    specified point of the next mapping space. -/
noncomputable def postPoint (point : Simplicial.Map Simplicial.Point (mappingSpace M X Y)) :
    Simplicial.Map (mappingSpace M V X) (mappingSpace M V Y) where
  apply word := (composition M V X Y).apply (word, point.apply PUnit.unit)
  natural shape word := by
    have same := point.natural shape PUnit.unit
    exact (congrArg (fun vertex => (composition M V X Y).apply
      ((mappingSpace M V X).restrict shape word, vertex)) same).trans
      ((composition M V X Y).natural shape (word, point.apply PUnit.unit))

private theorem postPoint_unit :
    postPoint M V (unit M X) = Simplicial.Map.identity (mappingSpace M V X) :=
  Simplicial.Map.ext (fun word => right_unit M word)

private theorem postPoint_comp (left : Simplicial.Map Simplicial.Point (mappingSpace M X Y))
    (right : Simplicial.Map Simplicial.Point (mappingSpace M Y Z)) :
    (postPoint M V left).thenMap (postPoint M V right) = postPoint M V (composePoints M left right) :=
  Simplicial.Map.ext (fun word => associative M word (left.apply PUnit.unit) (right.apply PUnit.unit))

/-- A homotopy of postcomposed points induces a homotopy of maps on
    the entire hammock mapping space. -/
noncomputable def postPointHomotopy {first next : Simplicial.Map Simplicial.Point (mappingSpace M X Y)}
    (homotopy : Simplicial.Homotopy first next) :
    Simplicial.Homotopy (postPoint M V first) (postPoint M V next) where
  value word time := (composition M V X Y).apply (word, homotopy.value PUnit.unit time)
  zero word := congrArg (fun vertex => (composition M V X Y).apply (word, vertex)) (homotopy.zero PUnit.unit)
  one word := congrArg (fun vertex => (composition M V X Y).apply (word, vertex)) (homotopy.one PUnit.unit)
  natural shape word time :=
    (congrArg (fun vertex => (composition M V X Y).apply ((mappingSpace M V X).restrict shape word, vertex))
      (homotopy.natural shape PUnit.unit time)).trans
      ((composition M V X Y).natural shape (word, homotopy.value PUnit.unit time))

/-- The actual maps postcomposing with a marked arrow and with its
    backwards word are simplicial homotopy inverses. -/
noncomputable def postForwardBackward (f : C.Hom X Y) (weak : M.weak f) :
    Simplicial.Homotopy (Simplicial.Map.identity (mappingSpace M V X))
      ((postPoint M V (forward M f)).thenMap (postPoint M V (backward M f weak))) := by
  rw [postPoint_comp, ← postPoint_unit]
  exact postPointHomotopy M V (forwardBackward M f weak)

noncomputable def postBackwardForward (f : C.Hom X Y) (weak : M.weak f) :
    Simplicial.Homotopy ((postPoint M V (backward M f weak)).thenMap (postPoint M V (forward M f)))
      (Simplicial.Map.identity (mappingSpace M V Y)) := by
  rw [postPoint_comp, ← postPoint_unit]
  exact postPointHomotopy M V (backwardForward M f weak)

/-- Precompose with a specified point while retaining the other endpoint. -/
noncomputable def prePoint (point : Simplicial.Map Simplicial.Point (mappingSpace M X Y)) :
    Simplicial.Map (mappingSpace M Y V) (mappingSpace M X V) where
  apply word := (composition M X Y V).apply (point.apply PUnit.unit, word)
  natural shape word := by
    have same := point.natural shape PUnit.unit
    exact (congrArg (fun vertex => (composition M X Y V).apply
      (vertex, (mappingSpace M Y V).restrict shape word)) same).trans
      ((composition M X Y V).natural shape (point.apply PUnit.unit, word))

private theorem prePoint_unit :
    prePoint M V (unit M X) = Simplicial.Map.identity (mappingSpace M X V) :=
  Simplicial.Map.ext (fun word => left_unit M word)

private theorem prePoint_comp (left : Simplicial.Map Simplicial.Point (mappingSpace M X Y))
    (right : Simplicial.Map Simplicial.Point (mappingSpace M Y Z)) :
    (prePoint M V right).thenMap (prePoint M V left) = prePoint M V (composePoints M left right) :=
  Simplicial.Map.ext (fun word => (associative M (left.apply PUnit.unit) (right.apply PUnit.unit) word).symm)

/-- A homotopy of precomposed points induces a homotopy of maps on
    the entire hammock mapping space. -/
noncomputable def prePointHomotopy {first next : Simplicial.Map Simplicial.Point (mappingSpace M X Y)}
    (homotopy : Simplicial.Homotopy first next) :
    Simplicial.Homotopy (prePoint M V first) (prePoint M V next) where
  value word time := (composition M X Y V).apply (homotopy.value PUnit.unit time, word)
  zero word := congrArg (fun vertex => (composition M X Y V).apply (vertex, word)) (homotopy.zero PUnit.unit)
  one word := congrArg (fun vertex => (composition M X Y V).apply (vertex, word)) (homotopy.one PUnit.unit)
  natural shape word time :=
    (congrArg (fun vertex => (composition M X Y V).apply (vertex, (mappingSpace M Y V).restrict shape word))
      (homotopy.natural shape PUnit.unit time)).trans
      ((composition M X Y V).natural shape (homotopy.value PUnit.unit time, word))

/-- Precomposition with a marked arrow and with its backwards column
    gives two simplicial homotopy inverses. -/
noncomputable def preForwardBackward (f : C.Hom X Y) (weak : M.weak f) :
    Simplicial.Homotopy (Simplicial.Map.identity (mappingSpace M X V))
      ((prePoint M V (backward M f weak)).thenMap (prePoint M V (forward M f))) := by
  rw [prePoint_comp, ← prePoint_unit]
  exact prePointHomotopy M V (forwardBackward M f weak)

noncomputable def preBackwardForward (f : C.Hom X Y) (weak : M.weak f) :
    Simplicial.Homotopy ((prePoint M V (forward M f)).thenMap (prePoint M V (backward M f weak)))
      (Simplicial.Map.identity (mappingSpace M Y V)) := by
  rw [prePoint_comp, ← prePoint_unit]
  exact prePointHomotopy M V (backwardForward M f weak)

end SyntacticCwF.Hammock

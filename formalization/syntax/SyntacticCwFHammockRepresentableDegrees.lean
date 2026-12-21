import SyntacticCwFHammockFinalForward

namespace SyntacticCwF.Hammock.RepresentableDegrees

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor Transformation)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open Word.FinalForward (Prefix tip decompose assemble assemble_decompose decompose_assemble assemble_post)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (M : Marking C) (X : C.Obj)

private def toLast {n : Nat} (i : Fin (n+1)) : (Nerve.ordinal n).Hom i (Fin.last n) := ⟨Nat.le_of_lt_succ i.isLt⟩

/-- The exact right leg of a column into a constant column is
    determined by its original last row. -/
def nameLast {n : Nat} {A : Column M n} {Y : C.Obj} (f : C.Hom (A.diagram.obj (Fin.last n)) Y) :
    Column.Hom A (Column.constant M n Y) where
  component i := C.thenDo (A.diagram.map (toLast i)) f
  natural {_i j} step :=
    (C.assoc _ _ _).symm.trans ((congrArg (fun w => C.thenDo w f)
      ((A.diagram.map_comp step (toLast j)).symm.trans (congrArg A.diagram.map (Subsingleton.elim _ _)))).trans
        (C.then_id _).symm)

@[simp] theorem nameLast_reads {n : Nat} {A : Column M n} {Y : C.Obj} (f : C.Hom (A.diagram.obj (Fin.last n)) Y) :
    (nameLast M f).component (Fin.last n) = f := by
  change C.thenDo (A.diagram.map (toLast (Fin.last n))) f = f
  have here : toLast (Fin.last n) = (Nerve.ordinal n).id (Fin.last n) := Subsingleton.elim _ _
  exact (congrArg (fun edge => C.thenDo (A.diagram.map edge) f) here).trans
    ((congrArg (fun q => C.thenDo q f) (A.diagram.map_id _)).trans (C.id_then _))

@[simp] theorem readLast_names {n : Nat} {A : Column M n} {Y : C.Obj} (arrow : Column.Hom A (Column.constant M n Y)) :
    nameLast M (arrow.component (Fin.last n)) = arrow :=
  Column.hom_ext fun i => (arrow.natural (toLast i)).trans (C.then_id _)

/-- A generator is the actual reduced prefix with no trailing
    forward column, with its original terminal column retained. -/
abbrev Generator (n : Nat) := Prefix (Column.marking M n) (Column.constant M n X)

abbrev domain {n : Nat} (g : Generator M X n) : C.Obj := (tip g).diagram.obj (Fin.last n)

abbrev Names (Y : C.Obj) (n : Nat) := Σ g : Generator M X n, C.Hom (domain M X g) Y

/-- Read the literal prefix and the original last-row hom. This chart
    is on actual reduced simplices, before realization. -/
def read {Y : C.Obj} {n : Nat} (w : Grade M n X Y) : Names M X Y n :=
  let data := decompose w
  ⟨data.1, data.2.component (Fin.last n)⟩

def write {Y : C.Obj} {n : Nat} (data : Names M X Y n) : Grade M n X Y :=
  assemble ⟨data.1, nameLast M data.2⟩

theorem read_write {Y : C.Obj} {n : Nat} (data : Names M X Y n) : read M X (write M X data) = data := by
  obtain ⟨g, f⟩ := data
  unfold read write
  erw [decompose_assemble]
  exact congrArg (Sigma.mk g) (nameLast_reads M f)

theorem write_read {Y : C.Obj} {n : Nat} (w : Grade M n X Y) : write M X (read M X w) = w := by
  unfold write read
  erw [readLast_names]
  exact assemble_decompose w

/-- The actual forward target action acts only on the represented
    right arrow in this degreewise coproduct. -/
theorem write_post {Y Z : C.Obj} {n : Nat} (g : Generator M X n) (f : C.Hom (domain M X g) Y) (h : C.Hom Y Z) :
    (postPoint M X (forward M h)).apply (write M X ⟨g, f⟩) = write M X ⟨g, C.thenDo f h⟩ := by
  have composeNames : Column.thenDo (nameLast M f) (Column.constantHom M n h) = nameLast M (C.thenDo f h) :=
    Column.hom_ext fun i => C.assoc _ _ _
  change Word.reduce ((write M X ⟨g, f⟩).val.append (Word.reduce (forwardWord M n h)).val) = _
  exact (Word.reduce_append_right _ _).trans ((assemble_post ⟨g, nameLast M f⟩ (Column.constantHom M n h)).trans
    (congrArg (fun leg => assemble ⟨g, leg⟩) composeNames))

theorem read_post {Y Z : C.Obj} {n : Nat} (w : Grade M n X Y) (h : C.Hom Y Z) :
    read M X ((postPoint M X (forward M h)).apply w) =
      ⟨(read M X w).1, C.thenDo (read M X w).2 h⟩ := by
  let r := read M X w
  exact (congrArg (fun x => read M X ((postPoint M X (forward M h)).apply x)) (write_read M X w).symm).trans
    ((congrArg (read M X) (write_post M X r.1 r.2 h)).trans (read_write M X _))

/-- The generator and final arrow selected by any ordinal
    restriction. The identity right leg probes the exact choice. -/
def restrictedGenerator {m n : Nat} (a : Nerve.OrdinalMap m n) (g : Generator M X n) : Names M X (domain M X g) m :=
  read M X ((restriction M a).map (write M X ⟨g, C.id _⟩))

/-- Restricting arbitrary hammock degrees changes the generator and
    composes the old terminal leg with exactly its induced arrow. -/
theorem write_restrict {Y : C.Obj} {m n : Nat} (a : Nerve.OrdinalMap m n) (g : Generator M X n) (f : C.Hom (domain M X g) Y) :
    (restriction M a).map (write M X ⟨g, f⟩) =
      write M X ⟨(restrictedGenerator M X a g).1, C.thenDo (restrictedGenerator M X a g).2 f⟩ := by
  let original := write M X ⟨g, C.id (domain M X g)⟩
  have start : (postPoint M X (forward M f)).apply original = write M X ⟨g, f⟩ :=
    (write_post M X g (C.id _) f).trans (congrArg (fun k => write M X ⟨g, k⟩) (C.id_then f))
  let newer := restrictedGenerator M X a g
  exact (congrArg ((restriction M a).map) start).symm.trans
    (((postPoint M X (forward M f)).natural a original).symm.trans
      ((congrArg (postPoint M X (forward M f)).apply (write_read M X ((restriction M a).map original)).symm).trans
        (write_post M X newer.1 newer.2 f)))

theorem read_restrict {Y : C.Obj} {m n : Nat} (a : Nerve.OrdinalMap m n) (w : Grade M n X Y) :
    read M X ((restriction M a).map w) =
      ⟨(restrictedGenerator M X a (read M X w).1).1, C.thenDo (restrictedGenerator M X a (read M X w).1).2 (read M X w).2⟩ :=
  (congrArg (fun p => read M X ((restriction M a).map p)) (write_read M X w).symm).trans
    ((congrArg (read M X) (write_restrict M X a _ _)).trans (read_write M X _))

end
end SyntacticCwF.Hammock.RepresentableDegrees

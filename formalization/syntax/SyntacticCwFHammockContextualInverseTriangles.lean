import SyntacticCwFHammockInverseTriangles

namespace SyntacticCwF.Hammock.ContextualInverseTriangles

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.Glue.Sections.SignatureBisimplicialSkeletalAttachment (representable)
open InverseTriangles (forwardTriangle backwardTriangle edge01 edge12 edge02)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (M : Marking C) {A X Y B : C.Obj}

abbrev Contexts (A X Y B : C.Obj) (T : Simplicial.{u}) :=
  simplicialProduct (mappingSpace M A X) (simplicialProduct T (mappingSpace M Y B))

/-- Insert a central reduced hammock between any two original
    reduced hammocks in the same simplex degree. -/
def insert {n : Nat} (left : Grade M n A X) (middle : Grade M n X Y) (right : Grade M n Y B) :
    Grade M n A B :=
  (composition M A Y B).apply ((composition M A X Y).apply (left, middle), right)

private theorem insert_restrict {m n : Nat} (shape : Nerve.OrdinalMap m n)
    (left : Grade M n A X) (middle : Grade M n X Y) (right : Grade M n Y B) :
    insert M ((mappingSpace M A X).restrict shape left) ((mappingSpace M X Y).restrict shape middle)
      ((mappingSpace M Y B).restrict shape right) =
      (mappingSpace M A B).restrict shape (insert M left middle right) :=
  (congrArg (fun x => (composition M A Y B).apply (x, (mappingSpace M Y B).restrict shape right))
    ((composition M A X Y).natural shape (left, middle))).trans
      ((composition M A Y B).natural shape ((composition M A X Y).apply (left, middle), right))

/-- The finite insertion uses the actual simplicial composition with
    the complete prefix and continuation, not a pointwise replacement
    of either surrounding context. -/
def inContext {T : Simplicial.{u}} (motion : Simplicial.Map T (mappingSpace M X Y)) :
    Simplicial.Map (Contexts M A X Y B T) (mappingSpace M A B) where
  apply s := insert M s.1 (motion.apply s.2.1) s.2.2
  natural shape s :=
    (congrArg (fun value =>
      insert M ((mappingSpace M A X).restrict shape s.1) value ((mappingSpace M Y B).restrict shape s.2.2))
      (motion.natural shape s.2.1)).trans (insert_restrict M shape s.1 (motion.apply s.2.1) s.2.2)

/-- An actual homotopy may be inserted into both surrounding
    hammocks, with all original vertical refinements still present. -/
def homotopy {T : Simplicial.{u}} {first next : Simplicial.Map T (mappingSpace M X Y)}
    (middle : Simplicial.Homotopy first next) :
    Simplicial.Homotopy (inContext M (A := A) (B := B) first) (inContext M next) where
  value s time := insert M s.1 (middle.value s.2.1 time) s.2.2
  zero s := congrArg (fun value => insert M s.1 value s.2.2) (middle.zero s.2.1)
  one s := congrArg (fun value => insert M s.1 value s.2.2) (middle.one s.2.1)
  natural shape s time :=
    (congrArg (fun value =>
      insert M ((mappingSpace M A X).restrict shape s.1) value ((mappingSpace M Y B).restrict shape s.2.2))
      (middle.natural shape s.2.1 time)).trans
        (insert_restrict M shape s.1 (middle.value s.2.1 time) s.2.2)

variable (f : C.Hom X Y) (marked : M.weak f)

abbrev inForwardContext :=
  inContext M (A := A) (B := B) (forwardTriangle M f marked)

abbrev inBackwardContext :=
  inContext M (A := A) (B := B) (backwardTriangle M f marked)

theorem forward_first_context {n : Nat} (time : Nerve.OrdinalMap n 1)
    (left : Grade M n A X) (right : Grade M n Y B) :
    (inForwardContext M f marked).apply (left, ⟨time.comp edge01⟩, right) =
      insert M left ((composition M X X Y).apply
        ((forwardBackward M f marked).value PUnit.unit time, (forward M f).apply PUnit.unit)) right :=
  congrArg (fun mid => insert M left mid right) (InverseTriangles.forward_first M f marked time)

theorem forward_last_context {n : Nat} (time : Nerve.OrdinalMap n 1)
    (left : Grade M n A X) (right : Grade M n Y B) :
    (inForwardContext M f marked).apply (left, ⟨time.comp edge12⟩, right) =
      insert M left ((composition M X Y Y).apply
        ((forward M f).apply PUnit.unit, (backwardForward M f marked).value PUnit.unit time)) right :=
  congrArg (fun mid => insert M left mid right) (InverseTriangles.forward_last M f marked time)

theorem forward_skip_context {n : Nat} (time : Nerve.OrdinalMap n 1)
    (left : Grade M n A X) (right : Grade M n Y B) :
    (inForwardContext M f marked).apply (left, ⟨time.comp edge02⟩, right) =
      insert M left ((forward M f).apply PUnit.unit) right :=
  congrArg (fun mid => insert M left mid right) (InverseTriangles.forward_skip M f marked time)

theorem backward_first_context {n : Nat} (time : Nerve.OrdinalMap n 1)
    (left : Grade M n A Y) (right : Grade M n X B) :
    (inBackwardContext M f marked).apply (left, ⟨time.comp edge01⟩, right) =
      insert M left ((composition M Y X X).apply
        ((backward M f marked).apply PUnit.unit, (forwardBackward M f marked).value PUnit.unit time)) right :=
  congrArg (fun mid => insert M left mid right) (InverseTriangles.backward_first M f marked time)

theorem backward_last_context {n : Nat} (time : Nerve.OrdinalMap n 1)
    (left : Grade M n A Y) (right : Grade M n X B) :
    (inBackwardContext M f marked).apply (left, ⟨time.comp edge12⟩, right) =
      insert M left ((composition M Y Y X).apply
        ((backwardForward M f marked).value PUnit.unit time, (backward M f marked).apply PUnit.unit)) right :=
  congrArg (fun mid => insert M left mid right) (InverseTriangles.backward_last M f marked time)

theorem backward_skip_context {n : Nat} (time : Nerve.OrdinalMap n 1)
    (left : Grade M n A Y) (right : Grade M n X B) :
    (inBackwardContext M f marked).apply (left, ⟨time.comp edge02⟩, right) =
      insert M left ((backward M f marked).apply PUnit.unit) right :=
  congrArg (fun mid => insert M left mid right) (InverseTriangles.backward_skip M f marked time)

end
end SyntacticCwF.Hammock.ContextualInverseTriangles

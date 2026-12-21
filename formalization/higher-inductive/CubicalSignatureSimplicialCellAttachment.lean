import CubicalSignatureSimplicialBoundaryProduct

namespace NatCubical.Glue.Sections.SignatureSimplicialCellAttachment

open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialFiltrationLifting (Pushout Lifts)
open SignatureSimplicialBoundaryProduct (Subobject)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve
  (OrdinalMap)

universe u

noncomputable section

variable {A : Simplicial.{u}} {I : Type u}

/-- Each attaching map is defined on an actual subpresheaf of a cell. -/
structure Family (A : Simplicial.{u}) (I : Type u) where
  cell : I → Simplicial.{u}
  boundary : ∀ i, Subobject (cell i)
  attach : ∀ i, Simplicial.Map (boundary i).domain A

namespace Family

variable (F : Family A I)

abbrev boundaries := Simplicial.sum (fun i => (F.boundary i).domain)
abbrev cells := Simplicial.sum F.cell

def boundaryInclusion : Simplicial.Map F.boundaries F.cells :=
  Simplicial.sumMap (fun i => (F.boundary i).include_)

def attachingMap : Simplicial.Map F.boundaries A where
  apply x := (F.attach x.1).apply x.2
  natural a x := (F.attach x.1).natural a x.2

/-- The cells outside the boundary remain tagged by their generator. -/
structure NewSimplex (n : Nat) where
  index : I
  value : (F.cell index).grade n
  outside : ¬ (F.boundary index).holds value

abbrev Grade (n : Nat) := A.grade n ⊕ F.NewSimplex n

def put {n : Nat} (i : I) (x : (F.cell i).grade n) : F.Grade n := by
  classical
  exact if inside : (F.boundary i).holds x then .inl ((F.attach i).apply ⟨x, inside⟩) else .inr ⟨i, x, inside⟩

theorem put_inside {n : Nat} (i : I) (x : (F.cell i).grade n) (inside : (F.boundary i).holds x) :
    F.put i x = .inl ((F.attach i).apply ⟨x, inside⟩) := by
  unfold put
  rw [dite_eq_left inside]

theorem put_outside {n : Nat} (i : I) (x : (F.cell i).grade n) (outside : ¬ (F.boundary i).holds x) :
    F.put i x = .inr ⟨i, x, outside⟩ := by
  unfold put
  rw [dite_eq_right outside]

def restrict {m n : Nat} (a : OrdinalMap m n) : F.Grade n → F.Grade m
  | .inl old => .inl (A.restrict a old)
  | .inr fresh => F.put fresh.index ((F.cell fresh.index).restrict a fresh.value)

theorem put_restrict {m n : Nat} (a : OrdinalMap m n) (i : I) (x : (F.cell i).grade n) :
    F.restrict a (F.put i x) = F.put i ((F.cell i).restrict a x) := by
  by_cases inside : (F.boundary i).holds x
  · have after := (F.boundary i).restrict a x inside
    rw [F.put_inside i x inside, F.put_inside i _ after]
    exact congrArg Sum.inl ((F.attach i).natural a ⟨x, inside⟩).symm
  · rw [F.put_outside i x inside]
    rfl

/-- Simultaneous attachment has a normal form: an old simplex, or a
    specified new cell simplex not in its original attaching boundary. -/
def attachment : Simplicial.{u} where
  grade := F.Grade
  restrict := F.restrict
  ident x := by
    cases x with
    | inl old => exact congrArg Sum.inl (A.ident old)
    | inr fresh =>
      exact (congrArg (F.put fresh.index) ((F.cell fresh.index).ident fresh.value)).trans
        (F.put_outside fresh.index fresh.value fresh.outside)
  comp a b x := by
    cases x with
    | inl old => exact congrArg Sum.inl (A.comp a b old)
    | inr fresh =>
      exact (F.put_restrict a fresh.index ((F.cell fresh.index).restrict b fresh.value)).trans
        (congrArg (F.put fresh.index) ((F.cell fresh.index).comp a b fresh.value))

def oldInclusion : Simplicial.Map A F.attachment := ⟨Sum.inl, fun _ _ => rfl⟩

theorem old_injective {n : Nat} : Function.Injective (F.oldInclusion.apply (n := n)) := fun _ _ same => Sum.inl.inj same

def cellInclusion : Simplicial.Map F.cells F.attachment where
  apply x := F.put x.1 x.2
  natural a x := (F.put_restrict a x.1 x.2).symm

section Universal

variable {Z : Simplicial.{u}} (old : Simplicial.Map A Z) (new : Simplicial.Map F.cells Z)
  (agrees : F.attachingMap.thenMap old = F.boundaryInclusion.thenMap new)

def read {n : Nat} : F.Grade n → Z.grade n
  | .inl value => old.apply value
  | .inr fresh => new.apply ⟨fresh.index, fresh.value⟩

include agrees in
theorem read_put {n : Nat} (i : I) (x : (F.cell i).grade n) :
    F.read old new (F.put i x) = new.apply ⟨i, x⟩ := by
  by_cases inside : (F.boundary i).holds x
  · rw [F.put_inside i x inside]
    exact congrArg (fun map : Simplicial.Map F.boundaries Z => map.apply (n := n) ⟨i, ⟨x, inside⟩⟩) agrees
  · rw [F.put_outside i x inside]
    rfl

include agrees in
def glue : Simplicial.Map F.attachment Z where
  apply := F.read old new
  natural a x := by
    cases x with
    | inl value => exact old.natural a value
    | inr fresh =>
      exact (F.read_put old new agrees fresh.index ((F.cell fresh.index).restrict a fresh.value)).trans
        (new.natural a ⟨fresh.index, fresh.value⟩)

end Universal

/-- This is the actual pushout of the chosen indexed coproduct of
    subpresheaf inclusions, not a replacement with the same points. -/
def pushout : Pushout F.attachingMap F.boundaryInclusion F.oldInclusion F.cellInclusion where
  square := Simplicial.Map.ext fun x => (F.put_inside x.1 x.2.val x.2.property).symm
  glue old new agrees := F.glue old new agrees
  readsLeft _ _ _ := rfl
  readsRight old new agrees := Simplicial.Map.ext fun x => F.read_put old new agrees x.1 x.2
  unique first next agreeOld agreeNew := by
    apply Simplicial.Map.ext
    intro n x
    cases x with
    | inl value => exact congrArg (fun map : Simplicial.Map A _ => map.apply (n := n) value) agreeOld
    | inr fresh =>
      have reads := congrArg (fun map : Simplicial.Map F.cells _ => map.apply (n := n) ⟨fresh.index, fresh.value⟩) agreeNew
      exact (congrArg first.apply (F.put_outside fresh.index fresh.value fresh.outside)).symm.trans
        (reads.trans (congrArg next.apply (F.put_outside fresh.index fresh.value fresh.outside)))

def liftOld {E T : Simplicial.{u}} (test : Simplicial.Map E T)
    (lifts : ∀ i, Lifts (F.boundary i).include_ test) : Lifts F.oldInclusion test :=
  F.pushout.lift test (Lifts.sums (fun i => (F.boundary i).include_) lifts)

end Family
end
end NatCubical.Glue.Sections.SignatureSimplicialCellAttachment

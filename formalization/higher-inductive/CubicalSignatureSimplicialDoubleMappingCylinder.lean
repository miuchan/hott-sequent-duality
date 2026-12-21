import CubicalSignatureSimplicialFiltrationLifting
import CubicalSignatureBisimplicialSkeletalAttachment

namespace NatCubical.Glue.Sections.SignatureSimplicialDoubleMappingCylinder

open SignatureSimplicialRealization (Simplicial Bisimplicial)
open SignatureSimplicialFiltrationLifting (Pushout)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve
  (OrdinalMap constantTime)

universe u

noncomputable section

/-- The two arrows of an ordinary simplicial pushout span. -/
structure Span where
  centre : Simplicial.{u}
  left : Simplicial.{u}
  right : Simplicial.{u}
  toLeft : Simplicial.Map centre left
  toRight : Simplicial.Map centre right

structure SpanMap (S T : Span.{u}) where
  centre : Simplicial.Map S.centre T.centre
  left : Simplicial.Map S.left T.left
  right : Simplicial.Map S.right T.right
  readsLeft : S.toLeft.thenMap left = centre.thenMap T.toLeft
  readsRight : S.toRight.thenMap right = centre.thenMap T.toRight

structure Cocone (S : Span.{u}) (P : Simplicial.{u}) where
  left : Simplicial.Map S.left P
  right : Simplicial.Map S.right P
  agrees : S.toLeft.thenMap left = S.toRight.thenMap right

variable (S : Span.{u})

/-- The two endpoints and the genuinely nonconstant clocks in an outer degree. -/
inductive Slot (n : Nat) : Type u where
  | left
  | right
  | middle (clock : OrdinalMap n 1) (notZero : clock ≠ constantTime n false) (notOne : clock ≠ constantTime n true)

def cell {n : Nat} : Slot.{u} n → Simplicial.{u}
  | .left => S.left
  | .right => S.right
  | .middle .. => S.centre

abbrev row (n : Nat) : Simplicial.{u} := Simplicial.sum (I := Slot.{u} n) (cell S (n := n))

abbrev At (n d : Nat) := (row S n).grade d

abbrev left {n d : Nat} (point : S.left.grade d) : At S n d := ⟨.left, point⟩
abbrev right {n d : Nat} (point : S.right.grade d) : At S n d := ⟨.right, point⟩

theorem ends_distinct (n : Nat) : constantTime n false ≠ constantTime n true := by
  intro reads
  have same := congrArg (fun t : OrdinalMap n 1 => (t.value 0).val) reads
  contradiction

def join {n d : Nat} (point : S.centre.grade d) (time : OrdinalMap n 1) : At S n d := by
  classical
  exact if zero : time = constantTime n false then left S (S.toLeft.apply point)
    else if one : time = constantTime n true then right S (S.toRight.apply point)
    else ⟨.middle time zero one, point⟩

@[simp] theorem join_zero {n d : Nat} (point : S.centre.grade d) :
    join S point (constantTime n false) = left S (S.toLeft.apply point) := by
  simp [join]

@[simp] theorem join_one {n d : Nat} (point : S.centre.grade d) :
    join S point (constantTime n true) = right S (S.toRight.apply point) := by
  simp [join, Ne.symm (ends_distinct n)]

theorem join_middle {n d : Nat} (point : S.centre.grade d) (time : OrdinalMap n 1)
    (zero : time ≠ constantTime n false) (one : time ≠ constantTime n true) :
    join S point time = ⟨.middle time zero one, point⟩ := by
  simp [join, zero, one]
  rfl

theorem inner_join {n d e : Nat} (a : OrdinalMap e d) (point : S.centre.grade d) (time : OrdinalMap n 1) :
    (row S n).restrict a (join S point time) = join S (S.centre.restrict a point) time := by
  by_cases zero : time = constantTime n false
  · subst time
    simp only [join_zero]
    exact congrArg (left S) (S.toLeft.natural a point).symm
  · by_cases one : time = constantTime n true
    · subst time
      simp only [join_one]
      exact congrArg (right S) (S.toRight.natural a point).symm
    · rw [join_middle S point time zero one, join_middle S _ time zero one]
      rfl

def outerFace {m n : Nat} (a : OrdinalMap m n) : ∀ {d}, At S n d → At S m d
  | _, ⟨.left, point⟩ => left S point
  | _, ⟨.right, point⟩ => right S point
  | _, ⟨.middle time _ _, point⟩ => join S point (a.comp time)

theorem outer_join {m n d : Nat} (a : OrdinalMap m n) (point : S.centre.grade d) (time : OrdinalMap n 1) :
    outerFace S a (join S point time) = join S point (a.comp time) := by
  by_cases zero : time = constantTime n false
  · subst time
    rw [join_zero, show a.comp (constantTime n false) = constantTime m false from rfl, join_zero]
    rfl
  · by_cases one : time = constantTime n true
    · subst time
      rw [join_one, show a.comp (constantTime n true) = constantTime m true from rfl, join_one]
      rfl
    · rw [join_middle S point time zero one]
      rfl

private def outerRestriction {m n : Nat} (a : OrdinalMap m n) : Simplicial.Map (row S n) (row S m) where
  apply := outerFace S a
  natural shape point := by
    rcases point with ⟨slot, point⟩
    cases slot with
    | left => rfl
    | right => rfl
    | middle time _ _ => exact (inner_join S shape point (a.comp time)).symm

/-- The ordinary double mapping cylinder as a bisimplicial replacement:
    taking an outer face at a constant clock reads the appropriate leg. -/
def cylinder : Bisimplicial.{u} where
  row := row S
  restrict := outerRestriction S
  ident n := Simplicial.Map.ext fun x => by
    rcases x with ⟨slot, point⟩
    cases slot with
    | left => rfl
    | right => rfl
    | middle time zero one => exact join_middle S point time zero one
  comp a b := Simplicial.Map.ext fun x => by
    rcases x with ⟨slot, point⟩
    cases slot with
    | left => rfl
    | right => rfl
    | middle time _ _ => exact outer_join S a point (b.comp time)

variable {S} {T : Span.{u}} (f : SpanMap S T)

def component {n : Nat} (slot : Slot.{u} n) : Simplicial.Map (cell S slot) (cell T slot) :=
  match slot with
  | .left => f.left
  | .right => f.right
  | .middle .. => f.centre

theorem map_join {n d : Nat} (point : S.centre.grade d) (time : OrdinalMap n 1) :
    (Simplicial.sumMap (component f)).apply (join S point time) = join T (f.centre.apply point) time := by
  by_cases zero : time = constantTime n false
  · subst time
    simp only [join_zero]
    exact congrArg (left T) (congrArg (fun map : Simplicial.Map S.centre T.left => map.apply point) f.readsLeft)
  · by_cases one : time = constantTime n true
    · subst time
      simp only [join_one]
      exact congrArg (right T) (congrArg (fun map : Simplicial.Map S.centre T.right => map.apply point) f.readsRight)
    · rw [join_middle S point time zero one, join_middle T _ time zero one]
      rfl

def map : Bisimplicial.Map (cylinder S) (cylinder T) where
  row _ := Simplicial.sumMap (component f)
  natural a := Simplicial.Map.ext fun x => by
    rcases x with ⟨slot, point⟩
    cases slot with
    | left => rfl
    | right => rfl
    | middle time _ _ => exact map_join f point (a.comp time)

variable {P : Simplicial.{u}} (target : Cocone S P)

def componentRead {n : Nat} (slot : Slot.{u} n) : Simplicial.Map (cell S slot) P :=
  match slot with
  | .left => target.left
  | .right => target.right
  | .middle .. => S.toRight.thenMap target.right

def rowAugment (n : Nat) : Simplicial.Map (row S n) P :=
  ⟨fun x => (componentRead target x.1).apply x.2, fun a x => (componentRead target x.1).natural a x.2⟩

theorem augment_join {n d : Nat} (point : S.centre.grade d) (time : OrdinalMap n 1) :
    (rowAugment target n).apply (join S point time) = target.right.apply (S.toRight.apply point) := by
  by_cases zero : time = constantTime n false
  · subst time
    rw [join_zero]
    exact congrArg (fun map : Simplicial.Map S.centre P => map.apply point) target.agrees
  · by_cases one : time = constantTime n true
    · subst time
      rw [join_one]
      rfl
    · rw [join_middle S point time zero one]
      rfl

/-- The augmentation is constant in the outer degree on the given pushout cocone. -/
def augment : Bisimplicial.Map (cylinder S) (Bisimplicial.inner P) where
  row := rowAugment target
  natural a := Simplicial.Map.ext fun x => by
    rcases x with ⟨slot, point⟩
    cases slot with
    | left => rfl
    | right => rfl
    | middle time _ _ => exact augment_join target point (a.comp time)

theorem augment_square {Q : Simplicial.{u}} (next : Cocone T Q) (compare : Simplicial.Map P Q)
    (left : target.left.thenMap compare = f.left.thenMap next.left)
    (right : target.right.thenMap compare = f.right.thenMap next.right) :
    (map f).diagonal.thenMap (augment next).diagonal = (augment target).diagonal.thenMap compare := by
  apply Simplicial.Map.ext
  rintro d ⟨slot, point⟩
  cases slot with
  | left => exact (congrArg (fun g : Simplicial.Map S.left Q => g.apply point) left).symm
  | right => exact (congrArg (fun g : Simplicial.Map S.right Q => g.apply point) right).symm
  | middle _ _ _ =>
    exact (congrArg next.right.apply (congrArg (fun g : Simplicial.Map S.centre T.right => g.apply point) f.readsRight)).symm.trans
      (congrArg (fun g : Simplicial.Map S.right Q => g.apply (S.toRight.apply point)) right).symm

end
end NatCubical.Glue.Sections.SignatureSimplicialDoubleMappingCylinder

import CubicalSignatureSimplicialRealization

namespace NatCubical.Glue.Sections.SignatureBisimplicialInnerMappingCylinder

open SignatureSimplicialRealization (Simplicial Bisimplicial Realization)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve
  (OrdinalMap constantTime)

universe u v w

noncomputable section

namespace Row

variable {X Y : Simplicial.{u}} (f : Simplicial.Map X Y)

/-- A cylinder simplex is either an original target simplex or a
    source simplex with a time name which is not entirely zero. -/
abbrev At (X Y : Simplicial.{u}) (n : Nat) :=
  Y.grade n ⊕ (X.grade n × {time : OrdinalMap n 1 // time ≠ constantTime n false})

def join {n : Nat} (point : X.grade n) (time : OrdinalMap n 1) : At X Y n := by
  classical
  exact if visible : time = constantTime n false then Sum.inl (f.apply point) else Sum.inr (point, ⟨time, visible⟩)

theorem join_zero {n : Nat} (point : X.grade n) : join f point (constantTime n false) = Sum.inl (f.apply point) := by
  classical
  simp [join]

theorem join_nonzero {n : Nat} (point : X.grade n) (time : OrdinalMap n 1) (actual : time ≠ constantTime n false) :
    join f point time = Sum.inr (point, ⟨time, actual⟩) := by
  classical
  simp [join, actual]

private theorem constant_comp {m n : Nat} (a : OrdinalMap m n) (side : Bool) :
    a.comp (constantTime n side) = constantTime m side := rfl

def restrict {m n : Nat} (a : OrdinalMap m n) : At X Y n → At X Y m
  | .inl point => .inl (Y.restrict a point)
  | .inr (point, time) => join f (X.restrict a point) (a.comp time.val)

theorem restrict_join {m n : Nat} (a : OrdinalMap m n) (point : X.grade n) (time : OrdinalMap n 1) :
    restrict f a (join f point time) = join f (X.restrict a point) (a.comp time) := by
  classical
  by_cases visible : time = constantTime n false
  · subst time
    rw [join_zero, restrict, constant_comp, join_zero, f.natural]
  · rw [join_nonzero f point time visible]
    rfl

/-- Form the actual ordered inner simplicial mapping cylinder. -/
def cylinder : Simplicial.{u} where
  grade := At X Y
  restrict := restrict f
  ident point := by
    cases point with
    | inl point => exact congrArg Sum.inl (Y.ident point)
    | inr pair =>
      change join f (X.restrict (OrdinalMap.identity _) pair.1) pair.2.val = _
      exact (congrArg (join f · pair.2.val) (X.ident pair.1)).trans (join_nonzero f pair.1 pair.2.val pair.2.property)
  comp a b point := by
    cases point with
    | inl point => exact congrArg Sum.inl (Y.comp a b point)
    | inr pair =>
      change restrict f a (join f (X.restrict b pair.1) (b.comp pair.2.val)) =
        join f (X.restrict (a.comp b) pair.1) ((a.comp b).comp pair.2.val)
      exact (restrict_join f a (X.restrict b pair.1) (b.comp pair.2.val)).trans
        (congrArg (join f · ((a.comp b).comp pair.2.val)) (X.comp a b pair.1))

private theorem nonzero_upper (n : Nat) : constantTime n true ≠ constantTime n false := by
  intro same
  have values := congrArg (fun time : OrdinalMap n 1 => (time.value 0).val) same
  cases values

def upper : Simplicial.Map X (cylinder f) where
  apply {n} point := join f point (constantTime n true)
  natural {_m n} a point := (congrArg (join f (X.restrict a point)) (constant_comp a true).symm).trans
    (restrict_join f a point (constantTime n true)).symm

theorem upper_injective {n : Nat} : Function.Injective (@(upper f).apply n) := by
  intro first next same
  change join f first (constantTime n true) = join f next (constantTime n true) at same
  rw [join_nonzero f _ _ (nonzero_upper n), join_nonzero f _ _ (nonzero_upper n)] at same
  exact congrArg Prod.fst (Sum.inr.inj same)

def sectionMap : Simplicial.Map Y (cylinder f) := ⟨Sum.inl, fun _ _ => rfl⟩

def read {n : Nat} : At X Y n → Y.grade n
  | .inl point => point
  | .inr pair => f.apply pair.1

theorem read_join {n : Nat} (point : X.grade n) (time : OrdinalMap n 1) : read f (join f point time) = f.apply point := by
  classical
  by_cases visible : time = constantTime n false
  · subst time
    rw [join_zero, read]
  · rw [join_nonzero f point time visible, read]

def retraction : Simplicial.Map (cylinder f) Y where
  apply := read f
  natural a point := by
    cases point with
    | inl _ => rfl
    | inr pair => exact (read_join f (X.restrict a pair.1) (a.comp pair.2.val)).trans (f.natural a pair.1)

theorem section_retraction : (sectionMap f).thenMap (retraction f) = Simplicial.Map.identity Y := rfl

theorem upper_retraction : (upper f).thenMap (retraction f) = f :=
  Simplicial.Map.ext fun {n} point => read_join f point (constantTime n true)

section Square

variable {U V : Simplicial.{u}} {g : Simplicial.Map U V}
  (source : Simplicial.Map X U) (target : Simplicial.Map Y V)
  (commutes : f.thenMap target = source.thenMap g)

private def act {n : Nat} : At X Y n → At U V n
  | .inl point => .inl (target.apply point)
  | .inr pair => .inr (source.apply pair.1, pair.2)

include commutes in
private theorem act_join {n : Nat} (point : X.grade n) (time : OrdinalMap n 1) :
    act source target (join f point time) = join g (source.apply point) time := by
  classical
  by_cases visible : time = constantTime n false
  · subst time
    rw [join_zero, act, join_zero]
    exact congrArg (fun map : Simplicial.Map X V => Sum.inl (map.apply point)) commutes
  · rw [join_nonzero f point time visible, join_nonzero g (source.apply point) time visible]
    rfl

/-- Act on an inner cylinder by an actual commutative square; the
    time name remains unchanged. -/
def map : Simplicial.Map (cylinder f) (cylinder g) where
  apply := act source target
  natural a point := by
    cases point with
    | inl point => exact congrArg Sum.inl (target.natural a point)
    | inr pair =>
      exact (act_join f source target commutes (X.restrict a pair.1) (a.comp pair.2.val)).trans
        (congrArg (join g · (a.comp pair.2.val)) (source.natural a pair.1))

theorem map_join {n : Nat} (point : X.grade n) (time : OrdinalMap n 1) :
    (map f source target commutes).apply (join f point time) = join g (source.apply point) time :=
  act_join f source target commutes point time

end Square

private theorem time_ext {n : Nat} {a b : OrdinalMap n 1} (same : ∀ i, a.value i = b.value i) : a = b := by
  cases a with
  | mk av _ =>
    cases b with
    | mk bv _ =>
      have reads : av = bv := funext same
      cases reads
      rfl

/-- The connection of two ordered simplicial clocks is their
    pointwise minimum in the actual finite ordinal. -/
def meet {n : Nat} (a b : OrdinalMap n 1) : OrdinalMap n 1 where
  value i := ⟨min (a.value i).val (b.value i).val,
    Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (a.value i).isLt⟩
  mono {_i _j} order := Nat.le_min.mpr
    ⟨Nat.le_trans (Nat.min_le_left _ _) (a.mono order), Nat.le_trans (Nat.min_le_right _ _) (b.mono order)⟩

theorem meet_left_zero {n : Nat} (time : OrdinalMap n 1) : meet (constantTime n false) time = constantTime n false :=
  time_ext fun i => Fin.ext (Nat.zero_min (time.value i).val)

theorem meet_right_zero {n : Nat} (time : OrdinalMap n 1) : meet time (constantTime n false) = constantTime n false :=
  time_ext fun i => Fin.ext (Nat.min_zero (time.value i).val)

theorem meet_right_one {n : Nat} (time : OrdinalMap n 1) : meet time (constantTime n true) = time :=
  time_ext fun i => Fin.ext (Nat.min_eq_left (Nat.le_of_lt_succ (time.value i).isLt))

def sweep {n : Nat} (time : OrdinalMap n 1) : At X Y n → At X Y n
  | .inl point => .inl point
  | .inr pair => join f pair.1 (meet pair.2.val time)

theorem sweep_join {n : Nat} (time : OrdinalMap n 1) (point : X.grade n) (position : OrdinalMap n 1) :
    sweep f time (join f point position) = join f point (meet position time) := by
  classical
  by_cases visible : position = constantTime n false
  · subst position
    rw [meet_left_zero, join_zero]
    rfl
  · rw [join_nonzero f point position visible]
    rfl

theorem sweep_natural {m n : Nat} (a : OrdinalMap m n) (point : At X Y n) (time : OrdinalMap n 1) :
    sweep f (a.comp time) (restrict f a point) = restrict f a (sweep f time point) := by
  cases point with
  | inl point => rfl
  | inr pair =>
    exact (sweep_join f (a.comp time) (X.restrict a pair.1) (a.comp pair.2.val)).trans
      (restrict_join f a pair.1 (meet pair.2.val time)).symm

/-- The actual inner homotopy from retraction followed by the section
    to identity, fixing every original target simplex. -/
def contraction : Simplicial.Homotopy ((retraction f).thenMap (sectionMap f)) (Simplicial.Map.identity (cylinder f)) where
  value point time := sweep f time point
  zero {_n} point := by
    cases point with
    | inl point => rfl
    | inr pair => exact (congrArg (join f pair.1) (meet_right_zero pair.2.val)).trans (join_zero f pair.1)
  one {_n} point := by
    cases point with
    | inl point => rfl
    | inr pair =>
      exact (congrArg (join f pair.1) (meet_right_one pair.2.val)).trans
        (join_nonzero f pair.1 pair.2.val pair.2.property)
  natural := sweep_natural f

theorem sweep_map {U V : Simplicial.{u}} {g : Simplicial.Map U V}
    (source : Simplicial.Map X U) (target : Simplicial.Map Y V) (commutes : f.thenMap target = source.thenMap g)
    {n : Nat} (point : At X Y n) (time : OrdinalMap n 1) :
    (map f source target commutes).apply (sweep f time point) =
      sweep g time ((map f source target commutes).apply point) := by
  cases point with
  | inl _ => rfl
  | inr pair => exact map_join f source target commutes pair.1 (meet pair.2.val time)

end Row

section Bisimplicial

variable {X Y : Bisimplicial.{u}} (f : Bisimplicial.Map X Y)

private def restrictOuter {m n : Nat} (a : OrdinalMap m n) :
    Simplicial.Map (Row.cylinder (f.row n)) (Row.cylinder (f.row m)) :=
  Row.map (f.row n) (X.restrict a) (Y.restrict a) (f.natural a).symm

/-- Form the mapping cylinder in the inner directions only. The outer
    restrictions act on the existing source and target, keeping time. -/
def cylinder : Bisimplicial.{u} where
  row p := Row.cylinder (f.row p)
  restrict := restrictOuter f
  ident p := by
    apply Simplicial.Map.ext
    intro q point
    cases point with
    | inl point =>
      exact congrArg Sum.inl
        (congrArg (fun map : Simplicial.Map (Y.row p) (Y.row p) => map.apply point) (Y.ident p))
    | inr pair =>
      exact congrArg (fun point => Sum.inr (point, pair.2))
        (congrArg (fun map : Simplicial.Map (X.row p) (X.row p) => map.apply pair.1) (X.ident p))
  comp {l _m n} a b := by
    apply Simplicial.Map.ext
    intro q point
    cases point with
    | inl point =>
      exact congrArg Sum.inl
        (congrArg (fun map : Simplicial.Map (Y.row n) (Y.row l) => map.apply point) (Y.comp a b))
    | inr pair =>
      exact congrArg (fun point => Sum.inr (point, pair.2))
        (congrArg (fun map : Simplicial.Map (X.row n) (X.row l) => map.apply pair.1) (X.comp a b))

def upper : Bisimplicial.Map X (cylinder f) where
  row p := Row.upper (f.row p)
  natural {_m n} a := Simplicial.Map.ext fun {q} point =>
    (Row.map_join (f.row n) (X.restrict a) (Y.restrict a) (f.natural a).symm point (constantTime q true)).symm

/-- The upper inclusion is monic at every pair of simplicial degrees. -/
theorem upper_injective (outer inner : Nat) : Function.Injective (@((upper f).row outer).apply inner) :=
  Row.upper_injective (f.row outer)

def sectionMap : Bisimplicial.Map Y (cylinder f) where
  row p := Row.sectionMap (f.row p)
  natural _ := Simplicial.Map.ext fun _ => rfl

def retraction : Bisimplicial.Map (cylinder f) Y where
  row p := Row.retraction (f.row p)
  natural {m n} a := by
    apply Simplicial.Map.ext
    intro q point
    cases point with
    | inl _ => rfl
    | inr pair => exact congrArg (fun map : Simplicial.Map (X.row n) (Y.row m) => map.apply pair.1) (f.natural a)

theorem section_retraction (rank : Nat) : ((sectionMap f).row rank).thenMap ((retraction f).row rank) =
    Simplicial.Map.identity (Y.row rank) := Row.section_retraction (f.row rank)

theorem upper_retraction (rank : Nat) : ((upper f).row rank).thenMap ((retraction f).row rank) = f.row rank :=
  Row.upper_retraction (f.row rank)

theorem diagonal_section_retraction : (sectionMap f).diagonal.thenMap (retraction f).diagonal = Simplicial.Map.identity Y.diagonal :=
  Simplicial.Map.ext fun _ => rfl

theorem diagonal_upper_retraction : (upper f).diagonal.thenMap (retraction f).diagonal = f.diagonal :=
  Simplicial.Map.ext fun {n} point => Row.read_join (f.row n) point (constantTime n true)

theorem outer_homotopy {m n q : Nat} (a : OrdinalMap m n) (point : Row.At (X.row n) (Y.row n) q) (time : OrdinalMap q 1) :
    ((cylinder f).restrict a).apply (Row.sweep (f.row n) time point) =
      Row.sweep (f.row m) time (((cylinder f).restrict a).apply point) :=
  Row.sweep_map (f.row n) (X.restrict a) (Y.restrict a) (f.natural a).symm point time

/-- The inner contraction respects all outer restrictions. Hence it
    induces the actual diagonal homotopy, still fixing the section. -/
def diagonalHomotopy : Simplicial.Homotopy ((retraction f).diagonal.thenMap (sectionMap f).diagonal)
    (Simplicial.Map.identity (cylinder f).diagonal) where
  value {n} point time := Row.sweep (f.row n) time point
  zero {n} point := (Row.contraction (f.row n)).zero point
  one {n} point := (Row.contraction (f.row n)).one point
  natural {m _n} a point time :=
    (Row.sweep_natural (f.row m) a (((cylinder f).restrict a).apply point) time).trans
      (congrArg (Row.restrict (f.row m) a) (outer_homotopy f a point time).symm)

section Functoriality

variable {U V : Bisimplicial.{u}} {g : Bisimplicial.Map U V}
  (source : Bisimplicial.Map X U) (target : Bisimplicial.Map Y V)
  (commutes : ∀ n, (f.row n).thenMap (target.row n) = (source.row n).thenMap (g.row n))

/-- Arbitrary commutative squares of bisimplicial maps induce strict
    cylinder maps over the original independent time coordinate. -/
def map : Bisimplicial.Map (cylinder f) (cylinder g) where
  row n := Row.map (f.row n) (source.row n) (target.row n) (commutes n)
  natural {m n} a := by
    apply Simplicial.Map.ext
    intro q point
    cases point with
    | inl point =>
      exact congrArg Sum.inl
        (congrArg (fun map : Simplicial.Map (Y.row n) (V.row m) => map.apply point) (target.natural a))
    | inr pair =>
      exact congrArg (fun point => Sum.inr (point, pair.2))
        (congrArg (fun map : Simplicial.Map (X.row n) (U.row m) => map.apply pair.1) (source.natural a))

theorem map_upper (rank : Nat) : ((upper f).row rank).thenMap ((map f source target commutes).row rank) =
    (source.row rank).thenMap ((upper g).row rank) :=
  Simplicial.Map.ext fun {n} point => Row.map_join (f.row rank) (source.row rank) (target.row rank)
    (commutes rank) point (constantTime n true)

theorem map_section (rank : Nat) : ((sectionMap f).row rank).thenMap ((map f source target commutes).row rank) =
    (target.row rank).thenMap ((sectionMap g).row rank) := Simplicial.Map.ext fun _ => rfl

theorem map_retraction (rank : Nat) : ((map f source target commutes).row rank).thenMap ((retraction g).row rank) =
    ((retraction f).row rank).thenMap (target.row rank) := by
  apply Simplicial.Map.ext
  intro n point
  cases point with
  | inl _ => rfl
  | inr pair => exact (congrArg (fun map : Simplicial.Map (X.row rank) (V.row rank) => map.apply pair.1) (commutes rank)).symm

theorem map_identity (rank : Nat) :
    ((map f
      (show Bisimplicial.Map X X from ⟨fun _ => Simplicial.Map.identity _, fun _ => rfl⟩)
      (show Bisimplicial.Map Y Y from ⟨fun _ => Simplicial.Map.identity _, fun _ => rfl⟩)
      (fun _ => rfl)).row rank) = Simplicial.Map.identity ((cylinder f).row rank) :=
  Simplicial.Map.ext fun point => by cases point <;> rfl

theorem map_composition {A B : Bisimplicial.{u}} {h : Bisimplicial.Map A B}
    (nextSource : Bisimplicial.Map U A) (nextTarget : Bisimplicial.Map V B)
    (next : ∀ n, (g.row n).thenMap (nextTarget.row n) = (nextSource.row n).thenMap (h.row n))
    (combinedSource : Bisimplicial.Map X A) (combinedTarget : Bisimplicial.Map Y B)
    (sourceEq : ∀ n, combinedSource.row n = (source.row n).thenMap (nextSource.row n))
    (targetEq : ∀ n, combinedTarget.row n = (target.row n).thenMap (nextTarget.row n))
    (combined : ∀ n, (f.row n).thenMap (combinedTarget.row n) = (combinedSource.row n).thenMap (h.row n))
    (rank : Nat) :
    ((map f source target commutes).row rank).thenMap ((map g nextSource nextTarget next).row rank) =
      (map f combinedSource combinedTarget combined).row rank := by
  apply Simplicial.Map.ext
  intro n point
  cases point with
  | inl point => exact congrArg (fun map => Sum.inl (map.apply point)) (targetEq rank).symm
  | inr pair => exact congrArg (fun map => Sum.inr (map.apply pair.1, pair.2)) (sourceEq rank).symm

end Functoriality

section Realization

variable {T : SortCategory.{v,w}} (eval : Realization.{u,v,w} T)

private def realizesRetraction {A B : Simplicial.{u}} (retract : Simplicial.Map A B) (sectionValue : Simplicial.Map B A)
    (split : sectionValue.thenMap retract = Simplicial.Map.identity B)
    (motion : Simplicial.Homotopy (retract.thenMap sectionValue) (Simplicial.Map.identity A)) :
    Inverse (eval.functor.map retract) :=
  ⟨eval.functor.map sectionValue,
    (eval.functor.map_comp retract sectionValue).symm.trans ((eval.homotopy motion).trans (eval.functor.map_id A)),
    (eval.functor.map_comp sectionValue retract).symm.trans ((congrArg eval.functor.map split).trans (eval.functor.map_id B))⟩

def rowRetractionInverse (rank : Nat) : Inverse (eval.functor.map ((retraction f).row rank)) :=
  realizesRetraction eval ((retraction f).row rank) ((sectionMap f).row rank) (section_retraction f rank) (Row.contraction (f.row rank))

def diagonalRetractionInverse : Inverse (eval.functor.map (retraction f).diagonal) :=
  realizesRetraction eval (retraction f).diagonal (sectionMap f).diagonal (diagonal_section_retraction f) (diagonalHomotopy f)

end Realization
end Bisimplicial

end
end NatCubical.Glue.Sections.SignatureBisimplicialInnerMappingCylinder

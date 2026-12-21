import CubicalPrincipalMatchingColimit
import CubicalSignatureMixedRealization
import CubicalSignatureSimplicialFiltrationLifting

namespace NatCubical.Glue.Sections.SignatureSimplicialSequence

open PrincipalMatching (SortCategory Diagram DiagramMap SuccessorSequence)
open SignatureSimplicialRealization (Simplicial)
open SignatureMixedRealization.Mixed (constantCube)
open SignatureSimplicialFiltrationLifting (Square Lifts)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve
  (OrdinalMap)

universe u

noncomputable section

private def simplexOpposite : SortCategory.{0,0} where
  Obj := Nat
  Hom n m := OrdinalMap m n
  id := OrdinalMap.identity
  thenDo a b := b.comp a
  id_then _ := rfl
  then_id _ := rfl
  assoc _ _ _ := rfl

/-- Regard a simplicial set as a diagram of constant cubical presheaves.
    The same verified pointwise sequence colimit then gives the
    simplicial sequence colimit by taking the degree-zero cubes. -/
private def asDiagram (X : Simplicial.{u}) : Diagram.{0,0,u} simplexOpposite where
  carrier n := constantCube (X.grade n)
  arrow a := ⟨X.restrict a, fun _ _ => rfl⟩
  identity := X.ident
  compose a b x := X.comp b a x

private def asDiagramMap {X Y : Simplicial.{u}} (f : Simplicial.Map X Y) : DiagramMap (asDiagram X) (asDiagram Y) where
  component _ := ⟨f.apply, fun _ _ => rfl⟩
  commutes a x := (f.natural a x).symm

private def atVertices (X : Diagram.{0,0,u} simplexOpposite) : Simplicial.{u} where
  grade n := (X.carrier n).At 0
  restrict a := (X.arrow a).apply
  ident := X.identity
  comp a b x := X.compose b a x

private def atVerticesMap {X Y : Diagram.{0,0,u} simplexOpposite} (f : DiagramMap X Y) :
    Simplicial.Map (atVertices X) (atVertices Y) where
  apply {n} := (f.component n).apply
  natural a x := (f.commutes a x).symm

structure Chain where
  stage : Nat → Simplicial.{u}
  step : ∀ k, Simplicial.Map (stage k) (stage (k+1))

namespace Chain

variable (C : Chain.{u})

private def sequence : SuccessorSequence.{0,0,u} simplexOpposite where
  stage k := asDiagram (C.stage k)
  next k := asDiagramMap (C.step k)

private abbrev actual := C.sequence.chain

def advance {a b : Nat} (le : a ≤ b) : Simplicial.Map (C.stage a) (C.stage b) :=
  atVerticesMap (C.sequence.advance a b le)

theorem advance_refl (n : Nat) : C.advance (Nat.le_refl n) = Simplicial.Map.identity (C.stage n) :=
  Simplicial.Map.ext (fun x => C.sequence.advance_refl x)

theorem advance_step {a b : Nat} (le : a ≤ b) :
    C.advance (Nat.le_succ_of_le le) = (C.advance le).thenMap (C.step b) :=
  Simplicial.Map.ext (fun x => C.sequence.advance_step le x)

theorem advance_compose {a b c : Nat} (first : a ≤ b) (next : b ≤ c) :
    (C.advance first).thenMap (C.advance next) = C.advance (Nat.le_trans first next) :=
  Simplicial.Map.ext fun x => C.sequence.advance_compose first next x

private theorem advance_cube {a b n d : Nat} (le : a ≤ b) (x : (C.stage a).grade n) :
    ((C.sequence.advance a b le).component n).apply (d := d) x = (C.advance le).apply x := by
  induction b with
  | zero =>
    have equal := Nat.eq_zero_of_le_zero le
    subst a
    exact (C.sequence.advance_refl (d := d) x).trans (C.sequence.advance_refl (d := 0) x).symm
  | succ b previous =>
    by_cases equal : a = b+1
    · subst a
      exact (C.sequence.advance_refl (d := d) x).trans (C.sequence.advance_refl (d := 0) x).symm
    · have short := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne le equal)
      exact (C.sequence.advance_step (d := d) short x).trans
        ((congrArg (C.step b).apply (previous short)).trans (C.sequence.advance_step (d := 0) short x).symm)

def colimit : Simplicial.{u} := atVertices C.actual.colimit

def inclusion (k : Nat) : Simplicial.Map (C.stage k) C.colimit := atVerticesMap (C.actual.inclusion k)

theorem inclusion_advance {a b : Nat} (le : a ≤ b) : (C.advance le).thenMap (C.inclusion b) = C.inclusion a :=
  Simplicial.Map.ext fun x => C.actual.include_move le x

theorem inclusion_step (k : Nat) : (C.step k).thenMap (C.inclusion (k+1)) = C.inclusion k := by
  have equals := (C.advance_step (Nat.le_refl k)).trans
    (congrArg (fun f => f.thenMap (C.step k)) (C.advance_refl k))
  exact (congrArg (fun f => f.thenMap (C.inclusion (k+1))) equals).symm.trans (C.inclusion_advance (Nat.le_succ k))

theorem represented {n : Nat} (x : C.colimit.grade n) :
    ∃ a, ∃ original : (C.stage a).grade n, (C.inclusion a).apply original = x := C.actual.represented x

theorem representedFinite {count : Nat} (rank : Fin count → Nat) (x : ∀ i, C.colimit.grade (rank i)) :
    ∃ a, ∃ original : ∀ i, (C.stage a).grade (rank i), ∀ i, (C.inclusion a).apply (original i) = x i :=
  C.actual.lift_finite rank (fun _ => 0) x

theorem same_inclusion {a b n : Nat} (x : (C.stage a).grade n) (y : (C.stage b).grade n) :
    (C.inclusion a).apply x = (C.inclusion b).apply y ↔
      ∃ k, ∃ left : a ≤ k, ∃ right : b ≤ k, (C.advance left).apply x = (C.advance right).apply y :=
  C.actual.include_equal_iff x y

theorem advance_injective (monic : ∀ k n, Function.Injective ((C.step k).apply (n := n))) {a b : Nat} (le : a ≤ b)
    (n : Nat) : Function.Injective ((C.advance le).apply (n := n)) := by
  induction b with
  | zero =>
    have equal := Nat.eq_zero_of_le_zero le
    subst a
    rw [C.advance_refl]
    exact fun _ _ same => same
  | succ b previous =>
    by_cases equal : a = b + 1
    · subst a
      rw [C.advance_refl]
      exact fun _ _ same => same
    · have earlier := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne le equal)
      rw [C.advance_step earlier]
      exact (monic b n).comp (previous earlier)

theorem inclusion_injective (monic : ∀ k n, Function.Injective ((C.step k).apply (n := n))) (a n : Nat) :
    Function.Injective ((C.inclusion a).apply (n := n)) := by
  intro x y same
  obtain ⟨k, left, _, reads⟩ := (C.same_inclusion x y).mp same
  exact C.advance_injective monic left n reads

theorem ext {T : Simplicial.{u}} {f g : Simplicial.Map C.colimit T}
    (equal : ∀ a, (C.inclusion a).thenMap f = (C.inclusion a).thenMap g) : f = g := by
  apply Simplicial.Map.ext
  intro n x
  obtain ⟨a, original, rfl⟩ := C.represented x
  exact congrArg (fun f : Simplicial.Map (C.stage a) T => f.apply (n := n) original) (equal a)

structure Cocone (T : Simplicial.{u}) where
  stage : ∀ k, Simplicial.Map (C.stage k) T
  step : ∀ k, (C.step k).thenMap (stage (k+1)) = stage k

namespace Cocone

variable {C} {T : Simplicial.{u}} (cone : C.Cocone T)

theorem advance {a b : Nat} (le : a ≤ b) : (C.advance le).thenMap (cone.stage b) = cone.stage a := by
  induction b with
  | zero =>
    have equal := Nat.eq_zero_of_le_zero le
    subst a
    rw [C.advance_refl]
    rfl
  | succ b next =>
    by_cases equal : a = b + 1
    · subst a
      rw [C.advance_refl]
      rfl
    · have earlier := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne le equal)
      rw [C.advance_step earlier]
      exact (congrArg (C.advance earlier).thenMap (cone.step b)).trans (next earlier)

private def actual : C.actual.Cocone (asDiagram T) where
  maps k := asDiagramMap (cone.stage k)
  compatible {_ b n d} le x :=
    (congrArg (cone.stage b).apply (C.advance_cube (d := d) le x)).trans
      (congrArg (fun f => f.apply (n := n) x) (cone.advance le))

def glue : Simplicial.Map C.colimit T := atVerticesMap cone.actual.factor

theorem glue_reads (k : Nat) : (C.inclusion k).thenMap cone.glue = cone.stage k := rfl

end Cocone

section Lifting

variable {E T : Simplicial.{u}} (test : Simplicial.Map E T) (square : Square (C.inclusion 0) test)
  (steps : ∀ k, Lifts (C.step k) test)

private abbrev StageLift (n : Nat) := {lift : Simplicial.Map (C.stage n) E //
  lift.thenMap test = (C.inclusion n).thenMap square.bottom}

private def stageLift : ∀ n, C.StageLift test square n
  | 0 => ⟨square.top, square.commutes⟩
  | n+1 =>
    let old := stageLift n
    let reads := old.property.trans (congrArg (·.thenMap square.bottom) (C.inclusion_step n).symm)
    let lift := steps n ⟨old.val, (C.inclusion (n+1)).thenMap square.bottom, reads⟩
    ⟨lift.map, lift.readsBottom⟩

private def liftCone : C.Cocone E where
  stage k := (C.stageLift test square steps k).val
  step k := (steps k _).readsTop

def lift : SignatureSimplicialFiltrationLifting.Filler square where
  map := (C.liftCone test square steps).glue
  readsTop := (C.liftCone test square steps).glue_reads 0
  readsBottom :=
    C.ext fun k => (congrArg (fun f => f.thenMap test) ((C.liftCone test square steps).glue_reads k)).trans
      (C.stageLift test square steps k).property

end Lifting
end Chain
end
end NatCubical.Glue.Sections.SignatureSimplicialSequence

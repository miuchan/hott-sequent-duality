import CubicalSignatureSimplicialWeightUnion
import CubicalSignatureSimplicialWeightZeroSkeleton
import CubicalSignatureSimplicialWeightSkeletalExtensions

namespace NatCubical.Glue.Sections.SignatureSimplicialWeightAdjoinZero

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Transformation)
open RoofNerves
open GuardedCarrierReflection.LocalizedEquivalence (compose)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDiagramMapping (Diagram transformation_ext)
open SignatureSimplicialRepresentableWeight (Weight diagram)
open SignatureSimplicialBoundaryProduct (Subobject)
open SignatureSimplicialWeightSkeleta (restrictTo intoSubobject skeleton intoWeight lastSource cellValue present)
open SignatureSimplicialRepresentableBar renaming representable → homDiagram
open SignatureSimplicialWeightVertex (summand zeroOrdinal zeroOrdinal_unique)
open SignatureSimplicialWeightZeroSkeleton (name name_reads assemble assemble_reads)
open SignatureSimplicialWeightSkeletalExtensions (StageLift)
open SignatureSimplicialWeightUnion (union includeLeft includeRight Agreement)

universe u
noncomputable section

variable {C : SortCategory.{u,u}} (W : Weight C) (S : Subobject W.shapes)

private def summandWithin (q : W.shapes.grade 0) (inside : S.holds q) :
    Transformation (homDiagram (lastSource W q)) (restrictTo W S) where
  component Y := ⟨fun {n} f =>
    ⟨((summand W q).component Y).apply f, S.restrict (zeroOrdinal n) q inside⟩, fun a f =>
    Subtype.ext (((summand W q).component Y).natural a f)⟩
  natural f := Simplicial.Map.ext fun x =>
    Subtype.ext (congrArg (fun t => t.apply x) ((summand W q).natural f))

private theorem summandWithin_reads (q : W.shapes.grade 0) (inside : S.holds q) :
    compose (summandWithin W S q inside) (intoSubobject W S) = compose (name W q) (intoWeight W 1) :=
  (name_reads W q).symm

variable {F G : Diagram.{u,u} C} (move : Transformation F G) (bottom : Transformation (diagram W) G)
  (onShort : Transformation (restrictTo W S) F)
  (over : compose onShort move = compose (intoSubobject W S) bottom)
  (fallback : StageLift W move bottom 1)

private def zeroFamily (q : W.shapes.grade 0) : Transformation (homDiagram (lastSource W q)) F :=
  open Classical in
  if inside : S.holds q then compose (summandWithin W S q inside) onShort else compose (name W q) fallback.lift

private theorem zeroFamily_reads (q : W.shapes.grade 0) (inside : S.holds q) :
    zeroFamily W S move bottom onShort fallback q = compose (summandWithin W S q inside) onShort := by
  unfold zeroFamily
  rw [dite_eq_left inside]

include over in
private theorem zeroFamily_over (q : W.shapes.grade 0) :
    compose (zeroFamily W S move bottom onShort fallback q) move =
      compose (name W q) (compose (intoWeight W 1) bottom) := by
  unfold zeroFamily
  classical
  by_cases inside : S.holds q
  · rw [dite_eq_left inside]
    exact (congrArg (compose (summandWithin W S q inside)) over).trans
      (congrArg (fun t => compose t bottom) (summandWithin_reads W S q inside))
  · rw [dite_eq_right inside]
    exact congrArg (compose (name W q)) fallback.over

/-- Choose the lifts on represented vertices so that a prescribed lift
    on the retained subweight is also read exactly on each common
    vertex. Use the existing zero lift at all other vertices. -/
def chooseZero : StageLift W move bottom 1 where
  lift := assemble W (zeroFamily W S move bottom onShort fallback)
  over := SignatureSimplicialWeightZeroSkeleton.ext W fun q =>
    (congrArg (fun t => compose t move) (assemble_reads W _ q)).trans
      (zeroFamily_over W S move bottom onShort over fallback q)

private theorem reflectedAtZero {n : Nat} {q : W.shapes.grade 0} (a : Nerve.OrdinalMap n 0)
    (inside : S.holds (W.shapes.restrict a q)) : S.holds q := by
  let pick : Nerve.OrdinalMap 0 n := ⟨fun _ => 0, fun _ => Nat.le_refl _⟩
  have loop : pick.comp a = Nerve.OrdinalMap.identity 0 :=
    (zeroOrdinal_unique (pick.comp a)).trans (zeroOrdinal_unique (Nerve.OrdinalMap.identity 0)).symm
  have reads : W.shapes.restrict pick (W.shapes.restrict a q) = q :=
    (W.shapes.comp pick a q).trans ((congrArg (fun t => W.shapes.restrict t q) loop).trans (W.shapes.ident q))
  exact reads ▸ S.restrict pick _ inside

private theorem agreeZero :
    Agreement W S (skeleton W 1) onShort (chooseZero W S move bottom onShort over fallback).lift := by
  intro Y n x inS inZero
  let rank := present W x (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ inZero))
  have head : W.shapes.restrict rank.index rank.chain = x.1 := congrArg Sigma.fst rank.reads
  have inside : S.holds rank.chain := reflectedAtZero W S rank.index (head.symm ▸ inS)
  have named : cellValue W rank.chain rank.name (zeroOrdinal n) = x :=
    (congrArg (cellValue W rank.chain rank.name) (zeroOrdinal_unique rank.index).symm).trans rank.reads
  have zeroReads := congrArg (fun m => (m.component Y).apply (n := n) rank.name)
    (assemble_reads W (zeroFamily W S move bottom onShort fallback) rank.chain)
  have onLeft : ((summandWithin W S rank.chain inside).component Y).apply rank.name = ⟨x, inS⟩ :=
    Subtype.ext named
  have onRight : ((name W rank.chain).component Y).apply rank.name = ⟨x, inZero⟩ :=
    Subtype.ext named
  have choice := congrArg (fun m => (m.component Y).apply (n := n) rank.name)
    (zeroFamily_reads W S move bottom onShort fallback rank.chain inside)
  exact (congrArg (onShort.component Y).apply onLeft).symm.trans
    (choice.symm.trans (zeroReads.symm.trans
      (congrArg ((chooseZero W S move bottom onShort over fallback).lift.component Y).apply onRight)))

/-- Adjoin the entire zero skeleton to an already lifted shape
    subobject. The result retains the given lift on the subobject,
    including all of its positive-dimensional generators. -/
def adjoinZero :
    { lift : Transformation (restrictTo W (union W S (skeleton W 1))) F //
      compose (includeLeft W S (skeleton W 1)) lift = onShort ∧
        compose lift move = compose (intoSubobject W (union W S (skeleton W 1))) bottom } := by
  let chosen := chooseZero W S move bottom onShort over fallback
  let agreement := agreeZero W S move bottom onShort over fallback
  let glued := SignatureSimplicialWeightUnion.glue W S (skeleton W 1) onShort chosen.lift agreement
  have left := SignatureSimplicialWeightUnion.glue_left W S (skeleton W 1) onShort chosen.lift agreement
  have right := SignatureSimplicialWeightUnion.glue_right W S (skeleton W 1) onShort chosen.lift agreement
  exact ⟨glued, left, SignatureSimplicialWeightUnion.ext W S (skeleton W 1)
    ((congrArg (fun t => compose t move) left).trans over)
    ((congrArg (fun t => compose t move) right).trans chosen.over)⟩

end
end NatCubical.Glue.Sections.SignatureSimplicialWeightAdjoinZero

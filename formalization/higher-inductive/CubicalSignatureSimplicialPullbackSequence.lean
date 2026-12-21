import CubicalSignatureSimplicialTrivialExtension
import CubicalSignatureSimplicialSequence

namespace NatCubical.Glue.Sections.SignatureSimplicialPullbackSequence

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialSequence (Chain)
open SignatureSimplicialDependentSections (pullback left right pullMap)

universe u
noncomputable section

variable {A B X : Simplicial.{u}}

variable (i : Simplicial.Map A B) (C : Chain.{u}) (over : C.Cocone B)

/-- Pull back each stage of the actual sequence over a fixed base. -/
def pullChain : Chain.{u} where
  stage k := pullback i (over.stage k)
  step k := pullMap i (C.step k) (over.step k)

private def leftCone : (pullChain i C over).Cocone A where
  stage k := left i (over.stage k)
  step _ := rfl

private theorem right_advance {a b : Nat} (le : a ≤ b) :
    ((pullChain i C over).advance le).thenMap (right i (over.stage b)) = (right i (over.stage a)).thenMap (C.advance le) := by
  induction b with
  | zero =>
    have isZero := Nat.eq_zero_of_le_zero le
    subst a
    rw [Chain.advance_refl, Chain.advance_refl]
    rfl
  | succ b previous =>
    by_cases same : a = b+1
    · subst a
      rw [Chain.advance_refl, Chain.advance_refl]
      rfl
    · have earlier := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne le same)
      have step : ((pullChain i C over).step b).thenMap (right i (over.stage (b+1))) =
          (right i (over.stage b)).thenMap (C.step b) := rfl
      rw [(pullChain i C over).advance_step earlier, C.advance_step earlier]
      exact (congrArg ((pullChain i C over).advance earlier).thenMap step).trans
        (congrArg (fun map => map.thenMap (C.step b)) (previous earlier))

private def pullCone : (pullChain i C over).Cocone (pullback i over.glue) where
  stage k := pullMap i (C.inclusion k) (over.glue_reads k)
  step k := Simplicial.Map.ext fun x => Subtype.ext (Prod.ext rfl
    (congrArg (fun map => map.apply x.val.2) (C.inclusion_step k)))

/-- The comparison from a sequence of literal pullbacks into the pullback
    of its actual simplicial colimit. -/
def pullColimit : Simplicial.Map (pullChain i C over).colimit (pullback i over.glue) :=
  (pullCone i C over).glue

theorem pullColimit_reads (k : Nat) : ((pullChain i C over).inclusion k).thenMap (pullColimit i C over) =
    pullMap i (C.inclusion k) (over.glue_reads k) := (pullCone i C over).glue_reads k

private theorem pullColimit_surjective (n : Nat) : Function.Surjective ((pullColimit i C over).apply (n := n)) := by
  intro point
  obtain ⟨k, value, reads⟩ := C.represented point.val.2
  have compatible : i.apply point.val.1 = (over.stage k).apply value :=
    (point.property.trans (congrArg over.glue.apply reads.symm)).trans
      (congrArg (fun map : Simplicial.Map (C.stage k) B => map.apply value) (over.glue_reads k))
  let original : ((pullChain i C over).stage k).grade n := ⟨(point.val.1, value), compatible⟩
  have pairRead : (pullMap i (C.inclusion k) (over.glue_reads k)).apply original = point :=
    Subtype.ext (Prod.ext rfl reads)
  exact ⟨((pullChain i C over).inclusion k).apply original,
    (congrArg (fun map => map.apply original) (pullColimit_reads i C over k)).trans pairRead⟩

private theorem pullColimit_injective (n : Nat) : Function.Injective ((pullColimit i C over).apply (n := n)) := by
  intro first next equal
  let pulled := pullChain i C over
  obtain ⟨k, x, rfl⟩ := pulled.represented first
  obtain ⟨l, y, rfl⟩ := pulled.represented next
  have names := (congrArg (fun map => map.apply x) (pullColimit_reads i C over k)).symm.trans
    (equal.trans (congrArg (fun map => map.apply y) (pullColimit_reads i C over l)))
  have sameLeft : x.val.1 = y.val.1 := congrArg (fun point : (pullback i over.glue).grade n => point.val.1) names
  have sameRight : (C.inclusion k).apply x.val.2 = (C.inclusion l).apply y.val.2 :=
    congrArg (fun point : (pullback i over.glue).grade n => point.val.2) names
  obtain ⟨d, moveX, moveY, there⟩ := (C.same_inclusion x.val.2 y.val.2).mp sameRight
  have firstRead := congrArg (fun map => map.apply x) ((leftCone i C over).advance moveX)
  have nextRead := congrArg (fun map => map.apply y) ((leftCone i C over).advance moveY)
  have firstRight := congrArg (fun map => map.apply x) (right_advance i C over moveX)
  have nextRight := congrArg (fun map => map.apply y) (right_advance i C over moveY)
  exact (pulled.same_inclusion x y).mpr
    ⟨d, moveX, moveY, Subtype.ext (Prod.ext (firstRead.trans (sameLeft.trans nextRead.symm))
      (firstRight.trans (there.trans nextRight.symm)))⟩

/-- Pullback commutes strictly with the actual simplicial sequential colimit,
    including sequences with nonmonic transition maps. -/
def pullColimitInverse : Inverse (E := Simplicial.category) (pullColimit i C over) := by
  let f := pullColimit i C over
  let recover {n} (point : (pullback i over.glue).grade n) := Classical.choose (pullColimit_surjective i C over n point)
  have reads {n} (point : (pullback i over.glue).grade n) : f.apply (recover point) = point :=
    Classical.choose_spec (pullColimit_surjective i C over n point)
  let back : Simplicial.Map (pullback i over.glue) (pullChain i C over).colimit :=
    ⟨recover, fun a point => pullColimit_injective i C over _
      ((reads _).trans (((f.natural a (recover point)).trans (congrArg _ (reads point))).symm))⟩
  exact ⟨back, Simplicial.Map.ext fun point => pullColimit_injective i C over _ (reads (f.apply point)), Simplicial.Map.ext reads⟩

end
end NatCubical.Glue.Sections.SignatureSimplicialPullbackSequence

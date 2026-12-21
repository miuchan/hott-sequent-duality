import SyntacticCwFHammockRelativeRoundTrip
import SyntacticCwFHammockSuccessorRealization

namespace SyntacticCwF.Hammock.MarkedTerminalContraction

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Transformation Inverse)
open RoofNerves
open GuardedCarrierReflection
open NatCubical.Glue.Sections.SignatureCocycleNerveInitiality (constant)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial Realization)

universe u v w

noncomputable section

variable {C : SortCategory.{u,u}} (M : Marking C) (z : C.Obj)

private abbrev collapse := constant C C z

private abbrev actual (n : Nat) := Column.mapFunctor (M := M) M (collapse z) (fun _ _ => M.identity z) n
private abbrev fixed (n : Nat) := constant (Column.category M n) (Column.category M n) (Column.constant M n z)

private theorem fixedColumn {n : Nat} (A : Column M n) : (actual M z n).obj A = Column.constant M n z :=
  Column.ext (RoofLocalization.Functor.ext_pointwise (fun _ => rfl) (fun _ => HEq.rfl))

private theorem fixedFunctor (n : Nat) : actual M z n = fixed M z n :=
  RoofLocalization.Functor.ext_pointwise (fixedColumn M z) (fun {A B} _ =>
    Column.hom_heq (fixedColumn M z A) (fixedColumn M z B) (fun _ => HEq.rfl))

private theorem reducedConst {n : Nat} : ∀ {A B : Column M n} (word : Word (Column.marking M n) A B),
    Word.reduce (word.map (Column.marking M n) (fixed M z n)
      (fun _ _ => (Column.marking M n).identity (Column.constant M n z))) =
      Word.Reduced.identity (M := Column.marking M n) (Column.constant M n z)
  | _, _, .nil _ => Word.reduce_reduced (Word.Reduced.identity (M := Column.marking M n) (Column.constant M n z))
  | _, _, .cons direction _ tail => by
    cases direction
    · exact (Word.reduce_eq_of_steps (.single (Word.Step.drop .forward _))).trans (reducedConst tail)
    · exact (Word.reduce_eq_of_steps (.single (Word.Step.drop .backward _))).trans (reducedConst tail)

private theorem mapped_heq {n : Nat} {F G : RoofLocalization.Functor (Column.category M n) (Column.category M n)}
    (eq : F = G) (a : ∀ {X Y} (f : Column.Hom X Y), (Column.marking M n).weak f → (Column.marking M n).weak (F.map f))
    (b : ∀ {X Y} (f : Column.Hom X Y), (Column.marking M n).weak f → (Column.marking M n).weak (G.map f))
    {A B : Column M n} (word : Word (Column.marking M n) A B) :
    HEq (Word.reduce (word.map (Column.marking M n) F a)) (Word.reduce (word.map (Column.marking M n) G b)) := by
  cases eq
  rfl

private theorem collapsed {n : Nat} {A B : Column M n} (word : Word (Column.marking M n) A B) :
    Word.reduce (word.map (Column.marking M n) (actual M z n)
      (fun _ marks => Column.map_marked M (collapse z) (fun _ _ => M.identity z) marks)) =
      Word.Reduced.identity (M := Column.marking M n) (Column.constant M n z) :=
  eq_of_heq ((mapped_heq M (fixedFunctor M z n) _ _ word).trans (heq_of_eq (reducedConst M z word)))

theorem collapse_reads (X Y : C.Obj) :
    mapMappingSpace M (collapse z) (fun _ _ => M.identity z) X Y =
      (Simplicial.point (mappingSpace M X Y)).thenMap (unit M z) :=
  Simplicial.Map.ext fun word =>
    (congrArg (mapMappingSpace M (collapse z) (fun _ _ => M.identity z) X Y).apply (Word.reduce_reduced word)).symm.trans
      ((LengthFiltration.mapped_reduce M M (collapse z) (fun _ _ => M.identity z) X Y word.val).trans
        (collapsed M z word.val))

/-- A strictly natural marked map into a constant object contracts
    every original reduced hammock mapping space after realization. -/
def pointInverse {T : SortCategory.{v,w}} (eval : Realization.{u,v,w} T)
    (toward : Transformation (Nerve.identity C) (collapse z)) (marked : ∀ X, M.weak (toward.component X))
    (X Y : C.Obj) : Inverse (eval.functor.map (Simplicial.point (mappingSpace M X Y))) := by
  let down := eval.functor.map (Simplicial.point (mappingSpace M X Y))
  let center := eval.functor.map (unit M z)
  let after := eval.functor.map (Simplicial.point (mappingSpace M z z))
  let both := RelativeRoundTrip.fromUnit eval M (collapse z) (fun _ _ => M.identity z) toward marked X Y
  have forward : Inverse (T.thenDo down center) :=
    ((congrArg eval.functor.map (collapse_reads M z X Y)).trans (eval.functor.map_comp _ _)) ▸ both
  have retraction : T.thenDo center after = T.id _ :=
    (eval.functor.map_comp _ _).symm.trans
      ((congrArg eval.functor.map (Simplicial.Map.ext (fun _ => rfl) :
        (unit M z).thenMap (Simplicial.point (mappingSpace M z z)) = Simplicial.Map.identity _)).trans
        (eval.functor.map_id _))
  have known : Inverse center := by
    refine ⟨after, retraction, ?_⟩
    apply Inverse.cancel_left forward
    exact ((T.assoc down center (T.thenDo after center)).trans
      ((congrArg (T.thenDo down) ((T.assoc center after center).symm.trans
        ((congrArg (fun m => T.thenDo m center) retraction).trans (T.id_then center)))).trans
        (T.then_id (T.thenDo down center)).symm))
  exact InvertibleSquare.top (T.id_then (T.thenDo down center)).symm
    ⟨_, T.id_then _, T.id_then _⟩ known forward

end
end SyntacticCwF.Hammock.MarkedTerminalContraction

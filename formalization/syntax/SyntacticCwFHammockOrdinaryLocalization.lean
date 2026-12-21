import SyntacticCwFHammockComponents
import SyntacticCwFHammockEvaluation
import SyntacticCwFHammockZeroColumn

namespace SyntacticCwF.Hammock.Components

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor Inverse)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves

universe u v w

variable {C : SortCategory.{u,u}} (M : Marking C) {D : SortCategory.{v,w}} {X Y Z : C.Obj}

private theorem readEdge (F : Functor C D) (inverts : Evaluation.Inverts M F)
    {first next : Grade M 0 X Y} (step : Edge (mappingSpace M X Y) first next) :
    Evaluation.atZero M F inverts first = Evaluation.atZero M F inverts next := by
  obtain ⟨hammock, lower, upper⟩ := step
  have before : Evaluation.atZero M F inverts first = Evaluation.atZero M F inverts hammock :=
    (congrArg (Evaluation.atZero M F inverts) lower).symm.trans
      (Evaluation.atZero_restrict M F inverts (Nerve.constantTime 0 false) hammock)
  have after : Evaluation.atZero M F inverts next = Evaluation.atZero M F inverts hammock :=
    (congrArg (Evaluation.atZero M F inverts) upper).symm.trans
      (Evaluation.atZero_restrict M F inverts (Nerve.constantTime 0 true) hammock)
  exact before.trans after.symm

/-- Evaluate actual reduced hammock components in any ordinary category
    in which the original marked arrows become invertible. -/
noncomputable def descend (F : Functor C D) (inverts : Evaluation.Inverts M F) : Functor (category M) D where
  obj := F.obj
  map arrow := Quot.liftOn arrow (Evaluation.atZero M F inverts) (fun _ _ step => readEdge M F inverts step)
  map_id X := Evaluation.atZero_identity (n := 0) M F inverts X
  map_comp first next := Quot.inductionOn first (fun f => Quot.inductionOn next (fun g =>
    Evaluation.atZero_comp M F inverts f g))

theorem descend_agrees (F : Functor C D) (inverts : Evaluation.Inverts M F) :
    (inclusion M).comp (descend M F inverts) = F :=
  Functor.ext_pointwise (first := (inclusion M).comp (descend M F inverts)) (next := F)
    (fun _ => rfl) (fun {_ _} f => heq_of_eq (Evaluation.atZero_singleForward (n := 0) M F inverts f))

private def imageInverse {A B : (category M).Obj} (G : Functor (category M) D)
    {arrow : (category M).Hom A B} (old : Inverse arrow) : Inverse (G.map arrow) where
  inv := G.map old.inv
  forward_inv := (G.map_comp arrow old.inv).symm.trans ((congrArg G.map old.forward_inv).trans (G.map_id A))
  inv_forward := (G.map_comp old.inv arrow).symm.trans ((congrArg G.map old.inv_forward).trans (G.map_id B))

private theorem invertsThrough (G : Functor (category M) D) :
    Evaluation.Inverts M ((inclusion M).comp G) :=
  fun f weak => ⟨imageInverse M G (marked_inverse M f weak)⟩

private noncomputable def classOfWord (word : Word M X Y) : Points (mappingSpace M X Y) :=
  classOf (Word.reduce (ZeroColumn.writeWord M word))

private theorem classOfWord_append (first : Word M X Y) (next : Word M Y Z) :
    classOfWord M (first.append next) = (category M).thenDo (classOfWord M first) (classOfWord M next) := by
  have routed := Word.map_append (Column.marking M 0) (ZeroColumn.constant M)
    (fun _ => Column.constant_marked M 0) first next
  have reduced := congrArg (fun word : Word (Column.marking M 0) (Column.constant M 0 X) (Column.constant M 0 Z) =>
    Word.reduce word) routed
  exact congrArg classOf (reduced.trans (Word.reduce_append (ZeroColumn.writeWord M first) (ZeroColumn.writeWord M next)).symm)

private theorem descend_mappedWord (G : Functor (category M) D) (word : Word M X Y) :
    (descend M ((inclusion M).comp G) (invertsThrough M G)).map (classOfWord M word) =
      G.map (classOfWord M word) := by
  let H := descend M ((inclusion M).comp G) (invertsThrough M G)
  have onIdentity (X : C.Obj) : H.map ((category M).id X) = G.map ((category M).id X) :=
    (H.map_id X).trans (G.map_id X).symm
  have onForward {X Y : C.Obj} (f : C.Hom X Y) : H.map ((inclusion M).map f) = G.map ((inclusion M).map f) :=
    Evaluation.atZero_singleForward (n := 0) M ((inclusion M).comp G) (invertsThrough M G) f
  have onBackward {X Y : C.Obj} (f : C.Hom Y X) (weak : M.weak f) :
      H.map (marked_inverse M f weak).inv = G.map (marked_inverse M f weak).inv :=
    Evaluation.atZero_singleBackward (n := 0) M ((inclusion M).comp G) (invertsThrough M G) f weak
      (imageInverse M G (marked_inverse M f weak))
  change H.map (classOfWord M word) = G.map (classOfWord M word)
  induction word with
  | nil X =>
    have identity : classOfWord M (.nil X) = (category M).id X :=
      congrArg classOf (Word.reduce_reduced (Word.Reduced.identity (M := Column.marking M 0) (Column.constant M 0 X)))
    exact (congrArg H.map identity).trans ((onIdentity X).trans (congrArg G.map identity).symm)
  | @cons X Y Z direction arrow tail ih =>
    let edge := Word.cons direction arrow (.nil Y)
    have split : classOfWord M (.cons direction arrow tail) =
        (category M).thenDo (classOfWord M edge) (classOfWord M tail) :=
      classOfWord_append M edge tail
    have single : H.map (classOfWord M edge) = G.map (classOfWord M edge) := by
      cases direction
      · exact onForward arrow
      · exact onBackward arrow.val arrow.property
    let first := classOfWord M edge
    let next := classOfWord M tail
    have source := (congrArg H.map split).trans (H.map_comp first next)
    have target := (congrArg G.map split).trans (G.map_comp first next)
    have firstRead := congrArg (fun a : D.Hom (G.obj X) (G.obj Y) => D.thenDo a (H.map next)) single
    have nextRead := congrArg (fun a : D.Hom (G.obj Y) (G.obj Z) => D.thenDo (G.map first) a) ih
    exact source.trans (firstRead.trans (nextRead.trans target.symm))

private theorem descend_through (G : Functor (category M) D) :
    descend M ((inclusion M).comp G) (invertsThrough M G) = G := by
  refine Functor.ext_pointwise (first := descend M _ _) (next := G) (fun _ => rfl) ?_
  intro X Y arrow
  apply heq_of_eq
  refine Quot.inductionOn arrow ?_
  intro word
  have reads : classOfWord M (ZeroColumn.readWord M word.val) = classOf word :=
    congrArg classOf ((congrArg Word.reduce (ZeroColumn.write_read_word M word.val)).trans (Word.reduce_reduced word))
  exact (congrArg (descend M _ _).map reads).symm.trans
    ((descend_mappedWord M G (ZeroColumn.readWord M word.val)).trans (congrArg G.map reads))

/-- The component category satisfies the ordinary localization
    universal property at the original marked arrows. -/
theorem universal (F : Functor C D) (inverts : Evaluation.Inverts M F) :
    ∃ lifted : Functor (category M) D, (inclusion M).comp lifted = F ∧
      ∀ other : Functor (category M) D, (inclusion M).comp other = F → other = lifted := by
  refine ⟨descend M F inverts, descend_agrees M F inverts, ?_⟩
  intro other agrees
  cases agrees
  exact (descend_through M other).symm

end SyntacticCwF.Hammock.Components

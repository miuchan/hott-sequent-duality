import CubicalSignatureCubicalElementHomotopy

namespace NatCubical.Glue.Sections.SignatureCubicalElementRealization

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation Inverse)
open SignatureSimplicialRealization (Simplicial Bisimplicial Realization)
open SignatureMixedRealization (Mixed MixedRealization)
open SignatureCubicalElementColumns (bisimplicial diagonalFunctor)
open SignatureCubicalElements (constantLabel constantVertex constantLabel_natural constantVertex_natural constantVertex_label)

universe u v w

def labels (X : Simplicial.{u}) : Bisimplicial.Map (bisimplicial (Mixed.constant X)) (Bisimplicial.outer X) where
  row n := constantLabel (X.grade n)
  natural a := constantLabel_natural (X.restrict a)

def vertices (X : Simplicial.{u}) : Bisimplicial.Map (Bisimplicial.outer X) (bisimplicial (Mixed.constant X)) where
  row n := constantVertex (X.grade n)
  natural a := (constantVertex_natural (X.restrict a)).symm

theorem vertices_section (X : Simplicial.{u}) :
    (vertices X).diagonal.thenMap (labels X).diagonal = Simplicial.Map.identity X := rfl

def compare : Transformation (RoofNerves.Nerve.identity Simplicial.category.{u}) (Mixed.embed.comp diagonalFunctor) where
  component X := (vertices X).diagonal
  natural {X Y} f := Simplicial.Map.ext fun {n} x =>
    congrArg (fun m : Simplicial.Map (Simplicial.constant (X.grade n)) ((bisimplicial (Mixed.constant Y)).row n) =>
      m.apply (n := n) x) (constantVertex_natural (f.apply (n := n))).symm

variable {T : SortCategory.{v,w}} (eval : Realization.{u,v,w} T)

def labelInverse (X : Simplicial.{u}) : Inverse (eval.functor.map (labels X).diagonal) :=
  eval.rows (labels X) (fun n => SignatureCubicalElements.constantLabel_inverse eval (X.grade n))

def vertexInverse (X : Simplicial.{u}) : Inverse (eval.functor.map (vertices X).diagonal) :=
  GuardedCarrierReflection.inverseOfSection (labelInverse eval X)
    ((eval.functor.map_comp (vertices X).diagonal (labels X).diagonal).symm.trans
      ((congrArg eval.functor.map (vertices_section X)).trans (eval.functor.map_id X)))

def realizedComparison : Transformation eval.functor (Mixed.embed.comp (diagonalFunctor.comp eval.functor)) where
  component X := eval.functor.map ((vertices X).diagonal)
  natural f := (eval.functor.map_comp f (compare.component _)).symm.trans
    ((congrArg eval.functor.map (compare.natural f)).trans
      (eval.functor.map_comp (compare.component _) (diagonalFunctor.map (Mixed.constantMap f))))

/-- Take the nerve of the actual cube elements at every ordinal degree
    and then take the diagonal. All mixed realization laws follow from
    the simplicial realization laws of the given evaluation. -/
def canonical : MixedRealization eval where
  cubical := SignatureCubicalElements.realize eval
  both := diagonalFunctor.comp eval.functor
  constant := realizedComparison eval
  constantInverse := vertexInverse eval
  contract {_ _ f} witness := SignatureCubicalElements.inverse f witness eval
  rows f rows := eval.rows (SignatureCubicalElementColumns.map f) rows
  columns f columns := SignatureCubicalElementColumns.diagonalInverse f eval columns
  homotopy motion := eval.homotopy (SignatureCubicalElementHomotopy.diagonal motion)

end NatCubical.Glue.Sections.SignatureCubicalElementRealization

import CubicalSignatureQuillenRealizedEquivalence

namespace SyntacticCwF.CartesianCommaRealization

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Transformation Inverse)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.SignatureCocycleNerveInitiality (Contraction)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial Realization)

universe u v w

noncomputable section

variable {A B K : SortCategory.{u,u}} {F : Functor A B} {seed : B.Obj}

abbrev Comma (F : Functor A B) (seed : B.Obj) := MarkedComma.category F seed

/-- A chosen Cartesian lift represents the arrows from the strict fibre to an object of
the under comma category. The witness retains the original comma arrow and its exact
factorization through the chosen lift. -/
structure CartesianCommaLift (inclusion : Functor K (Comma F seed)) where
  object : (Comma F seed).Obj → K.Obj
  counit : ∀ X, (Comma F seed).Hom (inclusion.obj (object X)) X
  lift : ∀ {Y X}, (Comma F seed).Hom (inclusion.obj Y) X → K.Hom Y (object X)
  lift_factors : ∀ {Y X} (arrow : (Comma F seed).Hom (inclusion.obj Y) X),
    (Comma F seed).thenDo (inclusion.map (lift arrow)) (counit X) = arrow
  lift_unique : ∀ {Y X} (arrow : (Comma F seed).Hom (inclusion.obj Y) X) (other : K.Hom Y (object X)),
    (Comma F seed).thenDo (inclusion.map other) (counit X) = arrow → other = lift arrow

namespace CartesianCommaLift

variable {inclusion : Functor K (Comma F seed)} (chosen : CartesianCommaLift inclusion)

private abbrev comma := Comma F seed

private def reindexedArrow {X Y : (comma (F := F) (seed := seed)).Obj}
    (arrow : (Comma F seed).Hom X Y) : K.Hom (chosen.object X) (chosen.object Y) :=
  chosen.lift ((Comma F seed).thenDo (chosen.counit X) arrow)

/-- The chosen lifts are functorial by uniqueness. No normalization of the chosen
lift at an identity, and no split choice under composition, is required. -/
def reindex : Functor (Comma F seed) K where
  obj := chosen.object
  map := chosen.reindexedArrow
  map_id X := by
    symm
    apply chosen.lift_unique _ _
    exact (congrArg (fun arrow => (Comma F seed).thenDo arrow (chosen.counit X)) (inclusion.map_id (chosen.object X))).trans
      (((Comma F seed).id_then _).trans ((Comma F seed).then_id _).symm)
  map_comp {X Y Z} first next := by
    symm
    apply chosen.lift_unique _ _
    let D := Comma F seed
    let movedFirst := chosen.reindexedArrow first
    let movedNext := chosen.reindexedArrow next
    calc
      _ = D.thenDo (D.thenDo (inclusion.map movedFirst) (inclusion.map movedNext)) (chosen.counit Z) :=
        congrArg (fun arrow => D.thenDo arrow (chosen.counit Z)) (inclusion.map_comp movedFirst movedNext)
      _ = D.thenDo (inclusion.map movedFirst) (D.thenDo (inclusion.map movedNext) (chosen.counit Z)) := D.assoc _ _ _
      _ = D.thenDo (inclusion.map movedFirst) (D.thenDo (chosen.counit Y) next) :=
        congrArg (D.thenDo (inclusion.map movedFirst)) (chosen.lift_factors _)
      _ = D.thenDo (D.thenDo (inclusion.map movedFirst) (chosen.counit Y)) next := (D.assoc _ _ _).symm
      _ = D.thenDo (D.thenDo (chosen.counit X) first) next :=
        congrArg (fun arrow => D.thenDo arrow next) (chosen.lift_factors _)
      _ = _ := D.assoc _ _ _

/-- The same comparison arrows form the counit on the entire comma category. -/
def compare : Transformation (chosen.reindex.comp inclusion) (Nerve.identity (Comma F seed)) where
  component := chosen.counit
  natural arrow := chosen.lift_factors ((Comma F seed).thenDo (chosen.counit _) arrow)

def contraction (fibre : Contraction K) : Contraction (Comma F seed) :=
  fibre.retract chosen.reindex inclusion chosen.compare

end CartesianCommaLift

/-- Under-comma Cartesian lifts and contractions of the actual strict fibres imply
that the realized nerve map has an inverse. -/
def realizedInverse {T : SortCategory.{v,w}} (F : Functor A B) (eval : Realization.{u,v,w} T)
    (fibre : B.Obj → SortCategory.{u,u}) (inclusion : ∀ seed, Functor (fibre seed) (Comma F seed))
    (choose : ∀ seed, CartesianCommaLift (inclusion seed)) (contracts : ∀ seed, Contraction (fibre seed)) :
    Inverse (eval.functor.map (Simplicial.nerveMap F)) :=
  NatCubical.Glue.Sections.SignatureQuillenDoubleNerve.realizedInverse F eval
    (fun seed => (choose seed).contraction (contracts seed))

end

end SyntacticCwF.CartesianCommaRealization

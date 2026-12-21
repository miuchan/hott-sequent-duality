import CubicalSignatureSimplicialCompletionInversion
import CubicalSignatureSimplicialMonoProduct

namespace NatCubical.Glue.Sections.SignatureSimplicialFibrantTests

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialFiltrationLifting (Square Filler Lifts)
open SignatureSimplicialReedyComparison (TestClass Against)
open SignatureSimplicialHornProductReduction (BasicProducts KanTests)
open SignatureSimplicialBoundaryProduct (Subobject box)
open SignatureBisimplicialSkeletalAttachment (boundary boundaryInclusion)
open SignatureSimplicialMappingObject
  (product productMap exponent precompose postcompose curry uncurry curry_source curry_target
    uncurry_source uncurry_target curry_uncurry)
open SignatureSimplicialBoundaryProductLifting
  (relativeTarget relativeTest readBoundary readFull relativeTarget_agrees relativeLifts boxLifts)
open SignatureSimplicialKanHomotopyCategory (KanComplex category complete completion)
open SignatureSimplicialCompletionCylinder (fromBasicProducts extendRelativeWithTests)
open SignatureSimplicialCompletionInversion (injectiveFromPointLift inverseFromPointAndCylinder)

universe u

noncomputable section

/-- The original horn-lifting tests whose codomain is itself Kan. -/
abbrev FibrantTests : TestClass.{u} := fun {E T} (test : Simplicial.Map E T) =>
  KanTests test ∧ Nonempty (SignatureSimplicialHorn.Kan (Simplicial.point T))

private def empty (D : Simplicial.{u}) : Subobject D where
  holds _ := False
  restrict _ _ := id

private def emptyBoxLift (D : Simplicial.{u}) {E T : Simplicial.{u}}
    (test : Simplicial.Map E T) (kan : SignatureSimplicialHorn.Kan test) (horn : SignatureSimplicialHorn.Shape) :
    Lifts (productMap (Simplicial.Map.identity D) (SignatureSimplicialHorn.inclusion horn)) test := by
  let C := SignatureSimplicialHorn.subobject.{u} horn
  let A := empty D
  let intoBox : Simplicial.Map (product D C.domain) (SignatureSimplicialMonoProduct.union A C).domain.diagonal :=
    ⟨fun value => ⟨(value.1, value.2.val), Or.inr value.2.property⟩, fun _ _ => rfl⟩
  let outBox : Simplicial.Map (SignatureSimplicialMonoProduct.union A C).domain.diagonal (product D C.domain) :=
    ⟨fun value => ⟨value.val.1, ⟨value.val.2, value.property.resolve_left id⟩⟩, fun _ _ => rfl⟩
  exact Lifts.compose (Lifts.alongInverse intoBox outBox rfl rfl)
    (SignatureSimplicialMonoProduct.hornBoxLifts A test horn kan)

/-- Form the actual mapping object of a Kan test at an arbitrary
    simplicial set, by currying its original horn product lifts. -/
def exponentMapKan (D : Simplicial.{u}) {E T : Simplicial.{u}} (test : Simplicial.Map E T)
    (kan : SignatureSimplicialHorn.Kan test) :
    SignatureSimplicialHorn.Kan (postcompose (K := D) test) := fun horn square => by
  let left := SignatureSimplicialHorn.inclusion.{u} horn
  have agrees : (uncurry square.top).thenMap test =
      (productMap (Simplicial.Map.identity D) left).thenMap (uncurry square.bottom) :=
    (uncurry_target square.top test).symm.trans
      ((congrArg uncurry square.commutes).trans (uncurry_source left square.bottom))
  let fill := emptyBoxLift D test kan horn ⟨uncurry square.top, uncurry square.bottom, agrees⟩
  exact ⟨curry fill.map,
    (curry_source left fill.map).symm.trans ((congrArg curry fill.readsTop).trans (curry_uncurry square.top)),
    (curry_target fill.map test).symm.trans ((congrArg curry fill.readsBottom).trans (curry_uncurry square.bottom))⟩

private def exponentPoint (D A : Simplicial.{u}) : Simplicial.Map A (exponent D Simplicial.Point) :=
  ⟨fun _ => Simplicial.point _, fun _ _ => rfl⟩

/-- Actual powers of a Kan complex are Kan. -/
def exponentKan (D T : Simplicial.{u}) (kan : SignatureSimplicialHorn.Kan (Simplicial.point T)) :
    SignatureSimplicialHorn.Kan (Simplicial.point (exponent D T)) := fun horn square => by
  let pointwise := exponentMapKan D (Simplicial.point T) kan
  let fill := pointwise horn ⟨square.top, exponentPoint D _, Simplicial.Map.ext fun _ =>
    Simplicial.Map.ext fun _ => (show (_ : PUnit) = _ from Subsingleton.elim _ _)⟩
  exact ⟨fill.map, fill.readsTop, Simplicial.Map.ext fun _ =>
    (show (_ : PUnit) = _ from Subsingleton.elim _ _)⟩

/-- Composition preserves the Kan lifting structure. -/
def composeKan {A B C : Simplicial.{u}} (first : Simplicial.Map A B) (next : Simplicial.Map B C)
    (lower : SignatureSimplicialHorn.Kan first) (upper : SignatureSimplicialHorn.Kan next) :
    SignatureSimplicialHorn.Kan (first.thenMap next) := fun horn square => by
  let middle := upper horn ⟨square.top.thenMap first, square.bottom, square.commutes⟩
  let fill := lower horn ⟨square.top, middle.map, middle.readsTop.symm⟩
  exact ⟨fill.map, fill.readsTop, (congrArg (fun map => map.thenMap next) fill.readsBottom).trans middle.readsBottom⟩

local notation "Δ" => SignatureBisimplicialSkeletalAttachment.representable

variable {E T : Simplicial.{u}} (n : Nat) (test : Simplicial.Map E T)
  (kan : SignatureSimplicialHorn.Kan test)

private abbrev fullPre := precompose (Y := T) (boundaryInclusion n)

/-- The exact second projection of the relative target is Kan by
    pullback of the original test's boundary power. -/
def readFullKan : SignatureSimplicialHorn.Kan (readFull n test) := fun horn square => by
  let prior := exponentMapKan (boundary n) test kan
  let lower := prior horn ⟨square.top.thenMap (readBoundary n test), square.bottom.thenMap (fullPre (T := T) n),
    (congrArg square.top.thenMap (relativeTarget_agrees n test)).trans
      (congrArg (fun map => map.thenMap (fullPre (T := T) n)) square.commutes)⟩
  let chosen : Simplicial.Map (SignatureSimplicialHorn.simplex horn) (relativeTarget n test) :=
    ⟨fun point => ⟨(lower.map.apply point, square.bottom.apply point),
      congrArg (fun map => map.apply point) lower.readsBottom⟩,
      fun shape point => Subtype.ext (Prod.ext (lower.map.natural shape point) (square.bottom.natural shape point))⟩
  exact ⟨chosen, Simplicial.Map.ext fun point => Subtype.ext (Prod.ext
    (congrArg (fun map => map.apply point) lower.readsTop)
    (congrArg (fun map => map.apply point) square.commutes).symm), rfl⟩

/-- The relative mapping target is itself Kan whenever the original
    test's codomain is Kan. -/
def relativeTargetKan (target : SignatureSimplicialHorn.Kan (Simplicial.point T)) :
    SignatureSimplicialHorn.Kan (Simplicial.point (relativeTarget n test)) := by
  have same : (readFull n test).thenMap (Simplicial.point (exponent (Δ n) T)) =
      Simplicial.point (relativeTarget n test) := rfl
  exact same ▸ composeKan (readFull n test) (Simplicial.point _) (readFullKan n test kan) (exponentKan (Δ n) T target)

/-- The ordinary relative test preserves the restricted test class. -/
theorem relativeFibrant (basic : BasicProducts.{u}) (marked : FibrantTests test) :
    FibrantTests (relativeTest n test) :=
  let kan := Classical.choice marked.1
  ⟨⟨fun horn => relativeLifts n test (SignatureSimplicialHorn.subobject horn) (basic n horn test kan)⟩,
   ⟨relativeTargetKan n test kan (Classical.choice marked.2)⟩⟩

/-- The actual ordinary boundary product lifts against the restricted
    Kan tests by its corresponding relative lifting square. -/
def boundaryProduct (basic : BasicProducts.{u}) {X : Simplicial.{u}} (rank : Nat) (C : Subobject X)
    (lifts : Against FibrantTests C.include_) : Against FibrantTests (box rank C).include_ := fun test marked =>
  boxLifts rank test C (lifts (relativeTest rank test) (relativeFibrant rank test basic marked))

theorem pointMarked (K : KanComplex.{u}) : FibrantTests (Simplicial.point K.val) :=
  ⟨K.property, ⟨fun _ _ => ⟨Simplicial.point _, Simplicial.Map.ext fun _ =>
    (show (_ : PUnit) = _ from Subsingleton.elim _ _), Simplicial.Map.ext fun _ =>
    (show (_ : PUnit) = _ from Subsingleton.elim _ _)⟩⟩⟩

omit n test kan in
/-- The same chosen completion inverts maps lifting against Kan tests
    with Kan codomain. The completed source's point test supplies the
    actual monomorphism proof required by the relative cylinder. -/
def inverseFromLifts (basic : BasicProducts.{u}) {X Y : Simplicial.{u}}
    (f : Simplicial.Map X Y) (lifts : Against FibrantTests f) :
    Inverse (E := category) ((completion (fromBasicProducts basic)).map f) :=
  let pointLift := lifts (Simplicial.point (complete X).val) (pointMarked (complete X))
  inverseFromPointAndCylinder f (fromBasicProducts basic) pointLift
    (fun {K} first next h =>
      (extendRelativeWithTests (K := K) f (injectiveFromPointLift f pointLift) first next h
        (pointMarked K) (fun sub fits => boundaryProduct basic 1 sub fits) lifts).homotopy)

end
end NatCubical.Glue.Sections.SignatureSimplicialFibrantTests

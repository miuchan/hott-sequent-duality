import CubicalSignatureNativePrefixExpressions
import CubicalSignatureKaposiKovacsDisplayedUniverse

namespace NatCubical.Glue.Sections.SignatureNativePrefixEvaluatedFibreLifts

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {R T U A : Shape P} (base : Morphism R T) (original : Morphism U A) (change : Morphism T A) (read : Morphism R U)

/-- A whole-motion square whose actual fibre maps admit Cartesian lifts. -/
structure Cartesian where
  square : read.thenMap original = base.thenMap change
  lifts : ∀ X, (⟨read.map X, fun point => congrArg (fun move => (move.map X).apply point) square⟩ :
    FamilyMap (base.map X) (original.map X) (change.map X)).Lift

variable {base original change read} (cartesian : Cartesian base original change read)
  {S : Shape P} (parameter : Morphism S T) (payload : Morphism S U)
  (fits : payload.thenMap original = parameter.thenMap change)

include fits in
private theorem at_fit (X : C.Obj) {d : Nat} (point : (S.space X).At d) :
    (original.map X).apply ((payload.map X).apply point) = (change.map X).apply ((parameter.map X).apply point) :=
  congrArg (fun move => (move.map X).apply point) fits

private abbrev mapAt (X : C.Obj) :=
  liftMap (cartesian.lifts X) (parameter.map X) (payload.map X) (at_fit parameter payload fits X)

private theorem parameter_read (X : C.Obj) {d : Nat} (point : (S.space X).At d) :
    (base.map X).apply ((mapAt cartesian parameter payload fits X).apply point) = (parameter.map X).apply point :=
  (cartesian.lifts X).lift_parameter _ _ (at_fit parameter payload fits X point)

private theorem payload_read (X : C.Obj) {d : Nat} (point : (S.space X).At d) :
    (read.map X).apply ((mapAt cartesian parameter payload fits X).apply point) = (payload.map X).apply point :=
  (cartesian.lifts X).lift_value _ _ (at_fit parameter payload fits X point)

/-- The Cartesian lift of two evaluated maps is evaluated on the entire
    model mapping path. Its two observations determine it uniquely. -/
def lift : Morphism S R where
  map := mapAt cartesian parameter payload fits
  natural {X Y} f := by
    apply Map.equal_of_apply_eq
    intro d point
    let lifted := (mapAt cartesian parameter payload fits X).apply point
    let after := (S.change f).apply point
    apply (cartesian.lifts Y).ext
    · exact (congrArg (fun move => move.apply lifted) (base.natural f)).symm.trans
        ((congrArg (T.change f).apply (parameter_read cartesian parameter payload fits X point)).trans
          ((congrArg (fun move => move.apply point) (parameter.natural f)).trans
            (parameter_read cartesian parameter payload fits Y after).symm))
    · exact (congrArg (fun move => move.apply lifted) (read.natural f)).symm.trans
        ((congrArg (U.change f).apply (payload_read cartesian parameter payload fits X point)).trans
          ((congrArg (fun move => move.apply point) (payload.natural f)).trans
            (payload_read cartesian parameter payload fits Y after).symm))
  preserves {_ Y} f := by
    apply Map.equal_of_apply_eq
    intro d point
    let X := (P f).apex
    let lifted := (mapAt cartesian parameter payload fits X).apply point
    let after := (S.motion f).apply point
    apply (cartesian.lifts Y).ext
    · exact (congrArg (fun move => move.apply lifted) (base.preserves f)).symm.trans
        ((congrArg (T.motion f).apply (parameter_read cartesian parameter payload fits X point)).trans
          ((congrArg (fun move => move.apply point) (parameter.preserves f)).trans
            (parameter_read cartesian parameter payload fits Y after).symm))
    · exact (congrArg (fun move => move.apply lifted) (read.preserves f)).symm.trans
        ((congrArg (U.motion f).apply (payload_read cartesian parameter payload fits X point)).trans
          ((congrArg (fun move => move.apply point) (payload.preserves f)).trans
            (payload_read cartesian parameter payload fits Y after).symm))

theorem lift_parameter : (lift cartesian parameter payload fits).thenMap base = parameter :=
  Morphism.ext (funext fun X => Map.equal_of_apply_eq (parameter_read cartesian parameter payload fits X))

theorem lift_payload : (lift cartesian parameter payload fits).thenMap read = payload :=
  Morphism.ext (funext fun X => Map.equal_of_apply_eq (payload_read cartesian parameter payload fits X))

include cartesian in
theorem unique {first next : Morphism S R} (commonParameter : first.thenMap base = next.thenMap base)
    (commonPayload : first.thenMap read = next.thenMap read) : first = next :=
  Morphism.ext (funext fun X => Map.equal_of_apply_eq fun point => (cartesian.lifts X).ext
    (congrArg (fun map => (map.map X).apply point) commonParameter)
    (congrArg (fun map => (map.map X).apply point) commonPayload))

end
end NatCubical.Glue.Sections.SignatureNativePrefixEvaluatedFibreLifts

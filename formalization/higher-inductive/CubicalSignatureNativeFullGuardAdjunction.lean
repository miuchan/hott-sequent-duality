import CubicalSignatureNativeRawRoofInitiality

namespace NatCubical.Glue.Sections.SignatureNativeFullGuardAdjunction

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeGuardedCellModels (Rule Model Arrow category forget)
open SignatureNativeGuardedPrefixPaths (Evaluation)
open SignatureNativeRawRoofInitiality (Step)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} (rule : Rule P.carrier)

/-- The written guard covers every actual argument at each earlier
    model, including the case of an empty evaluated input. -/
def Full : Prop :=
  ∀ (X : P.models.Obj) {d : Nat} (point : (rule.arity.space X).At d), (rule.arity.face X).Holds point

variable (covered : Full rule)

def atModel (X : P.models.Obj) : Model rule where
  old := X
  value := ⟨fun point => (rule.boundary X).apply ⟨point, covered X point⟩,
    fun point sub => (rule.boundary X).natural ⟨point, covered X point⟩ sub⟩
  over := Map.equal_of_apply_eq fun point =>
    congrArg (fun map => map.apply ⟨point, covered X point⟩) (rule.boundary_over X)
  onBoundary := Map.equal_of_apply_eq fun _ => rfl

private def lift {X : P.models.Obj} (Y : Model rule) (f : P.models.Hom X Y.old) :
    Arrow (atModel rule covered X) Y where
  old := f
  preserves := Map.equal_of_apply_eq fun point =>
    let guarded := ⟨point, covered X point⟩
    (congrArg (fun map => map.apply guarded) (rule.boundary_natural f)).trans
      (congrArg (fun map => map.apply ((rule.arity.guardMap f).apply guarded)) Y.onBoundary).symm

private def free : Functor P.models (category rule) where
  obj := atModel rule covered
  map f := lift rule covered _ f
  map_id _ := Arrow.ext rfl
  map_comp _ _ := Arrow.ext rfl

/-- A lowered decoded head with full written guard adds its canonical
    field without changing the old carrier or inherited marks. -/
def step (evaluate : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), Evaluation rule (P.paths f)) :
    Step P (P.guard rule evaluate) where
  free := free rule covered
  forget := forget rule
  adjunction := {
    raise arrow := arrow.old
    lower f := lift rule covered _ f
    lower_raise _ := Arrow.ext rfl
    raise_lower _ := rfl
    pre _ _ := Arrow.ext rfl
    post _ _ := Arrow.ext rfl }
  marked _ marked := marked
  forgetMarked _ marked := marked

end
end NatCubical.Glue.Sections.SignatureNativeFullGuardAdjunction

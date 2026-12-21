import CubicalSignatureNativeGuardedCellModelsPullbacks
import CubicalSignatureGuardedDerivedInitiality

namespace NatCubical.Glue.Sections.SignatureNativeGuardedCellModels

open SignatureIdentityCompiler (Context)
open PrincipalMatching (SortCategory)
open SignatureNativeGuardedCellModelsPullbacks (Preserved nativeCarrier nativePreserved preservesFurther)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (HypercoverSystem Cocycle)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedDerivedInitiality
  (Initial nerveContraction)

universe u

noncomputable section

/-- The data needed to adjoin another constructor over the same computed dependent carrier. -/
structure Telescope (B : Context.{u}) where
  models : SortCategory.{u+1,u+1}
  covered : ∀ {X Y : models.Obj}, models.Hom X Y → Prop
  covers : HypercoverSystem (D := models) covered
  carrier : Functor models (SignatureNativeDependentSorts.category B)
  preservesMarks : ∀ {X Y : models.Obj} (move : models.Hom X Y), covered move →
    SignatureNativeDependentSorts.Marked (carrier.map move)
  preservesPullbacks : ∀ {X Y Z : models.Obj} (a : models.Hom X Z) (b : models.Hom Y Z) (mark : covered b),
    Preserved (carrier := carrier) (covers.baseChange a b mark).val

namespace Telescope

variable {B : Context.{u}}

def native (B : Context.{u}) : Telescope B where
  models := SignatureNativeDependentSorts.category B
  covered := SignatureNativeDependentSorts.Marked
  covers := SignatureNativeDependentSortPullbacks.hypercovers B
  carrier := nativeCarrier B
  preservesMarks _ mark := mark
  preservesPullbacks a b mark := nativePreserved a b (Classical.choice mark.1) (Classical.choice mark.2)

variable (old : Telescope B) (rule : Rule old.carrier)

/-- The old-to-new successor retains the pullback data for further declarations.
    The next arity, index and boundary may use every earlier chosen constructor. -/
def adjoin : Telescope B where
  models := category rule
  covered := Marked rule old.covered
  covers := SignatureNativeGuardedCellModelsPullbacks.hypercovers rule old.covers old.preservesPullbacks
  carrier := (forget rule).comp old.carrier
  preservesMarks move mark := old.preservesMarks move.old mark
  preservesPullbacks a b mark :=
    let previous := old.covers.baseChange a.old b.old mark
    let selected := old.preservesPullbacks a.old b.old mark
    preservesFurther a b previous.val selected selected

def roofs (source target : old.models.Obj) : SortCategory :=
  Cocycle.category (D := old.models) old.covered source target

section EmptyArity

variable {start : old.models.Obj}
  (initial : Initial (D := old.models) start)
  (empty : ∀ {d : Nat} (_probe : (rule.arity.space start).At d), False)

def emptyConstructor : Model rule where
  old := start
  value := ⟨fun probe => (empty probe).elim, fun probe _ => (empty probe).elim⟩
  over := Map.equal_of_apply_eq fun probe => (empty probe).elim
  onBoundary := Map.equal_of_apply_eq fun probe => (empty probe.val).elim

def fromEmpty (target : Model rule) : Arrow (emptyConstructor old rule empty) target :=
  ⟨initial.arrow target.old, Map.equal_of_apply_eq fun probe => (empty probe).elim⟩

/-- An empty actual input telescope at the old initial model preserves strict initiality. -/
def initialExtension : Initial (D := (adjoin old rule).models) (emptyConstructor old rule empty) :=
  ⟨fromEmpty old rule initial empty, fun target arrow => Arrow.ext (initial.unique target.old arrow.old)⟩

def initialRoofContraction (target : Model rule) :=
  nerveContraction (initialExtension old rule initial empty) (Marked rule old.covered)
    ((adjoin old rule).covers.identities (emptyConstructor old rule empty)) target

end EmptyArity

end Telescope

end
end NatCubical.Glue.Sections.SignatureNativeGuardedCellModels

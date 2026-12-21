import CubicalSignatureInverseFlagFunctors
import CubicalSignatureOperationalHypercovers

namespace NatCubical.Glue.Sections.SignatureInverseFlagRoofRetag

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor)
open SignatureSubdivisionBoundaryAnchor (Flag inverseShape)

universe u v w a b r

variable {C : SortCategory.{v,w}} (marked : ∀ {A B : C.Obj}, C.Hom A B → Prop)
  {A B A' B' : C.Obj} (source : A = A') (target : B = B')

def roof (R : Cocycle marked A B) : Cocycle marked A' B' := by
  cases source
  cases target
  exact R

def refinement {R T : Cocycle marked A B} (f : Cocycle.Refinement marked R T) :
    Cocycle.Refinement marked (roof marked source target R) (roof marked source target T) := by
  cases source
  cases target
  exact f

variable {V : Type u} {precedes : V → V → Prop}

def data (before : SignatureInverseFlagFunctors.Data precedes (Cocycle.category marked A B)) : SignatureInverseFlagFunctors.Data precedes (Cocycle.category marked A' B') := by
  cases source
  cases target
  exact before

/-- Retagging a roof flag diagram commutes with reading and rendering its proper refinements. -/
theorem mapped_proper (before : SignatureInverseFlagFunctors.Data precedes (Cocycle.category marked A B))
    {D : SortCategory.{a,b}} (F : Functor (Cocycle.category marked A' B') D)
    {i j : Flag precedes} (edge : (inverseShape precedes).Edge i j) :
    HEq (F.map ((data marked source target before).properMap edge))
      (F.map (refinement marked source target (before.properMap edge))) := by
  cases source
  cases target
  rfl

/-- Observation of the underlying proper arrow commutes with endpoint retagging. -/
theorem observed_proper
    (before : SignatureInverseFlagFunctors.Data precedes (Cocycle.category marked A B))
    {Output : C.Obj → C.Obj → Sort r}
    (observe : ∀ {X Y : C.Obj}, C.Hom X Y → Output X Y)
    {i j : Flag precedes} (edge : (inverseShape precedes).Edge i j) :
    HEq (observe ((data marked source target before).properMap edge).value)
      (observe (refinement marked source target (before.properMap edge)).value) := by
  cases source
  cases target
  rfl

end NatCubical.Glue.Sections.SignatureInverseFlagRoofRetag

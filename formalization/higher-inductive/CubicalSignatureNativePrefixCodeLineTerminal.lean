import CubicalSignatureNativePrefixCodeLineLimits
import CubicalSignatureNativeMixedPrefixes

namespace NatCubical.Glue.Sections.SignatureNativePrefixCodeLineTerminal

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCylinders (cylinder signed)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativePrefixCodeLineLimits (extendedCarrier)
open SignatureNativePrefixMatchingLimits (Terminal)
open SignatureNativePrefixUniverseModels (matchingMap)
open SignatureNativePointedRoofs (unitFamily)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S : Shape P} {ends : Bool → Endpoint S}

/-- Reindexing the chosen unit composition is exact at any argument map. -/
theorem unit_reindex {A D : Context.{u}} (map : Map A D) :
    (unitFamily D).reindex map = unitFamily A := by
  rfl

variable (prior : Terminal carrier)
  (unitEnds : ∀ side, (ends side).family prior.obj = unitFamily (S.space prior.obj))

/-- A terminal code line when the prescribed old terminal endpoints are
    literally the chosen unit displays. -/
def model : Model ends where
  native := SignatureNativePrefixUniverseTerminal.terminalAt (cylinder S) prior.obj
  atEnd side := (unit_reindex ((signed S side).map prior.obj)).trans (unitEnds side).symm

variable (X : Model ends)

private abbrev wholeArrow := SignatureNativePrefixUniverseTerminal.arrow (cylinder S) X.native (prior.arrow X.old)

private theorem unit_ext {d : Nat} {one next : (model prior unitEnds).native.total.At d}
    (base : one.1 = next.1) : one = next :=
  Sigma.ext base (heq_of_eq (Subsingleton.elim (α := PUnit.{u+1}) _ _))

/-- In the terminal whole display it suffices to verify the signed base square.
    This uses the actual endpoint arrows of the earlier model. -/
def arrow : Arrow X (model prior unitEnds) where
  native := wholeArrow prior X
  atEnd side := Map.equal_of_apply_eq fun point => unit_ext prior unitEnds (by
    let f := prior.arrow X.old
    let base := ((ends side).family X.old).family.projection.apply point
    have atLeft :
        ((wholeArrow prior X).value.value.apply ((X.includeEnd side).value.apply point)).1 =
          ((cylinder S).change f).apply (((signed S side).map X.old).apply base) :=
      ((wholeArrow prior X).value.over ((X.includeEnd side).value.apply point)).trans
        (congrArg ((cylinder S).change f).apply ((X.includeEnd side).over point))
    have atRight :
        (((model prior unitEnds).includeEnd side).value.apply (((ends side).change f).value.apply point)).1 =
          ((signed S side).map prior.obj).apply ((S.change f).apply base) :=
      (((model prior unitEnds).includeEnd side).over (((ends side).change f).value.apply point)).trans
        (congrArg ((signed S side).map prior.obj).apply (((ends side).change f).over point))
    exact atLeft.trans ((congrArg (fun name => name.apply base) ((signed S side).natural f)).trans atRight.symm))

theorem arrow_unique (other : Arrow X (model prior unitEnds)) :
    other = arrow prior unitEnds X :=
  Arrow.ext (SignatureNativePrefixUniverseTerminal.arrow_unique (cylinder S) X.native (prior.arrow X.old)
    other.native (prior.unique other.native.old))

def matchingKan : Kan Cofibrations.original (matchingMap (arrow prior unitEnds X).native) :=
  SignatureNativePrefixUniverseTerminal.matchingKan _ X.native (prior.arrow X.old)

def terminal : Terminal (extendedCarrier ends) where
  obj := model prior unitEnds
  arrow := arrow prior unitEnds
  unique f := arrow_unique prior unitEnds _ f
  fibration X := prior.fibration X.old
  sectionMap := prior.sectionMap
  section_over := prior.section_over
  retract := prior.retract

section Pair

open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixCodeLineModels (pairEndpoints)
open SignatureNativePrefixUniverseShapes (weaken)

variable (before : Prefix B) (arity : Shape before.paths)

abbrev first := before.adjoinUniverse arity
abbrev second := (first before arity).adjoinUniverse (weaken arity arity)

/-- The two actual preceding universes have unit at their selected terminal. -/
theorem pair_unit (side : Bool) :
    (pairEndpoints arity side).family (second before arity).terminal.obj =
      unitFamily ((SignatureNativePrefixCodeLineModels.pairArity arity).space (second before arity).terminal.obj) := by
  cases side <;> rfl

def pairTerminal : Terminal (extendedCarrier (pairEndpoints arity)) :=
  terminal (second before arity).terminal (pair_unit before arity)

end Pair

end
end NatCubical.Glue.Sections.SignatureNativePrefixCodeLineTerminal

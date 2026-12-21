import CubicalSignatureNativePrefixCodeLineModels
import CubicalSignatureNativePrefixUniversePullbacks
import CubicalSignatureNativePrefixUniversePathMarking
import CubicalSignatureNativePrefixUniverseTerminal

namespace NatCubical.Glue.Sections.SignatureNativePrefixCodeLineLimits

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths Diagram)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixShapePullbacks (AtPullback)
open SignatureNativePrefixCylinders (cylinder signed cylinder_pullback)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow category forget whole)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open OperationalHypercovers (Pullback)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S : Shape P} {ends : Bool → Endpoint S} {X Y Z : Model ends}

abbrev extendedCarrier (ends : Bool → Endpoint S) := (forget ends).comp carrier

/-- A prescribed restriction includes the chosen Kan structure. -/
abbrev Prescribed (ends : Bool → Endpoint S) (family : SignatureNativePrefixUniverseModels.Model (cylinder S)) :=
  ∀ side, family.family.reindex ((signed S side).map family.old) = (ends side).family family.old

abbrev installed {family : SignatureNativePrefixUniverseModels.Model (cylinder S)}
    (prescribed : Prescribed ends family) : Model ends := ⟨family, prescribed⟩

/-- This is the exact square a chosen whole-family arrow must have on each signed display. -/
abbrev SignedArrow (X Y : Model ends) (wholeMap : SignatureNativePrefixUniverseModels.Arrow X.native Y.native) :=
  ∀ side, (X.includeEnd side).value.thenMap wholeMap.value.value =
    ((ends side).change wholeMap.old).value.thenMap (Y.includeEnd side).value

section Paths

variable (f : Arrow X Y)

open SignatureNativePrefixUniversePaths in
/-- A choice of endpoint-compatible path uses the already constructed
    whole path, and asks precisely for the three restrictions and both chosen families. -/
structure PathReady where
  prescribed : Prescribed ends (apex f.native)
  left : SignedArrow (installed prescribed) X (left f.native)
  right : SignedArrow (installed prescribed) Y (right f.native)
  graph : SignedArrow X (installed prescribed) (graph f.native)

variable (ready : PathReady f)

def pathLeft : Arrow (installed ready.prescribed) X :=
  ⟨SignatureNativePrefixUniversePaths.left f.native, ready.left⟩

def pathRight : Arrow (installed ready.prescribed) Y :=
  ⟨SignatureNativePrefixUniversePaths.right f.native, ready.right⟩

def pathGraph : Arrow X (installed ready.prescribed) :=
  ⟨SignatureNativePrefixUniversePaths.graph f.native, ready.graph⟩

abbrev prior := P f.native.old

/-- The constant graph and both strict path legs lift to the constrained category. -/
def pathDiagram : Diagram (extendedCarrier ends) f where
  apex := installed ready.prescribed
  left := pathLeft f ready
  right := pathRight f ready
  graph := pathGraph f ready
  graph_left := Arrow.ext (SignatureNativePrefixUniversePaths.graph_left f.native)
  graph_right := Arrow.ext (SignatureNativePrefixUniversePaths.graph_right f.native)
  marked := (prior f).marked
  jointKan := (prior f).jointKan
  indexLine := (prior f).indexLine
  totalLine := (prior f).totalLine
  index_lower := (prior f).index_lower
  index_upper := (prior f).index_upper
  index_graph := (prior f).index_graph
  total_lower := (prior f).total_lower
  total_upper := (prior f).total_upper
  total_graph := (prior f).total_graph
  projects := (prior f).projects
  read := (prior f).read
  read_index := (prior f).read_index
  read_left := (prior f).read_left
  read_line := (prior f).read_line
  ext := (prior f).ext

end Paths

section Pullbacks

open SignatureNativePrefixUniversePullbacks (model left right square chosenPullback presheafTotal)
open SignatureNativePrefixUniverseModels (matchingMap)

variable (a : Arrow X Z) (b : Arrow Y Z) (old : Pullback a.native.old b.native.old)
  (kan : Kan Cofibrations.original (matchingMap b.native))

/-- Compatibility concerns the actual chosen matching pullback, not an
    independently chosen family isomorphic to its apex. -/
structure PullbackReady where
  prescribed : Prescribed ends (model a.native b.native old kan)
  left : SignedArrow (installed prescribed) X (left a.native b.native old kan)
  right : SignedArrow (installed prescribed) Y (right a.native b.native old kan)

variable (ready : PullbackReady a b old kan) (arityCone : AtPullback S old)

def first : Arrow (installed ready.prescribed) X :=
  ⟨left a.native b.native old kan, ready.left⟩

def second : Arrow (installed ready.prescribed) Y :=
  ⟨right a.native b.native old kan, ready.right⟩

private abbrev wholeCone := chosenPullback a.native b.native old kan
private abbrev totalCone :=
  presheafTotal a.native b.native old kan (cylinder_pullback S old arityCone)

variable {T : Model ends} (p : Arrow T X) (q : Arrow T Y) (agrees : p.thenMap a = q.thenMap b)

include agrees in
private theorem wholeAgree : p.native.thenMap a.native = q.native.thenMap b.native :=
  congrArg Arrow.native agrees

private def liftWhole :=
  (wholeCone a b old kan).lift p.native q.native (wholeAgree a b p q agrees)

include arityCone in
private theorem checkLift : SignedArrow T (installed ready.prescribed)
    (liftWhole a b old kan p q agrees) := by
  intro sign
  let lifted := liftWhole a b old kan p q agrees
  let cone := wholeCone a b old kan
  have lower := cone.lift_left p.native q.native (wholeAgree a b p q agrees)
  have upper := cone.lift_right p.native q.native (wholeAgree a b p q agrees)
  apply (totalCone a b old kan arityCone).hom_ext
  · calc
      _ = (T.includeEnd sign).value.thenMap p.native.value.value :=
        congrArg (fun arrow => (T.includeEnd sign).value.thenMap arrow.value.value) lower
      _ = ((ends sign).change p.native.old).value.thenMap (X.includeEnd sign).value := p.atEnd sign
      _ = (((ends sign).change lifted.old).value.thenMap ((ends sign).change cone.left.old).value).thenMap
          (X.includeEnd sign).value := by
        have base : C.thenDo lifted.old cone.left.old = p.native.old :=
          congrArg SignatureNativePrefixUniverseModels.Arrow.old lower
        exact congrArg (fun map => map.thenMap (X.includeEnd sign).value)
          ((congrArg (fun move => ((ends sign).change move).value) base.symm).trans
            ((ends sign).map_comp lifted.old cone.left.old))
      _ = _ := (congrArg ((ends sign).change lifted.old).value.thenMap (ready.left sign)).symm
  · calc
      _ = (T.includeEnd sign).value.thenMap q.native.value.value :=
        congrArg (fun arrow => (T.includeEnd sign).value.thenMap arrow.value.value) upper
      _ = ((ends sign).change q.native.old).value.thenMap (Y.includeEnd sign).value := q.atEnd sign
      _ = (((ends sign).change lifted.old).value.thenMap ((ends sign).change cone.right.old).value).thenMap
          (Y.includeEnd sign).value := by
        have base : C.thenDo lifted.old cone.right.old = q.native.old :=
          congrArg SignatureNativePrefixUniverseModels.Arrow.old upper
        exact congrArg (fun map => map.thenMap (Y.includeEnd sign).value)
          ((congrArg (fun move => ((ends sign).change move).value) base.symm).trans
            ((ends sign).map_comp lifted.old cone.right.old))
      _ = _ := (congrArg ((ends sign).change lifted.old).value.thenMap (ready.right sign)).symm

private def lift : Arrow T (installed ready.prescribed) :=
  ⟨liftWhole a b old kan p q agrees, checkLift a b old kan ready arityCone p q agrees⟩

/-- The chosen pullback is created in the strict endpoint category.
    Commutation of the lift with the signs follows from the actual total cone. -/
def pullback : Pullback (D := category ends) a b where
  apex := installed ready.prescribed
  left := first a b old kan ready
  right := second a b old kan ready
  square := Arrow.ext (square a.native b.native old kan)
  lift p q same := lift a b old kan ready arityCone p q same
  lift_left p q same := Arrow.ext ((wholeCone a b old kan).lift_left p.native q.native (wholeAgree a b p q same))
  lift_right p q same := Arrow.ext ((wholeCone a b old kan).lift_right p.native q.native (wholeAgree a b p q same))
  unique p q same candidate h₀ h₁ :=
    Arrow.ext ((wholeCone a b old kan).unique p.native q.native (wholeAgree a b p q same)
      candidate.native (congrArg Arrow.native h₀) (congrArg Arrow.native h₁))

end Pullbacks

end
end NatCubical.Glue.Sections.SignatureNativePrefixCodeLineLimits

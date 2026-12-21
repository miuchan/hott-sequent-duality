import CubicalSignatureNativeRaisedGeneratedSupport

namespace NatCubical.Glue.Sections.SignatureNativeRaisedStructuralComparisons

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeRelativeKanSmallness (raised)
open SignatureNativeRaisedTableSupport (raiseObject raiseMove)
open SignatureNativeRaisedStructuralCharts (Chart RaisedIndex carrier path parameterChart productChart)
open SignatureNativeRaisedStructuralGuards (ComparisonMatch ParameterMatch guardChart faceUp)
open SignatureNativePrefixRecursiveCellTower (Object Move Endofunctor)
open SignatureNativePrefixRawArityMonos (Comparison variableArity parameterArity vertical productArity)
open SignatureNativePrefixRecursiveFixedGuards (guard Parameter includeGuard)
open SignatureNativePrefixRelativeMapSpaces (fst)
open SignatureNativePathInputExactness (verticalEndpoint verticalEndpoint_over_at)

universe u

noncomputable section

variable {A : Context.{u}}

def identity (F : Endofunctor A) : Comparison F F where
  value X := Move.id (F.obj X)
  natural _ := rfl

def thenComparison {F H I : Endofunctor A} (before : Comparison F H) (next : Comparison H I) :
    Comparison F I where
  value X := (before.value X).thenDo (next.value X)
  natural {X Y} f := by
    change (before.value X).thenDo ((next.value X).thenDo (I.map f)) =
      ((F.map f).thenDo (before.value Y)).thenDo (next.value Y)
    rw [next.natural f]
    change ((before.value X).thenDo (H.map f)).thenDo (next.value Y) = _
    rw [before.natural f]

theorem identity_reads {F : Endofunctor A} {G : Endofunctor (raised A)} (chart : Chart F G) :
    ComparisonMatch chart chart (identity F) (identity G) := fun _ => rfl

/-- Exact promotion of comparisons composes over the original
intermediate object and its whole slice map. -/
theorem composition_reads {F H I : Endofunctor A} {G J L : Endofunctor (raised A)}
    {left : Chart F G} {middle : Chart H J} {right : Chart I L}
    {before : Comparison F H} {next : Comparison H I} {beforeUp : Comparison G J} {nextUp : Comparison J L}
    (first : ComparisonMatch left middle before beforeUp) (later : ComparisonMatch middle right next nextUp) :
    ComparisonMatch left right (thenComparison before next) (thenComparison beforeUp nextUp) := by
  intro X
  change ((left.name X).thenDo (beforeUp.value (raiseObject X))).thenDo (nextUp.value (raiseObject X)) =
    (raiseMove (before.value X)).thenDo ((raiseMove (next.value X)).thenDo (right.name X))
  rw [first X]
  change (raiseMove (before.value X)).thenDo ((middle.name X).thenDo (nextUp.value (raiseObject X))) = _
  rw [later X]

/-- Forget the original external coordinate without changing the
recursive value or its result index. -/
def forgetParameter (F : Endofunctor A) (K : Context.{u}) : Comparison (parameterArity F K) F where
  value X := ⟨fst (F.obj X).total K, rfl⟩
  natural _ := rfl

theorem forgetParameter_reads {F : Endofunctor A} {G : Endofunctor (raised A)}
    (chart : Chart F G) (K : Context.{u}) :
    ComparisonMatch (parameterChart chart K) chart (forgetParameter F K) (forgetParameter G (raised K)) :=
  fun _ => rfl

/-- A fixed original product position keeps its actual varying input
and exact result projection. -/
def productPosition {J : Type u} (parts : J → Endofunctor A) (position : J) :
    Comparison (productArity parts) (parts position) where
  value _ := ⟨⟨fun point => point.val.2 position, fun _ _ => rfl⟩,
    Map.equal_of_apply_eq fun point => point.property position⟩
  natural _ := rfl

theorem productPosition_reads {J : Type u} {F : J → Endofunctor A} {G : J → Endofunctor (raised A)}
    (parts : ∀ i, Chart (F i) (G i)) (position : J) :
    ComparisonMatch (productChart parts) (parts position) (productPosition F position)
      (productPosition (fun i : RaisedIndex J => G i.down) ⟨position⟩) := fun _ => rfl

/-- Specializing a whole vertical path yields its original signed
endpoint at the same stationary result index. -/
def endpoint (A : Context.{u}) (side : Bool) : Comparison (vertical (A := A)) (variableArity A) where
  value X := ⟨verticalEndpoint X.project side,
    Map.equal_of_apply_eq fun point => verticalEndpoint_over_at X.project point side⟩
  natural f := Subtype.ext (Map.equal_of_apply_eq fun point => (f.val.natural point.val.2 (CubeSub.close side)).symm)

theorem endpoint_reads (A : Context.{u}) (side : Bool) :
    ComparisonMatch (path A) (carrier A) (endpoint A side) (endpoint (raised A) side) := fun _ => rfl

/-- A structural guard remembers its literal inclusion in the body. -/
def inclusion {F : Endofunctor A} {K : Context.{u}} (p : Parameter F K)
    (face : CofibrantParameterFace Cofibrations.original K) : Comparison (guard F p face) F where
  value X := includeGuard F p face X
  natural _ := rfl

theorem inclusion_reads {F : Endofunctor A} {G : Endofunctor (raised A)} {K : Context.{u}}
    (body : Chart F G) (old : Parameter F K) (new : Parameter G (raised K)) (agreement : ParameterMatch body old new)
    (face : CofibrantParameterFace Cofibrations.original K) :
    ComparisonMatch (guardChart body old new agreement face) body (inclusion old face) (inclusion new (faceUp face)) :=
  fun _ => rfl

end
end NatCubical.Glue.Sections.SignatureNativeRaisedStructuralComparisons

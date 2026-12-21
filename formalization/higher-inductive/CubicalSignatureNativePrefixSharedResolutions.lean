import CubicalSignatureNativePrefixFillerArities

namespace NatCubical.Glue.Sections.SignatureNativePrefixSharedResolutions

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixFillerArities
  (fillers argument argumentUniform whole whole_cap whole_base upper upper_over
   shared sharedFirst sharedNext sharedArgument sharedArgument_next sharedUniform)
open SignatureNativePrefixArityLimits
  (pathShape pathMorphism endpointMorphism lift lift_left lift_right hom_ext)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownDenominators (UniformFillers)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S : Shape P}

/-- One actual resolution over the common argument arity. The chosen
    uniform lifts concern its complete argument projection. -/
structure Resolution (S : Shape P) where
  arity : Shape P
  toArgument : Morphism arity S
  uniform : ∀ X, UniformFillers (over := toArgument.map X) Cofibrations.original

namespace Resolution

variable {V Q : Shape P} (over : Morphism V Q)
  (cap : Morphism S V) (trace : Morphism S (pathShape Q))
  (starts : cap.thenMap over = trace.thenMap (endpointMorphism Q false))

/-- An actual relative lower filler space is a resolution before any
    further guard clock is adjoined. -/
def ofFiller (kan : ∀ X, Kan Cofibrations.original (over.map X)) : Resolution S :=
  ⟨fillers over cap trace starts, argument over cap trace starts,
    fun X => argumentUniform over cap trace starts X (kan X)⟩

end Resolution

/-- Take the common original argument together with every independent
    whole resolution. The empty collection requires only that argument. -/
def combine : List (Resolution S) → Resolution S
  | [] => ⟨S, Morphism.id S, fun X => UniformFillers.identity (S.space X) Cofibrations.original⟩
  | first :: rest =>
    let tail := combine rest
    ⟨shared first.toArgument tail.toArgument, sharedArgument first.toArgument tail.toArgument,
      fun X => sharedUniform first.toArgument tail.toArgument X (first.uniform X) (tail.uniform X)⟩

/-- Projection to the original resolved argument of any indexed component.
    The map retains the whole motion recorded by the component. -/
def projection : ∀ (inputs : List (Resolution S)) (position : Fin inputs.length),
    Morphism (combine inputs).arity (inputs.get position).arity
  | [], position => position.elim0
  | first :: rest, ⟨0, _⟩ => sharedFirst first.toArgument (combine rest).toArgument
  | first :: rest, ⟨index+1, fits⟩ =>
    (sharedNext first.toArgument (combine rest).toArgument).thenMap
      (projection rest ⟨index, Nat.lt_of_succ_lt_succ fits⟩)

/-- All component projections keep the same original arguments. -/
theorem projection_argument : ∀ (inputs : List (Resolution S)) (position : Fin inputs.length),
    (projection inputs position).thenMap (inputs.get position).toArgument = (combine inputs).toArgument
  | [], position => position.elim0
  | _ :: _, ⟨0, _⟩ => rfl
  | first :: rest, ⟨index+1, fits⟩ =>
    (congrArg (sharedNext first.toArgument (combine rest).toArgument).thenMap
      (projection_argument rest ⟨index, Nat.lt_of_succ_lt_succ fits⟩)).trans
      (sharedArgument_next first.toArgument (combine rest).toArgument).symm

/-- An observation already read on the original arguments can be pulled
    through any component without changing its selected result. -/
theorem projection_read {D : Shape P} (inputs : List (Resolution S)) (position : Fin inputs.length)
    (observed : Morphism (inputs.get position).arity D) (original : Morphism S D)
    (reads : observed = (inputs.get position).toArgument.thenMap original) :
    (projection inputs position).thenMap observed = (combine inputs).toArgument.thenMap original :=
  (congrArg (projection inputs position).thenMap reads).trans
    (congrArg (fun map => map.thenMap original) (projection_argument inputs position))

section Filler

variable {V Q : Shape P} (over : Morphism V Q)
  (cap : Morphism S V) (trace : Morphism S (pathShape Q))
  (starts : cap.thenMap over = trace.thenMap (endpointMorphism Q false))
  (kan : ∀ X, Kan Cofibrations.original (over.map X))
  (inputs : List (Resolution S)) (position : Fin inputs.length)
  (found : inputs.get position = Resolution.ofFiller over cap trace starts kan)

private def retag {T : Shape P} {before after : Resolution S} (same : before = after)
    (move : Morphism T before.arity) : Morphism T after.arity :=
  same ▸ move

private theorem retag_reads {T : Shape P} {before after : Resolution S} (same : before = after)
    (move : Morphism T before.arity) :
    (retag same move).thenMap after.toArgument = move.thenMap before.toArgument := by
  cases same
  rfl

def toFiller : Morphism (combine inputs).arity (fillers over cap trace starts) :=
  retag found (projection inputs position)

theorem toFiller_argument :
    (toFiller over cap trace starts kan inputs position found).thenMap (argument over cap trace starts) =
      (combine inputs).toArgument :=
  (retag_reads found (projection inputs position)).trans (projection_argument inputs position)

abbrev componentLine : Morphism (combine inputs).arity (pathShape V) :=
  (toFiller over cap trace starts kan inputs position found).thenMap (whole over cap trace starts)

theorem componentLine_cap :
    (componentLine over cap trace starts kan inputs position found).thenMap (endpointMorphism V false) =
      (combine inputs).toArgument.thenMap cap :=
  (congrArg (toFiller over cap trace starts kan inputs position found).thenMap (whole_cap over cap trace starts)).trans
    (congrArg (fun map => map.thenMap cap) (toFiller_argument over cap trace starts kan inputs position found))

theorem componentLine_base :
    (componentLine over cap trace starts kan inputs position found).thenMap (pathMorphism over) =
      (combine inputs).toArgument.thenMap trace :=
  (congrArg (toFiller over cap trace starts kan inputs position found).thenMap (whole_base over cap trace starts)).trans
    (congrArg (fun map => map.thenMap trace) (toFiller_argument over cap trace starts kan inputs position found))

abbrev componentUpper : Morphism (combine inputs).arity V :=
  (toFiller over cap trace starts kan inputs position found).thenMap (upper over cap trace starts)

theorem componentUpper_line :
    (componentLine over cap trace starts kan inputs position found).thenMap (endpointMorphism V true) =
      componentUpper over cap trace starts kan inputs position found :=
  rfl

theorem componentUpper_over :
    (componentUpper over cap trace starts kan inputs position found).thenMap over =
      ((combine inputs).toArgument.thenMap trace).thenMap (endpointMorphism Q true) :=
  (congrArg (toFiller over cap trace starts kan inputs position found).thenMap (upper_over over cap trace starts)).trans
    (congrArg (fun map => (map.thenMap trace).thenMap (endpointMorphism Q true))
      (toFiller_argument over cap trace starts kan inputs position found))

end Filler

variable {T : Shape P}

/-- The common lift has its exact original argument and every actual
    component map. -/
structure Assembled (inputs : List (Resolution S)) (original : Morphism T S)
    (components : ∀ position : Fin inputs.length, Morphism T (inputs.get position).arity) where
  value : Morphism T (combine inputs).arity
  argument : value.thenMap (combine inputs).toArgument = original
  reads : ∀ position, value.thenMap (projection inputs position) = components position

/-- Form the common lift from independent resolutions which agree on
    their original arguments. -/
def assemble (original : Morphism T S) : ∀ (inputs : List (Resolution S))
    (components : ∀ position : Fin inputs.length, Morphism T (inputs.get position).arity),
    (∀ position, (components position).thenMap (inputs.get position).toArgument = original) →
    Assembled inputs original components
  | [], components, _ =>
      ⟨original, Morphism.ext (funext fun X => Map.equal_of_apply_eq fun _ => rfl), fun pos => pos.elim0⟩
  | first :: rest, components, agrees => by
    let previous := assemble original rest (fun pos => components pos.succ) (fun pos => agrees pos.succ)
    let head := components ⟨0, Nat.zero_lt_succ _⟩
    have over : head.thenMap first.toArgument = previous.value.thenMap (combine rest).toArgument :=
      (agrees ⟨0, Nat.zero_lt_succ _⟩).trans previous.argument.symm
    let square := fun X => congrArg (fun map => map.map X) over
    let name := lift first.toArgument (combine rest).toArgument head previous.value square
    have readHead : name.thenMap (sharedFirst first.toArgument (combine rest).toArgument) = head :=
      Morphism.ext (funext (lift_left first.toArgument (combine rest).toArgument head previous.value square))
    have readTail : name.thenMap (sharedNext first.toArgument (combine rest).toArgument) = previous.value :=
      Morphism.ext (funext (lift_right first.toArgument (combine rest).toArgument head previous.value square))
    refine ⟨name, (congrArg (fun map => map.thenMap first.toArgument) readHead).trans (agrees ⟨0, Nat.zero_lt_succ _⟩), ?_⟩
    intro position
    exact Fin.cases (motive := fun position => name.thenMap (projection (first :: rest) position) = components position)
      readHead (fun tail =>
        (congrArg (fun map => map.thenMap (projection rest tail)) readTail).trans (previous.reads tail)) position

/-- The original argument and each whole component determine the
    common lift, including the empty-collection case. -/
theorem ext : ∀ (inputs : List (Resolution S)) {first next : Morphism T (combine inputs).arity},
    first.thenMap (combine inputs).toArgument = next.thenMap (combine inputs).toArgument →
    (∀ position, first.thenMap (projection inputs position) = next.thenMap (projection inputs position)) →
    first = next
  | [], first, next, same, _ => by
      apply Morphism.ext
      funext X
      exact congrArg (fun map => map.map X) same
  | head :: tail, first, next, same, reads => by
    let left := sharedFirst head.toArgument (combine tail).toArgument
    let right := sharedNext head.toArgument (combine tail).toArgument
    have firstOver := congrArg first.thenMap (sharedArgument_next head.toArgument (combine tail).toArgument)
    have nextOver := congrArg next.thenMap (sharedArgument_next head.toArgument (combine tail).toArgument)
    have tails : first.thenMap right = next.thenMap right :=
      ext tail (firstOver.symm.trans (same.trans nextOver)) (fun position => reads position.succ)
    exact hom_ext head.toArgument (combine tail).toArgument
      (fun X => congrArg (fun map => map.map X) (reads ⟨0, Nat.zero_lt_succ _⟩))
      (fun X => congrArg (fun map => map.map X) tails)

theorem Assembled.unique {inputs : List (Resolution S)} {original : Morphism T S}
    {components : ∀ position : Fin inputs.length, Morphism T (inputs.get position).arity}
    (chosen : Assembled inputs original components) (candidate : Morphism T (combine inputs).arity)
    (argumentMatch : candidate.thenMap (combine inputs).toArgument = original)
    (componentMatches : ∀ position, candidate.thenMap (projection inputs position) = components position) :
    candidate = chosen.value :=
  ext inputs (argumentMatch.trans chosen.argument.symm)
    (fun position => (componentMatches position).trans (chosen.reads position).symm)

end
end NatCubical.Glue.Sections.SignatureNativePrefixSharedResolutions

import CubicalSignatureNativeCoherentConstructorCalls

namespace NatCubical.Glue.Sections.SignatureNativeCoherentConstructorCalls

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsSyntax (Host Scope RawType)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureNativeTelescopeTransport (Arguments Transport leafContext_spine)
open SignatureKaposiKovacsLargeGuardedFields (Boundary)
open SignatureAlgebraMapCubes (Parameters time)

universe u v

noncomputable section

namespace ArgumentCoherence

private theorem name_then {Ω A B C : Context.{u}} {p : Map Ω A} {q : Map Ω B} {r : Map Ω C}
    {f : Map A B} {g : Map B C} (first : p.thenMap f = q) (next : q.thenMap g = r) :
    p.thenMap (f.thenMap g) = r :=
  (congrArg (fun named => named.thenMap g) first).trans next

/-- At every actual cut, the first transported name is the second
    checked argument name. Thus the whole dependent tapes compose. -/
theorem thenMap {Ω A B C : Context.{u}} {a : TypeForm A} {b : TypeForm B} {c : TypeForm C}
    {p : Map Ω A} {q : Map Ω B} {r : Map Ω C} {f : Map A B} {g : Map B C}
    {left : Transport a b f} {right : Transport b c g}
    {source : Arguments Ω a p} {shared : Arguments Ω b q} {target : Arguments Ω c r}
    (before : ArgumentCoherence Ω left source shared) (next : ArgumentCoherence Ω right shared target) :
    ArgumentCoherence Ω (left.thenTransport right) source target := by
  induction before generalizing C with
  | leaf named =>
    cases next with
    | leaf selected => exact .leaf (name_then named selected)
  | positive named _ induction =>
    cases next with
    | positive selected tail => exact .positive (name_then named selected) (induction tail)
  | external named _ induction =>
    cases next with
    | external selected tail => exact .external (name_then named selected) (induction tail)

end ArgumentCoherence

section Calls

variable {firstHost middleHost lastHost : Host.{u}} {firstScope middleScope lastScope firstFrame middleFrame lastFrame : Scope.{u}}
  {firstWritten middleWritten lastWritten : RawType}
  {a : TypeForm firstFrame.total} {b : TypeForm middleFrame.total} {c : TypeForm lastFrame.total}
  {firstRecipe : Recipe firstHost firstFrame firstWritten a} {middleRecipe : Recipe middleHost middleFrame middleWritten b}
  {lastRecipe : Recipe lastHost lastFrame lastWritten c}
  (source : CheckedCall (current := firstScope) firstRecipe) (shared : CheckedCall (current := middleScope) middleRecipe)
  (target : CheckedCall (current := lastScope) lastRecipe)
  {f : Map firstFrame.total middleFrame.total} {g : Map middleFrame.total lastFrame.total}
  (before : Transport a b f) (next : Transport b c g)

private theorem carry_then {A B C A' B' C' : Context.{u}} (first : A = A') (middle : B = B') (last : C = C')
    (f : Map A B) (g : Map B C) :
    (show Map A' B' from first ▸ middle ▸ f).thenMap (show Map B' C' from middle ▸ last ▸ g) =
    (show Map A' C' from first ▸ last ▸ f.thenMap g) := by
  cases first
  cases middle
  cases last
  rfl

/-- The terminal context maps computed from the three actual spines compose strictly. -/
theorem terminalMap_then :
    (terminalMap source shared before).thenMap (terminalMap shared target next) =
      terminalMap source target (before.thenTransport next) := by
  unfold terminalMap
  rw [Transport.leafMap_then]
  exact carry_then (leafContext_spine source.spine) (leafContext_spine shared.spine) (leafContext_spine target.spine)
    before.leafMap next.leafMap

variable {source shared target before next} {rank : Nat}

/-- Compose the varying result maps at the same exterior parameter. -/
def ResultCube.thenMap (left : ResultCube source shared before rank) (right : ResultCube shared target next rank) :
    ResultCube source target (before.thenTransport next) rank where
  value := {
    apply point := right.value.apply (left.value.apply point, point.2)
    natural point sub := (right.value.natural (left.value.apply point, point.2) sub).trans
      (congrArg right.value.apply (Prod.ext (left.value.natural point sub) rfl)) }
  over point := (right.over (left.value.apply point, point.2)).trans
    ((congrArg (terminalMap shared target next).apply (left.over point)).trans
      (congrArg (fun map => map.apply (source.spine.terminal.formed.formed.projection.apply point.1))
        (terminalMap_then source shared target before next)))

theorem ResultCube.thenMap_restrict (left : ResultCube source shared before rank) (right : ResultCube shared target next rank)
    {degree : Nat} (sub : CubeSub rank degree) :
    (left.thenMap right).restrict sub = (left.restrict sub).thenMap (right.restrict sub) :=
  FamilyMap.equal_of_value_eq fun _ => rfl

variable {X : Context.{u}} {p : Map (Parameters X rank) firstScope.total} {q : Map (Parameters X rank) middleScope.total}
  {r : Map (Parameters X rank) lastScope.total}
  {left : ResultCube source shared before rank} {right : ResultCube shared target next rank}

theorem ResultPreserves.thenMap (first : ResultPreserves source shared before p q left)
    (second : ResultPreserves shared target next q r right) :
    ResultPreserves source target (before.thenTransport next) p r (left.thenMap right) :=
  fun point => (congrArg (fun name => right.value.apply (name, point.2)) (first point)).trans (second point)

variable {firstBoundary : Boundary source.spine.terminal.formed (source.resultAt p).parameter}
  {middleBoundary : Boundary shared.spine.terminal.formed (shared.resultAt q).parameter}
  {lastBoundary : Boundary target.spine.terminal.formed (target.resultAt r).parameter}

/-- Compose boundary witnesses through the same actual middle guard. -/
def GuardCoherence.thenMap
    (first : GuardCoherence source shared before p q left firstBoundary middleBoundary)
    (second : GuardCoherence shared target next q r right middleBoundary lastBoundary) :
    GuardCoherence source target (before.thenTransport next) p r (left.thenMap right) firstBoundary lastBoundary where
  guardMap := second.guardMap.thenMap first.guardMap
  over := (congrArg second.guardMap.thenMap first.over).trans second.over
  expected point := by
    have named := congrArg (fun map => (map.apply point).2) second.over
    have agrees := (congrArg (fun stamp => left.value.apply
        (firstBoundary.expected.value.apply (first.guardMap.apply (second.guardMap.apply point)), stamp)) named.symm).trans
      (first.expected (second.guardMap.apply point))
    exact (congrArg (fun name => right.value.apply (name, (lastBoundary.along.apply point).2)) agrees).trans (second.expected point)

section GuardReplay

variable {FirstIndex MiddleIndex LastIndex : Type v} (original : source.GuardedProbe p FirstIndex)
  (middleGuards : MiddleIndex → Boundary shared.spine.terminal.formed (shared.resultAt q).parameter)
  (lastGuards : LastIndex → Boundary target.spine.terminal.formed (target.resultAt r).parameter)
  (firstIndex : MiddleIndex → FirstIndex) (nextIndex : LastIndex → MiddleIndex)
  (firstWitness : ∀ index, GuardCoherence source shared before p q left (original.boundaries (firstIndex index)) (middleGuards index))
  (nextWitness : ∀ index, GuardCoherence shared target next q r right (middleGuards (nextIndex index)) (lastGuards index))
  (firstLaw : ResultPreserves source shared before p q left) (nextLaw : ResultPreserves shared target next q r right)

/-- Direct replay and two sequential replays select the same target guard family
    for the same checker-selected saturated result. -/
theorem replayGuards_thenMap :
    replayGuards (replayGuards original middleGuards firstIndex firstWitness firstLaw) lastGuards nextIndex nextWitness nextLaw =
      replayGuards original lastGuards (fun index => firstIndex (nextIndex index))
        (fun index => (firstWitness (nextIndex index)).thenMap (nextWitness index)) (firstLaw.thenMap nextLaw) :=
  rfl

end GuardReplay
end Calls

end
end NatCubical.Glue.Sections.SignatureNativeCoherentConstructorCalls

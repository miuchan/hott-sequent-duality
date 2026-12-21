import CubicalNativeEndpointForksFromSource
import CubicalNativeDeclaredEndpointFactory

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.EndpointForkReaderExample

open ScheduledRussellProducts (Small)
open RecursiveSystemTerms (pack)
open GeneratedFormation (Names Resolver Certificate)
open GeneratedFormation.SourceRegistration (Compare Table compare buildProof buildProof_available exposePath expose_declared_available)
open NativeCutProof (DeclaredEndpointFork computedPathRedex declaredPathRedex suppliedRetaggedFork)
open NativeCutProof.NatNormalization
open EndpointForksFromSource (ForkAt readAt declaredFork inspectHead inspectDeclared_available)
open ScopedPathApplication (Head Introduction readIntroduction)
open AutomaticOrdinary (cutFree_replays)
open DependentPaths (Ambient BoundaryMatches Endpoints Interval endpointPosition endpointSite line)

set_option maxHeartbeats 1500000

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n}

/-- Read only the actual cut-free introduction and application
    position. The result keeps every dependent checked premise. -/
private abbrev SourceData (s : Telescope c n) := Introduction s × Map c Interval

private def headData {proof : NativeCutProof scope} : Head proof → SourceData scope
  | .computed body position => (.computed body, position)
  | .declared boundaries body fit position => (.declared boundaries body fit, position)

private def readSourceData {A : Small c} {value : Section A} :
    NativeJudgement true scope value → Option (SourceData scope)
  | .pathApply _ _ operand position => (readIntroduction operand).map fun read => (read.val, position)
  | _ => none

private def dataFromProof (proof : NativeCutProof scope) : Option (SourceData scope) :=
  readSourceData proof.proof

private def packData : SourceData scope → (proof : NativeCutProof scope) × Head proof
  | (.computed body, position) => ⟨computedPathRedex body position, .computed body position⟩
  | (.declared boundaries body fit, position) =>
    ⟨declaredPathRedex boundaries body fit position, .declared boundaries body fit position⟩

private theorem packed_head {proof : NativeCutProof scope} (head : Head proof) :
    packData (headData head) = ⟨proof, head⟩ := by cases head <;> rfl

private theorem read_computed {ambient : Ambient c} {value : Section ambient}
    (body : NativeJudgement false scope.dimension value) :
    readIntroduction (.path body.allowCuts) = some ⟨.computed body, rfl⟩ := by
  simp only [readIntroduction, cutFree_replays, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

private theorem read_declared {ambient : Ambient c} {value : Section ambient} {ends : Endpoints ambient}
    (boundary : ∀ side, NativeJudgement false scope (ends side))
    (body : NativeJudgement false scope.dimension value) (fit : BoundaryMatches value ends) :
    readIntroduction (.pathAt (fun side => (boundary side).allowCuts) body.allowCuts fit) =
      some ⟨.declared boundary body fit, rfl⟩ := by
  simp only [readIntroduction, cutFree_replays, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  apply congrArg some
  apply Subtype.ext
  congr
  funext side
  cases side <;> rfl

private theorem sourceData_exact {proof : NativeCutProof scope} (head : Head proof) :
    dataFromProof proof = some (headData head) := by
  cases head with
  | computed body position =>
    change (readIntroduction (.path body.allowCuts)).map _ = some (Introduction.computed body, position)
    rw [read_computed]
    rfl
  | declared boundary body fit position =>
    change (readIntroduction (.pathAt (fun side => (boundary side).allowCuts) body.allowCuts fit)).map _ =
      some (Introduction.declared boundary body fit, position)
    rw [read_declared]
    rfl

/-- A recognized native Path head at a fixed proof index retains
    exactly its original dependent introduction and position. -/
theorem heads_agree {proof : NativeCutProof scope} (first last : Head proof) : first = last := by
  have names := Option.some.inj ((sourceData_exact first).symm.trans (sourceData_exact last))
  have exact := (packed_head first).symm.trans ((congrArg (packData (scope := scope)) names).trans (packed_head last))
  exact eq_of_heq (Sigma.mk.inj exact).2

set_option allowUnsafeReducibility true in
attribute [local reducible] pack

section Checked

variable {ambient : Ambient c} {value : Section ambient} {ends : Endpoints ambient}
  (boundary : ∀ side, NativeJudgement false scope (ends side))
  (body : NativeJudgement false scope.dimension value) (fit : BoundaryMatches value ends)
  (position : Map c Interval) (side : Bool)

private abbrev proof := declaredPathRedex boundary body fit position

/-- Given a single successful literal source build, a signed coordinate
    and the exact expected endpoint formation, readAt returns the
    checked original fork. The result fixes both original boundaries. -/
theorem readAt_declared (probe : Compare) (initial : Table) (basis : FiniteGenerators c)
    (ready : (buildProof probe initial (proof boundary body fit position)).isSome = true)
    (signed : position = endpointPosition c side)
    (correct : (boundary side).formation = .pull body.formation (endpointSite c side)) :
    ∃ found, readAt probe initial basis side (proof boundary body fit position) = some found ∧
      found.fork = declaredFork boundary body fit side correct := by
  have exposed := expose_declared_available probe initial boundary body fit position ready
  obtain ⟨built, registered⟩ := Option.isSome_iff_exists.mp ready
  unfold exposePath at exposed
  rw [registered] at exposed
  change (ScopedPathApplication.expose built.registry.resolve (proof boundary body fit position).proof).isSome = true at exposed
  obtain ⟨introduced, readIntro⟩ := Option.isSome_iff_exists.mp exposed
  have exactIntro : introduced = Head.declared boundary body fit position := heads_agree _ _
  obtain ⟨result, answer, exactFork⟩ := inspectDeclared_available boundary body fit side basis position built signed correct
  refine ⟨result, ?_, exactFork⟩
  unfold readAt
  rw [registered]
  change ((ScopedPathApplication.expose built.registry.resolve (proof boundary body fit position).proof).bind _ : Option
    (ForkAt (proof boundary body fit position))) = some result
  rw [readIntro, exactIntro]
  exact answer


/-- A literal declared introduction at another original coordinate
    cannot manufacture a fork for the tested sign. This rejection is
    independent of how the finite source inventory was built. -/
theorem readAt_other_coordinate (probe : Compare) (initial : Table) (basis : FiniteGenerators c)
    (different : position ≠ endpointPosition c side) :
    readAt probe initial basis side (proof boundary body fit position) = none := by
  unfold readAt
  cases builtAt : buildProof probe initial (proof boundary body fit position) with
  | none => rfl
  | some built =>
    cases shown : ScopedPathApplication.expose built.registry.resolve (proof boundary body fit position).proof with
    | none =>
      change ((ScopedPathApplication.expose built.registry.resolve (proof boundary body fit position).proof).bind
        fun head => inspectHead built.registry.resolve basis side head) = none
      rw [shown]
      rfl
    | some head =>
      change ((ScopedPathApplication.expose built.registry.resolve (proof boundary body fit position).proof).bind
        fun head => inspectHead built.registry.resolve basis side head) = none
      rw [shown, heads_agree head (Head.declared boundary body fit position)]
      change EndpointForksFromSource.inspectDeclared boundary body fit side built.registry.resolve basis position = none
      unfold EndpointForksFromSource.inspectDeclared
      split
      · rename_i checkEndpoint
        exact (different ((compareIntervalMaps_exact basis _ _).mp checkEndpoint)).elim
      · rfl

end Checked


section Fixture

open PresheafNat (terminal fibrantNat)
open Russell.UATransport (intervalProduct intervalEndpoint)
open FormationCompiler (Derivation)
open BoundSides (CubeSub)
open NativeCutProof.NatNormalization.Integrated (boundaryRepairs)
open NativeCutProof.NatNormalization.Integrated.Partial.DeclaredEndpointFactory (Reached retagged_endpoint_selected)

private abbrev context := Telescope.empty terminal

private def forget : Map (intervalProduct terminal) terminal := ⟨fun _ => (), fun _ _ => rfl⟩
private abbrev family : Ambient terminal := fibrantNat.reindex forget
private abbrev formation : Derivation _ family := .given family

private def value : Section family :=
  ⟨⟨fun point => ⟨point, (7 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def presentation (side : Bool) : Derivation terminal (family.reindex (endpointSite terminal side)) :=
  .given _

private def endpointCode (side : Bool) : MixedSubstitution.Code terminal context.dimension (endpointSite terminal side) :=
  MixedSubstitution.Code.factor context.dimension (endpointSite terminal side)

/-- A real declared application at either signed coordinate, with
    both boundaries independently checked in the retagged family. -/
def testFork (side : Bool) : DeclaredEndpointFork context :=
  suppliedRetaggedFork formation value presentation side (endpointCode side)

/-- Classical equality supplies comparisons only for this fixture.
    The generic reader still takes an explicit finite comparison
    provider, and the interval probe basis here has one generator. -/
private noncomputable def fixtureCompare : Compare :=
  fun first next => some (Classical.propDecidable (first = next))

private theorem build_fixture (side : Bool) :
    (buildProof fixtureCompare Table.empty (testFork side).redex).isSome = true := by
  apply buildProof_available
  intro first _ next _
  unfold GeneratedFormation.SourceRegistration.compare fixtureCompare
  split <;> rfl

/-- Run the actual reader on the real signed typed source. The fresh
    inventory starts empty and the output keeps both original
    checked endpoint proofs, not a recomputed boundary. -/
theorem fixture_readAt (side : Bool) :
    ∃ found, readAt fixtureCompare Table.empty FiniteGenerators.terminal side (testFork side).redex = some found ∧
      found.fork = testFork side :=
  readAt_declared (testFork side).boundary (testFork side).body (testFork side).fit
    (endpointPosition terminal side) side fixtureCompare Table.empty FiniteGenerators.terminal
    (build_fixture side) rfl (testFork side).exactEndpoint

private theorem signs_distinct (side : Bool) :
    endpointPosition terminal side ≠ endpointPosition terminal (!side) := by
  intro same
  have endpoint := congrArg (fun map => map.apply (d := 0) ()) same
  let clock : Interval.At 0 → Bool :=
    Quot.lift (fun sub : CubeSub 1 0 => (sub 0).erase.eval (fun _ => false))
      (fun _ _ same => same 0 (fun _ => false))
  have equal := congrArg clock endpoint
  cases side <;> exact Bool.noConfusion equal

theorem fixture_opposite_none (side : Bool) :
    readAt fixtureCompare Table.empty FiniteGenerators.terminal (!side) (testFork side).redex = none :=
  readAt_other_coordinate (testFork side).boundary (testFork side).body (testFork side).fit
    (endpointPosition terminal side) (!side) fixtureCompare Table.empty FiniteGenerators.terminal (signs_distinct side)

/-- Connecting the actual typed source reader to the endpoint factory
    repairs the declared endpoint to its literal beta branch. -/
theorem fixture_replay (side : Bool) :
    ∃ found, readAt fixtureCompare Table.empty FiniteGenerators.terminal side (testFork side).redex = some found ∧
      ∃ step : {after // boundaryRepairs.moves found.fork.endpoint.proof after},
        (Reached.endpoint found.fork).select = some (.found step) ∧ pack step.val = (testFork side).beta := by
  obtain ⟨found, read, exactFork⟩ := fixture_readAt side
  refine ⟨found, read, ?_⟩
  rw [exactFork]
  exact retagged_endpoint_selected formation value presentation side (endpointCode side)

end Fixture

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.EndpointForkReaderExample

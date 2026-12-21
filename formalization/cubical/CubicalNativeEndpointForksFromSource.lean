import CubicalNativeExactReachableExecution

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.EndpointForksFromSource

open ScheduledRussellProducts (Small)
open GeneratedFormation (Names Resolver certify certify_complete)
open GeneratedFormation.SourceRegistration (Compare Table Registered proofFields buildProof siteFields_listed)
open NativeCutProof (DeclaredEndpointFork declaredPathRedex)
open NativeCutProof.NatNormalization
open DependentPaths (Ambient BoundaryMatches Endpoints Interval endpointPosition endpointSite line)
open ResidualReceiptCatalogue (ScopedProof)
open ScopedPathApplication (Head)

set_option maxHeartbeats 1250000

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n}

/-- The entire native source of the fork is the actual reached proof,
    including the original body and both checked boundary proofs. -/
structure ForkAt (source : NativeCutProof scope) where
  fork : DeclaredEndpointFork scope
  reads : fork.redex = source

section Declared

variable {ambient : Ambient c} {value : Section ambient} {ends : Endpoints ambient}
  (boundary : ∀ side, NativeJudgement false scope (ends side))
  (body : NativeJudgement false scope.dimension value) (fit : BoundaryMatches value ends)
  (side : Bool)

def declaredFork (agrees : (boundary side).formation = .pull body.formation (endpointSite c side)) :
    DeclaredEndpointFork scope :=
  ⟨ambient, value, ends, body, boundary, fit, side, agrees,
    MixedSubstitution.Code.factor scope.dimension (endpointSite c side)⟩

private abbrev atRedex (position : Map c Interval) := declaredPathRedex boundary body fit position

def fromEndpoint {position : Map c Interval} (aligned : position = endpointPosition c side)
    (agrees : (boundary side).formation = .pull body.formation (endpointSite c side)) :
    ForkAt (atRedex boundary body fit position) :=
  ⟨declaredFork boundary body fit side agrees, congrArg (declaredPathRedex boundary body fit) aligned.symm⟩

variable {names : Names} (forms : Resolver names) (basis : FiniteGenerators c)

/-- Compare the actual original coordinate with the indicated sign,
    then compare the exact endpoint formation with the literal pull of
    the written body. Successful comparisons retain the whole fork. -/
def inspectDeclared (position : Map c Interval) : Option (ForkAt (atRedex boundary body fit position)) :=
  if signed : compareIntervalMaps basis position (endpointPosition c side) = true then do
    let actual ← certify forms (boundary side).formation
    let required ← certify forms (.pull body.formation (endpointSite c side))
    match actual.decideFormation required with
    | isTrue agrees =>
      some (fromEndpoint boundary body fit side ((compareIntervalMaps_exact basis _ _).mp signed) agrees)
    | isFalse _ => none
  else none

private theorem allowCuts_formation {A : Small c} {member : Section A} (proof : NativeJudgement false scope member) :
    proof.allowCuts.formation = proof.formation := by
  rw [← proof.allowCuts.eliminate_formation, NativeJudgement.allowCuts_eliminate]

theorem boundary_listed (position : Map c Interval) :
    ScopedProof.ofProof (pack (boundary side).allowCuts) ∈
      AdaptiveResidualDecisions.premises (atRedex boundary body fit position).proof := by
  change _ ∈ AdaptiveResidualDecisions.premises
    (.pathApply body.formation (line ends)
      (.pathAt (fun sign => (boundary sign).allowCuts) body.allowCuts fit) position)
  rw [AdaptiveResidualDecisions.premises.eq_def]
  apply List.mem_cons_of_mem
  change _ ∈ AdaptiveResidualDecisions.premises (.pathAt (fun sign => (boundary sign).allowCuts) body.allowCuts fit)
  rw [AdaptiveResidualDecisions.premises.eq_def]
  apply List.mem_cons_of_mem
  change _ ∈ AdaptiveResidualDecisions.premises body.allowCuts ++
    (AdaptiveResidualDecisions.premises (boundary false).allowCuts ++ AdaptiveResidualDecisions.premises (boundary true).allowCuts)
  apply List.mem_append_right
  cases side
  · apply List.mem_append_left
    rw [AdaptiveResidualDecisions.premises.eq_def]
    exact List.mem_cons_self
  · apply List.mem_append_right
    rw [AdaptiveResidualDecisions.premises.eq_def]
    exact List.mem_cons_self

private theorem endpoint_fields :
    GeneratedFormation.Inventory.fields (atRedex boundary body fit (endpointPosition c side)).proof.formation =
      GeneratedFormation.Inventory.fields (.pull body.formation (endpointSite c side)) := by
  change GeneratedFormation.Inventory.fields (.pull body.formation (DependentPaths.evaluationSite (line ends) (endpointPosition c side))) =
    GeneratedFormation.Inventory.fields (.pull body.formation (endpointSite c side))
  rw [DependentPaths.expectedSite]

/-- Naming the actual application provides the needed endpoint
    certificates. There is no separate inventory for a synthesized
    boundary or for the expected endpoint formation. -/
theorem inspectDeclared_available {probe : Compare} {initial : Table} (position : Map c Interval)
    (built : Registered probe initial (proofFields (atRedex boundary body fit position)))
    (atEnd : position = endpointPosition c side)
    (correct : (boundary side).formation = .pull body.formation (endpointSite c side)) :
    ∃ reached, inspectDeclared boundary body fit side built.registry.resolve basis position = some reached ∧
      reached.fork = declaredFork boundary body fit side correct := by
  obtain ⟨actualNamed⟩ := built.certificate (boundary side).formation fun item present => by
    apply siteFields_listed (atRedex boundary body fit position) (boundary_listed boundary body fit side position)
    apply List.mem_append_left
    change item ∈ GeneratedFormation.Inventory.fields (boundary side).allowCuts.formation
    rw [allowCuts_formation]
    exact present
  obtain ⟨neededNamed⟩ := built.certificate (.pull body.formation (endpointSite c side)) fun item present => by
    apply siteFields_listed (atRedex boundary body fit position)
      (site := ScopedProof.ofProof (atRedex boundary body fit position))
    · rw [AdaptiveResidualDecisions.premises.eq_def]
      exact List.mem_cons_self
    · apply List.mem_append_left
      change item ∈ GeneratedFormation.Inventory.fields (atRedex boundary body fit position).proof.formation
      rw [atEnd, endpoint_fields boundary body fit side]
      exact present
  obtain ⟨_, actual⟩ := Option.isSome_iff_exists.mp
    (certify_complete built.registry.resolve built.registry.complete actualNamed)
  obtain ⟨_, required⟩ := Option.isSome_iff_exists.mp
    (certify_complete built.registry.resolve built.registry.complete neededNamed)
  have signed := (compareIntervalMaps_exact basis _ _).mpr atEnd
  unfold inspectDeclared
  rw [dite_eq_left signed, actual, required]
  simp only [Option.bind_eq_bind, Option.bind_some]
  split
  · exact ⟨_, rfl, rfl⟩
  · rename_i refused _
    exact (refused correct).elim

end Declared

def inspectHead {names : Names} (forms : Resolver names) (basis : FiniteGenerators c) (side : Bool)
    {proof : NativeCutProof scope} : Head proof → Option (ForkAt proof)
  | .computed _ _ => none
  | .declared boundary body fit position => inspectDeclared boundary body fit side forms basis position

/-- Expose a declared literal application using the same current name
    table that supports the rest of the reached-proof evaluator. -/
def readAt (probe : Compare) (initial : Table) (basis : FiniteGenerators c) (side : Bool)
    (proof : NativeCutProof scope) : Option (ForkAt proof) := do
  let built ← buildProof probe initial proof
  let exposed : Head proof ← ScopedPathApplication.expose built.registry.resolve proof.proof
  inspectHead built.registry.resolve basis side exposed

/-- A whole literal fork, with both branches at their original type and
    member. Try the two signs independently, including when both
    endpoint maps agree in an empty scope. -/
def read (probe : Compare) (initial : Table) (basis : FiniteGenerators c) (proof : NativeCutProof scope) :
    Option (ForkAt proof) :=
  (readAt probe initial basis false proof).orElse fun _ => readAt probe initial basis true proof

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.EndpointForksFromSource

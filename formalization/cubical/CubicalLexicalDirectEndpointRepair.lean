import CubicalLexicalDirectCutFusion
import CubicalLexicalDirectContextLexRank

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open BoundSides (Dimension)
open DependentPaths (endpointSite)
open Lexical (SubstitutionContext)
open CutBoundary (PrincipalComputation PathPremises)

/-- Keep the two actual accepted principal choices of a declared
Path redex, with their distinct outer constructors. -/
structure CheckedEndpointFork (host : Host) {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} (beta endpoint : CutSource scope decls) where
  family : Expr .formation count (scope.dimensionCount + 1)
  lower : CutSource scope decls
  upper : CutSource scope decls
  line : CutSource scope.dimension decls.dimensionExtension
  position : Dimension scope.dimensionCount
  betaStep : PrincipalRoot host (.pathApply (.pathAt family lower upper line) position) beta
  endpointStep : PrincipalRoot host (.pathApply (.pathAt family lower upper line) position) endpoint
  betaShape : beta = .cut (SubstitutionContext.singleDimension decls position) (.ascribeBuilt family line)
  endpointShape : ∃ (type : Expr .formation count scope.dimensionCount) (body : CutSource scope decls),
    endpoint = .ascribeBuilt type body

namespace CheckedEndpointFork

theorem toEquality {host : Host} {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {beta endpoint : CutSource scope decls}
    (fork : CheckedEndpointFork host beta endpoint) : ContextualEquality host beta endpoint :=
  .trans (.symm fork.betaStep.toEquality) fork.endpointStep.toEquality

theorem exact {host : Host} {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {beta endpoint : CutSource scope decls}
    (fork : CheckedEndpointFork host beta endpoint) :
    Nonempty (PrincipalComputation host beta endpoint) := by
  obtain ⟨left⟩ := fork.betaStep.exact
  obtain ⟨right⟩ := fork.endpointStep.exact
  exact ⟨CutBoundary.PrincipalComputation.joinReadings left right⟩

end CheckedEndpointFork

/-- An administrative rule between the two residuals chooses the
smaller term. Equal weights are oriented from the outer cut to the
outer ascription. Both existing principal choices remain available. -/
inductive EndpointRepairRoot (host : Host) : {context : Presheaf.{0}} → {count : Nat} →
    {scope : Telescope context count} → {decls : VariableDeclarations scope} →
    CutSource scope decls → CutSource scope decls → Prop
  | toEndpoint {beta endpoint : CutSource scope decls} :
      CheckedEndpointFork host beta endpoint → endpoint.reductionWeight ≤ beta.reductionWeight →
      EndpointRepairRoot host beta endpoint
  | toBeta {beta endpoint : CutSource scope decls} :
      CheckedEndpointFork host beta endpoint → beta.reductionWeight < endpoint.reductionWeight →
      EndpointRepairRoot host endpoint beta

theorem EndpointRepairRoot.toEquality {host : Host} {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {first next : CutSource scope decls}
    (move : EndpointRepairRoot host first next) : ContextualEquality host first next := by
  cases move with
  | toEndpoint fork _ => exact fork.toEquality
  | toBeta fork _ => exact .symm fork.toEquality

theorem EndpointRepairRoot.decreases {host : Host} {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {first next : CutSource scope decls}
    (move : EndpointRepairRoot host first next) : LexRankLt next first := by
  cases move with
  | toEndpoint fork weak =>
    by_cases strict : next.reductionWeight < first.reductionWeight
    · exact .inl strict
    · have sameWeight := Nat.le_antisymm weak (Nat.le_of_not_gt strict)
      obtain ⟨type, body, exactEndpoint⟩ := fork.endpointShape
      have sameShapes :=
        (congrArg reductionWeight exactEndpoint).symm.trans
          (sameWeight.trans (congrArg reductionWeight fork.betaShape))
      let inserted := CutSource.cut (SubstitutionContext.singleDimension decls fork.position)
        (.ascribeBuilt fork.family fork.line)
      have ranked : LexRankLt (.ascribeBuilt type body) inserted :=
        cutAboveAscribe (SubstitutionContext.singleDimension decls fork.position)
          type (.ascribeBuilt fork.family fork.line) body sameShapes
      have rankedEndpoint := (congrArg (fun term => LexRankLt term inserted) exactEndpoint).mpr ranked
      exact (congrArg (LexRankLt next) fork.betaShape).mpr rankedEndpoint
  | toBeta _ strict => exact .inl strict

def withEndpointRepair (host : Host) : RootRelation where
  moves first next := (principalWithCutFusion host).moves first next ∨ EndpointRepairRoot host first next

theorem withEndpointRepair_sound (host : Host) : RootSound (withEndpointRepair host) host := by
  intro context count scope decls first next move
  rcases move with official | repair
  · exact principalWithCutFusion_sound host official
  · exact repair.toEquality

theorem withEndpointRepair_decreases (host : Host) : RootLexDecreasing (withEndpointRepair host) := by
  intro context count scope decls first next move
  rcases move with official | repair
  · exact .inl (principalWithCutFusion_decrease host official)
  · exact repair.decreases

theorem withEndpointRepair_stronglyNormalizing (host : Host) {context : Presheaf.{0}}
    {scope : Telescope context count} {decls : VariableDeclarations scope} :
    WellFounded (fun next first : CutSource scope decls => ContextStep (withEndpointRepair host) first next) :=
  ContextStep.lexStronglyNormalizing (withEndpointRepair_decreases host)

def CheckedEndpointFork.joiningTerm {host : Host} {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {beta endpoint : CutSource scope decls}
    (_fork : CheckedEndpointFork host beta endpoint) : CutSource scope decls :=
  if endpoint.reductionWeight ≤ beta.reductionWeight then endpoint else beta

theorem CheckedEndpointFork.joiningTerm_paths {host : Host} {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {beta endpoint : CutSource scope decls}
    (fork : CheckedEndpointFork host beta endpoint) :
    ContextSteps (withEndpointRepair host) beta fork.joiningTerm ∧
      ContextSteps (withEndpointRepair host) endpoint fork.joiningTerm := by
  by_cases shorter : endpoint.reductionWeight ≤ beta.reductionWeight
  · rw [joiningTerm, ite_eq_left shorter]
    exact ⟨.single (.root (.inr (.toEndpoint fork shorter))), .refl endpoint⟩
  · rw [joiningTerm, ite_eq_right shorter]
    exact ⟨.refl beta, .single (.root (.inr (.toBeta fork (Nat.lt_of_not_ge shorter))))⟩

theorem CheckedEndpointFork.join {host : Host} {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {beta endpoint : CutSource scope decls}
    (fork : CheckedEndpointFork host beta endpoint) :
    ∃ target, ContextSteps (withEndpointRepair host) beta target ∧
      ContextSteps (withEndpointRepair host) endpoint target :=
  ⟨fork.joiningTerm, fork.joiningTerm_paths⟩

theorem withEndpointRepair_normal_form_exists (host : Host) {context : Presheaf.{0}}
    {scope : Telescope context count} {decls : VariableDeclarations scope} (term : CutSource scope decls) :
    ∃ terminal, ContextSteps (withEndpointRepair host) term terminal ∧
      ∀ candidate, ¬ ContextStep (withEndpointRepair host) terminal candidate := by
  classical
  apply (withEndpointRepair_stronglyNormalizing host (decls := decls)).induction term
  intro current descended
  by_cases available : ∃ candidate, ContextStep (withEndpointRepair host) current candidate
  · obtain ⟨next, edge⟩ := available
    obtain ⟨terminal, path, normal⟩ := descended next edge
    exact ⟨terminal, .more edge path, normal⟩
  · exact ⟨current, .refl current, fun candidate edge => available ⟨candidate, edge⟩⟩

theorem withEndpointRepair_normalize_preserves {host : Host} {context : Presheaf.{0}}
    {scope : Telescope context count} {decls : VariableDeclarations scope} {term : CutSource scope decls}
    {output : ParameterSurface scope} (accepted : compile host term = some output) :
    ∃ (terminal : CutSource scope decls) (result : ParameterSurface scope),
      ContextSteps (withEndpointRepair host) term terminal ∧
      (∀ candidate, ¬ ContextStep (withEndpointRepair host) terminal candidate) ∧
      compile host terminal = some result ∧ result.CutFreeSyntax ∧
      ∀ receiver, output.infer receiver = result.infer receiver := by
  obtain ⟨terminal, path, normal⟩ := withEndpointRepair_normal_form_exists host term
  obtain ⟨result, compiled, cutFree, reads⟩ :=
    (path.toEquality (withEndpointRepair_sound host)).compile_preserves accepted
  exact ⟨terminal, result, path, normal, compiled, cutFree, reads⟩

section Concrete

variable {host : Host} {context : Presheaf.{0}} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {family : Expr .formation count (scope.dimensionCount + 1)}
variable {lower upper : CutSource scope decls} {body : CutSource scope.dimension decls.dimensionExtension}
variable {ambient : Lexical.TypeReading (Russell.UATransport.intervalProduct context)}
variable {low high : SurfaceReading scope} {line : SurfaceReading scope.dimension}

/-- Each checked beta/endpoint overlap of the declared Path rule
gives the actual oriented administrative fork witness. -/
def checkedDeclaredPathFork
    (familyAt : Forms host scope.dimension decls.dimensionExtension family ambient)
    (lowerAt : Derives host lower low) (upperAt : Derives host upper high) (bodyAt : Derives host body line)
    (boundary : PathPremises host.lexical ambient.expected.form low high line)
    (position : Dimension scope.dimensionCount) (side : Bool)
    (atEnd : Geometry.AtEndpoint (WrittenPosition.ofScoped scope position) side)
    {endpointCode : Expr .formation count scope.dimensionCount}
    (endpointAt : Forms host scope decls endpointCode
      ⟨⟨_, .pull ambient.expected.form (endpointSite context side)⟩, none⟩) :
    CheckedEndpointFork host
      (.cut (SubstitutionContext.singleDimension decls position) (.ascribeBuilt family body))
      (.ascribeBuilt endpointCode (if side then upper else lower)) where
  family := family
  lower := lower
  upper := upper
  line := body
  position := position
  betaStep := .declaredPath familyAt lowerAt upperAt bodyAt boundary position
  endpointStep := .endpoint familyAt lowerAt upperAt bodyAt boundary position side atEnd endpointAt
  betaShape := rfl
  endpointShape := ⟨_, _, rfl⟩

end Concrete

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

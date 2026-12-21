import CubicalCanonicalDeclaredPathReplay
import CubicalUnitalGlueObservation
import CubicalUnitalSigmaSecond
import CubicalAcceptedFullKanReplay

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open CodeExposurePrincipalOrigin (presented)
open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open DependentPaths (endpointSite)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s} {host : Host}

/-- The agreement required of a host is checked on formation programs
and accepted operands. No native conversion or principal replay is
assumed. Operand agreement compares two successful checks. -/
structure PrincipalPreparationAgreement (host : Host) : Prop where
  conversions : host.lexical.conversions.RespectsUnital
  formation : ∀ {site : Presheaf.{0}} {k : Nat} {scope : Telescope site k} {variables : VariableDeclarations scope}
    {written : Expr .formation k scope.dimensionCount} {read : Lexical.TypeReading site},
    Forms host scope variables written read → Forms host scope variables (UniverseReduction.normalize written) read
  operand : ∀ {site : Presheaf.{0}} {k : Nat} {scope : Telescope site k} {variables : VariableDeclarations scope}
    {term : CutSource scope variables} {before after : SurfaceReading scope},
    Derives host term before → eliminateUnital host (presented term) = some after →
    before.inferredMember.unital = after.inferredMember.unital

theorem PrincipalPreparationAgreement.observe_operand {term : CutSource s decls} {before after : SurfaceReading s}
    (agreement : PrincipalPreparationAgreement host) (legacy : Derives host term before)
    (prepared : eliminateUnital host (presented term) = some after) : PreparedObservation host term before := by
  unfold PreparedObservation
  rw [prepared]
  exact congrArg some (agreement.operand legacy prepared).symm

private theorem mappedBind_first {A : Type u} {B : Type v} {C : Type w}
    {input : Option A} {continuation : A → Option B} {finish : B → C} {out : C}
    (accepted : (input.bind continuation).map finish = some out) : ∃ value, input = some value := by
  obtain ⟨_, checked, _⟩ := Option.map_eq_some_iff.mp accepted
  obtain ⟨value, read, _⟩ := Option.bind_eq_some_iff.mp checked
  exact ⟨value, read⟩

private theorem application_operand_checked {fn arg : CutSource s decls} {read : SurfaceReading s}
    (accepted : eliminateUnital host (.apply fn arg) = some read) :
    ∃ picked, eliminateUnital host arg = some picked := by
  change ((eliminateUnital host fn).bind (fun funRead => (eliminateUnital host arg).bind
    (fun argument => funRead.apply host.lexical.conversions argument))).map unitalReading = _ at accepted
  obtain ⟨_, checked, _⟩ := Option.map_eq_some_iff.mp accepted
  obtain ⟨_, _, next⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨picked, found, _⟩ := Option.bind_eq_some_iff.mp next
  exact ⟨picked, found⟩

private theorem checkedPair_operands {domain : Small c} {family : Small domain.family.total}
    {head : Derivation c domain} {tail : Derivation _ family} {lhs rhs : CutSource s decls}
    (accepted : ∃ read, eliminateUnital host (.pair head tail lhs rhs) = some read) :
    ∃ left right, eliminateUnital host lhs = some left ∧ eliminateUnital host rhs = some right := by
  obtain ⟨read, accepted⟩ := accepted
  change ((do
    let first ← eliminateUnital host lhs
    let left ← first.coerce host.lexical.conversions head
    let next ← eliminateUnital host rhs
    let right ← next.coerce host.lexical.conversions (.pull tail left.member.member)
    return SurfaceReading.ofDecorated (.pair tail left.term right.term)) : Option (SurfaceReading s)).map unitalReading = _ at accepted
  simp only [Option.map_eq_some_iff, Option.bind_eq_bind, Option.bind_eq_some_iff] at accepted
  obtain ⟨_, ⟨left, leftAt, _, _, right, rightAt, _⟩, _⟩ := accepted
  exact ⟨left, right, leftAt, rightAt⟩

private theorem pairObservations_of_checked {domain : Small c} {family : Small domain.family.total}
    {head : Derivation c domain} {tail : Derivation _ family} {lhs rhs : CutSource s decls}
    (legacy : PairPremises host head tail lhs rhs) (agreement : PrincipalPreparationAgreement host)
    (accepted : ∃ read, eliminateUnital host (.pair head tail (presented lhs) (presented rhs)) = some read) :
    PreparedObservation host lhs legacy.firstReading ∧ PreparedObservation host rhs legacy.secondReading := by
  obtain ⟨_, _, leftAt, rightAt⟩ := checkedPair_operands accepted
  exact ⟨agreement.observe_operand legacy.firstAccepted leftAt, agreement.observe_operand legacy.secondAccepted rightAt⟩

/-- All constructors of the written principal-step judgement use the
same actual compiler. With the host agreement, an accepted redex
supplies the premises needed for the corresponding rule. -/
theorem PrincipalRoot.replay_of_prepared_acceptance {first next : CutSource s decls}
    (root : PrincipalRoot host first next) (agreement : PrincipalPreparationAgreement host)
    {read : SurfaceReading s} (accepted : eliminateUnital host (presented first) = some read) :
    ReplayedPrincipalRoot host first next := by
  cases root with
  | lambda bodyAt argAt chosen script =>
    obtain ⟨_, operand⟩ := application_operand_checked accepted
    exact ReplayedPrincipalRoot.lambda_of_observation bodyAt argAt chosen agreement.conversions
      (agreement.observe_operand argAt operand) script
  | path body position => exact ReplayedPrincipalRoot.path body position
  | declaredPath family low high body boundary position =>
    obtain ⟨prepared⟩ := CheckedUnitalPathPremises.of_accepted_application position accepted
    exact ReplayedPrincipalRoot.declaredPathBeta position (.declaredPath family low high body boundary position) prepared
  | endpoint family low high body boundary position side atEnd endpoint =>
    obtain ⟨prepared⟩ := CheckedUnitalPathPremises.of_accepted_application position accepted
    have expected := agreement.formation family
    have same := Option.some.inj (prepared.formed.accepts.symm.trans expected.accepts)
    exact ReplayedPrincipalRoot.declaredPathEndpoint position side atEnd
      (.endpoint family low high body boundary position side atEnd endpoint) prepared (same.symm ▸ agreement.formation endpoint)
  | first pair expected =>
    obtain ⟨left, right⟩ := pairObservations_of_checked pair agreement (mappedBind_first accepted)
    exact ReplayedPrincipalRoot.sigmaFirst_of_observations pair agreement.conversions left right expected
      (agreement.formation expected)
  | second pair expected =>
    obtain ⟨left, right⟩ := pairObservations_of_checked pair agreement (mappedBind_first accepted)
    exact ReplayedPrincipalRoot.sigmaSecond_with_changing_tail pair agreement.conversions left right expected
      (agreement.formation expected)
  | unglue boundary baseType baseAt partAt =>
    exact ReplayedPrincipalRoot.unglue_ascribed_of_accepted (.unglue boundary baseType baseAt partAt)
      (agreement.formation baseType) accepted
  | unglueIdentity boundary baseAt partAt identity =>
    exact ReplayedPrincipalRoot.unglue_bare_of_accepted (.unglueIdentity boundary baseAt partAt identity)
      agreement.conversions identity (fun checked => (agreement.operand baseAt checked).symm) accepted
  | kanFull family cap walls boundary index full wallType upperType offered =>
    exact ReplayedPrincipalRoot.kanFull_of_accepted (agreement.formation family) index full (agreement.formation wallType)
      (agreement.formation upperType) offered agreement.conversions
      (.kanFull family cap walls boundary index full wallType upperType offered) accepted

theorem PrincipalPreparationAgreement.accepted_roots (agreement : PrincipalPreparationAgreement host) :
    AcceptedPresentationRootReplay host (presentedRootRules (principalRules host)) := by
  rintro _ _ _ _ _ _ _ ⟨first, next, root, rfl, rfl⟩ checked
  exact (root.replay_of_prepared_acceptance agreement checked).2.recheck checked

theorem CanonicalFormationOrigin.checks_every_principal_step {first next : CutSource s decls}
    (agreement : PrincipalPreparationAgreement host) (step : ContextStep (principalRules host) first next)
    {read : SurfaceReading s} (checked : eliminateCanonicalExposure host (scriptClass first) = some read) :
    PrincipalStep host (scriptClass first) (scriptClass next) :=
  principal_of_accepted_context step step agreement.accepted_roots checked

namespace CanonicalFormationOrigin

open CertifiedPeakCompletion (RankOrder Signed)
open RankedOriginCompletion (WrittenSystem WrittenConversion)
open SimpleFunctions (ReductionJoin ReductionPath)

/-- The written rule inventory before imposing native replay on a
principal edge. The rank does not depend on the compiler's success. -/
def fullWrittenSystem (host : Host) : WrittenSystem s decls ((Nat × Nat) × Nat) where
  moves first next := QuotientScriptStep (checkedCodeExposureRules host) first next ∨
    QuotientScriptStep (principalRules host) first next ∨ CodeExposurePrincipalOrigin.RussellStep host first next
  rank := checkedCodeExposureRank
  decreases := by
    rintro _ _ (administrative | ⟨_, _, step, rfl, rfl⟩ | russell)
    · exact checkedCodeExposure_rank_lt administrative
    · exact .left _ _ (.left _ _ (step.decreases (principalRules_decrease host)))
    · exact (CodeExposurePrincipalOrigin.russellSystem host).decreases (.inr russell)

theorem fullWrittenSystem_stronglyNormalizing (host : Host) :
    WellFounded (fun next first : ScriptClass s decls => (fullWrittenSystem host).moves first next) :=
  Subrelation.wf (fullWrittenSystem host).decreases
    (InvImage.wf checkedCodeExposureRank (RankOrder.founded (Weight := (Nat × Nat) × Nat)))

theorem fullWrittenSystem_iff_certified_on_accepted (agreement : PrincipalPreparationAgreement host)
    {first next : ScriptClass s decls} {read : SurfaceReading s}
    (accepted : eliminateCanonicalExposure host first = some read) :
    (fullWrittenSystem host).moves first next ↔ (system host).moves first next := by
  constructor
  · rintro (admin | ⟨_, _, step, rfl, rfl⟩ | russell)
    · exact .inl admin
    · exact .inr (.inl (checks_every_principal_step agreement step accepted))
    · exact .inr (.inr russell)
  · rintro (admin | principal | russell)
    · exact .inl admin
    · exact .inr (.inl principal.1)
    · exact .inr (.inr russell)

def CheckedFullWrittenMove (host : Host) (first next : ScriptClass s decls) : Prop :=
  (fullWrittenSystem host).moves first next ∧
    (eliminateCanonicalExposure host first).isSome ∧ (eliminateCanonicalExposure host next).isSome

private theorem conversion_checks_each_script (agreement : PrincipalPreparationAgreement host)
    {first next : ScriptClass s decls} (conversion : WrittenConversion (system host) first next)
    (accepted : (eliminateCanonicalExposure host first).isSome) :
    ReductionPath (Signed (CheckedFullWrittenMove host)) first next := by
  induction conversion with
  | refl => exact .refl _
  | more edge _ ih =>
    obtain ⟨_, before⟩ := Option.isSome_iff_exists.mp accepted
    obtain ⟨_, after, _⟩ := replay_edge edge before
    have afterAccepted := Option.isSome_iff_exists.mpr ⟨_, after⟩
    apply ReductionPath.more _ (ih afterAccepted)
    exact edge.imp
      (fun forward => ⟨(fullWrittenSystem_iff_certified_on_accepted agreement before).mpr forward, accepted, afterAccepted⟩)
      (fun backward => ⟨(fullWrittenSystem_iff_certified_on_accepted agreement after).mpr backward, afterAccepted, accepted⟩)

/-- The joint completion joins precisely the original written
conversions whose entire finite signed path lies in accepted scripts. -/
theorem join_iff_checkedFullWritten (agreement : PrincipalPreparationAgreement host)
    {first next : State host s decls} :
    ReductionJoin Step (complete first) (complete next) ↔
      ReductionPath (Signed (CheckedFullWrittenMove host)) first.origin next.origin := by
  constructor
  · intro joined
    obtain ⟨_, checked, _⟩ := first.witness
    exact conversion_checks_each_script agreement (join_iff_written.mp joined) (Option.isSome_iff_exists.mpr ⟨_, checked⟩)
  · intro written
    have certify {a b : ScriptClass s decls} (move : CheckedFullWrittenMove host a b) : (system host).moves a b := by
      obtain ⟨_, checked⟩ := Option.isSome_iff_exists.mp move.2.1
      exact (fullWrittenSystem_iff_certified_on_accepted agreement checked).mp move.1
    exact join_iff_written.mpr (written.lift id (fun edge => .single (edge.imp certify certify)))

/-- The joint normalization yields a cut-free native output and a
written terminal with respect to the whole stated rule inventory. -/
theorem emissions_reaches_fullWritten_normal (agreement : PrincipalPreparationAgreement host)
    {written : CutSource s decls} {read : SurfaceReading s}
    (accepted : eliminateCanonicalExposure host (scriptClass written) = some read) :
    ∃ (terminal : State host s decls) (output : ParameterSurface s),
      ReductionPath Step (complete (fromReading accepted)) (complete terminal) ∧
      (∀ after, ¬ Step (complete terminal) after) ∧
      (∀ after, ¬ (fullWrittenSystem host).moves terminal.origin after) ∧
      output.CutFreeSyntax ∧
      ∀ receiver, output.infer receiver = observeUnital host (presented written) := by
  obtain ⟨terminal, output, path, noStep, noCertified, free, exactRead⟩ := emissions_reaches_cutFree accepted
  obtain ⟨_, checked, _⟩ := terminal.witness
  exact ⟨terminal, output, path, noStep, fun after step =>
    noCertified after ((fullWrittenSystem_iff_certified_on_accepted agreement checked).mp step), free, exactRead⟩

end CanonicalFormationOrigin

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

import CubicalLexicalConnectedNameMerges
import CubicalLexicalAnchoredSelectedPeaks

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.AnchoredNames

open CutSource
open SimpleFunctions (ReductionJoin)

variable {parameters : Presheaf.{0}} (names : AnchoredNames parameters) (host : Host)
variable (catalogue : LostEndpointCatalogue) (profile : PrincipalSelectionProfile (names.install host))
variable (offers : IdentityCatalogue) (tests : names.ParameterTests)
variable {context : Presheaf.{0}} {scope : Telescope context n} {decls : VariableDeclarations scope}

variable (endpoints : EndpointMergeCatalogue (names.repairedRules host catalogue profile offers tests) (names.install host))
variable (spines : SpineMergeCatalogue (names.repairedRules host catalogue profile offers tests))
variable (continuations : RecoveryContinuationCatalogue catalogue profile)

local notation "Continued" =>
  (names.continuedRules host catalogue profile offers tests endpoints spines continuations)

theorem continuedRootSound (stable : CarrierConversions host.lexical.conversions) :
    RootSound Continued (names.install host) := by
  intro _ _ _ _ source target root
  have witnessed : SourceConversion Continued source target := .single (.inl (.root root))
  have ordinary := (names.continuedConversion_iff host catalogue profile offers tests endpoints spines continuations source target).mp witnessed
  exact ordinary.toEquality (names.combinedRootSound host catalogue profile offers tests endpoints spines stable)

theorem continuedRoot_view {source target : CutSource scope decls}
    (step : (Continued).moves source target) :
    profile.selectedMoves source target ∨ (ascriptionComputationRules (names.install host)).moves source target ∨
      RepairShell source := by
  rcases step with base | added | follow
  · exact names.combinedRoot_view host catalogue profile offers tests endpoints spines (.inl base)
  · exact names.combinedRoot_view host catalogue profile offers tests endpoints spines (.inr added)
  · exact .inr (.inr (continuations.checked follow).cutShell)

private theorem continued_excludes_intro : ExcludesPrincipalIntro Continued := by
  intro _ _ _ _ _ _ step introShell
  rcases names.continuedRoot_view host catalogue profile offers tests endpoints spines continuations step with
    principal | ascription | shell
  · cases profile.selected_principal principal <;> exact introShell
  · rcases ascription with (ordinary | code) | exposure
    · cases ordinary; exact introShell
    · cases code; exact introShell
    · cases exposure; exact introShell
  · cases shell <;> exact introShell

private theorem selectedRoot_unique {source first next : CutSource scope decls}
    (chosen : profile.selectedMoves source first) (move : (Continued).moves source next) : first = next := by
  rcases names.continuedRoot_view host catalogue profile offers tests endpoints spines continuations move with
    principal | ascription | shell
  · exact Option.some.inj (chosen.symm.trans principal)
  · rcases ascription with (ordinary | code) | exposure
    · cases ordinary; cases profile.selected_principal chosen
    · cases code; cases profile.selected_principal chosen
    · cases exposure; cases profile.selected_principal chosen
  · cases shell <;> cases profile.selected_principal chosen

theorem continuedSelectedRootPeak (stable : CarrierConversions host.lexical.conversions)
    {source first next : CutSource scope decls} (root : profile.selectedMoves source first)
    (competing : ContextStep Continued source next) :
    ReductionJoin (ContextStep Continued) first next :=
  profile.selected_rootPeak_with (rule := Continued)
    (fun move => .inl (.inl (.inr (.inl (profile.selectedAscription_moves_iff.mpr (.inl move))))))
    (names.continuedRootSound host catalogue profile offers tests endpoints spines continuations stable)
    (names.continued_excludes_intro host catalogue profile offers tests endpoints spines continuations)
    (fun choice other => names.selectedRoot_unique host catalogue profile offers tests endpoints spines continuations choice other)
    root competing

private theorem continuesAscriptions :
    ∀ {c k} {s : Telescope c k} {ds : VariableDeclarations s} {a b : CutSource s ds},
      (ascriptionComputationRules (names.install host)).moves a b → (Continued).moves a b :=
  fun move => .inl (.inl (.inr (.inl (profile.selectedAscription_moves_iff.mpr (.inr move)))))

private theorem continued_code_root {code : Expr .code n scope.dimensionCount} {body next : CutSource scope decls}
    (step : (Continued).moves (.ascribeBuiltCode code body) next) :
    (ascriptionComputationRules (names.install host)).moves (.ascribeBuiltCode code body) next := by
  rcases names.continuedRoot_view host catalogue profile offers tests endpoints spines continuations step with
    principal | ascription | shell
  · cases profile.selected_principal principal
  · exact ascription
  · cases shell

theorem continuedCodeRootPeak (stable : CarrierConversions host.lexical.conversions)
    {code : Expr .code n scope.dimensionCount} {body first next : CutSource scope decls}
    (root : IdentityCodeAscriptionRoot (names.install host) (.ascribeBuiltCode code body) first ∨
      CodeAscriptionExposureRoot (names.install host) (.ascribeBuiltCode code body) first)
    (competing : ContextStep Continued (.ascribeBuiltCode code body) next) :
    ReductionJoin (ContextStep Continued) first next :=
  ascriptionComputation_rootPeak_with
    (names.continuesAscriptions host catalogue profile offers tests endpoints spines continuations)
    (names.continuedRootSound host catalogue profile offers tests endpoints spines continuations stable)
    (root.elim (fun identity => .inl (.inr identity)) Or.inr)
    (fun step => names.continued_code_root host catalogue profile offers tests endpoints spines continuations step) competing

theorem continuedIdentityProperPeak (stable : CarrierConversions host.lexical.conversions)
    {written : Expr .formation n scope.dimensionCount} {body moved : CutSource scope decls}
    (identity : IdentityAscriptionRoot (names.install host) (.ascribeBuilt written body) body)
    (inner : ContextSteps Continued body moved) :
    ReductionJoin (ContextStep Continued) body (.ascribeBuilt written moved) :=
  identity.child_join (names.continuedRootSound host catalogue profile offers tests endpoints spines continuations stable)
    (fun step => names.continuesAscriptions host catalogue profile offers tests endpoints spines continuations (.inl (.inl step))) inner

section Connected

variable (seeds : MergeSeedCatalogue) (goals : AscriptionGoalTests (names.install host))

def connectedContinuationRules : RootRelation :=
  continuedRules names host catalogue profile offers tests
    (fun {_} {_} {_} {_} source => names.seededEndpoints host catalogue profile offers tests seeds goals source)
    (fun {_} {_} {_} {_} source => names.connectedMerges host catalogue profile offers tests seeds source)
    continuations

def normalizeConnectedContinuations (source : CutSource scope decls) :
    FinishedReduction (names.connectedContinuationRules host catalogue profile offers tests continuations seeds goals) source :=
  names.continuedNormalize host catalogue profile offers tests
    (names.seededEndpoints host catalogue profile offers tests seeds goals)
    (names.connectedMerges host catalogue profile offers tests seeds) continuations source

theorem connectedContinuationConversion_iff (first next : CutSource scope decls) :
    SourceConversion (names.connectedContinuationRules host catalogue profile offers tests continuations seeds goals) first next ↔
    SourceConversion (names.jointRules host catalogue profile) first next :=
  (names.continuedConversion_iff host catalogue profile offers tests
    (names.seededEndpoints host catalogue profile offers tests seeds goals)
    (names.connectedMerges host catalogue profile offers tests seeds) continuations first next).trans
    (names.connectedSeedConversion_iff host catalogue profile offers tests seeds goals first next)

theorem normalizeConnectedContinuations_observe (stable : CarrierConversions host.lexical.conversions)
    (source : CutSource scope decls) :
    observe (names.install host)
      (names.normalizeConnectedContinuations host catalogue profile offers tests continuations seeds goals source).normal =
    observe (names.install host) source :=
  names.continuedNormalize_observe host catalogue profile offers tests
    (names.seededEndpoints host catalogue profile offers tests seeds goals)
    (names.connectedMerges host catalogue profile offers tests seeds) continuations stable source

end Connected

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.AnchoredNames

import CubicalUnitalWrittenCanonicalCompiler
import CubicalLexicalDirectScriptComputations
import CubicalRankedOriginCompletion

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionPath ReductionJoin)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s}

/-- Quote/decode contraction at written annotations, together with
unit erasure and adjacent-cut composition at written term positions. -/
abbrev unitalAnnotationRules : RootRelation := mixedSourceRules unitalCutRoots

abbrev UnitalAnnotationStep (first next : ScriptClass s decls) : Prop :=
  QuotientScriptStep unitalAnnotationRules first next

private theorem ContextStep.unital_mapAnnotations {first next : CutSource s decls}
    (move : ContextStep unitalCutRoots first next) (change : AnnotationMap) :
    ContextStep unitalCutRoots (first.mapAnnotations change) (next.mapAnnotations change) := by
  induction move with
  | root chosen =>
    cases (show UnitalCutShape _ _ from chosen) with
    | identity term => exact .root (.identity (term.mapAnnotations change))
    | fuse target variables geometry term => exact .root (.fuse target variables geometry (term.mapAnnotations change))
  | ascribeBuilt type _ ih => exact .ascribeBuilt (change type) ih
  | ascribeBuiltCode code _ ih => exact .ascribeBuiltCode (change code) ih
  | cut ctx _ ih => exact .cut ctx ih
  | lambda head _ ih => exact .lambda head ih
  | applyFn arg _ ih => exact .applyFn (arg.mapAnnotations change) ih
  | applyArg fn _ ih => exact .applyArg (fn.mapAnnotations change) ih
  | pairLeft head tail right _ ih => exact .pairLeft head tail (right.mapAnnotations change) ih
  | pairRight head tail left _ ih => exact .pairRight head tail (left.mapAnnotations change) ih
  | first _ ih => exact .first ih
  | second _ ih => exact .second ih
  | pathAbstract _ ih => exact .pathAbstract ih
  | pathLower family upper body _ ih =>
    exact .pathLower (change family) (upper.mapAnnotations change) (body.mapAnnotations change) ih
  | pathUpper family lower body _ ih =>
    exact .pathUpper (change family) (lower.mapAnnotations change) (body.mapAnnotations change) ih
  | pathBody family lower upper _ ih =>
    exact .pathBody (change family) (lower.mapAnnotations change) (upper.mapAnnotations change) ih
  | pathApply position _ ih => exact .pathApply position ih
  | glueBase formed part _ ih => exact .glueBase formed (part.mapAnnotations change) ih
  | gluePart formed base _ ih => exact .gluePart formed (base.mapAnnotations change) ih
  | unglue _ ih => exact .unglue ih
  | composeCap family guards walls _ ih =>
    exact .composeCap (change family) guards (fun row => (walls row).mapAnnotations change) ih
  | composeWall family cap guards index _ others ih =>
    exact .composeWall (change family) (cap.mapAnnotations change) guards index ih
      (fun row different => congrArg (mapAnnotations change) (others row different))

private theorem QuotientScriptStep.unital_normalizeAnnotations {first next : ScriptClass s decls}
    (move : QuotientScriptStep unitalCutRoots first next) :
    QuotientScriptStep unitalCutRoots (normalizeScriptClassAnnotations first) (normalizeScriptClassAnnotations next) := by
  obtain ⟨_, _, actual, rfl, rfl⟩ := move
  exact ⟨_, _, actual.unital_mapAnnotations UniverseReduction.normalize, rfl, rfl⟩

def scriptAnnotationWeight (source : ScriptClass s decls) : Nat :=
  (quotientComputationRank source).2

private theorem ContextStep.unital_keepsAnnotationWeight {first next : CutSource s decls}
    (move : ContextStep unitalCutRoots first next) : first.annotationWeight = next.annotationWeight := by
  induction move with
  | root chosen => cases (show UnitalCutShape _ _ from chosen) <;> rfl
  | @composeWall _ _ _ _ _ family cap guards before after index _ others ih =>
    have weights : (fun i => (before i).annotationWeight) = fun i => (after i).annotationWeight := by
      funext row
      by_cases picked : row = index
      · subst row
        exact ih
      · exact congrArg annotationWeight (others row picked)
    simp only [annotationWeight, weights]
  | _ => simp only [annotationWeight, *]

private theorem unitalPath_keepsAnnotationWeight {first next : ScriptClass s decls}
    (path : ReductionPath (QuotientScriptStep unitalCutRoots) first next) :
    scriptAnnotationWeight first = scriptAnnotationWeight next := by
  induction path with
  | refl => rfl
  | more edge _ tail =>
    obtain ⟨first, next, actual, rfl, rfl⟩ := edge
    exact actual.unital_keepsAnnotationWeight.trans tail

private theorem classAnnotations_reaches (source : ScriptClass s decls) :
    ReductionPath (QuotientScriptStep annotationRules) source (normalizeScriptClassAnnotations source) := by
  induction source using Quotient.inductionOn with
  | _ written =>
    exact (normalizeAnnotations_reaches written).lift scriptClass (fun moved => .single ⟨_, _, moved, rfl, rfl⟩)

private theorem classAnnotations_idempotent (source : ScriptClass s decls) :
    normalizeScriptClassAnnotations (normalizeScriptClassAnnotations source) = normalizeScriptClassAnnotations source := by
  induction source using Quotient.inductionOn with
  | _ written => exact congrArg scriptClass (normalizeAnnotations_idempotent written)

private theorem annotationClassStep_decreases {first next : ScriptClass s decls}
    (move : QuotientScriptStep annotationRules first next) :
    scriptAnnotationWeight next < scriptAnnotationWeight first := by
  obtain ⟨_, _, actual, rfl, rfl⟩ := move
  exact actual.annotation_decreases

private theorem annotationClassStep_keepsNormalizer {first next : ScriptClass s decls}
    (move : QuotientScriptStep annotationRules first next) :
    normalizeScriptClassAnnotations first = normalizeScriptClassAnnotations next := by
  obtain ⟨_, _, actual, rfl, rfl⟩ := move
  exact congrArg scriptClass actual.normalizeAnnotations_eq

private theorem classAnnotations_weight_le (source : ScriptClass s decls) :
    scriptAnnotationWeight (normalizeScriptClassAnnotations source) ≤ scriptAnnotationWeight source := by
  have nonincrease {first next : ScriptClass s decls} (path : ReductionPath (QuotientScriptStep annotationRules) first next) :
      scriptAnnotationWeight next ≤ scriptAnnotationWeight first := by
    induction path with
    | refl => exact Nat.le_refl _
    | more edge _ ih => exact Nat.le_trans ih (Nat.le_of_lt (annotationClassStep_decreases edge))
  exact nonincrease (classAnnotations_reaches source)

noncomputable def canonicalUnitalAnnotationClass (source : ScriptClass s decls) : ScriptClass s decls :=
  canonicalUnitalClass (normalizeScriptClassAnnotations source)

theorem canonicalUnitalAnnotationClass_reaches (source : ScriptClass s decls) :
    ReductionPath UnitalAnnotationStep source (canonicalUnitalAnnotationClass source) :=
  ((classAnnotations_reaches source).lift id (fun move => .single (move.weakenRoots Or.inr))).trans
    ((canonicalUnitalClass_reaches (normalizeScriptClassAnnotations source)).lift id
      (fun move => .single (move.weakenRoots Or.inl)))

theorem canonicalUnitalAnnotationClass_step_eq {first next : ScriptClass s decls}
    (move : UnitalAnnotationStep first next) :
    canonicalUnitalAnnotationClass first = canonicalUnitalAnnotationClass next := by
  obtain ⟨first, next, actual, rfl, rfl⟩ := move
  rcases actual.splitMixedSource with unital | annotation
  · have edge : QuotientScriptStep unitalCutRoots (scriptClass first) (scriptClass next) :=
      ⟨_, _, unital, rfl, rfl⟩
    exact canonicalUnitalClass_path_eq (.single edge.unital_normalizeAnnotations)
  · exact congrArg canonicalUnitalClass (congrArg scriptClass annotation.normalizeAnnotations_eq)

theorem unitalAnnotationClass_rank_lt {first next : ScriptClass s decls} (step : UnitalAnnotationStep first next) :
    Prod.Lex Nat.lt Nat.lt (scriptClassWeight next, scriptAnnotationWeight next)
      (scriptClassWeight first, scriptAnnotationWeight first) := by
  obtain ⟨first, next, actual, rfl, rfl⟩ := step
  rcases actual.splitMixedSource with unit | annotation
  · exact .left _ _ (unit.decreases (fun root => UnitalCutShape.decreases root))
  · apply Prod.lex_def.mpr
    have same : scriptClassWeight (scriptClass next) = scriptClassWeight (scriptClass first) :=
      congrArg (fun rank : Nat × Nat => rank.1) annotation.annotation_lexRank_eq.symm
    exact .inr ⟨same, annotation.annotation_decreases⟩

theorem unitalAnnotationClass_stronglyNormalizing :
    WellFounded (fun next first : ScriptClass s decls => UnitalAnnotationStep first next) :=
  Subrelation.wf unitalAnnotationClass_rank_lt
    (InvImage.wf (fun source => (scriptClassWeight source, scriptAnnotationWeight source))
      (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf)

theorem ContextStep.geometric_unital_decreases_cuts {first next : CutSource s decls}
    (move : ContextStep geometricUnitalRoots first next) : next.explicitCuts < first.explicitCuts := by
  induction move with
  | root chosen =>
    cases (show GeometricUnitalCut _ _ from chosen) with
    | erase _ _ term =>
      change term.explicitCuts < term.explicitCuts + 1
      omega
    | fuse _ _ _ term =>
      change term.explicitCuts + 1 < term.explicitCuts + 1 + 1
      omega
  | @composeWall _ _ _ _ _ family cap guards before after index _ others ih =>
    have smaller := wallWeight_lt_at (before := fun i => (before i).explicitCuts) (after := fun i => (after i).explicitCuts)
      index ih (fun j different => congrArg explicitCuts (others j different))
    simp only [explicitCuts]
    omega
  | _ => simp only [explicitCuts] <;> omega

theorem canonicalUnitalAnnotationClass_terminal (source : ScriptClass s decls) :
    ∀ next, ¬ UnitalAnnotationStep (canonicalUnitalAnnotationClass source) next := by
  intro target moved
  let input := normalizeScriptClassAnnotations source
  let normal := canonicalUnitalClass input
  have rawPath := canonicalUnitalClass_reaches input
  have normalizedPath := rawPath.lift normalizeScriptClassAnnotations
    (next := QuotientScriptStep unitalCutRoots) (fun step => .single step.unital_normalizeAnnotations)
  have sameWeights : scriptAnnotationWeight normal = scriptAnnotationWeight (normalizeScriptClassAnnotations normal) := by
    have before := unitalPath_keepsAnnotationWeight rawPath
    have after := unitalPath_keepsAnnotationWeight normalizedPath
    change scriptAnnotationWeight (normalizeScriptClassAnnotations (normalizeScriptClassAnnotations source)) = _ at after
    rw [classAnnotations_idempotent] at after
    exact before.symm.trans after
  obtain ⟨first, next, actual, fromEq, toEq⟩ := moved
  rcases actual.splitMixedSource with unital | annotation
  · exact canonicalUnitalClass_terminal input target ⟨first, next, unital, fromEq, toEq⟩
  · have edge : QuotientScriptStep annotationRules normal target := ⟨first, next, annotation, fromEq, toEq⟩
    have balance := classAnnotations_weight_le target
    rw [← annotationClassStep_keepsNormalizer edge, ← sameWeights] at balance
    exact Nat.not_lt_of_ge balance (annotationClassStep_decreases edge)

private theorem canonicalUnitalAnnotationClass_path_eq {first next : ScriptClass s decls}
    (path : ReductionPath UnitalAnnotationStep first next) :
    canonicalUnitalAnnotationClass first = canonicalUnitalAnnotationClass next := by
  induction path with
  | refl => rfl
  | more edge _ rest => exact (canonicalUnitalAnnotationClass_step_eq edge).trans rest

theorem unitalAnnotationClass_confluent {source first next : ScriptClass s decls}
    (left : ReductionPath UnitalAnnotationStep source first) (right : ReductionPath UnitalAnnotationStep source next) :
    ReductionJoin UnitalAnnotationStep first next := by
  have same := (canonicalUnitalAnnotationClass_path_eq left).symm.trans (canonicalUnitalAnnotationClass_path_eq right)
  exact ⟨_, canonicalUnitalAnnotationClass_reaches first, same.symm ▸ canonicalUnitalAnnotationClass_reaches next⟩

theorem canonicalUnitalAnnotationClass_eq_iff_conversion {first next : ScriptClass s decls} :
    canonicalUnitalAnnotationClass first = canonicalUnitalAnnotationClass next ↔
      ScriptClassConversion unitalAnnotationRules first next := by
  constructor
  · intro same
    have forward (source : ScriptClass s decls) : ScriptClassConversion unitalAnnotationRules source
        (canonicalUnitalAnnotationClass source) :=
      (canonicalUnitalAnnotationClass_reaches source).lift id (fun move => .single (.inl move))
    have backward (source : ScriptClass s decls) : ScriptClassConversion unitalAnnotationRules
        (canonicalUnitalAnnotationClass source) source := by
      have reverse {a b : ScriptClass s decls} (path : ReductionPath UnitalAnnotationStep a b) :
          ScriptClassConversion unitalAnnotationRules b a := by
        induction path with
        | refl => exact .refl _
        | more edge _ rest => exact rest.trans (.single (.inr edge))
      exact reverse (canonicalUnitalAnnotationClass_reaches source)
    exact (forward first).trans (same.symm ▸ backward next)
  · intro path
    induction path with
    | refl => rfl
    | more edge _ rest =>
      exact (edge.elim canonicalUnitalAnnotationClass_step_eq
        (fun reversed => (canonicalUnitalAnnotationClass_step_eq reversed).symm)).trans rest

/-- Check the canonical script for both equations at once. The
compiler normalizes written universe annotations before choosing
the cut normal form and producing a native proof. -/
noncomputable def eliminateUnitalAnnotated (host : Host) (source : ScriptClass s decls) : Option (SurfaceReading s) :=
  eliminateUnitalClass host (canonicalUnitalAnnotationClass source)

theorem eliminateUnitalAnnotated_exact (host : Host) (written : CutSource s decls) :
    (eliminateUnitalAnnotated host (scriptClass written)).map SurfaceReading.inferredMember =
      observeUnital host written.normalizeAnnotations :=
  eliminateCanonicalUnital_exact host written.normalizeAnnotations

theorem eliminateUnitalAnnotated_step (host : Host) {first next : ScriptClass s decls}
    (move : UnitalAnnotationStep first next) :
    eliminateUnitalAnnotated host first = eliminateUnitalAnnotated host next :=
  congrArg (eliminateUnitalClass host) (canonicalUnitalAnnotationClass_step_eq move)

/-- Soundness with respect to the pre-existing checker is a property
of the host's actual interpretation of written annotations. -/
def UnitalAnnotationHostSound (host : Host) : Prop :=
  ∀ {base : Presheaf.{0}} {k : Nat} {scope : Telescope base k} {variables : VariableDeclarations scope}
    {first next : CutSource scope variables},
    AnnotationRoot first next → observeUnital host first = observeUnital host next

theorem eliminateUnitalAnnotated_originalExact {host : Host} (sound : UnitalAnnotationHostSound host)
    (written : CutSource s decls) :
    (eliminateUnitalAnnotated host (scriptClass written)).map SurfaceReading.inferredMember = observeUnital host written := by
  have preserved {first next : CutSource s decls} (path : AnnotationSteps first next) :
      observeUnital host first = observeUnital host next := by
    induction path with
    | refl => rfl
    | more move _ rest =>
      exact (move.observeWith_eq InferredMember.unital (fun root => sound root)).trans rest
  exact (eliminateUnitalAnnotated_exact host written).trans (preserved (normalizeAnnotations_reaches written)).symm

noncomputable def compileUnitalAnnotated (host : Host) (written : CutSource s decls) : Option (ParameterSurface s) :=
  (eliminateUnitalAnnotated host (scriptClass written)).map (fun read => .decorated read.term)

theorem compileUnitalAnnotated_exact (host : Host) (written : CutSource s decls) (receiver : Conversions) :
    (compileUnitalAnnotated host written).bind (ParameterSurface.infer receiver) =
      observeUnital host written.normalizeAnnotations := by
  rw [← eliminateUnitalAnnotated_exact host written]
  unfold compileUnitalAnnotated
  cases eliminateUnitalAnnotated host (scriptClass written) <;> rfl

theorem compileUnitalAnnotated_emits_cutFree {host : Host} {written : CutSource s decls} {result : ParameterSurface s}
    (accepted : compileUnitalAnnotated host written = some result) : result.CutFreeSyntax := by
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp accepted
  trivial

theorem normalizeUnitalAnnotatedWith_class (units : RootSelector geometricErasureRoots) (written : CutSource s decls) :
    scriptClass (normalizeUnitalWith units written.normalizeAnnotations).normal =
      canonicalUnitalAnnotationClass (scriptClass written) :=
  normalizeUnitalWith_class units written.normalizeAnnotations

noncomputable def compileUnitalAnnotatedWith (host : Host) (units : RootSelector geometricErasureRoots)
    (written : CutSource s decls) : Option (ParameterSurface s) :=
  compileCanonicalUnitalWith host units written.normalizeAnnotations

theorem compileUnitalAnnotatedWith_exact (host : Host) (units : RootSelector geometricErasureRoots)
    (written : CutSource s decls) :
    compileUnitalAnnotatedWith host units written = compileUnitalAnnotated host written :=
  compileCanonicalUnitalWith_exact host units written.normalizeAnnotations

namespace RankedOriginCompletion

open OriginCompletion (compileState)

def unitalAnnotationSystem : WrittenSystem s decls (Nat × Nat) where
  moves := UnitalAnnotationStep
  rank source := (scriptClassWeight source, scriptAnnotationWeight source)
  decreases := unitalAnnotationClass_rank_lt

theorem unitalAnnotation_signedReplay (host : Host) :
    SignedReplay unitalAnnotationSystem (eliminateUnitalAnnotated (s := s) (decls := decls) host) := by
  apply signedReplay_of_invariant
  intro _ _ move
  exact eliminateUnitalAnnotated_step host move

/-- Both cut and written universe equations reflect in the joined
state because it retains the actual canonical compiler origin. -/
theorem unitalAnnotation_emissions_join_iff_written (host : Host) {first next : CutSource s decls}
    {left right : SurfaceReading s}
    (before : eliminateUnitalAnnotated host (scriptClass first) = some left)
    (after : eliminateUnitalAnnotated host (scriptClass next) = some right) :
    ReductionJoin Step
      (complete unitalAnnotationSystem (compileState (check := eliminateUnitalAnnotated host) before))
      (complete unitalAnnotationSystem (compileState (check := eliminateUnitalAnnotated host) after)) ↔
    ScriptClassConversion unitalAnnotationRules (scriptClass first) (scriptClass next) :=
  join_iff_written (unitalAnnotation_signedReplay host)

end RankedOriginCompletion

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

import CubicalUnitalWrittenConfluence
import CubicalNativeMixedCompletion

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionPath ReductionJoin)
open NativeCutProof (CompletedMixedStep completedMixed ofReading)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s}

/-- The proof-producing interpreter depends on actual interpreted
cuts, including when its presentation rule is nontrivial. -/
theorem ScriptEquivalent.eliminateWith_eq {first next : CutSource s decls} (same : ScriptEquivalent first next)
    (host : Host) (present : ∀ {base : Presheaf.{0}} {k : Nat} {scope : Telescope base k},
      SurfaceReading scope → SurfaceReading scope) :
    eliminateWith host present first = eliminateWith host present next := by
  induction same with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right
  | cut ctx written geometry actual _ ih =>
    simp only [eliminateWith, recodeCut, ih, actual]
  | _ => simp only [eliminateWith, *]

/-- Checking a script class returns the same actual proof for every
recoding representative. -/
noncomputable def eliminateUnitalClass (host : Host) : ScriptClass s decls → Option (SurfaceReading s) :=
  Quotient.lift (eliminateUnital host) (fun _ _ same => same.eliminateWith_eq host unitalReading)

theorem eliminateUnitalClass_exact (host : Host) (source : ScriptClass s decls) :
    (eliminateUnitalClass host source).map SurfaceReading.inferredMember = observeUnitalClass host source := by
  induction source using Quotient.inductionOn with
  | _ written => exact eliminateUnital_exact host written

noncomputable def canonicalUnitalClass (source : ScriptClass s decls) : ScriptClass s decls :=
  Classical.choose (unitalClassStep_normalForm source)

theorem canonicalUnitalClass_reaches (source : ScriptClass s decls) :
    ReductionPath (QuotientScriptStep unitalCutRoots) source (canonicalUnitalClass source) :=
  (Classical.choose_spec (unitalClassStep_normalForm source)).1

theorem canonicalUnitalClass_terminal (source : ScriptClass s decls) :
    ∀ after, ¬ QuotientScriptStep unitalCutRoots (canonicalUnitalClass source) after :=
  (Classical.choose_spec (unitalClassStep_normalForm source)).2.1

theorem canonicalUnitalClass_unique {source terminal : ScriptClass s decls}
    (reached : ReductionPath (QuotientScriptStep unitalCutRoots) source terminal)
    (normal : ∀ after, ¬ QuotientScriptStep unitalCutRoots terminal after) :
    terminal = canonicalUnitalClass source :=
  (Classical.choose_spec (unitalClassStep_normalForm source)).2.2 terminal reached normal

theorem canonicalUnitalClass_eq_iff_join {first next : ScriptClass s decls} :
    canonicalUnitalClass first = canonicalUnitalClass next ↔
      ReductionJoin (QuotientScriptStep unitalCutRoots) first next := by
  constructor
  · intro same
    exact ⟨_, canonicalUnitalClass_reaches first, same.symm ▸ canonicalUnitalClass_reaches next⟩
  · rintro ⟨common, left, right⟩
    have tail := canonicalUnitalClass_reaches common
    exact (canonicalUnitalClass_unique (left.trans tail) (canonicalUnitalClass_terminal common)).symm.trans
      (canonicalUnitalClass_unique (right.trans tail) (canonicalUnitalClass_terminal common))

theorem canonicalUnitalClass_path_eq {first next : ScriptClass s decls}
    (path : ReductionPath (QuotientScriptStep unitalCutRoots) first next) :
    canonicalUnitalClass first = canonicalUnitalClass next :=
  canonicalUnitalClass_eq_iff_join.mpr ⟨_, path, .refl _⟩

private theorem unitalPath_observation {host : Host} {first next : ScriptClass s decls}
    (path : ReductionPath (QuotientScriptStep unitalCutRoots) first next) :
    observeUnitalClass host first = observeUnitalClass host next := by
  induction path with
  | refl => rfl
  | more edge _ tail => exact (unitalClassStep_observe_eq edge).trans tail

/-- Orient the written unit and composition equations first, then
produce a native proof from the unique resulting script class.
This interface selects the normal script by classical choice. -/
noncomputable def eliminateCanonicalUnital (host : Host) (written : CutSource s decls) : Option (SurfaceReading s) :=
  eliminateUnitalClass host (canonicalUnitalClass (scriptClass written))

theorem eliminateCanonicalUnital_exact (host : Host) (written : CutSource s decls) :
    (eliminateCanonicalUnital host written).map SurfaceReading.inferredMember = observeUnital host written :=
  (eliminateUnitalClass_exact host _).trans (unitalPath_observation (canonicalUnitalClass_reaches (scriptClass written))).symm

theorem eliminateCanonicalUnital_class_eq (host : Host) {first next : CutSource s decls}
    (same : unitalScriptClass first = unitalScriptClass next) :
    eliminateCanonicalUnital host first = eliminateCanonicalUnital host next :=
  congrArg (eliminateUnitalClass host)
    (canonicalUnitalClass_eq_iff_join.mpr (unitalScriptClass_eq_iff_join.mp same))

theorem eliminateCanonicalUnital_step (host : Host) {first next : CutSource s decls}
    (step : ContextStep unitalCutRoots first next) :
    eliminateCanonicalUnital host first = eliminateCanonicalUnital host next :=
  eliminateCanonicalUnital_class_eq host (unitalScriptClass_eq step)

theorem eliminateCanonicalUnital_acceptance (host : Host) (written : CutSource s decls) :
    (eliminateCanonicalUnital host written).isSome = (eliminateUnital host written).isSome := by
  have same := (eliminateCanonicalUnital_exact host written).trans (eliminateUnital_exact host written).symm
  simpa only [Option.isSome_map] using congrArg Option.isSome same

noncomputable def compileCanonicalUnital (host : Host) (written : CutSource s decls) : Option (ParameterSurface s) :=
  (eliminateCanonicalUnital host written).map fun read => .decorated read.term

theorem compileCanonicalUnital_exact (host : Host) (written : CutSource s decls) (receiver : Conversions) :
    (compileCanonicalUnital host written).bind (ParameterSurface.infer receiver) = observeUnital host written := by
  rw [← eliminateCanonicalUnital_exact]
  unfold compileCanonicalUnital
  cases eliminateCanonicalUnital host written <;> rfl

theorem compileCanonicalUnital_emits_cutFree {host : Host} {written : CutSource s decls} {output : ParameterSurface s}
    (accepted : compileCanonicalUnital host written = some output) : output.CutFreeSyntax := by
  obtain ⟨reading, _, rfl⟩ := Option.map_eq_some_iff.mp accepted
  trivial

/-- Unit contractions and fusions at arbitrary written positions now
emit the same native proof, even when a separate intermediate check
would have inserted a conversion between the two substitutions. -/
theorem compileCanonicalUnital_step (host : Host) {first next : CutSource s decls}
    (step : ContextStep unitalCutRoots first next) :
    compileCanonicalUnital host first = compileCanonicalUnital host next :=
  congrArg (Option.map (fun read : SurfaceReading s => ParameterSurface.decorated read.term))
    (eliminateCanonicalUnital_step host step)

theorem eliminateCanonicalUnital_mixedJoin {host : Host} {first next : CutSource s decls}
    {left right : SurfaceReading s} (same : unitalScriptClass first = unitalScriptClass next)
    (leftAccepted : eliminateCanonicalUnital host first = some left)
    (rightAccepted : eliminateCanonicalUnital host next = some right) :
    ReductionJoin CompletedMixedStep (completedMixed (ofReading left)) (completedMixed (ofReading right)) := by
  rw [eliminateCanonicalUnital_class_eq host same, rightAccepted] at leftAccepted
  cases Option.some.inj leftAccepted
  exact ReductionJoin.refl _ _

def geometricErasureRoots : RootRelation := ⟨GeometricErasure⟩

private theorem erasedRoot {first next : CutSource s decls} (move : geometricErasureRoots.moves first next) :
    geometricUnitalRoots.moves first next := by
  cases (show GeometricErasure first next from move) with
  | erase geometry unit term => exact GeometricUnitalCut.erase geometry unit term

private def selectStagedFusion (source : CutSource s decls) :
    Option {target : CutSource s decls // geometricUnitalRoots.moves source target} :=
  match readStagedCuts source with
  | none => none
  | some (.checked inner target declarations geometry payload) =>
    some ⟨.cut (inner.thenDo target declarations geometry) payload,
      GeometricUnitalCut.fuse target declarations geometry payload⟩

/-- Adjacent cuts are found by their actual syntax. The supplied unit
selector is only responsible for deciding when a typed substitution
denotes the identity on the unchanged telescope and declarations. -/
def unitalRootSelector (units : RootSelector geometricErasureRoots) : RootSelector geometricUnitalRoots where
  next source := (selectStagedFusion source).orElse (fun _ =>
    (units.next source).map (fun found => ⟨found.val, erasedRoot found.property⟩))
  exhausted source missing target moved := by
    have noFusion : selectStagedFusion source = none := by
      cases staged : selectStagedFusion source with
      | none => rfl
      | some found => simp only [staged, Option.orElse_some, reduceCtorEq] at missing
    have noErasure : units.next source = none := by
      have observed := missing
      rw [noFusion] at observed
      exact Option.map_eq_none_iff.mp observed
    cases (show GeometricUnitalCut source target from moved) with
    | erase geometry unit body => exact units.exhausted _ noErasure _ (.erase geometry unit body)
    | fuse site variables geometry payload =>
      change selectStagedFusion (stagedCuts site variables geometry payload) = none at noFusion
      simp only [selectStagedFusion, readStagedCuts_exact, reduceCtorEq] at noFusion

/-- The original contextual search supplies a concrete normal script,
using only the unit selector for its model-specific tests. -/
def normalizeUnitalWith (units : RootSelector geometricErasureRoots) (written : CutSource s decls) :
    FinishedReduction geometricUnitalRoots written :=
  normalizeWith (unitalRootSelector units) GeometricUnitalCut.decreases written

theorem normalizeUnitalWith_class (units : RootSelector geometricErasureRoots) (written : CutSource s decls) :
    scriptClass (normalizeUnitalWith units written).normal = canonicalUnitalClass (scriptClass written) := by
  let result := normalizeUnitalWith units written
  apply canonicalUnitalClass_unique
  · apply unitalScriptPath_iff_geometric.mpr
    exact result.path.lift scriptClass (fun moved => .single ⟨_, _, moved, rfl, rfl⟩)
  · exact (unitalClass_terminal_iff_noGeometricStep result.normal).mpr result.terminal

noncomputable def compileCanonicalUnitalWith (host : Host) (units : RootSelector geometricErasureRoots)
    (written : CutSource s decls) : Option (ParameterSurface s) :=
  compileUnitalWritten host (normalizeUnitalWith units written).normal

theorem compileCanonicalUnitalWith_exact (host : Host) (units : RootSelector geometricErasureRoots)
    (written : CutSource s decls) :
    compileCanonicalUnitalWith host units written = compileCanonicalUnital host written := by
  change (eliminateUnitalClass host (scriptClass (normalizeUnitalWith units written).normal)).map
    (fun read => ParameterSurface.decorated read.term) = compileCanonicalUnital host written
  rw [normalizeUnitalWith_class]
  rfl

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

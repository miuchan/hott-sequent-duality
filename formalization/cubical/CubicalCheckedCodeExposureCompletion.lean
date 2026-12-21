import CubicalUnitalAnnotationCompletion
import CubicalLexicalDirectCodeAscription

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionPath ReductionJoin)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s}

/-- Use the explicit decoded presentation for built code ascriptions
before any conversion queries. All actual term and cut indices remain
those of the input program. -/
def exposeCodePresentations :
    {base : Presheaf.{0}} → {k : Nat} → {scope : Telescope base k} → {d : VariableDeclarations scope} →
    CutSource scope d → CutSource scope d
  | _, _, _, _, .ascribe type term => .ascribe type term
  | _, _, _, _, .ascribeCode code term => .ascribeCode code term
  | _, _, _, _, .ascribeBuilt type body => .ascribeBuilt type (exposeCodePresentations body)
  | _, _, _, _, .ascribeBuiltCode code body => .ascribeBuilt (.decode code) (exposeCodePresentations body)
  | _, _, _, _, .name label => .name label
  | _, _, _, _, .variable index => .variable index
  | _, _, _, _, .cut ctx body => .cut ctx (exposeCodePresentations body)
  | _, _, _, _, .lambda head body => .lambda head (exposeCodePresentations body)
  | _, _, _, _, .apply fn arg => .apply (exposeCodePresentations fn) (exposeCodePresentations arg)
  | _, _, _, _, .pair head tail left right =>
    .pair head tail (exposeCodePresentations left) (exposeCodePresentations right)
  | _, _, _, _, .first body => .first (exposeCodePresentations body)
  | _, _, _, _, .second body => .second (exposeCodePresentations body)
  | _, _, _, _, .pathAbstract body => .pathAbstract (exposeCodePresentations body)
  | _, _, _, _, .pathAt family lower upper body =>
    .pathAt family (exposeCodePresentations lower) (exposeCodePresentations upper) (exposeCodePresentations body)
  | _, _, _, _, .pathApply body pos => .pathApply (exposeCodePresentations body) pos
  | _, _, _, _, .glue form base part => .glue form (exposeCodePresentations base) (exposeCodePresentations part)
  | _, _, _, _, .unglue body => .unglue (exposeCodePresentations body)
  | _, _, _, _, .compose family cap guards walls =>
    .compose family (exposeCodePresentations cap) guards (fun i => exposeCodePresentations (walls i))

theorem ScriptEquivalent.exposeCodePresentations {first next : CutSource s decls} (recoded : ScriptEquivalent first next) :
    ScriptEquivalent (exposeCodePresentations first) (exposeCodePresentations next) := by
  induction recoded with
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ left right => exact .trans left right
  | ascribeBuilt type _ ih => exact .ascribeBuilt type ih
  | ascribeBuiltCode code _ ih => exact .ascribeBuilt (.decode code) ih
  | cut ctx written geometry same _ ih => exact .cut ctx written geometry same ih
  | lambda head _ ih => exact .lambda head ih
  | apply _ _ left right => exact .apply left right
  | pair head tail _ _ left right => exact .pair head tail left right
  | first _ ih => exact .first ih
  | second _ ih => exact .second ih
  | pathAbstract _ ih => exact .pathAbstract ih
  | pathAt family _ _ _ lower upper line => exact .pathAt family lower upper line
  | pathApply pos _ ih => exact .pathApply pos ih
  | glue form _ _ base part => exact .glue form base part
  | unglue _ ih => exact .unglue ih
  | compose family guards _ _ cap walls => exact .compose family guards cap walls

def exposeCodeClass : ScriptClass s decls → ScriptClass s decls :=
  Quotient.lift (fun written => scriptClass (exposeCodePresentations written))
    (fun _ _ recoded => Quotient.sound recoded.exposeCodePresentations)

variable {host : Host}

abbrev checkedCodeExposureRules (host : Host) : RootRelation :=
  withCodeExposure host unitalAnnotationRules

private theorem exposure_root_projects {first next : CutSource s decls}
    (move : (checkedCodeExposureRules host).moves first next) :
    ContextSteps unitalAnnotationRules (exposeCodePresentations first) (exposeCodePresentations next) := by
  rcases move with (unital | annotation) | exposure
  · cases unital with
    | identity term => exact .single (.root (.inl (.identity (exposeCodePresentations term))))
    | fuse target declarations geometry term =>
      exact .single (.root (.inl (.fuse target declarations geometry (exposeCodePresentations term))))
  · cases annotation with
    | ascribe term inner => exact .single (.root (.inr (.ascribe term inner)))
    | ascribeCode term inner => exact .single (.root (.inr (.ascribeCode term inner)))
    | ascribeBuilt body inner => exact .single (.root (.inr (.ascribeBuilt (exposeCodePresentations body) inner)))
    | ascribeBuiltCode body inner =>
      exact .single (.root (.inr (.ascribeBuilt (exposeCodePresentations body) (.underDecode inner))))
    | pathAt lower upper body inner =>
      exact .single (.root (.inr (.pathAt (exposeCodePresentations lower) (exposeCodePresentations upper)
        (exposeCodePresentations body) inner)))
    | compose cap guards walls inner =>
      exact .single (.root (.inr (.compose (exposeCodePresentations cap) guards
        (fun i => exposeCodePresentations (walls i)) inner)))
  · cases exposure
    exact .refl _

theorem ContextStep.exposeCodePresentations_projects {first next : CutSource s decls}
    (move : ContextStep (checkedCodeExposureRules host) first next) :
    ContextSteps unitalAnnotationRules (exposeCodePresentations first) (exposeCodePresentations next) := by
  have lift {base out : Presheaf.{0}} {k j : Nat} {source : Telescope base k} {dest : Telescope out j}
      {sd : VariableDeclarations source} {dd : VariableDeclarations dest}
      (plug : CutSource source sd → CutSource dest dd)
      (respects : ∀ {a b}, ContextStep unitalAnnotationRules a b → ContextStep unitalAnnotationRules (plug a) (plug b))
      {a b : CutSource source sd} (path : ContextSteps unitalAnnotationRules a b) :
      ContextSteps unitalAnnotationRules (plug a) (plug b) :=
    path.lift plug (fun edge => .single (respects edge))
  induction move with
  | root moved => exact exposure_root_projects moved
  | ascribeBuilt type _ ih => exact lift (CutSource.ascribeBuilt type) (ContextStep.ascribeBuilt type) ih
  | ascribeBuiltCode code _ ih => exact lift (CutSource.ascribeBuilt (.decode code)) (ContextStep.ascribeBuilt _) ih
  | cut ctx _ ih => exact lift (CutSource.cut ctx) (ContextStep.cut ctx) ih
  | lambda head _ ih => exact lift (CutSource.lambda head) (ContextStep.lambda head) ih
  | applyFn arg _ ih => exact lift _ (ContextStep.applyFn (exposeCodePresentations arg)) ih
  | applyArg fn _ ih => exact lift _ (ContextStep.applyArg (exposeCodePresentations fn)) ih
  | pairLeft head tail right _ ih => exact lift _ (ContextStep.pairLeft head tail (exposeCodePresentations right)) ih
  | pairRight head tail left _ ih => exact lift _ (ContextStep.pairRight head tail (exposeCodePresentations left)) ih
  | first _ ih => exact lift CutSource.first ContextStep.first ih
  | second _ ih => exact lift CutSource.second ContextStep.second ih
  | pathAbstract _ ih => exact lift CutSource.pathAbstract ContextStep.pathAbstract ih
  | pathLower family upper body _ ih =>
    exact lift _ (ContextStep.pathLower family (exposeCodePresentations upper) (exposeCodePresentations body)) ih
  | pathUpper family lower body _ ih =>
    exact lift _ (ContextStep.pathUpper family (exposeCodePresentations lower) (exposeCodePresentations body)) ih
  | pathBody family lower upper _ ih =>
    exact lift _ (ContextStep.pathBody family (exposeCodePresentations lower) (exposeCodePresentations upper)) ih
  | pathApply pos _ ih => exact lift _ (ContextStep.pathApply pos) ih
  | glueBase form part _ ih => exact lift _ (ContextStep.glueBase form (exposeCodePresentations part)) ih
  | gluePart form base _ ih => exact lift _ (ContextStep.gluePart form (exposeCodePresentations base)) ih
  | unglue _ ih => exact lift CutSource.unglue ContextStep.unglue ih
  | composeCap family guards walls _ ih =>
    exact lift _ (ContextStep.composeCap family guards (fun i => exposeCodePresentations (walls i))) ih
  | @composeWall _ _ _ _ _ family cap guards before after index _ others ih =>
    let walls := fun i => exposeCodePresentations (before i)
    let targets := fun i => exposeCodePresentations (after i)
    have path := ContextSteps.composeWall_path guards walls family (exposeCodePresentations cap) index ih
    have table := eq_replaceWall_of_others guards walls targets index
      (fun i different => congrArg exposeCodePresentations (others i different))
    rw [← table] at path
    exact path

theorem checkedCodeExposure_projects {first next : ScriptClass s decls}
    (move : QuotientScriptStep (checkedCodeExposureRules host) first next) :
    ReductionPath UnitalAnnotationStep (exposeCodeClass first) (exposeCodeClass next) := by
  obtain ⟨_, _, actual, rfl, rfl⟩ := move
  exact actual.exposeCodePresentations_projects.lift scriptClass (fun edge => .single ⟨_, _, edge, rfl, rfl⟩)

private theorem annotation_keeps_quoteShape {first next : CutSource s decls}
    (move : ContextStep annotationRules first next) : first.quoteShapeCost = next.quoteShapeCost := by
  induction move with
  | root chosen => cases (show AnnotationRoot _ _ from chosen) <;> rfl
  | @composeWall _ _ _ _ _ family cap guards before after index _ others ih =>
    have same : (fun i => (before i).quoteShapeCost) = fun i => (after i).quoteShapeCost := by
      funext i
      by_cases equal : i = index
      · subst i
        exact ih
      · exact congrArg quoteShapeCost (others i equal)
    simp only [quoteShapeCost, same]
  | _ => simp only [quoteShapeCost, *]

private def scriptQuoteShapeCost : ScriptClass s decls → Nat :=
  Quotient.lift quoteShapeCost (fun _ _ same => same.quoteShapeCost_eq)

def checkedCodeExposureRank (source : ScriptClass s decls) : (Nat × Nat) × Nat :=
  ((scriptClassWeight source, scriptQuoteShapeCost source), scriptAnnotationWeight source)

theorem checkedCodeExposure_rank_lt {first next : ScriptClass s decls}
    (move : QuotientScriptStep (checkedCodeExposureRules host) first next) :
    Prod.Lex (Prod.Lex Nat.lt Nat.lt) Nat.lt (checkedCodeExposureRank next) (checkedCodeExposureRank first) := by
  obtain ⟨first, next, actual, rfl, rfl⟩ := move
  rcases ContextStep.splitRootUnion (left := unitalAnnotationRules) (right := ⟨CodeAscriptionExposureRoot host⟩) actual
    with certified | exposure
  · rcases certified.splitMixedSource with unital | annotation
    · exact .left _ _ (.left _ _ (unital.decreases (fun edge => UnitalCutShape.decreases edge)))
    · have mass : scriptClassWeight (scriptClass next) = scriptClassWeight (scriptClass first) :=
        congrArg (fun p : Nat × Nat => p.1) annotation.annotation_lexRank_eq.symm
      have rank : (checkedCodeExposureRank (scriptClass next)).1 = (checkedCodeExposureRank (scriptClass first)).1 :=
        Prod.ext mass (annotation_keeps_quoteShape annotation).symm
      exact Prod.lex_def.mpr (.inr ⟨rank, annotation.annotation_decreases⟩)
  · have widened : ContextStep (withCodeExposure host unitalCutRoots) first next :=
      exposure.weakenRoots (nextRule := withCodeExposure host unitalCutRoots) (fun edge => .inr edge)
    exact .left _ _ (withCodeExposure_rank_lt (fun edge => UnitalCutShape.decreases edge) widened)

/-- This compiler uses the decoded presentation for all built code
ascriptions. The recorded written relation still contains only the
host's actually checked code exposures. -/
noncomputable def eliminateCanonicalExposure (host : Host) (source : ScriptClass s decls) : Option (SurfaceReading s) :=
  eliminateUnitalAnnotated host (exposeCodeClass source)

theorem eliminateCanonicalExposure_step (host : Host) {first next : ScriptClass s decls}
    (move : QuotientScriptStep (checkedCodeExposureRules host) first next) :
    eliminateCanonicalExposure host first = eliminateCanonicalExposure host next := by
  have keeps {a b : ScriptClass s decls} (path : ReductionPath UnitalAnnotationStep a b) :
      eliminateUnitalAnnotated host a = eliminateUnitalAnnotated host b := by
    induction path with
    | refl => rfl
    | more edge _ rest => exact (eliminateUnitalAnnotated_step host edge).trans rest
  exact keeps (checkedCodeExposure_projects move)

theorem eliminateCanonicalExposure_exact (host : Host) (written : CutSource s decls) :
    (eliminateCanonicalExposure host (scriptClass written)).map SurfaceReading.inferredMember =
      observeUnital host (exposeCodePresentations written).normalizeAnnotations :=
  eliminateUnitalAnnotated_exact host (exposeCodePresentations written)

namespace RankedOriginCompletion

open OriginCompletion (compileState)

def checkedCodeExposureSystem (host : Host) : WrittenSystem s decls ((Nat × Nat) × Nat) where
  moves := QuotientScriptStep (checkedCodeExposureRules host)
  rank := checkedCodeExposureRank
  decreases := checkedCodeExposure_rank_lt

theorem checkedCodeExposure_signedReplay (host : Host) :
    SignedReplay (checkedCodeExposureSystem host) (eliminateCanonicalExposure (s := s) (decls := decls) host) := by
  apply signedReplay_of_invariant
  intro _ _ move
  exact eliminateCanonicalExposure_step host move

theorem checkedCodeExposure_emissions_join_iff_written {first next : CutSource s decls}
    {left right : SurfaceReading s}
    (before : eliminateCanonicalExposure host (scriptClass first) = some left)
    (after : eliminateCanonicalExposure host (scriptClass next) = some right) :
    ReductionJoin Step
      (complete (checkedCodeExposureSystem host) (compileState (check := eliminateCanonicalExposure host) before))
      (complete (checkedCodeExposureSystem host) (compileState (check := eliminateCanonicalExposure host) after)) ↔
    ScriptClassConversion (checkedCodeExposureRules host) (scriptClass first) (scriptClass next) :=
  join_iff_written (checkedCodeExposure_signedReplay host)

end RankedOriginCompletion

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

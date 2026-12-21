import CubicalNativeUnitalWrittenReflection

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open DependentPaths (computedEndpoints formPath)
open SimpleFunctions (ReductionPath)
open Lexical (SubstitutionContext)

/-- Reuse the local sequent checks, but allow the observation of each
premise to be presented in a canonical formation before it is used. -/
def observeWith (host : Host) (present : ∀ {c : Presheaf.{0}}, InferredMember c → InferredMember c)
    {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
    (term : CutSource scope decls) : Option (InferredMember c) :=
  ((match term with
  | .ascribe type term => (checkAscription host decls type term).map SurfaceReading.inferredMember
  | .ascribeCode code term => (checkDecoded host scope decls code term).map SurfaceReading.inferredMember
  | .ascribeBuilt type term => do
    let formed ← infer host scope decls type
    let body ← observeWith host present term
    CutBoundary.observeCoercion host.lexical.conversions formed.expected.form body
  | .ascribeBuiltCode code term => do
    let formed ← infer host scope decls code
    let body ← observeWith host present term
    (CutBoundary.observeSection host.lexical.conversions formed.formed.expected.form body).map fun value =>
      ⟨_, cast (congrArg Section formed.decodes.symm) value, formed.asType.form⟩
  | .name label => (host.lexical.termName scope label).map SurfaceReading.inferredMember
  | .variable index => some (decls.readVariable index).inferredMember
  | .cut change term => (observeWith host present term).map (fun read => read.onPullback change.geometry.map)
  | .lambda head body =>
    (observeWith host present body).map fun read =>
      ⟨_, DependentPiSigma.lambda read.member, .pi head read.formation⟩
  | .apply fn arg => do
    let function ← observeWith host present fn
    let argument ← observeWith host present arg
    Observation.apply host.lexical.conversions function argument
  | .pair head tail lhs rhs => do
    let first ← observeWith host present lhs
    match CutBoundary.observeSection host.lexical.conversions head first with
    | none => none
    | some left => do
      let next ← observeWith host present rhs
      (CutBoundary.observeSection host.lexical.conversions (.pull tail left.member) next).map
        (fun right => ⟨_, pairTerm left right, .sigma head tail⟩)
  | .first term => (observeWith host present term).bind Observation.first
  | .second term => (observeWith host present term).bind Observation.second
  | .pathAbstract body =>
    (observeWith host present body).map fun read =>
      ⟨_, DependentPaths.abstract read.member, formPath read.formation (computedEndpoints read.member)⟩
  | .pathAt family lower upper body => do
    let formed ← infer host scope.dimension decls.dimensionExtension family
    let low ← observeWith host present lower
    let high ← observeWith host present upper
    let line ← observeWith host present body
    CutBoundary.observePath host.lexical formed.expected.form low high line
  | .pathApply term pos => (observeWith host present term).bind (fun read => Observation.pathApply scope read pos)
  | .glue formed base part => do
    let whole ← observeWith host present base
    let localPart ← observeWith host present part
    CutBoundary.observeGlue host.lexical formed whole localPart
  | .unglue term => (observeWith host present term).bind (Observation.unglue scope)
  | .compose family cap guards walls => do
    let ambient ← infer host scope.dimension decls.dimensionExtension family
    let lower ← observeWith host present cap
    let sides ← allTable (fun i => observeWith host present (walls i))
    CutBoundary.observeCompose host.lexical ambient lower ⟨_, guards, sides⟩) : Option (InferredMember c)).map present

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s} {host : Host}

@[simp] theorem observeWith_id (host : Host) (term : CutSource s decls) :
    observeWith host (fun read => read) term = observe host term := by
  induction term <;> simp only [observeWith, observe, Option.map_id_apply', *] <;> rfl

/-- Contextual steps preserve observations when the roots do.
The ordered Kan case preserves all observations other than the one
being replaced, and transports that observation by the same induction. -/
theorem ContextStep.observeWith_eq {rule : RootRelation}
    (present : ∀ {c : Presheaf.{0}}, InferredMember c → InferredMember c)
    (sound : ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {d : VariableDeclarations s}
      {first next : CutSource s d}, rule.moves first next → observeWith host present first = observeWith host present next)
    {first next : CutSource s decls} (step : ContextStep rule first next) :
    observeWith host present first = observeWith host present next := by
  induction step with
  | root moved => exact sound moved
  | @composeWall _ _ _ _ _ family cap guards before after index _ others ih =>
    have sameWalls : (fun i => observeWith host present (before i)) =
        (fun i => observeWith host present (after i)) := by
      funext i
      by_cases same : i = index
      · subst i
        exact ih
      · rw [others i same]
    simp only [observeWith, sameWalls]
  | _ => simp only [observeWith, *]

/-- The written observation for cut equations uses the same
sequent operations, with unital formation at every premise. -/
noncomputable def observeUnital (host : Host) (term : CutSource s decls) : Option (InferredMember c) :=
  observeWith host InferredMember.unital term

theorem observeUnital_fixed (host : Host) (term : CutSource s decls) :
    (observeUnital host term).map InferredMember.unital = observeUnital host term := by
  unfold observeUnital
  rw [observeWith.eq_def, Option.map_map]
  simp only [Function.comp_def, InferredMember.unital_idempotent]

/-- Promote the two bare cut equations to actual written roots in
this checker, retaining full normalized types and sections. -/
def unitalCutRoots : RootRelation := ⟨fun first next => UnitalCutShape first next⟩

theorem UnitalCutShape.observeUnital_eq {first next : CutSource s decls} (move : UnitalCutShape first next) :
    observeUnital host first = observeUnital host next := by
  cases move with
  | identity term =>
    change observeWith host InferredMember.unital (.cut (identityCutContext _) term) = observeUnital host term
    simp only [observeWith]
    change ((observeUnital host term).map (fun read => read.onPullback (Map.identityMap _))).map
      InferredMember.unital = observeUnital host term
    rw [Option.map_map]
    simpa only [Function.comp_def, InferredMember.unital_pull_identity] using (observeUnital_fixed host term)
  | @fuse _ first _ target decls _ geometry term =>
    simp only [observeUnital, observeWith]
    change (((observeUnital host term).map (fun read => read.onPullback first.geometry.map)).map
      InferredMember.unital |>.map (fun read => read.onPullback geometry.map) |>.map InferredMember.unital) =
      ((observeUnital host term).map (fun read => read.onPullback (geometry.map.thenMap first.geometry.map))).map
        InferredMember.unital
    cases observeUnital host term with
    | none => rfl
    | some read =>
      change some (((read.onPullback first.geometry.map).unital.onPullback geometry.map).unital) =
        some ((read.onPullback (geometry.map.thenMap first.geometry.map)).unital)
      rw [InferredMember.unital_onPullback, InferredMember.unital_pull_compose]

theorem unitalCutContext_observe_eq {first next : CutSource s decls}
    (step : ContextStep unitalCutRoots first next) :
    observeUnital host first = observeUnital host next :=
  step.observeWith_eq InferredMember.unital (fun moved => UnitalCutShape.observeUnital_eq moved)

theorem unitalCutContext_stronglyNormalizing :
    WellFounded (fun next first : CutSource s decls => ContextStep unitalCutRoots first next) :=
  ContextStep.stronglyNormalizing (fun moved => UnitalCutShape.decreases moved)

theorem unitalCutConversion_observe_eq {first next : CutSource s decls}
    (converted : ReductionPath (fun a b => ContextStep unitalCutRoots a b ∨ ContextStep unitalCutRoots b a) first next) :
    observeUnital host first = observeUnital host next := by
  induction converted with
  | refl => rfl
  | more edge _ rest =>
    exact (edge.elim unitalCutContext_observe_eq (fun reversed => (unitalCutContext_observe_eq reversed).symm)).trans rest

theorem ScriptEquivalent.observeWith_eq {first next : CutSource s decls}
    (same : ScriptEquivalent first next)
    (present : ∀ {c : Presheaf.{0}}, InferredMember c → InferredMember c) :
    observeWith host present first = observeWith host present next := by
  induction same with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right
  | cut change written geometry maps _ ih =>
    simp only [observeWith, recodeCut, ih, maps]
  | _ => simp only [observeWith, *]

noncomputable def observeUnitalClass (host : Host) : ScriptClass s decls → Option (InferredMember c) :=
  Quotient.lift (observeUnital host) (fun _ _ same => same.observeWith_eq InferredMember.unital)

theorem unitalClassStep_observe_eq {first next : ScriptClass s decls}
    (step : QuotientScriptStep unitalCutRoots first next) :
    observeUnitalClass host first = observeUnitalClass host next := by
  obtain ⟨source, target, moved, rfl, rfl⟩ := step
  exact unitalCutContext_observe_eq moved

theorem unitalClassStep_stronglyNormalizing :
    WellFounded (fun next first : ScriptClass s decls => QuotientScriptStep unitalCutRoots first next) := by
  apply Subrelation.wf _ (measure scriptClassWeight).wf
  intro next first move
  obtain ⟨source, target, moved, rfl, rfl⟩ := move
  exact moved.decreases (fun root => UnitalCutShape.decreases root)

/-- Quotient by the contextual unit and composition equations on
actual script classes. Both syntactic recoding and unital reductions
are respected by the new written observation. -/
def unitalScriptSetoid (s : Telescope c n) (decls : VariableDeclarations s) : Setoid (ScriptClass s decls) where
  r := ScriptClassConversion unitalCutRoots
  iseqv := ⟨ReductionPath.refl, fun path => by
    induction path with
    | refl term => exact .refl term
    | more edge _ tail => exact tail.trans (.single (edge.elim Or.inr Or.inl)), ReductionPath.trans⟩

abbrev UnitalScriptClass (s : Telescope c n) (decls : VariableDeclarations s) :=
  Quotient (unitalScriptSetoid s decls)

def unitalScriptClass (term : CutSource s decls) : UnitalScriptClass s decls :=
  Quotient.mk _ (scriptClass term)

theorem unitalScriptClass_eq {first next : CutSource s decls} (step : ContextStep unitalCutRoots first next) :
    unitalScriptClass first = unitalScriptClass next :=
  Quotient.sound (.single (.inl ⟨first, next, step, rfl, rfl⟩))

private theorem unitalClassConversion_observe_eq {first next : ScriptClass s decls}
    (converted : ScriptClassConversion unitalCutRoots first next) :
    observeUnitalClass host first = observeUnitalClass host next := by
  induction converted with
  | refl => rfl
  | more edge _ rest =>
    exact (edge.elim unitalClassStep_observe_eq (fun reversed => (unitalClassStep_observe_eq reversed).symm)).trans rest

noncomputable def UnitalScriptClass.observation (host : Host) : UnitalScriptClass s decls → Option (InferredMember c) :=
  Quotient.lift (observeUnitalClass host) (fun _ _ same => unitalClassConversion_observe_eq same)

@[simp] theorem observe_unitalScriptClass (host : Host) (term : CutSource s decls) :
    (unitalScriptClass term).observation host = observeUnital host term := rfl

/-- A written mixed substitution acts on unital script classes.
Its typing and source and target declarations are those of the cut. -/
def UnitalScriptClass.substitute (change : SubstitutionContext) :
    UnitalScriptClass change.source change.sourceDecls → UnitalScriptClass change.target change.targetDecls :=
  Quotient.lift (fun source => Quotient.mk _ (cutScriptClass change source)) (fun _ _ path => Quotient.sound
    (path.lift (cutScriptClass change) (fun edge => .single (edge.imp
      (QuotientScriptStep.underCut (ctx := change)) (QuotientScriptStep.underCut (ctx := change))))))

@[simp] theorem UnitalScriptClass.substitute_written (change : SubstitutionContext)
    (body : CutSource change.source change.sourceDecls) :
    substitute change (unitalScriptClass body) = unitalScriptClass (.cut change body) := rfl

theorem UnitalScriptClass.substitute_identity (value : UnitalScriptClass s decls) :
    substitute (identityCutContext decls) value = value := by
  induction value using Quotient.inductionOn with
  | _ value =>
    induction value using Quotient.inductionOn with
    | _ value => exact unitalScriptClass_eq (.root (.identity value))

theorem UnitalScriptClass.substitute_composition (first : SubstitutionContext) {written : LexicalSubstitution
    first.m first.target.dimensionCount n s.dimensionCount}
    (geometry : LexicalSubstitution.Geometry first.target s written)
    (value : UnitalScriptClass first.source first.sourceDecls) :
    substitute (first.next s decls geometry) (substitute first value) =
      substitute (first.thenDo s decls geometry) value := by
  induction value using Quotient.inductionOn with
  | _ value =>
    induction value using Quotient.inductionOn with
    | _ value => exact unitalScriptClass_eq (.root (.fuse s decls geometry value))

theorem UnitalScriptClass.substitute_observation (host : Host) (change : SubstitutionContext)
    (value : UnitalScriptClass change.source change.sourceDecls) :
    (substitute change value).observation host =
      (value.observation host).map (fun read => (read.onPullback change.geometry.map).unital) := by
  induction value using Quotient.inductionOn with
  | _ value =>
    induction value using Quotient.inductionOn with
    | _ value =>
      change observeUnital host (.cut change value) = _
      simp only [observeUnital, observeWith, Option.map_map, Function.comp_def]
      rfl

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

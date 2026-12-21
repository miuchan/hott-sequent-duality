import CubicalUnitalWrittenObservation
import CubicalLexicalDirectScriptCriticalPeaks
import CubicalLexicalDirectWallFusionConfluence

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open Lexical (SubstitutionContext)
open LexicalSubstitution (Geometry)
open SimpleFunctions (ReductionPath ReductionJoin)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s}

/-- A literal representative of a unit contraction can have arbitrary
written coordinates and factorization provided its actual map is
identity and both declared telescopes are literally the same. -/
inductive GeometricUnitalCut : {c : Presheaf.{0}} → {n : Nat} → {s : Telescope c n} →
    {decls : VariableDeclarations s} → CutSource s decls → CutSource s decls → Prop
  | erase {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s}
      {written : LexicalSubstitution n s.dimensionCount n s.dimensionCount} (geometry : Geometry s s written)
      (unit : geometry.map = Map.identityMap c) (term : CutSource s decls) :
      GeometricUnitalCut (.cut (recodeCut (identityCutContext decls) written geometry) term) term
  | fuse {first : SubstitutionContext} {new : Presheaf.{0}} (target : Telescope new count)
      (decls : VariableDeclarations target)
      {written : LexicalSubstitution first.m first.target.dimensionCount count target.dimensionCount}
      (geometry : Geometry first.target target written)
      (term : CutSource first.source first.sourceDecls) :
      GeometricUnitalCut (.cut (first.next target decls geometry) (.cut first term))
        (.cut (first.thenDo target decls geometry) term)

def geometricUnitalRoots : RootRelation := ⟨GeometricUnitalCut⟩

theorem GeometricUnitalCut.decreases {first next : CutSource s decls} (step : GeometricUnitalCut first next) :
    next.reductionWeight < first.reductionWeight := by
  cases step with
  | erase _ _ term =>
    change term.reductionWeight < term.reductionWeight + 1
    omega
  | fuse _ _ _ term =>
    change term.reductionWeight + 1 < term.reductionWeight + 1 + 1
    omega

private theorem bare_in_geometric {first next : CutSource s decls} (step : UnitalCutShape first next) :
    GeometricUnitalCut first next := by
  cases step with
  | identity term => exact .erase (Geometry.identity _) rfl term
  | fuse target decls geometry term => exact .fuse target decls geometry term

theorem geometricUnital_scriptReplay : RootScriptReplay geometricUnitalRoots := by
  intro _ _ _ _ source target representative moved scripts
  change GeometricUnitalCut source target at moved
  cases moved with
  | @erase _ _ site variables written geometry unit term =>
    let ctx := recodeCut (identityCutContext variables) written geometry
    obtain ⟨newWritten, newGeometry, child, rfl, map, body⟩ := scripts.cutShape ctx
    exact ⟨child, .erase newGeometry (map.symm.trans unit) child, body⟩
  | @fuse _ first _ target vars written geometry term =>
    obtain ⟨outerWritten, outerGeometry, child, rfl, outerMap, innerScripts⟩ :=
      scripts.cutShape (first.next target vars geometry)
    obtain ⟨innerWritten, innerGeometry, payload, rfl, innerMap, payloadEq⟩ := innerScripts.cutShape first
    let newFirst := recodeCut first innerWritten innerGeometry
    let fused := newFirst.thenDo target vars outerGeometry
    refine ⟨.cut fused payload, .fuse (first := newFirst) target vars outerGeometry payload, ?_⟩
    apply ScriptEquivalent.cut (first.thenDo target vars geometry) fused.written fused.geometry _ payloadEq
    change geometry.map.thenMap first.geometry.map = outerGeometry.map.thenMap innerGeometry.map
    exact (congrArg (fun (map : Map _ first.new) => map.thenMap first.geometry.map) outerMap).trans
      (congrArg (fun (map : Map first.new first.old) => outerGeometry.map.thenMap map) innerMap)

private theorem identicalFaces {first next : CutSource s decls} (same : ScriptEquivalent first next) :
    ScriptJoin geometricUnitalRoots first next :=
  ⟨first, next, .refl _, .refl _, same⟩

/-- A typed unit redex, allowing any written code whose interpreted
map is the identity on its unchanged telescope and declarations. -/
inductive GeometricErasure : {c : Presheaf.{0}} → {n : Nat} → {s : Telescope c n} →
    {decls : VariableDeclarations s} → CutSource s decls → CutSource s decls → Prop
  | erase {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s}
      {written : LexicalSubstitution n s.dimensionCount n s.dimensionCount} (geometry : Geometry s s written)
      (unit : geometry.map = Map.identityMap c) (term : CutSource s decls) :
      GeometricErasure (.cut (recodeCut (identityCutContext decls) written geometry) term) term

private def fuseIfStaged (term : CutSource s decls) : Option (CutSource s decls) :=
  (readStagedCuts term).map (fun staged => match staged with
  | .checked inner target variables geometry payload => .cut (inner.thenDo target variables geometry) payload)

private theorem atRootCases {first next : CutSource s decls} (step : GeometricUnitalCut first next) :
    GeometricErasure first next ∨ fuseIfStaged first = some next := by
  cases step with
  | erase geometry unit term => exact .inl (.erase geometry unit term)
  | fuse _ _ _ _ => exact .inr rfl

theorem geometricUnital_rootPeaks : ScriptRootContextPeaks geometricUnitalRoots := by
  intro _ _ _ _ source left right rooted step
  change GeometricUnitalCut source left at rooted
  cases rooted with
  | @erase _ _ site vars written geometry unit body =>
    let ctx := recodeCut (identityCutContext vars) written geometry
    rcases step.cut_view with atRoot | ⟨later, inside, rfl⟩
    · change GeometricUnitalCut (.cut ctx body) right at atRoot
      dsimp only [ctx, recodeCut, identityCutContext] at atRoot
      cases atRoot with
      | erase => exact identicalFaces (.refl _)
      | @fuse _ inner _ _ _ _ outer payload =>
        refine identicalFaces (.cut _ _ _ ?_ (.refl payload))
        exact (Map.equal_of_apply_eq fun _ => rfl).trans
          (congrArg (fun map : Map inner.new inner.new => map.thenMap inner.geometry.map) unit).symm
    · exact ScriptJoin.ofJoin ⟨later, .single inside, .single (.root (.erase geometry unit later))⟩
  | @fuse _ first _ target vars written geometry body =>
    rcases step.cut_view with atRoot | ⟨middle, inside, rfl⟩
    · change GeometricUnitalCut (.cut (first.next target vars geometry) (.cut first body)) right at atRoot
      rcases atRootCases atRoot with rivalUnit | sameFusion
      · cases first with
        | mk sourceSite middleSite instantiation initial sourceDecls middleDecls =>
          dsimp only [SubstitutionContext.next, recodeCut, identityCutContext] at rivalUnit
          cases rivalUnit with
          | erase outer unit term =>
            refine identicalFaces (.cut _ _ _ ?_ (.refl body))
            exact (congrArg (fun map => map.thenMap initial.map) unit).trans
              (Map.equal_of_apply_eq fun _ => rfl)
      · have same := Option.some.inj (sameFusion : some _ = some _)
        cases same
        exact identicalFaces (.refl _)
    · rcases inside.cut_view with atInner | ⟨later, descendant, rfl⟩
      · change GeometricUnitalCut (.cut first body) middle at atInner
        cases first with
        | mk sourceSite middleSite instantiation initial sourceDecls middleDecls =>
          cases atInner with
          | erase inner unit payload =>
            refine identicalFaces (.cut _ _ _ ?_ (.refl payload))
            exact (congrArg (fun map => geometry.map.thenMap map) unit).trans
              (Map.equal_of_apply_eq fun _ => rfl)
          | @fuse _ deepest _ middle middleDecls _ inner payload =>
            let firstTwo := deepest.thenDo middleSite middleDecls inner
            refine ⟨_, _, .single (.root (.fuse (first := deepest) target vars (inner.thenDo geometry) payload)),
              .single (.root (.fuse (first := firstTwo) target vars geometry payload)), ?_⟩
            let leftFinal := deepest.thenDo target vars (inner.thenDo geometry)
            let rightFinal := firstTwo.thenDo target vars geometry
            exact .cut leftFinal rightFinal.written rightFinal.geometry (Map.equal_of_apply_eq fun _ => rfl) (.refl payload)
      · exact ScriptJoin.ofJoin ⟨_, .single (.cut (first.thenDo target vars geometry) descendant),
          .single (.root (.fuse target vars geometry later))⟩

section DirectedReplay

variable {rule result : RootRelation} (replay : ∀ {base : Presheaf.{0}} {k : Nat}
    {site : Telescope base k} {variables : VariableDeclarations site} {before after : CutSource site variables},
    rule.moves before after → ContextSteps result before after)

include replay in
private theorem replayDirected {first next : CutSource s decls} (step : ContextStep rule first next) :
    ContextSteps result first next := by
  have lift {old new : Presheaf.{0}} {i j : Nat} {fromSite : Telescope old i} {toSite : Telescope new j}
      {fromDecls : VariableDeclarations fromSite} {toDecls : VariableDeclarations toSite}
      (plug : CutSource fromSite fromDecls → CutSource toSite toDecls)
      (respects : ∀ {a b}, ContextStep result a b → ContextStep result (plug a) (plug b))
      {left right : CutSource fromSite fromDecls} (path : ContextSteps result left right) :
      ContextSteps result (plug left) (plug right) :=
    path.lift plug (fun step => .single (respects step))
  induction step with
  | root move => exact replay move
  | ascribeBuilt type _ ih => exact lift _ (ContextStep.ascribeBuilt type) ih
  | ascribeBuiltCode code _ ih => exact lift _ (ContextStep.ascribeBuiltCode code) ih
  | cut ctx _ ih => exact lift _ (ContextStep.cut ctx) ih
  | lambda head _ ih => exact lift _ (ContextStep.lambda head) ih
  | applyFn arg _ ih => exact lift _ (ContextStep.applyFn arg) ih
  | applyArg fn _ ih => exact lift _ (ContextStep.applyArg fn) ih
  | pairLeft head tail right _ ih => exact lift _ (ContextStep.pairLeft head tail right) ih
  | pairRight head tail left _ ih => exact lift _ (ContextStep.pairRight head tail left) ih
  | first _ ih => exact lift _ ContextStep.first ih
  | second _ ih => exact lift _ ContextStep.second ih
  | pathAbstract _ ih => exact lift _ ContextStep.pathAbstract ih
  | pathLower family upper body _ ih => exact lift _ (ContextStep.pathLower family upper body) ih
  | pathUpper family lower body _ ih => exact lift _ (ContextStep.pathUpper family lower body) ih
  | pathBody family lower upper _ ih => exact lift _ (ContextStep.pathBody family lower upper) ih
  | pathApply position _ ih => exact lift _ (ContextStep.pathApply position) ih
  | glueBase formed part _ ih => exact lift _ (ContextStep.glueBase formed part) ih
  | gluePart formed base _ ih => exact lift _ (ContextStep.gluePart formed base) ih
  | unglue _ ih => exact lift _ ContextStep.unglue ih
  | composeCap family guards walls _ ih => exact lift _ (ContextStep.composeCap family guards walls) ih
  | @composeWall _ _ _ _ _ family cap guards walls after index _ others ih =>
    have path := ContextSteps.composeWall_path guards walls family cap index ih
    rw [← eq_replaceWall_of_others guards walls after index others] at path
    exact path

end DirectedReplay

private theorem replayBareRoots {first next : CutSource s decls} (move : geometricUnitalRoots.moves first next) :
    ContextSteps (withScriptChanges unitalCutRoots) first next := by
  change GeometricUnitalCut first next at move
  cases move with
  | erase geometry unit term =>
    have recoded := ScriptEquivalent.cut (identityCutContext _) _ geometry unit.symm (.refl term)
    exact .more (.root (.inr recoded.symm)) (.single (.root (.inl (.identity term))))
  | fuse target variables geometry term =>
    exact .single (.root (.inl (.fuse target variables geometry term)))

private theorem geometricToBare {first next : ScriptClass s decls}
    (edge : QuotientScriptStep geometricUnitalRoots first next) :
    ReductionPath (QuotientScriptStep unitalCutRoots) first next := by
  obtain ⟨source, target, moved, rfl, rfl⟩ := edge
  have written := replayDirected replayBareRoots moved
  have quoted := written.lift scriptClass
    (fun step => ReductionPath.single (step := QuotientScriptStep (withScriptChanges unitalCutRoots))
      ⟨_, _, step, rfl, rfl⟩)
  exact QuotientScriptStep.mapPathDroppingScripts (fun move => move) quoted

/-- On the actual script classes the representative trick changes no
directed reachability. A script change is discarded before forming
the path in the original contextual unit and fusion rules. -/
theorem unitalScriptPath_iff_geometric {first next : ScriptClass s decls} :
    ReductionPath (QuotientScriptStep unitalCutRoots) first next ↔
      ReductionPath (QuotientScriptStep geometricUnitalRoots) first next := by
  constructor
  · intro path
    exact path.lift id (fun edge => .single (edge.weakenRoots bare_in_geometric))
  · intro path
    exact path.lift id geometricToBare

private theorem geometricUnital_stronglyNormalizing :
    WellFounded (fun next first : ScriptClass s decls => QuotientScriptStep geometricUnitalRoots first next) := by
  apply Subrelation.wf _ (measure scriptClassWeight).wf
  intro next first move
  obtain ⟨source, target, step, rfl, rfl⟩ := move
  exact step.decreases GeometricUnitalCut.decreases

/-- The actual written unit/fusion relation is confluent on script
classes, at every annotated position and in dependent Kan walls. -/
theorem unitalClassStep_confluent {source first next : ScriptClass s decls}
    (left : ReductionPath (QuotientScriptStep unitalCutRoots) source first)
    (right : ReductionPath (QuotientScriptStep unitalCutRoots) source next) :
    ReductionJoin (QuotientScriptStep unitalCutRoots) first next := by
  obtain ⟨common, fromFirst, fromNext⟩ := ReductionPath.newman geometricUnital_stronglyNormalizing
    (quotientScriptLocalPeaks_of_rootPeaks geometricUnital_scriptReplay geometricUnital_rootPeaks)
    (unitalScriptPath_iff_geometric.mp left) (unitalScriptPath_iff_geometric.mp right)
  exact ⟨common, unitalScriptPath_iff_geometric.mpr fromFirst, unitalScriptPath_iff_geometric.mpr fromNext⟩

/-- Every actual script class has a unique reachable unit/fusion
terminal class. Written substitutions themselves need not be equal. -/
theorem unitalClassStep_normalForm (source : ScriptClass s decls) :
    ∃ terminal, ReductionPath (QuotientScriptStep unitalCutRoots) source terminal ∧
      (∀ after, ¬ QuotientScriptStep unitalCutRoots terminal after) ∧
      ∀ other, ReductionPath (QuotientScriptStep unitalCutRoots) source other →
        (∀ after, ¬ QuotientScriptStep unitalCutRoots other after) → other = terminal := by
  have found : ∃ terminal, ReductionPath (QuotientScriptStep unitalCutRoots) source terminal ∧
      ∀ after, ¬ QuotientScriptStep unitalCutRoots terminal after := by
    induction source using unitalClassStep_stronglyNormalizing.induction with
    | h term smaller =>
      by_cases reducible : ∃ after, QuotientScriptStep unitalCutRoots term after
      · obtain ⟨after, step⟩ := reducible
        obtain ⟨terminal, path, normal⟩ := smaller after step
        exact ⟨terminal, .more step path, normal⟩
      · exact ⟨term, .refl _, fun after step => reducible ⟨after, step⟩⟩
  obtain ⟨terminal, path, normal⟩ := found
  refine ⟨terminal, path, normal, ?_⟩
  intro other otherPath otherNormal
  obtain ⟨common, fromOther, fromTerminal⟩ := unitalClassStep_confluent otherPath path
  exact (ReductionPath.eq_of_normal otherNormal fromOther).trans
    (ReductionPath.eq_of_normal normal fromTerminal).symm

/-- The original quotient is terminal exactly when its written
representative contains no geometric unit or adjacent cuts, anywhere
a contextual step may reach. -/
theorem unitalClass_terminal_iff_noGeometricStep (source : CutSource s decls) :
    (∀ next, ¬ QuotientScriptStep unitalCutRoots (scriptClass source) next) ↔
      ∀ next, ¬ ContextStep geometricUnitalRoots source next := by
  constructor
  · intro normal next move
    have directed := geometricToBare ⟨source, next, move, rfl, rfl⟩
    have same := ReductionPath.eq_of_normal normal directed
    have sameWeight := congrArg scriptClassWeight same
    exact (Nat.ne_of_lt (move.decreases GeometricUnitalCut.decreases)) sameWeight.symm
  · intro normal next move
    obtain ⟨target, actual, _⟩ :=
      (QuotientScriptStep.atRepresentative geometricUnital_scriptReplay source next).mp
        (move.weakenRoots bare_in_geometric)
    exact normal target actual

/-- Equality in the existing contextual unit/fusion quotient is
equivalent to a common directed reduct in the original script classes. -/
theorem unitalScriptClass_eq_iff_join {first next : CutSource s decls} :
    unitalScriptClass first = unitalScriptClass next ↔
      ReductionJoin (QuotientScriptStep unitalCutRoots) (scriptClass first) (scriptClass next) := by
  have conversion_iff {left right : ScriptClass s decls} :
      ScriptClassConversion unitalCutRoots left right ↔
        ReductionJoin (QuotientScriptStep unitalCutRoots) left right := by
    constructor
    · intro conversion
      induction conversion with
      | refl term => exact ReductionJoin.refl _ term
      | more edge _ ih =>
        obtain ⟨common, fromMiddle, fromRight⟩ := ih
        rcases edge with forward | backward
        · exact ⟨common, .more forward fromMiddle, fromRight⟩
        · obtain ⟨joined, fromLeft, fromCommon⟩ := unitalClassStep_confluent (.single backward) fromMiddle
          exact ⟨joined, fromLeft, fromRight.trans fromCommon⟩
    · rintro ⟨common, fromLeft, fromRight⟩
      have forward : ScriptClassConversion unitalCutRoots left common :=
        fromLeft.lift id (fun edge => .single (.inl edge))
      have reverse {a b : ScriptClass s decls}
          (path : ReductionPath (QuotientScriptStep unitalCutRoots) a b) :
          ScriptClassConversion unitalCutRoots b a := by
        induction path with
        | refl term => exact .refl term
        | more edge _ tail => exact tail.trans (.single (.inr edge))
      exact forward.trans (reverse fromRight)
  exact ⟨fun same => conversion_iff.mp (Quotient.exact (s := unitalScriptSetoid s decls) same),
    fun joined => Quotient.sound (s := unitalScriptSetoid s decls) (conversion_iff.mpr joined)⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

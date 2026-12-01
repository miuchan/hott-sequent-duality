import CubicalLexicalDirectPrincipalPeaks
import CubicalLexicalDirectCutFrames
import CubicalRussellIsoPathReindex

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open CutBoundary (PrincipalComputation)
open FormationCompiler (Derivation)
open Lexical (SubstitutionContext)
open ScheduledRussellProducts (Small)

/-- The direct conversion starts from the literal composite pull,
then uses the original conversion after restoring the nested index. -/
def fusedCutConversion {old middle new : Presheaf.{0}} {type : Small old} {chosen : Small new}
    (outer : Map middle old) (inner : Map new middle)
    (staged : FibrantIso ((type.reindex outer).reindex inner) chosen) :
    FibrantIso (type.reindex (inner.thenMap outer)) chosen :=
  (CutFreeJudgement.reverseIso (source := type) (change := inner.thenMap outer)
    (flattenPullback type outer inner).identityIso).thenIso staged

theorem fusedCutConversion_member {old middle new : Presheaf.{0}} {type : Small old} {chosen : Small new}
    (outer : Map middle old) (inner : Map new middle) (member : Section type)
    (staged : FibrantIso ((type.reindex outer).reindex inner) chosen) :
    convert (fusedCutConversion outer inner staged) (member.pull (inner.thenMap outer)) =
      convert staged ((member.pull outer).pull inner) := by
  let collapse := (flattenPullback type outer inner).identityIso
  let nested := (member.pull outer).pull inner
  let direct := member.pull (inner.thenMap outer)
  apply section_eq_of_member
  apply Map.equal_of_apply_eq
  intro d site
  have actual : collapse.forward.value.apply (nested.member.apply site) = direct.member.apply site :=
    congrArg (fun value : Section (type.reindex (inner.thenMap outer)) => value.member.apply site)
      (flattenPullback_member member outer inner)
  change staged.forward.value.apply (collapse.backward.value.apply (direct.member.apply site)) =
    staged.forward.value.apply (nested.member.apply site)
  exact congrArg staged.forward.value.apply
    ((congrArg collapse.backward.value.apply actual.symm).trans (collapse.backward_forward (nested.member.apply site)))

section Fusion

variable {first : SubstitutionContext} {last : Presheaf.{0}}
variable (target : Telescope last count) (decls : VariableDeclarations target)
variable {replacement : LexicalSubstitution first.m first.target.dimensionCount count target.dimensionCount}
variable (geometry : LexicalSubstitution.Geometry first.target target replacement)

def stagedCuts (body : CutSource first.source first.sourceDecls) : CutSource target decls :=
  .cut (first.next target decls geometry) (.cut first body)

def fusedCut (body : CutSource first.source first.sourceDecls) : CutSource target decls :=
  .cut (first.thenDo target decls geometry) body

/-- Both registry queries are taken at their literal formation trees.
In the direct query the offered map must be the canonical transport
followed by the actual staged conversion. -/
structure CutFusionPremises (host : Host) (body : CutSource first.source first.sourceDecls)
    (goal : ExpectedType last) where
  initial : SurfaceReading first.source
  checked : Derives host body initial
  stagedIso : FibrantIso ((initial.type.reindex first.geometry.map).reindex geometry.map) goal.type
  stagedOffered : host.lexical.conversions.query
    (.pull (.pull initial.formation first.geometry.map) geometry.map) goal.form = some stagedIso
  fusedOffered : host.lexical.conversions.query
    (.pull initial.formation (geometry.map.thenMap first.geometry.map)) goal.form =
      some (fusedCutConversion first.geometry.map geometry.map stagedIso)

variable {target decls geometry} {host : Host} {body : CutSource first.source first.sourceDecls} {goal : ExpectedType last}
variable (premises : CutFusionPremises target geometry host body goal)

def CutFusionPremises.stagedRead : SurfaceReading target :=
  (premises.initial.pull first.target first.geometry.map).pull target geometry.map

def CutFusionPremises.fusedRead : SurfaceReading target :=
  premises.initial.pull target (geometry.map.thenMap first.geometry.map)

theorem CutFusionPremises.stagedAt :
    Derives host (stagedCuts target decls geometry body) premises.stagedRead :=
  .cut (.cut premises.checked)

theorem CutFusionPremises.fusedAt :
    Derives host (fusedCut target decls geometry body) premises.fusedRead :=
  .cut premises.checked

def CutFusionPremises.stagedChecked : SurfaceAt target goal.form :=
  ⟨_, .convert goal.form premises.stagedIso premises.stagedRead.term, rfl⟩

def CutFusionPremises.fusedChecked : SurfaceAt target goal.form :=
  ⟨_, .convert goal.form (fusedCutConversion first.geometry.map geometry.map premises.stagedIso)
    premises.fusedRead.term, rfl⟩

theorem CutFusionPremises.stagedChosen :
    premises.stagedRead.coerce host.lexical.conversions goal.form = some premises.stagedChecked := by
  apply (premises.stagedRead.coerce_exact host.lexical.conversions goal.form premises.stagedChecked).mpr
  refine ⟨premises.stagedIso, ?_, rfl⟩
  have form : premises.stagedRead.formation = .pull (.pull premises.initial.formation first.geometry.map) geometry.map :=
    (ParameterDecorated.pull_formation (premises.initial.pull first.target first.geometry.map).term target geometry.map).trans
      (congrArg (fun form => Derivation.pull form geometry.map)
        (ParameterDecorated.pull_formation premises.initial.term first.target first.geometry.map))
  rw [form]
  exact premises.stagedOffered

theorem CutFusionPremises.fusedChosen :
    premises.fusedRead.coerce host.lexical.conversions goal.form = some premises.fusedChecked := by
  apply (premises.fusedRead.coerce_exact host.lexical.conversions goal.form premises.fusedChecked).mpr
  refine ⟨fusedCutConversion first.geometry.map geometry.map premises.stagedIso, ?_, rfl⟩
  have form : premises.fusedRead.formation = .pull premises.initial.formation (geometry.map.thenMap first.geometry.map) :=
    ParameterDecorated.pull_formation premises.initial.term target (geometry.map.thenMap first.geometry.map)
  rw [form]
  exact premises.fusedOffered

theorem CutFusionPremises.unascribedReadings_differ :
    premises.stagedRead.inferredMember ≠ premises.fusedRead.inferredMember := by
  have staged := (premises.initial.pull first.target first.geometry.map).pull_reading target geometry.map
  have fused := premises.initial.pull_reading target (geometry.map.thenMap first.geometry.map)
  change (premises.initial.pull first.target first.geometry.map |>.pull target geometry.map).inferredMember ≠ _
  rw [staged]
  change _ ≠ (premises.initial.pull target (geometry.map.thenMap first.geometry.map)).inferredMember
  rw [fused]
  have form := (ParameterDecorated.pull_formation premises.initial.term first.target first.geometry.map)
  exact fun same => nestedCutReading_ne premises.initial.formation premises.initial.member first.geometry.map geometry.map
    ((congrArg (fun form => InferredMember.mk _ ((premises.initial.member.pull first.geometry.map).pull geometry.map)
      (.pull form geometry.map)) form).symm.trans same)

theorem CutFusionPremises.checkedMembers :
    premises.stagedChecked.member = premises.fusedChecked.member :=
  (fusedCutConversion_member first.geometry.map geometry.map premises.initial.member premises.stagedIso).symm

/-- Two successive cuts fuse under the same actual type ascription.
Both derivations are accepted and give the same member and formation. -/
def CutFusionPremises.typeAscription {written : Expr .formation count target.dimensionCount}
    {metadata : Option (ExpectedType.StandardPathHead goal)} (formed : Forms host target decls written ⟨goal, metadata⟩) :
    PrincipalComputation host (.ascribeBuilt written (stagedCuts target decls geometry body))
      (.ascribeBuilt written (fusedCut target decls geometry body)) :=
  ⟨.ofDecorated premises.stagedChecked.term, .ofDecorated premises.fusedChecked.term,
    .ascribeBuilt formed premises.stagedAt premises.stagedChosen, .ascribeBuilt formed premises.fusedAt premises.fusedChosen,
    (SurfaceAt.literalReading premises.stagedChecked).trans
      ((congrArg (fun member => InferredMember.mk goal.type member goal.form) premises.checkedMembers).trans
        (SurfaceAt.literalReading premises.fusedChecked).symm)⟩

/-- Fusion under a code ascription checks the same actual formed
presentation. Decoding takes both members to the same literal
universe-term formation. -/
def CutFusionPremises.codeAscription {written : Expr .code count target.dimensionCount} {read : Reading last}
    (premises : CutFusionPremises target geometry host body read.formed.expected)
    (formed : Forms host target decls written read) :
    PrincipalComputation host (.ascribeBuiltCode written (stagedCuts target decls geometry body))
      (.ascribeBuiltCode written (fusedCut target decls geometry body)) := by
  let before := read.atDecodedFormation premises.stagedChecked
  let after := read.atDecodedFormation premises.fusedChecked
  have together : before.member = after.member := by
    change (read.atDecodedFormation premises.stagedChecked).member = (read.atDecodedFormation premises.fusedChecked).member
    rw [read.atDecodedFormation_member, read.atDecodedFormation_member, premises.checkedMembers]
  exact ⟨.ofDecorated before.term, .ofDecorated after.term,
    .ascribeBuiltCode formed premises.stagedAt premises.stagedChosen, .ascribeBuiltCode formed premises.fusedAt premises.fusedChosen,
    (SurfaceAt.literalReading before).trans
      ((congrArg (fun member => InferredMember.mk read.asType.type member read.asType.form) together).trans
        (SurfaceAt.literalReading after).symm)⟩

end Fusion

/-- Actual administrative roots for the two explicit ascriptions.
Each rule removes one cut and keeps the final written goal. -/
inductive CutFusionRoot (host : Host) : {context : Presheaf.{0}} → {count : Nat} →
    {scope : Telescope context count} → {decls : VariableDeclarations scope} →
    CutSource scope decls → CutSource scope decls → Prop
  | type {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
      {first : SubstitutionContext} {replacement : LexicalSubstitution first.m first.target.dimensionCount count scope.dimensionCount}
      {geometry : LexicalSubstitution.Geometry first.target scope replacement}
      {body : CutSource first.source first.sourceDecls} {goal : ExpectedType context}
      {written : Expr .formation count scope.dimensionCount} {metadata : Option (ExpectedType.StandardPathHead goal)}
      (premises : CutFusionPremises scope geometry host body goal)
      (formed : Forms host scope decls written ⟨goal, metadata⟩) :
      CutFusionRoot host (.ascribeBuilt written (stagedCuts scope decls geometry body))
        (.ascribeBuilt written (fusedCut scope decls geometry body))
  | code {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
      {first : SubstitutionContext} {replacement : LexicalSubstitution first.m first.target.dimensionCount count scope.dimensionCount}
      {geometry : LexicalSubstitution.Geometry first.target scope replacement}
      {body : CutSource first.source first.sourceDecls} {read : Reading context}
      {written : Expr .code count scope.dimensionCount}
      (premises : CutFusionPremises scope geometry host body read.formed.expected)
      (formed : Forms host scope decls written read) :
      CutFusionRoot host (.ascribeBuiltCode written (stagedCuts scope decls geometry body))
        (.ascribeBuiltCode written (fusedCut scope decls geometry body))

theorem CutFusionRoot.exact {host : Host} {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {before after : CutSource scope decls}
    (step : CutFusionRoot host before after) : Nonempty (PrincipalComputation host before after) := by
  cases step with
  | type premises formed => exact ⟨premises.typeAscription formed⟩
  | code premises formed => exact ⟨premises.codeAscription formed⟩

theorem CutFusionRoot.decreases {host : Host} {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {before after : CutSource scope decls}
    (step : CutFusionRoot host before after) : after.reductionWeight < before.reductionWeight := by
  cases step <;> simp only [stagedCuts, fusedCut, reductionWeight] <;> exact Nat.lt_succ_self _

def principalWithCutFusion (host : Host) : RootRelation :=
  ⟨fun before after => PrincipalRoot host before after ∨ CutFusionRoot host before after⟩

theorem principalWithCutFusion_sound (host : Host) : RootSound (principalWithCutFusion host) host := by
  intro _ _ _ _ _ _ step
  rcases step with principal | fuse
  · exact principalRules_sound host principal
  · obtain ⟨calculation⟩ := fuse.exact
    exact .principal calculation

theorem principalWithCutFusion_decrease (host : Host) : RootDecreasing (principalWithCutFusion host) := by
  intro _ _ _ _ _ _ step
  rcases step with principal | fuse
  · exact principalRules_decrease host principal
  · exact fuse.decreases

theorem principalWithCutFusion_stronglyNormalizing (host : Host)
    {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope} :
    WellFounded (fun after before : CutSource scope decls => ContextStep (principalWithCutFusion host) before after) :=
  ContextStep.stronglyNormalizing (principalWithCutFusion_decrease host)

namespace FusionExample

open PresheafNat (terminal fibrantNat)
open Russell.UATransport (intervalEndpoint)

private abbrev scope := Telescope.empty terminal
private abbrev localScope := scope.dimension
private abbrev openScope := localScope.dimension
private abbrev finalDecls := VariableDeclarations.default scope
private def outerGeometry := LexicalSubstitution.Geometry.singleDimension localScope .bottom
private def innerGeometry := LexicalSubstitution.Geometry.singleDimension scope .top

private def outer : SubstitutionContext :=
  ⟨openScope, localScope, .singleDimension .bottom, outerGeometry, .default openScope, .default localScope⟩

private def natAt (context : Presheaf.{0}) : Small context :=
  fibrantNat.reindex ⟨fun _ => (), fun _ _ => rfl⟩

private def literal (scope : Telescope context count) : SurfaceReading scope :=
  let member : Section (natAt context) := ⟨⟨fun site => ⟨site, (7 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
  .ofDecorated (.given (.given (natAt context)) member)

private abbrev input := literal openScope
private abbrev f := outer.geometry.map
private abbrev g := innerGeometry.map

private def stagedExpected : ExpectedType terminal :=
  ⟨_, .pull (.pull input.formation f) g⟩

private def fusedExpected : ExpectedType terminal :=
  ⟨_, .pull input.formation (g.thenMap f)⟩

private def stagedIso : FibrantIso stagedExpected.type fusedExpected.type :=
  (flattenPullback input.type f g).identityIso

private def fusedIso : FibrantIso fusedExpected.type fusedExpected.type :=
  fusedCutConversion f g stagedIso

private def hasTwoPulls {context : Presheaf.{0}} {type : Small context}
    (form : Derivation context type) : Bool :=
  match form with
  | .pull (.pull _ _) _ => true
  | _ => false

private theorem expectedDifferent : fusedExpected ≠ stagedExpected := fun same =>
  Bool.noConfusion (congrArg (fun read : ExpectedType terminal => hasTwoPulls read.form) same)

private def retypeIso {first next old new : ExpectedType terminal}
    (source : first = old) (target : next = new) (iso : FibrantIso old.type new.type) :
    FibrantIso first.type next.type := by
  subst old
  subst new
  exact iso

private noncomputable def localOffers (first next : ExpectedType terminal) : Option (FibrantIso first.type next.type) := by
  classical
  exact if goal : next = fusedExpected then
    if staged : first = stagedExpected then some (retypeIso staged goal stagedIso)
    else if fused : first = fusedExpected then some (retypeIso fused goal fusedIso) else none
  else none

private noncomputable def conversions : Conversions where
  query {context} {_} {_} first next := by
    classical
    by_cases terminalAt : context = terminal
    · subst context
      exact localOffers ⟨_, first⟩ ⟨_, next⟩
    · exact none

private noncomputable def namedType (context : Presheaf.{0}) : Option (ExpectedType context) := by
  classical
  by_cases terminalAt : context = terminal
  · subst context
    exact some fusedExpected
  · exact none

private noncomputable def host : Host where
  lexical :=
    { conversions := conversions
      typeName {context} {_} _ _ := namedType context
      termName site _ := some (literal site)
      pathHead _ := none
      pathBoundary _ := none
      glueBoundary _ := none
      kanBoundary _ _ := none }
  name _ _ := none
  meaning _ _ _ := none
  extension := fun {_context} {_count} _ {_part} {_base} _ _ => none

private def body : CutSource outer.source outer.sourceDecls := .name 7
private def written : Expr .formation 0 scope.dimensionCount := .name 0

private noncomputable def offered : CutFusionPremises scope innerGeometry host body fusedExpected := by
  refine ⟨input, .name rfl, stagedIso, ?_, ?_⟩
  · change conversions.query stagedExpected.form fusedExpected.form = some stagedIso
    classical
    simp [conversions, localOffers, retypeIso]
  · change conversions.query fusedExpected.form fusedExpected.form = some fusedIso
    classical
    have different : (⟨fusedExpected.type, fusedExpected.form⟩ : ExpectedType terminal) ≠ stagedExpected :=
      expectedDifferent
    simp [conversions, localOffers, different, retypeIso]

private theorem formed : Forms host scope finalDecls written ⟨fusedExpected, none⟩ := by
  apply Forms.typeName
  change namedType terminal = some fusedExpected
  classical
  simp [namedType]

private noncomputable def checked := offered.typeAscription formed

/-- Two explicit interval cuts first assign zero to the newest
dimension and then one to the remaining dimension. Both actual
compiled ascriptions read the numeral seven at the stipulated
single-pull formation, even though their child readings differ. -/
theorem offeredFusion_compiles :
    (outer.thenDo scope finalDecls innerGeometry).geometry.map.apply (d := 0) () =
      (((), intervalEndpoint true), intervalEndpoint false) ∧
    offered.stagedRead.inferredMember ≠ offered.fusedRead.inferredMember ∧
    CutFusionRoot host (.ascribeBuilt written (stagedCuts scope finalDecls innerGeometry body))
      (.ascribeBuilt written (fusedCut scope finalDecls innerGeometry body)) ∧
    ∃ staged fused : ParameterSurface scope,
      compile host (.ascribeBuilt written (stagedCuts scope finalDecls innerGeometry body)) = some staged ∧
      compile host (.ascribeBuilt written (fusedCut scope finalDecls innerGeometry body)) = some fused ∧
      (∀ receiver, staged.infer receiver = some checked.after.inferredMember ∧
        fused.infer receiver = some checked.after.inferredMember) ∧
      (checked.after.member.member.apply (d := 0) ()).2 = (7 : Nat) := by
  obtain ⟨staged, fused, sourceAt, targetAt, _, _, reads, _, _⟩ := checked.compiles
  refine ⟨rfl, offered.unascribedReadings_differ, .type offered formed, staged, fused, sourceAt, targetAt, reads, ?_⟩
  have member : checked.after.member = input.member.pull (g.thenMap f) := by
    change offered.fusedChecked.member = input.member.pull (g.thenMap f)
    exact offered.checkedMembers.symm.trans (flattenPullback_member input.member f g)
  rw [member]
  rfl

end FusionExample

def PassiveSpine.cutCount : PassiveSpine → Nat
  | .name => 0
  | .cut child => child.cutCount + 1
  | .ascribe child | .ascribeCode child => child.cutCount

private theorem CutFusionRoot.requiresTwoCuts {host : Host} {context : Presheaf.{0}}
    {scope : Telescope context count} {decls : VariableDeclarations scope}
    {first next : CutSource scope decls} (step : CutFusionRoot host first next)
    {shape : PassiveSpine} (observed : first.passiveSpine = some shape) : 2 ≤ shape.cutCount := by
  cases step
  all_goals
    simp only [stagedCuts, passiveSpine] at observed
    obtain ⟨twice, twiceAt, rfl⟩ := Option.map_eq_some_iff.mp observed
    obtain ⟨once, onceAt, rfl⟩ := Option.map_eq_some_iff.mp twiceAt
    obtain ⟨body, _, rfl⟩ := Option.map_eq_some_iff.mp onceAt
    simp only [PassiveSpine.cutCount]
    omega

/-- On a passive spine, a compatible step needs enough written cuts
to contain the consecutive two-cut source of a fusion root. -/
theorem ContextStep.passive_requiresTwoCuts {host : Host} {context : Presheaf.{0}}
    {scope : Telescope context count} {decls : VariableDeclarations scope}
    {first next : CutSource scope decls} (step : ContextStep (principalWithCutFusion host) first next)
    {shape : PassiveSpine} (observed : first.passiveSpine = some shape) : 2 ≤ shape.cutCount := by
  induction step generalizing shape with
  | root move =>
    rcases move with principal | fusion
    · have impossible := (PrincipalStep.passiveSpine_none (.root principal)).symm.trans observed
      cases impossible
    · exact fusion.requiresTwoCuts observed
  | cut _ _ ih =>
    obtain ⟨child, shown, rfl⟩ := Option.map_eq_some_iff.mp observed
    exact Nat.le_trans (ih shown) (Nat.le_add_right _ _)
  | ascribeBuilt _ _ ih =>
    obtain ⟨child, shown, rfl⟩ := Option.map_eq_some_iff.mp observed
    exact ih (shape := child) shown
  | ascribeBuiltCode _ _ ih =>
    obtain ⟨child, shown, rfl⟩ := Option.map_eq_some_iff.mp observed
    exact ih (shape := child) shown
  | _ => cases observed

theorem PrincipalStep.toCutFusion {host : Host} {context : Presheaf.{0}}
    {scope : Telescope context count} {decls : VariableDeclarations scope}
    {first next : CutSource scope decls} (step : PrincipalStep host first next) :
    ContextStep (principalWithCutFusion host) first next := by
  induction step with
  | root move => exact .root (.inl move)
  | ascribeBuilt type _ ih => exact .ascribeBuilt type ih
  | ascribeBuiltCode code _ ih => exact .ascribeBuiltCode code ih
  | cut ctx _ ih => exact .cut ctx ih
  | lambda head _ ih => exact .lambda head ih
  | applyFn arg _ ih => exact .applyFn arg ih
  | applyArg fn _ ih => exact .applyArg fn ih
  | pairLeft head tail right _ ih => exact .pairLeft head tail right ih
  | pairRight head tail left _ ih => exact .pairRight head tail left ih
  | first _ ih => exact .first ih
  | second _ ih => exact .second ih
  | pathAbstract _ ih => exact .pathAbstract ih
  | pathLower family upper body _ ih => exact .pathLower family upper body ih
  | pathUpper family lower body _ ih => exact .pathUpper family lower body ih
  | pathBody family lower upper _ ih => exact .pathBody family lower upper ih
  | pathApply position _ ih => exact .pathApply position ih
  | glueBase formed part _ ih => exact .glueBase formed part ih
  | gluePart formed base _ ih => exact .gluePart formed base ih
  | unglue _ ih => exact .unglue ih
  | composeCap family guards walls _ ih => exact .composeCap family guards walls ih
  | composeWall family cap guards index _ others ih => exact .composeWall family cap guards index ih others

theorem cutFusionNormal_of_shortSpine {host : Host} {context : Presheaf.{0}}
    {scope : Telescope context count} {decls : VariableDeclarations scope}
    {written : CutSource scope decls} {shape : PassiveSpine} (observed : written.passiveSpine = some shape)
    (short : shape.cutCount < 2) :
    ∀ next, ¬ ContextStep (principalWithCutFusion host) written next :=
  fun _ step => (Nat.not_le_of_gt short) (step.passive_requiresTwoCuts observed)

private theorem no_join_of_normal {host : Host} {context : Presheaf.{0}}
    {scope : Telescope context count} {decls : VariableDeclarations scope} {first next : CutSource scope decls}
    (firstNormal : ∀ last, ¬ ContextStep (principalWithCutFusion host) first last)
    (nextNormal : ∀ last, ¬ ContextStep (principalWithCutFusion host) next last)
    (different : first ≠ next) :
    ¬ ∃ last, ContextSteps (principalWithCutFusion host) first last ∧ ContextSteps (principalWithCutFusion host) next last := by
  rintro ⟨last, fromFirst, fromNext⟩
  cases fromFirst with
  | more step _ => exact firstNormal _ step
  | refl =>
    cases fromNext with
    | more step _ => exact nextNormal _ step
    | refl => exact different rfl

/-- The actual declared Path fork remains a pair of distinct normal
forms with the same checked reading after adding cut fusion. -/
theorem exists_declared_path_cutFusion_peak :
    ∃ (host : Host) (decls : VariableDeclarations (Telescope.empty PresheafNat.terminal))
      (source first next : CutSource (Telescope.empty PresheafNat.terminal) decls),
      ContextStep (principalWithCutFusion host) source first ∧
      ContextStep (principalWithCutFusion host) source next ∧
      (∀ last, ¬ ContextStep (principalWithCutFusion host) first last) ∧
      (∀ last, ¬ ContextStep (principalWithCutFusion host) next last) ∧
      observe host first = observe host next ∧
      ¬ ∃ last, ContextSteps (principalWithCutFusion host) first last ∧ ContextSteps (principalWithCutFusion host) next last := by
  obtain ⟨host, decls, source, first, next, beta, endpoint, betaShape, endpointShape, observed⟩ :=
    PrincipalPathPeakExample.exists_declared_path_spine_peak
  have betaNormal := cutFusionNormal_of_shortSpine (host := host) betaShape (by decide)
  have endpointNormal := cutFusionNormal_of_shortSpine (host := host) endpointShape (by decide)
  have different : first ≠ next := by
    intro same
    rw [same, endpointShape] at betaShape
    cases betaShape
  exact ⟨host, decls, source, first, next, beta.toCutFusion, endpoint.toCutFusion,
    betaNormal, endpointNormal, observed, no_join_of_normal betaNormal endpointNormal different⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

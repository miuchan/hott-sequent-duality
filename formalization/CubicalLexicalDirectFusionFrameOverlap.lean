import CubicalLexicalDirectFusionPeaks

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open CutBoundary (PrincipalComputation)
open SimpleFunctions (ReductionJoin)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {host : Host}

private theorem IdentityFusionRoot.sameWeight {source target : CutSource scope decls}
    (bridge : IdentityFusionRoot host source target) : source.reductionWeight = target.reductionWeight := by
  cases bridge with
  | bridge erase fused =>
    cases erase
    cases fused
    rfl

/-- An ascribed fusion and the identity bridge at precisely its
staged-cut child determine the two actual branches. This rule
contracts the left-over annotation from that checked peak. -/
inductive FusionFrameRepairRoot (host : Host) : {context : Presheaf.{0}} → {count : Nat} →
    {scope : Telescope context count} → {decls : VariableDeclarations scope} →
    CutSource scope decls → CutSource scope decls → Prop
  | type {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count} {decls : VariableDeclarations scope}
      {written : Expr .formation count scope.dimensionCount} {staged bridged fused : CutSource scope decls} :
      CutFusionRoot host (.ascribeBuilt written staged) fused → IdentityFusionRoot host staged bridged →
      FusionFrameRepairRoot host (.ascribeBuilt written bridged) fused
  | code {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count} {decls : VariableDeclarations scope}
      {written : Expr .code count scope.dimensionCount} {staged bridged fused : CutSource scope decls} :
      CutFusionRoot host (.ascribeBuiltCode written staged) fused → IdentityFusionRoot host staged bridged →
      FusionFrameRepairRoot host (.ascribeBuiltCode written bridged) fused

theorem FusionFrameRepairRoot.checked {before after : CutSource scope decls}
    (repair : FusionFrameRepairRoot host before after) : Nonempty (PrincipalComputation host before after) := by
  have assemble {source left right : CutSource scope decls}
      (fusion : CutFusionRoot host source right) (child : ContextualEquality host source left) :
      Nonempty (PrincipalComputation host left right) := by
    obtain ⟨accepted⟩ := fusion.exact
    obtain ⟨moved, checked, reads⟩ := child.transport accepted.sourceAt
    exact ⟨⟨moved, accepted.after, checked, accepted.targetAt, reads.symm.trans accepted.reads⟩⟩
  cases repair with
  | type fusion bridge =>
    obtain ⟨checked⟩ := bridge.exact
    exact assemble fusion (.ascribeBuilt _ (.principal checked))
  | code fusion bridge =>
    obtain ⟨checked⟩ := bridge.exact
    exact assemble fusion (.ascribeBuiltCode _ (.principal checked))

theorem FusionFrameRepairRoot.decreases {before after : CutSource scope decls}
    (repair : FusionFrameRepairRoot host before after) : after.reductionWeight < before.reductionWeight := by
  cases repair with
  | type fusion bridge | code fusion bridge =>
    have smaller := fusion.decreases
    simp only [reductionWeight] at smaller ⊢
    rwa [← bridge.sameWeight]

/-- This checked directed extension solves the outer staged-frame
peak for both type and code ascriptions. -/
theorem FusionFrameRepairRoot.join {rule : RootRelation} {before after : CutSource scope decls}
    (repair : FusionFrameRepairRoot host before after)
    (includeRepair : FusionFrameRepairRoot host before after → rule.moves before after) :
    ReductionJoin (ContextStep rule) after before :=
  ⟨after, .refl _, .single (.root (includeRepair repair))⟩

/-- A source representative may re-encode the cut scripts of the
checked right branch. The repair still targets the exact checked
fused branch from the original peak. -/
def scriptFusionFrameRepairRules (host : Host) : RootRelation :=
  ⟨fun representative target =>
    ∃ original, FusionFrameRepairRoot host original target ∧ ScriptEquivalent original representative⟩

theorem scriptFusionFrameRepair_sound (host : Host) : RootSound (scriptFusionFrameRepairRules host) host := by
  rintro _ _ _ _ _ _ ⟨_, repair, scripts⟩
  obtain ⟨checked⟩ := repair.checked
  exact .principal ⟨checked.before, checked.after, scripts.recheck checked.sourceAt, checked.targetAt, checked.reads⟩

theorem scriptFusionFrameRepair_decreases (host : Host) : RootDecreasing (scriptFusionFrameRepairRules host) := by
  rintro _ _ _ _ _ _ ⟨_, repair, scripts⟩
  exact Nat.lt_of_lt_of_le repair.decreases (Nat.le_of_eq scripts.weight_eq)

theorem scriptFusionFrameRepair_scriptReplay (host : Host) : RootScriptReplay (scriptFusionFrameRepairRules host) := by
  rintro _ _ _ _ _ target _ ⟨original, checked, scripts⟩ recoded
  exact ⟨target, ⟨original, checked, scripts.trans recoded⟩, .refl _⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.FusionFrameExample

open FormationCompiler (Derivation)
open Lexical (SubstitutionContext)
open LexicalSubstitution (Geometry)
open PresheafNat (terminal fibrantNat)
open ScheduledRussellProducts (Small)

private abbrev site := Telescope.empty terminal
private abbrev declarations := VariableDeclarations.default site
private def second := Geometry.identity site
private def first : SubstitutionContext :=
  ⟨site, site, .identity, Geometry.identity site, declarations, declarations⟩

private def natAt (context : Presheaf.{0}) : Small context :=
  fibrantNat.reindex ⟨fun _ => (), fun _ _ => rfl⟩

private def numeral (scope : Telescope context count) : SurfaceReading scope :=
  let member : Section (natAt context) :=
    ⟨⟨fun point => ⟨point, (7 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
  .ofDecorated (.given (.given (natAt context)) member)

private abbrev input := numeral site
private abbrev f := first.geometry.map
private abbrev g := second.map
private def stagedGoal : ExpectedType terminal :=
  ⟨_, .pull (.pull input.formation f) g⟩
private def directGoal : ExpectedType terminal :=
  ⟨_, .pull input.formation (g.thenMap f)⟩
private def finalGoal : ExpectedType terminal :=
  ⟨directGoal.type, .given directGoal.type⟩

private def collapse : FibrantIso stagedGoal.type finalGoal.type :=
  (flattenPullback input.type f g).identityIso

private def requests : Bool × Bool → ConversionRequirement
  | (true, true) => ⟨⟨terminal, _, _, stagedGoal.form, finalGoal.form⟩, collapse⟩
  | (false, true) => ⟨⟨terminal, _, _, directGoal.form, finalGoal.form⟩, fusedCutConversion f g collapse⟩
  | (true, false) => ⟨⟨terminal, _, _, stagedGoal.form, stagedGoal.form⟩, FibrantIso.identity stagedGoal.type⟩
  | (false, false) =>
    ⟨⟨terminal, _, _, directGoal.form, stagedGoal.form⟩, fusedCutConversion f g (FibrantIso.identity stagedGoal.type)⟩

private def nestedPull : {context : Presheaf.{0}} → {type : Small context} → Derivation context type → Bool
  | _, _, .pull (.pull _ _) _ => true
  | _, _, _ => false

private def isGiven : {context : Presheaf.{0}} → {type : Small context} → Derivation context type → Bool
  | _, _, .given _ => true
  | _, _, _ => false

private def keyShape (key : ConversionKey) : Bool × Bool :=
  (nestedPull key.source, isGiven key.target)

private theorem keyShape_exact (index : Bool × Bool) : keyShape (requests index).key = index := by
  rcases index with ⟨left, right⟩
  cases left <;> cases right <;> rfl

private theorem coherent : ConversionRequirement.Coherent requests := by
  intro first next same
  have equal : first = next := (keyShape_exact first).symm.trans ((congrArg keyShape same).trans (keyShape_exact next))
  subst next
  rfl

private def noFallback : Conversions := ⟨fun _ _ => none⟩
private noncomputable def conversions : Conversions := ConversionRequirement.install requests noFallback

private noncomputable def typeName {context : Presheaf.{0}} {count : Nat} (_ : Telescope context count)
    (label : Nat) : Option (ExpectedType context) := by
  classical
  exact if whereRead : context = terminal then
    match label with
    | 0 => some (whereRead.symm ▸ finalGoal)
    | 1 => some (whereRead.symm ▸ stagedGoal)
    | _ => none
  else none

private noncomputable def fixture : Host where
  lexical :=
    { conversions := conversions
      typeName := typeName
      termName scope _ := some (numeral scope)
      pathHead _ := none
      pathBoundary _ := none
      glueBoundary _ := none
      kanBoundary _ _ := none }
  name _ _ := none
  meaning _ _ _ := none
  extension := fun {_} {_} _ {_} {_} _ _ => none

private abbrev body : CutSource site declarations := .name 7
private abbrev staged := stagedCuts site declarations second (first := first) body
private abbrev direct := fusedCut site declarations second (first := first) body
private abbrev typeA : Expr .formation 0 site.dimensionCount := .name 0
private abbrev typeB : Expr .formation 0 site.dimensionCount := .name 1
private abbrev source := CutSource.ascribeBuilt typeA staged
private abbrev left := CutSource.ascribeBuilt typeA direct
private abbrev bareBridgeTarget := CutSource.ascribeBuilt typeB direct
private abbrev right := CutSource.ascribeBuilt typeA bareBridgeTarget

private theorem goalA : Forms fixture site declarations typeA ⟨finalGoal, none⟩ :=
  .typeName (by classical simp [fixture, typeName])

private theorem goalB : Forms fixture site declarations typeB ⟨stagedGoal, none⟩ :=
  .typeName (by classical simp [fixture, typeName])

private noncomputable def outerPremises : CutFusionPremises site (first := first) second fixture body finalGoal :=
  ⟨input, .name rfl, collapse,
    ConversionRequirement.install_satisfies requests noFallback coherent (true, true),
    ConversionRequirement.install_satisfies requests noFallback coherent (false, true)⟩

private noncomputable def bridgePremises : CutFusionPremises site (first := first) second fixture body stagedGoal :=
  ⟨input, .name rfl, FibrantIso.identity _,
    ConversionRequirement.install_satisfies requests noFallback coherent (true, false),
    ConversionRequirement.install_satisfies requests noFallback coherent (false, false)⟩

private theorem outerFusion : CutFusionRoot fixture source left := .type outerPremises goalA

private theorem innerBridge : IdentityFusionRoot fixture staged bareBridgeTarget := by
  let atGoal : SurfaceAt site stagedGoal.form :=
    ⟨bridgePremises.stagedRead.member, bridgePremises.stagedRead.term, rfl⟩
  have erase : IdentityAscriptionRoot fixture (.ascribeBuilt typeB staged) staged :=
    .erase (checked := atGoal) goalB bridgePremises.stagedAt bridgePremises.stagedOffered
  exact .bridge erase (.type bridgePremises goalB)

/-- Both choices at the two-cut frame are actual accepted roots.
The competing bridge is used strictly inside the outer ascription. -/
theorem accepted_frame_peak :
    CutFusionRoot fixture source left ∧ IdentityFusionRoot fixture staged bareBridgeTarget ∧
    ContextStep (scriptComputationsWithEmpty fixture) source right ∧
    Nonempty (CutBoundary.PrincipalComputation fixture right left) ∧
    FusionFrameRepairRoot fixture right left := by
  have contract := FusionFrameRepairRoot.type outerFusion innerBridge
  have bridgeStep : (scriptComputationsWithEmpty fixture).moves staged bareBridgeTarget :=
    .inl (.inl (.inl (.inr innerBridge)))
  exact ⟨outerFusion, innerBridge, .ascribeBuilt typeA (.root bridgeStep), contract.checked, contract⟩

private def goalStamp (expected : ExpectedType context) : Nat :=
  if isGiven expected.form then 0 else if nestedPull expected.form then 1 else 2

private theorem uniqueWritten {written : Expr .formation 0 site.dimensionCount} {goal : Lexical.TypeReading terminal}
    (formed : Forms fixture site declarations written goal) {shape : Nat} (small : shape < 2)
    (stamp : goalStamp goal.expected = shape) : written = .name shape := by
  cases formed with
  | typeName offered =>
    rename_i label expected
    cases label with
    | zero =>
      have goalEq : expected = finalGoal := Option.some.inj (offered.symm.trans (by classical simp [fixture, typeName]))
      subst expected
      have index : 0 = shape := stamp
      subst shape
      rfl
    | succ label =>
      cases label with
      | zero =>
        have goalEq : expected = stagedGoal := Option.some.inj (offered.symm.trans (by classical simp [fixture, typeName]))
        subst expected
        have index : 1 = shape := stamp
        subst shape
        rfl
      | succ label =>
        simp [fixture, typeName] at offered
  | _ =>
    have excluded : 2 = shape := stamp
    omega

private theorem noAlias {label : Nat} {payload result : CutSource site declarations}
    {goal : ExpectedType terminal} {metadata : Option (ExpectedType.StandardPathHead goal)}
    (oldAt : Forms fixture site declarations (.name (kind := .formation) label) ⟨goal, metadata⟩)
    (small : label < 2) (stamp : goalStamp goal = label)
    (move : AscriptionAliasRoot fixture writtenFormationRank (.ascribeBuilt (.name label) payload) result) : False := by
  cases move with
  | changeType before after _ _ rank =>
    have picked := Option.some.inj (oldAt.accepts.symm.trans before.accepts)
    cases picked
    have same := uniqueWritten after small stamp
    rw [same] at rank
    exact Nat.lt_irrefl _ rank

private theorem noIdentity {label : Nat} {payload result : CutSource site declarations}
    {goal : ExpectedType terminal} {metadata : Option (ExpectedType.StandardPathHead goal)}
    (oldAt : Forms fixture site declarations (.name (kind := .formation) label) ⟨goal, metadata⟩)
    {read : SurfaceReading site} (bodyAt : Derives fixture payload read)
    (otherGoal : inferredExpected read.inferredMember ≠ goal)
    (move : IdentityAscriptionRoot fixture (.ascribeBuilt (.name label) payload) result) : False := by
  cases move with
  | erase formed checked identity =>
    rename_i expected path atGoal
    have picked := Option.some.inj (oldAt.accepts.symm.trans formed.accepts)
    cases picked
    have same := sameReading bodyAt checked
    exact otherGoal ((congrArg (fun read : SurfaceReading site => inferredExpected read.inferredMember) same).trans
      (congrArg inferredExpected (SurfaceAt.literalReading atGoal)))

private theorem checkedPathImpossible {context : Presheaf.{0}} {count : Nat}
    {scope : Telescope context count} {decls : VariableDeclarations scope}
    {family : Expr .formation count (scope.dimensionCount + 1)} {lower upper target : CutSource scope decls}
    {line : CutSource scope.dimension decls.dimensionExtension} {position : BoundSides.Dimension scope.dimensionCount}
    (move : PrincipalRoot fixture (.pathApply (.pathAt family lower upper line) position) target) : False := by
  cases move with
  | declaredPath _ _ _ _ boundary _ | endpoint _ _ _ _ boundary _ _ _ _ =>
    have rejected : none = some boundary.boundary := boundary.offered
    cases rejected

private theorem noPathRepair {source target : CutSource site declarations}
    (move : (scriptEndpointRepairRules fixture).moves source target) : False := by
  obtain ⟨_, old, _⟩ := move
  cases old with
  | toEndpoint fork _ | toBeta fork _ => exact checkedPathImpossible fork.betaStep

private def prefixCuts : {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {decls : VariableDeclarations scope} → CutSource scope decls → Nat
  | _, _, _, _, .cut _ payload => prefixCuts payload + 1
  | _, _, _, _, _ => 0

private def ascribedCuts (term : CutSource site declarations) : Nat :=
  match term with
  | .ascribeBuilt _ body | .ascribeBuiltCode _ body => prefixCuts body
  | _ => 0

private theorem fusion_requires_cut_pair {source target : CutSource site declarations}
    (move : CutFusionRoot fixture source target) : 2 ≤ ascribedCuts source := by
  cases move <;> simp only [ascribedCuts, prefixCuts, stagedCuts] <;> omega

private theorem bridge_requires_cut_pair {source target : CutSource site declarations}
    (move : IdentityFusionRoot fixture source target) : 2 ≤ prefixCuts source := by
  cases move with
  | bridge erased fused =>
    cases erased
    cases fused
    simp only [prefixCuts, stagedCuts]
    omega

private theorem noEmpty {source target : CutSource site declarations}
    (move : EmptyFaceRoot fixture source target) : False := by
  cases move with
  | equation empty _ _ _ => exact empty (d := 0) ()

private def passiveMoveView (rule : RootRelation) : {context : Presheaf.{0}} → {count : Nat} →
    {scope : Telescope context count} → {decls : VariableDeclarations scope} →
    CutSource scope decls → CutSource scope decls → Prop
  | _, _, _, _, .name label, target => rule.moves (.name label) target
  | _, _, _, _, .ascribeBuilt type body, target =>
    rule.moves (.ascribeBuilt type body) target ∨
      ∃ rebuilt, ContextStep rule body rebuilt ∧ target = .ascribeBuilt type rebuilt
  | _, _, _, _, _, _ => True

private theorem passive_move_view {rule : RootRelation} {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {source target : CutSource scope decls}
    (move : ContextStep rule source target) : passiveMoveView rule source target := by
  cases move with
  | root step => cases source <;> first | exact step | exact .inl step | exact True.intro
  | ascribeBuilt _ step => exact .inr ⟨_, step, rfl⟩
  | _ => exact True.intro

private theorem bodyTerminal : ∀ target, ¬ ContextStep (scriptComputationsWithEmpty fixture) body target := by
  intro target move
  have step : (scriptComputationsWithEmpty fixture).moves body target := passive_move_view move
  rcases step with (((((((principal | fuse) | endpoint) | identity) | bridge) | alias) | annotation) | empty)
  · cases principal
  · cases fuse
  · exact noPathRepair endpoint
  · cases identity
  · have length : 2 ≤ 0 := bridge_requires_cut_pair bridge
    omega
  · cases alias
  · cases annotation
  · exact noEmpty empty

private theorem directTerminal : ∀ target, ¬ ContextStep (scriptComputationsWithEmpty fixture) direct target := by
  intro target move
  rcases move.cut_view with atRoot | ⟨_, child, _⟩
  · rcases atRoot with step | empty
    · rcases scriptComputation_cut_root_cases step with bridge | endpoint
      · have length : 2 ≤ 1 := bridge_requires_cut_pair bridge
        omega
      · exact noPathRepair endpoint
    · exact noEmpty empty
  · exact bodyTerminal _ child

private theorem passiveAscriptionTerminal {label : Nat} {payload : CutSource site declarations}
    {goal : ExpectedType terminal} {metadata : Option (ExpectedType.StandardPathHead goal)}
    (oldAt : Forms fixture site declarations (.name (kind := .formation) label) ⟨goal, metadata⟩)
    (small : label < 2) (stamp : goalStamp goal = label)
    {read : SurfaceReading site} (bodyAt : Derives fixture payload read)
    (otherGoal : inferredExpected read.inferredMember ≠ goal)
    (tooFew : prefixCuts payload < 2)
    (childTerminal : ∀ target, ¬ ContextStep (scriptComputationsWithEmpty fixture) payload target) :
    ∀ target, ¬ ContextStep (scriptComputationsWithEmpty fixture) (.ascribeBuilt (.name label) payload) target := by
  intro target move
  have alternatives : (scriptComputationsWithEmpty fixture).moves (.ascribeBuilt (.name label) payload) target ∨
      ∃ rebuilt, ContextStep (scriptComputationsWithEmpty fixture) payload rebuilt ∧ target = .ascribeBuilt (.name label) rebuilt :=
    passive_move_view move
  rcases alternatives with step | ⟨rebuilt, child, _⟩
  · rcases step with (((((((principal | fuse) | endpoint) | identity) | bridge) | alias) | annotation) | empty)
    · cases principal
    · exact Nat.not_le_of_gt tooFew (fusion_requires_cut_pair fuse)
    · exact noPathRepair endpoint
    · exact noIdentity oldAt bodyAt otherGoal identity
    · have length : 2 ≤ 0 := bridge_requires_cut_pair bridge
      omega
    · exact noAlias oldAt small stamp alias
    · cases annotation with
      | ascribeBuilt _ change => cases change
    · exact noEmpty empty
  · exact childTerminal rebuilt child

private theorem headDirectGoal : inferredExpected outerPremises.fusedRead.inferredMember = directGoal := rfl

private theorem leftTerminal : ∀ target, ¬ ContextStep (scriptComputationsWithEmpty fixture) left target := by
  apply passiveAscriptionTerminal goalA (by decide) rfl outerPremises.fusedAt ?_ (by decide) directTerminal
  intro same
  have forms := congrArg goalStamp (headDirectGoal.symm.trans same)
  change 2 = 0 at forms
  cases forms

private theorem innerTerminal : ∀ target, ¬ ContextStep (scriptComputationsWithEmpty fixture) bareBridgeTarget target := by
  apply passiveAscriptionTerminal goalB (by decide) rfl outerPremises.fusedAt ?_ (by decide) directTerminal
  intro same
  have forms := congrArg goalStamp (headDirectGoal.symm.trans same)
  change 2 = 1 at forms
  cases forms

private theorem rightTerminal : ∀ target, ¬ ContextStep (scriptComputationsWithEmpty fixture) right target := by
  let output := bridgePremises.typeAscription goalB
  apply passiveAscriptionTerminal goalA (by decide) rfl output.targetAt ?_ (by decide) innerTerminal
  intro same
  have literal : inferredExpected output.after.inferredMember = stagedGoal :=
    congrArg inferredExpected (SurfaceAt.literalReading bridgePremises.fusedChecked)
  have forms := congrArg goalStamp (literal.symm.trans same)
  change 1 = 0 at forms
  cases forms

private theorem terminalPathEq {before after : CutSource site declarations}
    (terminal : ∀ target, ¬ ContextStep (scriptComputationsWithEmpty fixture) before target)
    (path : ContextSteps (scriptComputationsWithEmpty fixture) before after) : before = after := by
  cases path with
  | refl => rfl
  | more edge _ => exact (terminal _ edge).elim

/-- The actual outputs are terminal even in the full script calculus
with checked empty-face equations, and their unequal constructor
weights rule out equality of their script classes. -/
theorem accepted_frame_peak_not_joinable :
    (∀ target, ¬ ContextStep (scriptComputationsWithEmpty fixture) left target) ∧
    (∀ target, ¬ ContextStep (scriptComputationsWithEmpty fixture) right target) ∧
    ¬ ScriptJoin (scriptComputationsWithEmpty fixture) left right := by
  refine ⟨leftTerminal, rightTerminal, ?_⟩
  rintro ⟨first, next, leftPath, rightPath, equivalent⟩
  have initial := terminalPathEq leftTerminal leftPath
  have final := terminalPathEq rightTerminal rightPath
  have weights : left.reductionWeight = right.reductionWeight :=
    (congrArg reductionWeight initial).trans (equivalent.weight_eq.trans (congrArg reductionWeight final).symm)
  change 3 = 4 at weights
  cases weights

/-- The same accepted critical pair witnesses failure of local
confluence in the unrepaired script quotient. -/
theorem accepted_frame_quotient_peak :
    QuotientScriptStep (scriptComputationsWithEmpty fixture) (scriptClass source) (scriptClass left) ∧
    QuotientScriptStep (scriptComputationsWithEmpty fixture) (scriptClass source) (scriptClass right) ∧
    ¬ SimpleFunctions.ReductionJoin (QuotientScriptStep (scriptComputationsWithEmpty fixture))
      (scriptClass left) (scriptClass right) := by
  have root : (scriptComputationsWithEmpty fixture).moves source left :=
    .inl (.inl (.inl (.inl (.inl (.inl (.inr outerFusion))))))
  refine ⟨⟨source, left, .root root, rfl, rfl⟩, ⟨source, right, accepted_frame_peak.2.2.1, rfl, rfl⟩, ?_⟩
  intro joined
  exact accepted_frame_peak_not_joinable.2.2
    ((ScriptJoin.iff_quotientJoin (scriptComputationsWithEmpty_replay fixture) left right).mpr joined)

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.FusionFrameExample

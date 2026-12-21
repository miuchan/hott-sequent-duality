import CubicalLexicalDirectSelectedTypeAliasConfluence
import CubicalLexicalDirectEndpointAscriptionClosure
import CubicalLexicalDirectCheckedOppositeEndpoints

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionJoin ReductionPath)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {host : Host}

namespace PrincipalSelectionProfile

variable (profile : PrincipalSelectionProfile host)

/-- Add the existing oriented repairs, including their checked
outer spelling and mixed substitution script changes. -/
def withOuterEndpointRepairs : RootRelation :=
  ⟨fun first next => profile.selectedAscriptionAliasRules.moves first next ∨
    (endpointRepairAfterAscriptionRules host).moves first next⟩

theorem outerEndpointRepairs_sound : RootSound profile.withOuterEndpointRepairs host :=
  fun move => move.elim profile.selectedAscriptionAlias_sound (endpointRepairAfterAscription_sound host)

end PrincipalSelectionProfile

private def repairHead (term : CutSource scope decls) : Prop :=
  match term with
  | .cut _ _ | .ascribeBuilt _ _ => True
  | _ => False

private theorem repairHead_respectsScript {first next : CutSource scope decls} (same : ScriptEquivalent first next) :
    repairHead first ↔ repairHead next := by
  induction same with
  | symm _ ih => exact ih.symm
  | trans _ _ first next => exact first.trans next
  | _ => rfl

private theorem outerChange_preservesHead {first next : CutSource scope decls} (change : CheckedOuterAscriptionStep host first next) :
    repairHead next := by
  cases change with
  | alias root => cases root; exact True.intro
  | annotation => exact True.intro

private theorem repair_has_head {first next : CutSource scope decls}
    (move : (endpointRepairAfterAscriptionRules host).moves first next) : repairHead first := by
  obtain ⟨original, changed, ⟨literal, actual, originalScripts⟩, rewritten, finalScripts⟩ := move
  have old : repairHead literal := by
    cases actual with
    | toEndpoint fork _ => rw [fork.betaShape]; exact True.intro
    | toBeta fork _ =>
      obtain ⟨_, _, formed⟩ := fork.endpointShape
      rw [formed]
      exact True.intro
  have initial := (repairHead_respectsScript originalScripts).mp old
  have after {source target : CutSource scope decls}
      (path : ReductionPath (CheckedOuterAscriptionStep host) source target) :
      repairHead source → repairHead target := by
    induction path with
    | refl => exact id
    | more step _ tail => exact fun _ => tail (outerChange_preservesHead step)
  exact (repairHead_respectsScript finalScripts).mp (after rewritten initial)

private theorem repair_weight {first next : CutSource scope decls} (move : EndpointRepairRoot host first next) :
    3 ≤ first.reductionWeight := by
  have betaWeight {beta endpoint : CutSource scope decls} (fork : CheckedEndpointFork host beta endpoint) :
      3 ≤ beta.reductionWeight := by
    exact (congrArg (fun source => 3 ≤ source.reductionWeight) fork.betaShape).mpr
      (Nat.succ_le_succ (Nat.succ_le_succ (reductionWeight_pos fork.line)))
  cases move with
  | toEndpoint fork _ => exact betaWeight fork
  | toBeta fork smaller => exact Nat.le_trans (betaWeight fork) (Nat.le_of_lt smaller)

private theorem outerPath_weight {first next : CutSource scope decls}
    (path : ReductionPath (CheckedOuterAscriptionStep host) first next) :
    first.reductionWeight = next.reductionWeight := by
  induction path with
  | refl => rfl
  | more root _ ih =>
    cases root with
    | alias alias => cases alias; exact ih
    | annotation => exact ih

theorem outerEndpointRepair_weight {first next : CutSource scope decls}
    (move : (endpointRepairAfterAscriptionRules host).moves first next) : 3 ≤ first.reductionWeight := by
  obtain ⟨_, _, ⟨_, checked, original⟩, changes, scripts⟩ := move
  exact (original.weight_eq.trans ((outerPath_weight changes).trans scripts.weight_eq)) ▸ repair_weight checked

private def strictWeightRules : RootRelation :=
  ⟨fun first next => next.reductionWeight < first.reductionWeight⟩

private def stablePreorderRules : RootRelation :=
  ⟨fun first next => next.preorderWord = first.preorderWord⟩

private theorem stablePreorder_context {first next : CutSource scope decls}
    (move : ContextStep stablePreorderRules first next) : next.preorderWord = first.preorderWord := by
  induction move with
  | root root => exact root
  | @composeWall _ _ _ _ _ _ _ _ before after index _ others ih =>
    have same : (fun i => (after i).preorderWord) = fun i => (before i).preorderWord := by
      funext i
      by_cases selected : i = index
      · subst i
        exact ih
      · rw [others i selected]
    simp only [preorderWord, same]
  | _ => simp_all only [preorderWord]

namespace PrincipalSelectionProfile

variable (profile : PrincipalSelectionProfile host)

private theorem earlier_rank {first next : CutSource scope decls}
    (move : ContextStep profile.selectedAscriptionAliasRules first next) :
    LexRankLt next first ∨ next.lexRank = first.lexRank := by
  have classify {c n} {s : Telescope c n} {ds : VariableDeclarations s} {a b : CutSource s ds}
      (root : profile.selectedAscriptionAliasRules.moves a b) :
      strictWeightRules.moves a b ∨ stablePreorderRules.moves a b := by
    rcases root with (original | name) | typeAlias
    · rcases profile.selectedAscription_moves_iff.mp original with selected | administrative
      · exact .inl (profile.selected_decreases selected)
      · rcases administrative with (eraseType | eraseCode) | exposure
        · exact .inl eraseType.decreases
        · cases eraseCode
          exact .inl (Nat.lt_succ_self _)
        · cases exposure
          exact .inr rfl
    · cases name
      exact .inr rfl
    · cases typeAlias
      exact .inr rfl
  let rules : RootRelation := ⟨fun first next => strictWeightRules.moves first next ∨ stablePreorderRules.moves first next⟩
  have seen : ContextStep rules first next := move.weakenRoots (nextRule := rules) classify
  rcases ContextStep.splitRootUnion (left := strictWeightRules) (right := stablePreorderRules) seen with strict | stable
  · exact .inl (.inl (strict.decreases (fun root => root)))
  · have same := stablePreorder_context stable
    have weights := congrArg List.length same
    rw [preorderWord_length, preorderWord_length] at weights
    exact .inr (Prod.ext weights (congrArg preorderValue same))

/-- The outer repair union is still strongly normalizing.
Equal-weight repairs use the strict order of cuts, while code
exposure and spelling changes preserve that primary rank. -/
theorem outerEndpointRepairs_stronglyNormalizing :
    WellFounded (fun next first : CutSource scope decls => ContextStep profile.withOuterEndpointRepairs first next) := by
  let head := Prod.lex Nat.lt_wfRel Nat.lt_wfRel
  let tail : WellFoundedRelation (CutSource scope decls) :=
    ⟨fun next first => ContextStep profile.selectedAscriptionAliasRules first next,
      profile.selectedAscriptionAlias_stronglyNormalizing⟩
  refine Subrelation.wf ?_ (InvImage.wf (fun term => (term.lexRank, term)) (Prod.lex head tail).wf)
  intro next first move
  rcases ContextStep.splitRootUnion (left := profile.selectedAscriptionAliasRules)
      (right := endpointRepairAfterAscriptionRules host) move with earlier | repair
  · rcases profile.earlier_rank earlier with lower | same
    · exact .left _ _ lower.toProdLex
    · change Prod.Lex head.rel tail.rel (next.lexRank, next) (first.lexRank, first)
      rw [same]
      exact .right _ earlier
  · exact .left _ _ (repair.decreasesLex (endpointRepairAfterAscription_decreases host)).toProdLex

/-- An outer repair may occur inside a selected principal rule's
operand. The selected principal computation still replays, since
the repair has checked equality and cannot replace an introduction. -/
theorem selected_rootPeak_withOuterEndpointRepairs {source first next : CutSource scope decls}
    (chosen : profile.selectedMoves source first) (competing : ContextStep profile.withOuterEndpointRepairs source next) :
    ReductionJoin (ContextStep profile.withOuterEndpointRepairs) first next := by
  refine profile.selected_rootPeak_with (rule := profile.withOuterEndpointRepairs)
    (fun move => .inl (.inl (.inl (profile.selectedAscription_moves_iff.mpr (.inl move)))))
    profile.outerEndpointRepairs_sound ?_ ?_ chosen competing
  · intro _ _ _ _ source _ move atIntro
    rcases move with ((original | name) | spelling) | repair
    · rcases profile.selectedAscription_moves_iff.mp original with selected | administration
      · cases profile.selected_principal selected <;> exact atIntro
      · rcases administration with (ordinary | code) | exposure
        · cases ordinary; exact atIntro
        · cases code; exact atIntro
        · cases exposure; exact atIntro
    · cases name; exact atIntro
    · cases spelling; exact atIntro
    · have head := repair_has_head repair
      cases source <;> first | exact atIntro | exact head
  · intro _ _ _ _ _ _ _ first next
    rcases next with ((original | name) | spelling) | repair
    · rcases profile.selectedAscription_moves_iff.mp original with selected | administration
      · exact Option.some.inj (first.symm.trans selected)
      · rcases administration with (ordinary | code) | exposure
        · cases ordinary; cases profile.selected_principal first
        · cases code; cases profile.selected_principal first
        · cases exposure; cases profile.selected_principal first
    · cases name; cases profile.selected_principal first
    · cases spelling; cases profile.selected_principal first
    · have head := repair_has_head repair
      cases profile.selected_principal first <;> exact head.elim

end PrincipalSelectionProfile

private def bareNameKey (term : CutSource scope decls) : Option Nat :=
  match term with
  | .name label => some label
  | _ => none

private theorem bareNameKey_script {first next : CutSource scope decls} (scripts : ScriptEquivalent first next) :
    bareNameKey first = bareNameKey next := by
  induction scripts with
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right
  | _ => rfl

private theorem bareNameScript_rigid {other : CutSource scope decls} {label : Nat}
    (same : ScriptEquivalent (.name label) other) : other = .name label := by
  have observed := bareNameKey_script same
  cases other <;> simp_all [bareNameKey]

private theorem passiveName_respectsScript {first next : CutSource scope decls} {label : Nat}
    (same : ScriptEquivalent first next) (known : PassiveName label first) : PassiveName label next := by
  cases known with
  | name =>
    rw [bareNameScript_rigid same]
    exact .name
  | ascribe written =>
    obtain ⟨child, rfl, inner⟩ := same.ascriptionShape
    rw [bareNameScript_rigid inner]
    exact .ascribe written

private def passiveNameClass (label : Nat) : ScriptClass scope decls → Prop :=
  Quotient.lift (PassiveName label) (fun _ _ scripts => propext
    ⟨passiveName_respectsScript scripts, passiveName_respectsScript scripts.symm⟩)

private theorem noStep_at_protected_name (profile : PrincipalSelectionProfile host) {label : Nat}
    (noAlias : ∀ next : CutSource scope decls, ¬ CheckedNameAliasRoot host (.name label) next)
    {next : CutSource scope decls} (move : ContextStep profile.withOuterEndpointRepairs (.name label) next) : False := by
  cases move with
  | root root =>
    rcases root with ((original | name) | spelling) | repair
    · rcases profile.selectedAscription_moves_iff.mp original with selected | administration
      · cases profile.selected_principal selected
      · rcases administration with (ordinary | code) | exposure
        · cases ordinary
        · cases code
        · cases exposure
    · exact noAlias _ name
    · cases spelling
    · exact repair_has_head repair

private theorem protected_passive_step (profile : PrincipalSelectionProfile host) {label : Nat}
    (noAlias : ∀ next : CutSource scope decls, ¬ CheckedNameAliasRoot host (.name label) next)
    {first next : CutSource scope decls} (known : PassiveName label first) (move : ContextStep profile.withOuterEndpointRepairs first next) :
    PassiveName label next := by
  cases known with
  | name => exact (noStep_at_protected_name profile noAlias move).elim
  | ascribe written =>
    cases move with
    | ascribeBuilt _ inner => exact (noStep_at_protected_name profile noAlias inner).elim
    | root root =>
      rcases root with ((original | name) | spelling) | repair
      · rcases profile.selectedAscription_moves_iff.mp original with selected | administration
        · cases profile.selected_principal selected
        · rcases administration with (ordinary | code) | exposure
          · cases ordinary; exact .name
          · cases code
          · cases exposure
      · cases name
      · cases spelling; exact .ascribe _
      · have bound : 3 ≤ 2 := outerEndpointRepair_weight repair
        omega

private theorem protected_passive_path (profile : PrincipalSelectionProfile host) {label : Nat}
    (noAlias : ∀ next : CutSource scope decls, ¬ CheckedNameAliasRoot host (.name label) next)
    {first next : ScriptClass scope decls}
    (steps : ReductionPath (QuotientScriptStep profile.withOuterEndpointRepairs) first next) :
    passiveNameClass label first → passiveNameClass label next := by
  induction steps with
  | refl => exact id
  | more edge _ ih =>
    intro known
    apply ih
    obtain ⟨_, _, step, rfl, rfl⟩ := edge
    exact protected_passive_step profile noAlias known step

theorem protectedEndpoints_nonjoin (profile : PrincipalSelectionProfile host) {left right : Nat}
    (different : left ≠ right)
    (protectLeft : ∀ next : CutSource scope decls, ¬ CheckedNameAliasRoot host (.name left) next)
    (protectRight : ∀ next : CutSource scope decls, ¬ CheckedNameAliasRoot host (.name right) next)
    {first next : CutSource scope decls} (firstName : PassiveName left first) (nextName : PassiveName right next) :
    ¬ ReductionJoin (QuotientScriptStep profile.withOuterEndpointRepairs) (scriptClass first) (scriptClass next) := by
  rintro ⟨common, reached, alsoReached⟩
  have one := protected_passive_path profile protectLeft reached firstName
  have two := protected_passive_path profile protectRight alsoReached nextName
  obtain ⟨written, rfl⟩ := Quotient.exists_rep common
  exact different (one.label_unique two)

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.EndpointRepairSharedBetaExample

open BoundSides (Dimension)
open DependentPaths (computedEndpoints endpointSite)
open FormationCompiler (Derivation)
open Lexical (SubstitutionContext checkedEndpoints)
open PathConfluenceObstruction (classicalBoundary convert_section_heq eqIso registry)
open PresheafNat (terminal fibrantNat)
open Russell.UATransport (intervalProduct)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionJoin)

private abbrev site := Telescope.empty terminal
private abbrev decls := VariableDeclarations.default site
private def terminalMap (c : Presheaf.{0}) : Map c terminal := ⟨fun _ => (), fun _ _ => rfl⟩
private def family : Small (intervalProduct terminal) := fibrantNat.reindex (terminalMap _)
private def lineType : ExpectedType (intervalProduct terminal) := ⟨family, .given family⟩
private def endType (side : Bool) : ExpectedType terminal := ⟨_, .pull lineType.form (endpointSite _ side)⟩

private theorem upperCarrier : (endType false).type = (endType true).type := by
  change (fibrantNat.reindex (terminalMap (intervalProduct terminal))).reindex (endpointSite terminal false) =
    (fibrantNat.reindex (terminalMap (intervalProduct terminal))).reindex (endpointSite terminal true)
  rw [fibrantNat.reindex_compose, fibrantNat.reindex_compose]
  exact congrArg fibrantNat.reindex (Map.equal_of_apply_eq fun _ => rfl)

private def lineValue : Section family :=
  ⟨⟨fun site => ⟨site, (7 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def lowerValue : Section (endType false).type := computedEndpoints lineValue false

private def endpointReading {n : Nat} (scope : Telescope terminal n) (alternative : Bool) : SurfaceReading scope :=
  .ofDecorated (.given (if alternative then (endType false).form else .given (endType false).type) lowerValue)

private def lineReading {n : Nat} (scope : Telescope (intervalProduct terminal) n) : SurfaceReading scope :=
  .ofDecorated (.given lineType.form lineValue)

private def endpointName (alternative : Bool) : Nat := if alternative then 8 else 7

private noncomputable def offerType {c : Presheaf.{0}} {n : Nat} (_ : Telescope c n) (name : Nat) :
    Option (ExpectedType c) := by
  classical
  exact if name = 0 then
    if same : c = intervalProduct terminal then some (same.symm ▸ lineType) else none
  else if same : c = terminal then some (same.symm ▸ endType false) else none

private noncomputable def offerTerm {c : Presheaf.{0}} {n : Nat} (scope : Telescope c n) (name : Nat) :
    Option (SurfaceReading scope) := by
  classical
  by_cases line : name = 9
  · by_cases same : c = intervalProduct terminal
    · subst c
      exact some (lineReading scope)
    · exact none
  · by_cases same : c = terminal
    · subst c
      exact if name = 7 then some (endpointReading scope false)
        else if name = 8 then some (endpointReading scope true) else none
    · exact none

private noncomputable def fixture : Host where
  lexical := {
    conversions := registry
    typeName := offerType
    termName := offerTerm
    pathHead _ := none
    pathBoundary form := some (classicalBoundary form)
    glueBoundary _ := none
    kanBoundary _ _ := none
  }
  name _ _ := none
  meaning _ _ _ := none
  extension {_} {_} _ {_} {_} _ _ := none

private theorem endpointAt (alternative : Bool) :
    Derives fixture (.name (decls := decls) (endpointName alternative)) (endpointReading site alternative) := by
  cases alternative <;> exact .name (by classical simp [fixture, offerTerm, endpointName])

private theorem lineAt : Derives fixture (.name (decls := decls.dimensionExtension) 9) (lineReading site.dimension) :=
  .name (by classical simp [fixture, offerTerm])

private theorem offers {c : Presheaf.{0}} {first next : Small c}
    (original : Derivation c first) (goal : Derivation c next) (same : first = next) :
    fixture.lexical.conversions.query original goal = some (eqIso same) := by
  classical
  change (if equal : first = next then some (eqIso equal) else none) = _
  exact dite_eq_left same

private def lowerSelection (alternative : Bool) : SurfaceAt site (endType false).form :=
  ⟨_, .convert (endType false).form (FibrantIso.identity _) (endpointReading site alternative).term, rfl⟩

private def upperSelection : SurfaceAt site (endType true).form :=
  ⟨_, .convert (endType true).form (eqIso upperCarrier) (endpointReading site false).term, rfl⟩

private def lineSelection : SurfaceAt site.dimension lineType.form :=
  ⟨_, .convert lineType.form (FibrantIso.identity _) (lineReading site.dimension).term, rfl⟩

private noncomputable def premises (alternative : Bool) :
    CutBoundary.PathPremises fixture.lexical lineType.form
      (endpointReading site alternative) (endpointReading site false) (lineReading site.dimension) := by
  refine ⟨lowerSelection alternative, upperSelection, lineSelection, ?_, ?_, ?_, classicalBoundary lineType.type, rfl, ?_⟩
  · exact ((endpointReading site alternative).coerce_exact _ _ _).mpr ⟨_, offers _ _ rfl, rfl⟩
  · exact ((endpointReading site false).coerce_exact _ _ _).mpr ⟨_, offers _ _ upperCarrier, rfl⟩
  · exact ((lineReading site.dimension).coerce_exact _ _ _).mpr ⟨_, offers _ _ rfl, rfl⟩
  · have same : lineSelection.member = lineValue := section_eq_of_member (Map.equal_of_apply_eq fun _ => rfl)
    intro side
    rw [same]
    apply Map.equal_of_apply_eq
    intro d point
    cases side with
    | false => rfl
    | true =>
      have conversion := convert_section_heq upperCarrier lowerValue point
      exact eq_of_heq ((show HEq ((computedEndpoints lineValue true).member.apply point)
        (lowerValue.member.apply point) from HEq.rfl).trans conversion.symm)

private abbrev position : Dimension site.dimensionCount := .bottom
private abbrev lineCode : Expr .formation 0 (site.dimensionCount + 1) := .name 0
private abbrev endCode : Expr .formation 0 site.dimensionCount := .name 1
private abbrev beta : CutSource site decls :=
  .cut (SubstitutionContext.singleDimension decls position) (.ascribeBuilt lineCode (.name 9))
private abbrev endpoint (alternative : Bool) : CutSource site decls := .ascribeBuilt endCode (.name (endpointName alternative))

private theorem atZero : Geometry.AtEndpoint (WrittenPosition.ofScoped site position) false := by
  apply (Geometry.atEndpoint_iff _ _).mpr
  rw [WrittenPosition.interpret_scoped]
  exact Map.equal_of_apply_eq fun _ => rfl

private noncomputable def fork (alternative : Bool) : CheckedEndpointFork fixture beta (endpoint alternative) :=
  checkedDeclaredPathFork (.typeName (by classical simp [fixture, offerType, lineType]))
    (endpointAt alternative) (endpointAt false) lineAt (premises alternative) position false atZero
    (.typeName (by classical simp [fixture, offerType, endType, lineType]))

private theorem literal_repair (alternative : Bool) :
    (endpointRepairAfterAscriptionRules fixture).moves beta (endpoint alternative) :=
  endpointRepairAfterAscription_includesRepair ⟨_, .toEndpoint (fork alternative) (by decide : 2 ≤ 3), .refl _⟩

private theorem noOtherName (label : Nat) (not7 : label ≠ 7) (not8 : label ≠ 8) (not9 : label ≠ 9) :
    fixture.lexical.termName site label = none := by
  classical
  simp [fixture, offerTerm, not7, not8, not9]

private theorem noAliasSeven (next : CutSource site decls) :
    ¬ CheckedNameAliasRoot fixture (.name 7) next := by
  intro alias
  cases alias with
  | @alias _ label _ _ _ _ smaller _ chosen _ =>
    have denied := noOtherName label (by omega) (by omega) (by omega)
    have found := chosen.accepts
    change fixture.lexical.termName site label = some _ at found
    rw [denied] at found
    cases found

private def isPull {type : Small terminal} (form : Derivation terminal type) : Bool :=
  match form with
  | .pull _ _ => true
  | _ => false

private theorem noAliasEight (next : CutSource site decls) :
    ¬ CheckedNameAliasRoot fixture (.name 8) next := by
  intro alias
  cases alias with
  | @alias _ label _ _ left right smaller old chosen same =>
    by_cases seven : label = 7
    · subst label
      have literal := (congrArg SurfaceReading.inferredMember (sameReading (endpointAt true) old)).trans
        (same.trans (congrArg SurfaceReading.inferredMember (sameReading chosen (endpointAt false))))
      have shapes := congrArg (fun read : InferredMember terminal => isPull read.formation) literal
      change true = false at shapes
      cases shapes
    · have denied := noOtherName label seven (by omega) (by omega)
      have found := chosen.accepts
      change fixture.lexical.termName site label = some _ at found
      rw [denied] at found
      cases found

/-- Two accepted endpoints at the same genuine endpoint coordinate
produce oriented repairs of one β residual. Their converted
sections agree, but their raw formations prevent a name alias. -/
theorem actual_shared_beta_nonconfluence (profile : PrincipalSelectionProfile fixture) :
    QuotientScriptStep profile.withOuterEndpointRepairs (scriptClass beta) (scriptClass (endpoint false)) ∧
      QuotientScriptStep profile.withOuterEndpointRepairs (scriptClass beta) (scriptClass (endpoint true)) ∧
      observe fixture (endpoint false) = observe fixture (endpoint true) ∧
      ¬ ReductionJoin (QuotientScriptStep profile.withOuterEndpointRepairs)
        (scriptClass (endpoint false)) (scriptClass (endpoint true)) := by
  have same := (fork false).toEquality.observe_eq.symm.trans (fork true).toEquality.observe_eq
  exact ⟨⟨_, _, .root (.inr (literal_repair false)), rfl, rfl⟩, ⟨_, _, .root (.inr (literal_repair true)), rfl, rfl⟩,
    same, protectedEndpoints_nonjoin profile (by decide : 7 ≠ 8) noAliasSeven noAliasEight (.ascribe _) (.ascribe _)⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.EndpointRepairSharedBetaExample

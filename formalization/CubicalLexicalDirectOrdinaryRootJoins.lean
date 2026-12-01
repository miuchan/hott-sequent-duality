import CubicalLexicalDirectAscriptionAliases
import CubicalLexicalDirectCutScripts

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open CutBoundary (PrincipalComputation)
open FormationCompiler (Derivation)
open SimpleFunctions (ReductionJoin)
open ScheduledRussellProducts (Small)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count} {decls : VariableDeclarations scope}

/-- Delete a written ascription when the body already has its
literal formation and the actual registry query returns identity. -/
inductive IdentityAscriptionRoot (host : Host) : {context : Presheaf.{0}} → {count : Nat} →
    {scope : Telescope context count} → {decls : VariableDeclarations scope} →
    CutSource scope decls → CutSource scope decls → Prop
  | erase {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count} {decls : VariableDeclarations scope}
      {goal : ExpectedType context} {written : Expr .formation count scope.dimensionCount}
      {metadata : Option (ExpectedType.StandardPathHead goal)}
      {body : CutSource scope decls} {checked : SurfaceAt scope goal.form}
      (formed : Forms host scope decls written ⟨goal, metadata⟩)
      (accepted : Derives host body (.ofDecorated checked.term))
      (identity : host.lexical.conversions.query checked.term.read.formation goal.form =
        some (FibrantIso.identity goal.type)) :
      IdentityAscriptionRoot host (.ascribeBuilt written body) body

theorem IdentityAscriptionRoot.exact {host : Host} {before after : CutSource scope decls}
    (step : IdentityAscriptionRoot host before after) : Nonempty (PrincipalComputation host before after) := by
  cases step with
  | erase formed accepted identity =>
    rename_i goal written metadata checked
    let ascribed : SurfaceAt scope goal.form :=
      ⟨_, .convert goal.form (FibrantIso.identity goal.type) checked.term, rfl⟩
    have chosen : (SurfaceReading.ofDecorated checked.term).coerce host.lexical.conversions goal.form = some ascribed :=
      ((SurfaceReading.ofDecorated checked.term).coerce_exact host.lexical.conversions goal.form ascribed).mpr
        ⟨_, identity, rfl⟩
    have same : ascribed.member = checked.member := by
      apply section_eq_of_member
      exact Map.equal_of_apply_eq fun _ => rfl
    exact ⟨⟨.ofDecorated ascribed.term, .ofDecorated checked.term, .ascribeBuilt formed accepted chosen, accepted,
      ((SurfaceAt.literalReading ascribed).trans (congrArg (fun member => InferredMember.mk _ member goal.form) same)).trans
        (SurfaceAt.literalReading checked).symm⟩⟩

theorem IdentityAscriptionRoot.decreases {host : Host} {before after : CutSource scope decls}
    (step : IdentityAscriptionRoot host before after) : after.reductionWeight < before.reductionWeight := by
  cases step
  exact Nat.lt_succ_self _

def withIdentityAscriptions (base : RootRelation) (host : Host) : RootRelation :=
  ⟨fun first next => base.moves first next ∨ IdentityAscriptionRoot host first next⟩

theorem withIdentityAscriptions_sound {base : RootRelation} {host : Host} (prior : RootSound base host) :
    RootSound (withIdentityAscriptions base host) host := by
  intro _ _ _ _ _ _ edge
  rcases edge with earlier | erase
  · exact prior earlier
  · obtain ⟨calculation⟩ := erase.exact
    exact .principal calculation

theorem withIdentityAscriptions_decreases {base : RootRelation} {host : Host} (prior : RootLexDecreasing base) :
    RootLexDecreasing (withIdentityAscriptions base host) := by
  intro _ _ _ _ _ _ edge
  rcases edge with earlier | erase
  · exact prior earlier
  · exact .inl erase.decreases

def withOrdinaryRootJoins (host : Host) (rank : FormationRank) : RootRelation :=
  withAscriptionAliases (withIdentityAscriptions (withEndpointRepair host) host) host rank

theorem withOrdinaryRootJoins_sound (host : Host) (rank : FormationRank) : RootSound (withOrdinaryRootJoins host rank) host :=
  withAscriptionAliases_sound rank (withIdentityAscriptions_sound (withEndpointRepair_sound host))

theorem withOrdinaryRootJoins_stronglyNormalizing (host : Host) (rank : FormationRank) :
    WellFounded (fun next before : CutSource scope decls => ContextStep (withOrdinaryRootJoins host rank) before next) :=
  withAscriptionAliases_stronglyNormalizing rank (withIdentityAscriptions_decreases (withEndpointRepair_decreases host))

private def literalExpected (read : InferredMember context) : ExpectedType context :=
  ⟨read.type, read.formation⟩

private theorem literalGoal {goal : ExpectedType context} (checked : SurfaceAt scope goal.form) :
    literalExpected (SurfaceReading.ofDecorated checked.term).inferredMember = goal :=
  congrArg literalExpected (SurfaceAt.literalReading checked)

/-- Independently accepted built ascriptions of the same source body
can be compared using just equality of their complete readings.
The common literal goal and actual conversion are recovered. -/
theorem accepted_ascriptions_join (base : RootRelation) {host : Host} (rank : FormationRank)
    {left right : Expr .formation count scope.dimensionCount} {body : CutSource scope decls}
    {first next : SurfaceReading scope}
    (leftAt : Derives host (.ascribeBuilt left body) first) (rightAt : Derives host (.ascribeBuilt right body) next)
    (readings : first.inferredMember = next.inferredMember)
    (separates : rank left = rank right → left = right) :
    ReductionJoin (ContextStep (withAscriptionAliases base host rank)) (.ascribeBuilt left body) (.ascribeBuilt right body) := by
  cases leftAt with
  | ascribeBuilt leftType bodyAt chosen =>
    rename_i oldReading oldBody oldChecked
    cases rightAt with
    | ascribeBuilt rightType rightBody rightChosen =>
      rename_i newReading newBody newChecked
      rcases oldReading with ⟨oldGoal, oldMetadata⟩
      rcases newReading with ⟨newGoal, newMetadata⟩
      have sameGoal : oldGoal = newGoal := (literalGoal oldChecked).symm.trans
        ((congrArg literalExpected readings).trans (literalGoal newChecked))
      subst newGoal
      exact ascriptions_join_of_separated_key base host rank leftType rightType bodyAt chosen separates

/-- Whenever two principal steps leave ascriptions of the same
written operand, their literal goals and checked conversion agree.
The only extra rank premise concerns the competing written keys. -/
theorem PrincipalRoot.sameBodyAscriptions_join (rank : FormationRank) {host : Host}
    {source body : CutSource scope decls} {left right : Expr .formation count scope.dimensionCount}
    (first : PrincipalRoot host source (.ascribeBuilt left body))
    (next : PrincipalRoot host source (.ascribeBuilt right body))
    (separates : rank left = rank right → left = right) :
    ReductionJoin (ContextStep (withOrdinaryRootJoins host rank))
      (.ascribeBuilt left body) (.ascribeBuilt right body) := by
  obtain ⟨before⟩ := first.exact
  obtain ⟨after⟩ := next.exact
  let common := before.joinReadings after
  exact accepted_ascriptions_join (withIdentityAscriptions (withEndpointRepair host) host)
    rank common.sourceAt common.targetAt common.reads separates

theorem eraseIdentityAscription (rank : FormationRank) {host : Host} {goal : ExpectedType context}
    {written : Expr .formation count scope.dimensionCount} {metadata : Option (ExpectedType.StandardPathHead goal)}
    {body : CutSource scope decls} {checked : SurfaceAt scope goal.form}
    (formed : Forms host scope decls written ⟨goal, metadata⟩)
    (accepted : Derives host body (.ofDecorated checked.term))
    (identity : host.lexical.conversions.query checked.term.read.formation goal.form =
      some (FibrantIso.identity goal.type)) :
    ContextStep (withOrdinaryRootJoins host rank) (.ascribeBuilt written body) body :=
  .root (.inl (.inr (.erase formed accepted identity)))

def OrdinaryRootSource : {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {decls : VariableDeclarations scope} → CutSource scope decls → Prop
  | _, _, _, _, .apply _ _ | _, _, _, _, .first _ | _, _, _, _, .second _
  | _, _, _, _, .unglue _ => True
  | _, _, _, _, _ => False

def AnnotationKeysSeparate (rank : FormationRank) {localContext : Presheaf.{0}} {localCount : Nat}
    {localScope : Telescope localContext localCount} {localDecls : VariableDeclarations localScope} :
    CutSource localScope localDecls → CutSource localScope localDecls → Prop
  | .ascribeBuilt left _, .ascribeBuilt right _ => rank left = rank right → left = right
  | _, _ => True

private def BetaRootPair (host : Host) (source left right : CutSource scope decls) : Prop :=
  ∃ (domain : Small context) (head : Derivation context domain)
    (body : CutSource (.term scope domain) (decls.termExtension head)) (argument : CutSource scope decls),
    source = .apply (.lambda head body) argument ∧
      PrincipalRoot host (.apply (.lambda head body) argument) left ∧
      PrincipalRoot host (.apply (.lambda head body) argument) right

private theorem ordinary_root_cases (rank : FormationRank) {host : Host}
    {source left right : CutSource scope decls} (ordinary : OrdinaryRootSource source)
    (first : PrincipalRoot host source left) (next : PrincipalRoot host source right)
    (separates : AnnotationKeysSeparate rank left right) :
    BetaRootPair host source left right ∨ ReductionJoin (ContextStep (withOrdinaryRootJoins host rank)) left right := by
  cases first with
  | lambda body accepted chosen written =>
    cases next with
    | lambda bodyNext acceptedNext chosenNext writtenNext =>
      exact .inl ⟨_, _, _, _, rfl, .lambda body accepted chosen written,
        .lambda bodyNext acceptedNext chosenNext writtenNext⟩
  | first pair formed =>
    cases next with
    | first nextPair nextFormed =>
      exact .inr (PrincipalRoot.sameBodyAscriptions_join rank (.first pair formed) (.first nextPair nextFormed) separates)
  | second pair formed =>
    cases next with
    | second nextPair nextFormed =>
      exact .inr (PrincipalRoot.sameBodyAscriptions_join rank (.second pair formed) (.second nextPair nextFormed) separates)
  | unglue boundary formed baseAt partAt =>
    cases next with
    | unglue nextBoundary nextFormed nextBase nextPart =>
      exact .inr (PrincipalRoot.sameBodyAscriptions_join rank (.unglue boundary formed baseAt partAt)
        (.unglue nextBoundary nextFormed nextBase nextPart) separates)
    | unglueIdentity _ nextBase _ identity =>
      exact .inr ⟨_, .single (eraseIdentityAscription rank formed nextBase identity), .refl _⟩
  | unglueIdentity _ baseAt _ identity =>
    cases next with
    | unglue _ formed _ _ =>
      exact .inr ⟨_, .refl _, .single (eraseIdentityAscription rank formed baseAt identity)⟩
    | unglueIdentity _ _ _ _ =>
      exact .inr ⟨_, .refl _, .refl _⟩
  | _ => cases ordinary

/-- The identity and alias rules already join both projections and
unglue. Without explicit script normalization, the lambda case
can still be compared by the existing exact script equivalence. -/
theorem PrincipalRoot.ordinary_join_or_script (rank : FormationRank) {host : Host}
    {source left right : CutSource scope decls} (ordinary : OrdinaryRootSource source)
    (first : PrincipalRoot host source left) (next : PrincipalRoot host source right)
    (separates : AnnotationKeysSeparate rank left right) :
    ScriptEquivalent left right ∨ ReductionJoin (ContextStep (withOrdinaryRootJoins host rank)) left right := by
  rcases ordinary_root_cases rank ordinary first next separates with beta | complete
  · obtain ⟨_, head, body, _, _, fromFirst, fromNext⟩ := beta
    cases fromFirst with
    | lambda _ accepted chosen written =>
      cases fromNext with
      | lambda _ acceptedNext chosenNext writtenNext =>
        exact .inl (lambda_script_equivalent head body accepted acceptedNext chosen chosenNext written writtenNext)
  · exact .inr complete

section BetaScripts

open Lexical (SubstitutionContext)

/-- Replace the script of a checked single-term cut by a fixed
representative of its actual map. No arbitrary written substitution
or geometric data are changed. -/
inductive CanonicalBetaScriptRoot (host : Host) : {context : Presheaf.{0}} → {count : Nat} →
    {scope : Telescope context count} → {decls : VariableDeclarations scope} →
    CutSource scope decls → CutSource scope decls → Prop
  | reset {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count} {decls : VariableDeclarations scope}
      {domain : Small context} (head : Derivation context domain) {used : SurfaceAt scope head}
      {body : CutSource (.term scope domain) (decls.termExtension head)}
      {reading : SurfaceReading (.term scope domain)} (checked : Derives host body reading)
      {argument : CutSource scope decls} {argumentRead : SurfaceReading scope}
      (argumentAt : Derives host argument argumentRead)
      (chosen : argumentRead.coerce host.lexical.conversions head = some used)
      {script : LexicalTerm count scope.dimensionCount} (different : script ≠ .name 0) :
      CanonicalBetaScriptRoot host (.cut (SubstitutionContext.singleTerm decls head script used.member) body)
        (.cut (SubstitutionContext.singleTerm decls head (.name 0) used.member) body)

theorem CanonicalBetaScriptRoot.exact {host : Host} {before after : CutSource scope decls}
    (step : CanonicalBetaScriptRoot host before after) : Nonempty (PrincipalComputation host before after) := by
  cases step with
  | reset _ checked _ _ _ => exact ⟨⟨_, _, .cut checked, .cut checked, rfl⟩⟩

theorem CanonicalBetaScriptRoot.scriptEquivalent {host : Host} {before after : CutSource scope decls}
    (step : CanonicalBetaScriptRoot host before after) : ScriptEquivalent before after := by
  cases step with
  | reset head _ argumentAt chosen _ =>
    exact lambda_script_equivalent head _ argumentAt argumentAt chosen chosen _ _

def canonicalBetaScriptRules (host : Host) : RootRelation := ⟨CanonicalBetaScriptRoot host⟩

private def unionRoot (first next : RootRelation) : RootRelation :=
  ⟨fun before after => first.moves before after ∨ next.moves before after⟩

def withCanonicalBetaScripts (base : RootRelation) (host : Host) : RootRelation :=
  unionRoot base (canonicalBetaScriptRules host)

theorem withCanonicalBetaScripts_sound {base : RootRelation} {host : Host} (prior : RootSound base host) :
    RootSound (withCanonicalBetaScripts base host) host := by
  intro _ _ _ _ _ _ move
  rcases move with earlier | canonical
  · exact prior earlier
  · obtain ⟨checked⟩ := canonical.exact
    exact .principal checked

theorem ContextStep.withCanonicalScripts {base : RootRelation} {host : Host}
    {before after : CutSource scope decls} (step : ContextStep base before after) :
    ContextStep (withCanonicalBetaScripts base host) before after := by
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
  | pathLower family high body _ ih => exact .pathLower family high body ih
  | pathUpper family low body _ ih => exact .pathUpper family low body ih
  | pathBody family low high _ ih => exact .pathBody family low high ih
  | pathApply pos _ ih => exact .pathApply pos ih
  | glueBase formed part _ ih => exact .glueBase formed part ih
  | gluePart formed base _ ih => exact .gluePart formed base ih
  | unglue _ ih => exact .unglue ih
  | composeCap family guards walls _ ih => exact .composeCap family guards walls ih
  | composeWall family cap guards index _ others ih => exact .composeWall family cap guards index ih others

private theorem betaScript_join_toCanonical {base : RootRelation} {host : Host}
    {domain : Small context} (head : Derivation context domain) {used : SurfaceAt scope head}
    {body : CutSource (.term scope domain) (decls.termExtension head)}
    {reading : SurfaceReading (.term scope domain)} (checked : Derives host body reading)
    {argument : CutSource scope decls} {argumentRead : SurfaceReading scope}
    (argumentAt : Derives host argument argumentRead)
    (chosen : argumentRead.coerce host.lexical.conversions head = some used)
    (script : LexicalTerm count scope.dimensionCount) :
    ContextSteps (withCanonicalBetaScripts base host) (.cut (SubstitutionContext.singleTerm decls head script used.member) body)
      (.cut (SubstitutionContext.singleTerm decls head (.name 0) used.member) body) := by
  classical
  by_cases same : script = .name 0
  · subst script
    exact .refl _
  · exact .single (.root (.inr (.reset head checked argumentAt chosen same)))

/-- Two actual beta choices join literally by canonicalizing only
the written script. Deterministic operand checking and conversion
fix the section that the cut actually substitutes. -/
theorem PrincipalRoot.lambda_join {base : RootRelation} {host : Host} {domain : Small context}
    {head : Derivation context domain} {body : CutSource (.term scope domain) (decls.termExtension head)}
    {argument left right : CutSource scope decls}
    (first : PrincipalRoot host (.apply (.lambda head body) argument) left)
    (next : PrincipalRoot host (.apply (.lambda head body) argument) right) :
    ReductionJoin (ContextStep (withCanonicalBetaScripts base host)) left right := by
  cases first with
  | lambda bodyAt argumentAt chosen script =>
    cases next with
    | lambda nextBodyAt nextArgumentAt nextChosen nextScript =>
      have operands := sameReading argumentAt nextArgumentAt
      cases operands
      have used := Option.some.inj (chosen.symm.trans nextChosen)
      cases used
      exact ⟨_, betaScript_join_toCanonical head bodyAt argumentAt chosen script,
        betaScript_join_toCanonical head nextBodyAt nextArgumentAt nextChosen nextScript⟩

private def scriptEntryCost : {n d : Nat} → LexicalTerm n d → Nat
  | _, _, .name 0 => 0
  | _, _, _ => 1

private theorem scriptEntryCost_noncanonical {n d : Nat} {script : LexicalTerm n d}
    (different : script ≠ .name 0) : scriptEntryCost script = 1 := by
  cases script with
  | name label => cases label <;> first | rfl | contradiction
  | _ => rfl

/-- Count noncanonical ordinary script entries at each explicit cut.
The count is a ranking device. The normalization rule itself acts
only on a single-term cut justified by actual beta premises. -/
def betaScriptCost : {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {decls : VariableDeclarations scope} → CutSource scope decls → Nat
  | _, _, _, _, .ascribe _ _ | _, _, _, _, .ascribeCode _ _
  | _, _, _, _, .name _ | _, _, _, _, .variable _ => 0
  | _, _, _, _, .cut ctx body =>
    body.betaScriptCost + wallWeight (fun i => scriptEntryCost (ctx.written.variable i))
  | _, _, _, _, .ascribeBuilt _ body | _, _, _, _, .ascribeBuiltCode _ body
  | _, _, _, _, .lambda _ body | _, _, _, _, .pathAbstract body
  | _, _, _, _, .first body | _, _, _, _, .second body
  | _, _, _, _, .pathApply body _ | _, _, _, _, .unglue body => body.betaScriptCost
  | _, _, _, _, .apply lhs rhs | _, _, _, _, .pair _ _ lhs rhs | _, _, _, _, .glue _ lhs rhs =>
    lhs.betaScriptCost + rhs.betaScriptCost
  | _, _, _, _, .pathAt _ lower upper body => lower.betaScriptCost + upper.betaScriptCost + body.betaScriptCost
  | _, _, _, _, .compose _ cap _ walls => cap.betaScriptCost + wallWeight (fun i => (walls i).betaScriptCost)

theorem ContextStep.betaScripts_descend (rank : FormationRank) {host : Host}
    {before after : CutSource scope decls} (step : ContextStep (canonicalBetaScriptRules host) before after) :
    after.preorderWord = before.preorderWord ∧ ascriptionCost rank after = ascriptionCost rank before ∧
      after.betaScriptCost < before.betaScriptCost := by
  induction step
  case root guide =>
    cases guide with
    | reset head checked argument chosen different =>
      rename_i localContext localCount localScope localDecls domain used body bodyRead arg argRead script
      refine ⟨rfl, rfl, ?_⟩
      let suffix := wallWeight (fun i : Fin localCount =>
        scriptEntryCost (.variable i : LexicalTerm localCount localScope.dimensionCount))
      change body.betaScriptCost + (0 + suffix) < body.betaScriptCost + (scriptEntryCost script + suffix)
      rw [scriptEntryCost_noncanonical different]
      omega
  case composeWall family cap guards before after index _ others ih =>
    have sameWords : (fun i => (after i).preorderWord) = fun i => (before i).preorderWord := by
      funext i
      by_cases selected : i = index
      · subst i
        exact ih.1
      · exact congrArg preorderWord (others i selected).symm
    have sameCosts : (fun i => ascriptionCost rank (after i)) = fun i => ascriptionCost rank (before i) := by
      funext i
      by_cases selected : i = index
      · subst i
        exact ih.2.1
      · exact congrArg (ascriptionCost rank) (others i selected).symm
    refine ⟨by simp only [preorderWord, sameWords], by simp only [ascriptionCost, sameCosts], ?_⟩
    simp only [betaScriptCost]
    exact Nat.add_lt_add_left (wallWeight_lt_at index ih.2.2 (fun i different => congrArg betaScriptCost (others i different))) _
  all_goals simp only [preorderWord, ascriptionCost, betaScriptCost] at *
  all_goals refine ⟨?_, ?_, ?_⟩
  all_goals first | simp_all only | omega

private theorem ContextStep.splitUnionRoot {first next : RootRelation} {before after : CutSource scope decls}
    (step : ContextStep (unionRoot first next) before after) :
    ContextStep first before after ∨ ContextStep next before after := by
  induction step with
  | root choice => exact choice.imp ContextStep.root ContextStep.root
  | ascribeBuilt type _ ih => exact ih.imp (ContextStep.ascribeBuilt type) (ContextStep.ascribeBuilt type)
  | ascribeBuiltCode code _ ih => exact ih.imp (ContextStep.ascribeBuiltCode code) (ContextStep.ascribeBuiltCode code)
  | cut ctx _ ih => exact ih.imp (ContextStep.cut ctx) (ContextStep.cut ctx)
  | lambda head _ ih => exact ih.imp (ContextStep.lambda head) (ContextStep.lambda head)
  | applyFn arg _ ih => exact ih.imp (ContextStep.applyFn arg) (ContextStep.applyFn arg)
  | applyArg fn _ ih => exact ih.imp (ContextStep.applyArg fn) (ContextStep.applyArg fn)
  | pairLeft head tail right _ ih => exact ih.imp (ContextStep.pairLeft head tail right) (ContextStep.pairLeft head tail right)
  | pairRight head tail left _ ih => exact ih.imp (ContextStep.pairRight head tail left) (ContextStep.pairRight head tail left)
  | first _ ih => exact ih.imp ContextStep.first ContextStep.first
  | second _ ih => exact ih.imp ContextStep.second ContextStep.second
  | pathAbstract _ ih => exact ih.imp ContextStep.pathAbstract ContextStep.pathAbstract
  | pathLower family high body _ ih =>
    exact ih.imp (ContextStep.pathLower family high body) (ContextStep.pathLower family high body)
  | pathUpper family low body _ ih =>
    exact ih.imp (ContextStep.pathUpper family low body) (ContextStep.pathUpper family low body)
  | pathBody family low high _ ih =>
    exact ih.imp (ContextStep.pathBody family low high) (ContextStep.pathBody family low high)
  | pathApply pos _ ih => exact ih.imp (ContextStep.pathApply pos) (ContextStep.pathApply pos)
  | glueBase formed part _ ih => exact ih.imp (ContextStep.glueBase formed part) (ContextStep.glueBase formed part)
  | gluePart formed base _ ih => exact ih.imp (ContextStep.gluePart formed base) (ContextStep.gluePart formed base)
  | unglue _ ih => exact ih.imp ContextStep.unglue ContextStep.unglue
  | composeCap family guards walls _ ih =>
    exact ih.imp (ContextStep.composeCap family guards walls) (ContextStep.composeCap family guards walls)
  | composeWall family cap guards index _ others ih =>
    exact ih.imp (fun child => .composeWall family cap guards index child others)
      (fun child => .composeWall family cap guards index child others)

private abbrev AscriptionOrder := Prod.Lex (Prod.Lex Nat.lt Nat.lt) Nat.lt

private theorem equal_lex_of_equal_word {before after : CutSource scope decls}
    (words : after.preorderWord = before.preorderWord) : after.lexRank = before.lexRank :=
  Prod.ext ((preorderWord_length after).symm.trans ((congrArg List.length words).trans (preorderWord_length before)))
    (congrArg preorderValue words)

/-- The lexicographic structural rank and the annotation rank suffice
for checked aliases without using the spelling of a cut script. -/
theorem ContextStep.ascriptionRank_decreases (rank : FormationRank) {base : RootRelation} {host : Host}
    (decreases : RootLexDecreasing base)
    {before after : CutSource scope decls} (step : ContextStep (withAscriptionAliases base host rank) before after) :
    AscriptionOrder (ascriptionRank rank after) (ascriptionRank rank before) := by
  rcases (ContextStep.splitUnionRoot (next := ascriptionAliasRules host rank) step) with kept | alias
  · exact .left _ _ (kept.decreasesLex decreases).toProdLex
  · obtain ⟨words, less⟩ := alias.ascriptionAlias_descends
    change AscriptionOrder (after.lexRank, ascriptionCost rank after) (before.lexRank, ascriptionCost rank before)
    rw [equal_lex_of_equal_word words]
    exact .right _ less

def canonicalOrdinaryRules (host : Host) (rank : FormationRank) : RootRelation :=
  withCanonicalBetaScripts (withOrdinaryRootJoins host rank) host

theorem canonicalOrdinaryRules_sound (host : Host) (rank : FormationRank) : RootSound (canonicalOrdinaryRules host rank) host :=
  withCanonicalBetaScripts_sound (withOrdinaryRootJoins_sound host rank)

def canonicalOrdinaryRank (rank : FormationRank) (term : CutSource scope decls) : ((Nat × Nat) × Nat) × Nat :=
  (ascriptionRank rank term, term.betaScriptCost)

/-- Established rules decrease one of the original three ranks.
Script normalization leaves those ranks fixed and decreases the
fourth in every term context, including ordered whole walls. -/
theorem ContextStep.canonicalOrdinaryRank_decreases {host : Host} {rank : FormationRank}
    {before after : CutSource scope decls} (step : ContextStep (canonicalOrdinaryRules host rank) before after) :
    Prod.Lex (Prod.Lex (Prod.Lex Nat.lt Nat.lt) Nat.lt) Nat.lt
      (canonicalOrdinaryRank rank after) (canonicalOrdinaryRank rank before) := by
  rcases ContextStep.splitUnionRoot (next := canonicalBetaScriptRules host) step with prior | scripts
  · exact Prod.Lex.left _ _ (prior.ascriptionRank_decreases rank
      (withIdentityAscriptions_decreases (withEndpointRepair_decreases host)))
  · obtain ⟨words, annotations, less⟩ := scripts.betaScripts_descend rank
    have same : ascriptionRank rank after = ascriptionRank rank before :=
      Prod.ext (equal_lex_of_equal_word words) annotations
    change Prod.Lex AscriptionOrder Nat.lt (ascriptionRank rank after, after.betaScriptCost)
      (ascriptionRank rank before, before.betaScriptCost)
    rw [same]
    exact .right _ less

theorem canonicalOrdinaryRules_stronglyNormalizing (host : Host) (rank : FormationRank) :
    WellFounded (fun after before : CutSource scope decls => ContextStep (canonicalOrdinaryRules host rank) before after) :=
  Subrelation.wf (fun step => step.canonicalOrdinaryRank_decreases) (InvImage.wf (canonicalOrdinaryRank rank)
    (Prod.lex (Prod.lex (Prod.lex Nat.lt_wfRel Nat.lt_wfRel) Nat.lt_wfRel) Nat.lt_wfRel).wf)

/-- The canonical script and identity-ascription rules give literal
joins for all original ordinary root/root overlaps. For two written
annotations, a tie of their ranks must identify their written keys. -/
theorem PrincipalRoot.ordinary_join (rank : FormationRank) {host : Host}
    {source left right : CutSource scope decls} (ordinary : OrdinaryRootSource source)
    (first : PrincipalRoot host source left) (next : PrincipalRoot host source right)
    (separates : AnnotationKeysSeparate rank left right) :
    ReductionJoin (ContextStep (canonicalOrdinaryRules host rank)) left right := by
  rcases ordinary_root_cases rank ordinary first next separates with beta | complete
  · obtain ⟨_, _, _, _, _, fromFirst, fromNext⟩ := beta
    exact fromFirst.lambda_join fromNext
  · exact complete.map id (fun move => move.withCanonicalScripts)

end BetaScripts

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

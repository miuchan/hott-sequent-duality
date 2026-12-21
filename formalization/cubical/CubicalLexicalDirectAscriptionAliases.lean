import CubicalLexicalDirectEndpointRepair
import CubicalContextualMixedPeaks

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionJoin ReductionPath)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count} {decls : VariableDeclarations scope}

/-- An externally chosen order on written formations. Only the rank
of a written type annotation enters the administrative measure. -/
abbrev FormationRank := {n d : Nat} → Expr .formation n d → Nat

def nameRank : FormationRank
  | _, _, .name label => label
  | _, _, _ => 0

theorem nameRank_inj {n d : Nat} {left right : Nat}
    (equal : nameRank (.name (terms := n) (dimensions := d) left) = nameRank (.name (terms := n) (dimensions := d) right)) : left = right :=
  equal

/-- Rename a checked built annotation while retaining its literal
expected type and derived operand, including the actual conversion.
The Path metadata of the two type readings may differ. -/
inductive AscriptionAliasRoot (host : Host) (rank : FormationRank) : {context : Presheaf.{0}} → {count : Nat} →
    {scope : Telescope context count} → {decls : VariableDeclarations scope} →
    CutSource scope decls → CutSource scope decls → Prop
  | changeType {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {before after : Expr .formation count scope.dimensionCount}
      {goal : ExpectedType context} {oldPath newPath : Option (ExpectedType.StandardPathHead goal)}
      {body : CutSource scope decls} {original : SurfaceReading scope} {checked : SurfaceAt scope goal.form}
      (oldType : Forms host scope decls before ⟨goal, oldPath⟩)
      (newType : Forms host scope decls after ⟨goal, newPath⟩)
      (operand : Derives host body original)
      (chosen : original.coerce host.lexical.conversions goal.form = some checked)
      (smaller : rank after < rank before) :
      AscriptionAliasRoot host rank (.ascribeBuilt before body) (.ascribeBuilt after body)

theorem AscriptionAliasRoot.exact {host : Host} {rank : FormationRank} {first next : CutSource scope decls}
    (edge : AscriptionAliasRoot host rank first next) : Nonempty (CutBoundary.PrincipalComputation host first next) := by
  cases edge with
  | changeType oldType newType operand chosen _ =>
    exact ⟨⟨_, _, .ascribeBuilt oldType operand chosen, .ascribeBuilt newType operand chosen, rfl⟩⟩

theorem AscriptionAliasRoot.compile_eq {host : Host} {rank : FormationRank} {first next : CutSource scope decls}
    (edge : AscriptionAliasRoot host rank first next) : compile host first = compile host next := by
  cases edge with
  | changeType oldType newType operand chosen _ =>
    exact congrArg (Option.map (fun item => ParameterSurface.decorated item.term))
      ((Derives.ascribeBuilt oldType operand chosen).accepts.trans (Derives.ascribeBuilt newType operand chosen).accepts.symm)

/-- The tertiary rank adds the ranks of the written type annotations.
The Kan sum uses exactly the same dependent row order as reduction. -/
def ascriptionCost (rank : FormationRank) : {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {decls : VariableDeclarations scope} → CutSource scope decls → Nat
  | _, _, _, _, .ascribe _ _ | _, _, _, _, .ascribeCode _ _
  | _, _, _, _, .name _ | _, _, _, _, .variable _ => 0
  | _, _, _, _, .ascribeBuilt type child => ascriptionCost rank child + rank type
  | _, _, _, _, .ascribeBuiltCode _ child | _, _, _, _, .first child | _, _, _, _, .second child
  | _, _, _, _, .pathApply child _ | _, _, _, _, .unglue child | _, _, _, _, .cut _ child
  | _, _, _, _, .lambda _ child | _, _, _, _, .pathAbstract child => ascriptionCost rank child
  | _, _, _, _, .apply left right | _, _, _, _, .pair _ _ left right | _, _, _, _, .glue _ left right =>
    ascriptionCost rank left + ascriptionCost rank right
  | _, _, _, _, .pathAt _ lower upper body => ascriptionCost rank lower + ascriptionCost rank upper + ascriptionCost rank body
  | _, _, _, _, .compose _ cap _ walls => ascriptionCost rank cap + wallWeight (fun i => ascriptionCost rank (walls i))

def ascriptionAliasRules (host : Host) (rank : FormationRank) : RootRelation := ⟨AscriptionAliasRoot host rank⟩

def withAscriptionAliases (base : RootRelation) (host : Host) (rank : FormationRank) : RootRelation :=
  ⟨fun first next => base.moves first next ∨ AscriptionAliasRoot host rank first next⟩

theorem withAscriptionAliases_sound {base : RootRelation} {host : Host} (rank : FormationRank) (sound : RootSound base host) :
    RootSound (withAscriptionAliases base host rank) host := by
  intro localContext localCount localScope localDecls first next move
  rcases move with prior | alternative
  · exact sound prior
  · obtain ⟨actual⟩ := alternative.exact
    exact .principal actual

private theorem ContextStep.splitAscriptionAliases {base : RootRelation} {host : Host} {rank : FormationRank}
    {first next : CutSource scope decls} (move : ContextStep (withAscriptionAliases base host rank) first next) :
    ContextStep base first next ∨ ContextStep (ascriptionAliasRules host rank) first next := by
  induction move with
  | root choice => exact choice.imp ContextStep.root ContextStep.root
  | ascribeBuilt type _ ih => exact ih.imp (ContextStep.ascribeBuilt type) (ContextStep.ascribeBuilt type)
  | ascribeBuiltCode code _ ih => exact ih.imp (ContextStep.ascribeBuiltCode code) (ContextStep.ascribeBuiltCode code)
  | cut ctx _ ih => exact ih.imp (ContextStep.cut ctx) (ContextStep.cut ctx)
  | lambda head _ ih => exact ih.imp (ContextStep.lambda head) (ContextStep.lambda head)
  | applyFn arg _ ih => exact ih.imp (ContextStep.applyFn arg) (ContextStep.applyFn arg)
  | applyArg fn _ ih => exact ih.imp (ContextStep.applyArg fn) (ContextStep.applyArg fn)
  | pairLeft head tail rhs _ ih => exact ih.imp (ContextStep.pairLeft head tail rhs) (ContextStep.pairLeft head tail rhs)
  | pairRight head tail lhs _ ih => exact ih.imp (ContextStep.pairRight head tail lhs) (ContextStep.pairRight head tail lhs)
  | first _ ih => exact ih.imp ContextStep.first ContextStep.first
  | second _ ih => exact ih.imp ContextStep.second ContextStep.second
  | pathAbstract _ ih => exact ih.imp ContextStep.pathAbstract ContextStep.pathAbstract
  | pathLower family upper body _ ih =>
    exact ih.imp (ContextStep.pathLower family upper body) (ContextStep.pathLower family upper body)
  | pathUpper family lower body _ ih =>
    exact ih.imp (ContextStep.pathUpper family lower body) (ContextStep.pathUpper family lower body)
  | pathBody family lower upper _ ih =>
    exact ih.imp (ContextStep.pathBody family lower upper) (ContextStep.pathBody family lower upper)
  | pathApply pos _ ih => exact ih.imp (ContextStep.pathApply pos) (ContextStep.pathApply pos)
  | glueBase formed part _ ih => exact ih.imp (ContextStep.glueBase formed part) (ContextStep.glueBase formed part)
  | gluePart formed base _ ih => exact ih.imp (ContextStep.gluePart formed base) (ContextStep.gluePart formed base)
  | unglue _ ih => exact ih.imp ContextStep.unglue ContextStep.unglue
  | composeCap family guards walls _ ih =>
    exact ih.imp (ContextStep.composeCap family guards walls) (ContextStep.composeCap family guards walls)
  | composeWall family cap guards index _ others ih =>
    exact ih.imp (fun step => .composeWall family cap guards index step others)
      (fun step => .composeWall family cap guards index step others)

/-- An alias keeps the original constructor word and decreases the
tertiary cost even under any binder, face or actual dependent wall. -/
theorem ContextStep.ascriptionAlias_descends {host : Host} {rank : FormationRank} {first next : CutSource scope decls}
    (move : ContextStep (ascriptionAliasRules host rank) first next) :
    next.preorderWord = first.preorderWord ∧ ascriptionCost rank next < ascriptionCost rank first := by
  induction move
  case root chosen =>
    cases chosen with
    | changeType _ _ _ _ smaller => exact ⟨rfl, Nat.add_lt_add_left smaller _⟩
  case composeWall family cap guards before after index _ others ih =>
    have words : (fun i => (after i).preorderWord) = (fun i => (before i).preorderWord) := by
      funext i
      by_cases selected : i = index
      · subst i
        exact ih.1
      · exact congrArg preorderWord (others i selected).symm
    refine ⟨by simp only [preorderWord, words], ?_⟩
    simp only [ascriptionCost]
    exact Nat.add_lt_add_left
      (wallWeight_lt_at index ih.2 (fun i different => congrArg (ascriptionCost rank) (others i different))) _
  all_goals simp only [preorderWord, ascriptionCost] at *
  all_goals constructor
  all_goals first | simp_all only | omega

def ascriptionRank (rank : FormationRank) (term : CutSource scope decls) : (Nat × Nat) × Nat :=
  (term.lexRank, ascriptionCost rank term)

/-- Extend any relation already decreasing the structural and preorder
rank. The tertiary measure is used just for annotation changes. -/
theorem withAscriptionAliases_stronglyNormalizing {base : RootRelation} {host : Host} (rank : FormationRank)
    (decreases : RootLexDecreasing base) :
    WellFounded (fun next first : CutSource scope decls => ContextStep (withAscriptionAliases base host rank) first next) := by
  apply Subrelation.wf _ (InvImage.wf (ascriptionRank rank) (Prod.lex (Prod.lex Nat.lt_wfRel Nat.lt_wfRel) Nat.lt_wfRel).wf)
  intro next first move
  rcases move.splitAscriptionAliases with prior | alias
  · exact Prod.Lex.left _ _ (prior.decreasesLex decreases).toProdLex
  · obtain ⟨same, less⟩ := alias.ascriptionAlias_descends
    have sizes : next.reductionWeight = first.reductionWeight :=
      (preorderWord_length next).symm.trans ((congrArg List.length same).trans (preorderWord_length first))
    have priorRank : next.lexRank = first.lexRank := Prod.ext sizes (congrArg preorderValue same)
    change Prod.Lex (Prod.Lex Nat.lt Nat.lt) Nat.lt (next.lexRank, ascriptionCost rank next) (first.lexRank, ascriptionCost rank first)
    rw [priorRank]
    exact Prod.Lex.right _ less

/-- For any chosen natural ranking it suffices to separate the keys of
these two annotations. Both can use the same checked body conversion. -/
theorem ascriptions_join_of_separated_key (base : RootRelation) (host : Host) (rank : FormationRank)
    {left right : Expr .formation count scope.dimensionCount} {goal : ExpectedType context}
    {beforePath nextPath : Option (ExpectedType.StandardPathHead goal)}
    (leftAt : Forms host scope decls left ⟨goal, beforePath⟩) (rightAt : Forms host scope decls right ⟨goal, nextPath⟩)
    {body : CutSource scope decls} {original : SurfaceReading scope} {checked : SurfaceAt scope goal.form}
    (operand : Derives host body original) (chosen : original.coerce host.lexical.conversions goal.form = some checked)
    (separates : rank left = rank right → left = right) :
    ReductionJoin (ContextStep (withAscriptionAliases base host rank)) (.ascribeBuilt left body) (.ascribeBuilt right body) := by
  rcases Nat.lt_trichotomy (rank left) (rank right) with less | equal | greater
  · exact ⟨_, .refl _, .single (.root (.inr (.changeType rightAt leftAt operand chosen less)))⟩
  · cases separates equal
    exact ⟨_, .refl _, .refl _⟩
  · exact ⟨_, .single (.root (.inr (.changeType leftAt rightAt operand chosen greater))), .refl _⟩

/-- Two exact checked aliases of the same body join at the lesser
name. In particular the continuation of an endpoint fork need not
choose a unique spelling of its exact endpoint type. -/
theorem named_ascriptions_join (base : RootRelation) (host : Host) {left right : Nat} {goal : ExpectedType context}
    {beforePath nextPath : Option (ExpectedType.StandardPathHead goal)}
    (leftAt : Forms host scope decls (.name (kind := .formation) left) ⟨goal, beforePath⟩)
    (rightAt : Forms host scope decls (.name (kind := .formation) right) ⟨goal, nextPath⟩)
    {body : CutSource scope decls} {original : SurfaceReading scope} {checked : SurfaceAt scope goal.form}
    (operand : Derives host body original) (chosen : original.coerce host.lexical.conversions goal.form = some checked) :
    ReductionJoin (ContextStep (withAscriptionAliases base host nameRank))
      (.ascribeBuilt (.name left) body) (.ascribeBuilt (.name right) body) := by
  exact ascriptions_join_of_separated_key base host nameRank leftAt rightAt operand chosen
    (fun equal => congrArg (fun label => Expr.name (kind := .formation) label) (nameRank_inj equal))

/-- Starting with an actual accepted ascription, recover its selected
conversion directly, then orient the two checked type names. -/
theorem named_ascriptions_join_of_acceptance (base : RootRelation) (host : Host)
    {left right : Nat} {goal : ExpectedType context} {body : CutSource scope decls} {read : SurfaceReading scope}
    (leftDeclared : host.lexical.typeName scope left = some goal)
    (rightDeclared : host.lexical.typeName scope right = some goal)
    (accepted : eliminate host (.ascribeBuilt (.name left) body) = some read) :
    ReductionJoin (ContextStep (withAscriptionAliases base host nameRank))
      (.ascribeBuilt (.name left) body) (.ascribeBuilt (.name right) body) := by
  let oldType : Forms host scope decls (.name (kind := .formation) left) ⟨goal, none⟩ := .typeName leftDeclared
  let newType : Forms host scope decls (.name (kind := .formation) right) ⟨goal, none⟩ := .typeName rightDeclared
  rw [eliminate, oldType.accepts] at accepted
  simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at accepted
  obtain ⟨original, input, checked, chosen, _⟩ := accepted
  exact named_ascriptions_join base host oldType newType (eliminate_reflects host body original input) chosen

/-- The repaired endpoint relation extends with ordered name aliases
without losing strong normalization or its checked reading law. -/
theorem endpointRepair_withNameAliases_stronglyNormalizing (host : Host) :
    WellFounded (fun next first : CutSource scope decls => ContextStep (withAscriptionAliases (withEndpointRepair host) host nameRank) first next) :=
  withAscriptionAliases_stronglyNormalizing nameRank (withEndpointRepair_decreases host)

theorem endpointRepair_withNameAliases_sound (host : Host) :
    RootSound (withAscriptionAliases (withEndpointRepair host) host nameRank) host :=
  withAscriptionAliases_sound nameRank (withEndpointRepair_sound host)

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

import CubicalLexicalDirectOrientedEmptyAliases

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {host : Host}

private def sealAtRoot (host : Host) (term : CutSource scope decls) : Prop :=
  ∃ (goal : ExpectedType context) (empty : EmptyCubeContext context)
    (quote : EmptyQuotePresentation host decls goal empty), term = quote.quote

/-- A literal quotation at one actual occurrence. Every recursive
clause follows the actual scoped operand, including the selected
whole row of a dependent Kan table. -/
private def sealOccurs (host : Host) : {context : Presheaf.{0}} → {count : Nat} →
    {scope : Telescope context count} → {decls : VariableDeclarations scope} → CutSource scope decls → Prop
  | _, _, _, _, term => sealAtRoot host term ∨
    match term with
    | .ascribeBuilt _ body | .ascribeBuiltCode _ body | .first body | .second body
    | .pathApply body _ | .unglue body => sealOccurs host body
    | .cut _ body => sealOccurs host body
    | .lambda _ body => sealOccurs host body
    | .pathAbstract body => sealOccurs host body
    | .apply fn arg | .pair _ _ fn arg => sealOccurs host fn ∨ sealOccurs host arg
    | .pathAt _ lower upper body => sealOccurs host lower ∨ sealOccurs host upper ∨ sealOccurs host body
    | .glue _ base part => sealOccurs host base ∨ sealOccurs host part
    | .compose _ cap _ walls => sealOccurs host cap ∨ ∃ i, sealOccurs host (walls i)
    | _ => False

private theorem sealOccurs_of_step {first next : CutSource scope decls}
    (entered : ContextStep (writtenEmptySealRules host) first next) : sealOccurs host next := by
  induction entered with
  | root chosen =>
    cases chosen with
    | quote presentation _ => exact .inl ⟨_, _, presentation, rfl⟩
  | ascribeBuilt _ _ ih | ascribeBuiltCode _ _ ih | cut _ _ ih | lambda _ _ ih
  | first _ ih | second _ ih | pathAbstract _ ih | pathApply _ _ ih | unglue _ ih =>
    exact .inr ih
  | applyFn _ _ ih | pairLeft _ _ _ _ ih | glueBase _ _ _ ih | pathLower _ _ _ _ ih
  | composeCap _ _ _ _ ih => exact .inr (.inl ih)
  | applyArg _ _ ih | pairRight _ _ _ _ ih | gluePart _ _ _ ih => exact .inr (.inr ih)
  | pathUpper _ _ _ _ ih => exact .inr (.inr (.inl ih))
  | pathBody _ _ _ _ ih => exact .inr (.inr (.inr ih))
  | composeWall _ _ _ index _ _ ih => exact .inr (.inr ⟨index, ih⟩)

private theorem sealOccurs_self {term : CutSource scope decls}
    (found : sealOccurs host term) : ContextStep (writtenEmptySealRules host) term term := by
  have reflexive {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {term : CutSource scope decls}
      (found : sealAtRoot host term) : ContextStep (writtenEmptySealRules host) term term := by
    obtain ⟨_, _, quote, rfl⟩ := found
    exact .root (.quote quote (quote.emptyFaceRoot quote.checks (congrArg inferredExpected quote.reading_exact)))
  induction term with
  | ascribeBuilt type body ih => exact found.elim reflexive (fun below => .ascribeBuilt type (ih below))
  | ascribeBuiltCode code body ih => exact found.elim reflexive (fun below => .ascribeBuiltCode code (ih below))
  | cut ctx body ih => exact found.elim reflexive (fun below => .cut ctx (ih below))
  | lambda head body ih => exact found.elim reflexive (fun below => .lambda head (ih below))
  | apply fn arg fnIH argIH =>
    exact found.elim reflexive (fun below => below.elim (fun left => .applyFn arg (fnIH left))
      (fun right => .applyArg fn (argIH right)))
  | pair head tail first next firstIH nextIH =>
    exact found.elim reflexive (fun below => below.elim (fun left => .pairLeft head tail next (firstIH left))
      (fun right => .pairRight head tail first (nextIH right)))
  | first body ih => exact found.elim reflexive (fun below => .first (ih below))
  | second body ih => exact found.elim reflexive (fun below => .second (ih below))
  | pathAbstract body ih => exact found.elim reflexive (fun below => .pathAbstract (ih below))
  | pathAt family lower upper body lowIH highIH bodyIH =>
    exact found.elim reflexive (fun below => below.elim (fun low => .pathLower family upper body (lowIH low))
      (fun theRest => theRest.elim (fun high => .pathUpper family lower body (highIH high))
        (fun inner => .pathBody family lower upper (bodyIH inner))))
  | pathApply body position ih => exact found.elim reflexive (fun below => .pathApply position (ih below))
  | glue formed base part baseIH partIH =>
    exact found.elim reflexive (fun below => below.elim (fun first => .glueBase formed part (baseIH first))
      (fun next => .gluePart formed base (partIH next)))
  | unglue body ih => exact found.elim reflexive (fun below => .unglue (ih below))
  | compose family cap guards walls capIH wallsIH =>
    refine found.elim reflexive (fun below => ?_)
    rcases below with onCap | ⟨index, active⟩
    · exact .composeCap family guards walls (capIH onCap)
    · exact .composeWall family cap guards index (wallsIH index active) (fun _ _ => rfl)
  | _ => exact found.elim reflexive False.elim

private theorem alias_variable_impossible {position : Fin count} {next : CutSource scope decls}
    (step : ContextStep (checkedNameAliasRules host) (.variable position) next) : False := by
  cases step with
  | root root => cases root

private theorem alias_quote_impossible {goal : ExpectedType context} {empty : EmptyCubeContext context}
    (quote : EmptyQuotePresentation host decls goal empty) {next : CutSource scope decls}
    (step : ContextStep (checkedNameAliasRules host) quote.quote next) : False := by
  change ContextStep (checkedNameAliasRules host) (.ascribeBuilt quote.written (emptyVariableCut decls goal empty)) next at step
  cases step with
  | root root => cases root
  | ascribeBuilt _ child =>
    rcases child.cut_view with atCut | ⟨_, bodyStep, _⟩
    · cases atCut
    · exact alias_variable_impossible bodyStep

private theorem not_alias_at_seal {first next : CutSource scope decls}
    (step : ContextStep (checkedNameAliasRules host) first next) (located : sealAtRoot host first) : False := by
  obtain ⟨_, _, presentation, rfl⟩ := located
  exact alias_quote_impossible presentation step

private theorem aliases_below_seal {first next : CutSource scope decls} {below : Prop}
    (step : ContextStep (checkedNameAliasRules host) first next)
    (found : sealAtRoot host first ∨ below) : below :=
  found.resolve_left (not_alias_at_seal step)

/-- A compatible alias can only occur strictly outside a quotation.
At each changed operand follow the recursively transported witness;
if the seal was elsewhere, retain that actual occurrence. -/
private theorem sealOccurs_preserved_by_alias {first next : CutSource scope decls}
    (step : ContextStep (checkedNameAliasRules host) first next) : sealOccurs host first → sealOccurs host next := by
  induction step with
  | root move =>
    cases move with
    | alias smaller firstAt nextAt same =>
      exact fun found => (aliases_below_seal (.root (.alias smaller firstAt nextAt same)) found : False).elim
  | ascribeBuilt type child ih => exact fun found => .inr (ih (aliases_below_seal (.ascribeBuilt type child) found))
  | ascribeBuiltCode code child ih => exact fun found => .inr (ih (aliases_below_seal (.ascribeBuiltCode code child) found))
  | cut ctx child ih => exact fun found => .inr (ih (aliases_below_seal (.cut ctx child) found))
  | lambda head child ih => exact fun found => .inr (ih (aliases_below_seal (.lambda head child) found))
  | applyFn arg child ih => exact fun found => .inr ((aliases_below_seal (.applyFn arg child) found).imp ih id)
  | applyArg fn child ih => exact fun found => .inr ((aliases_below_seal (.applyArg fn child) found).imp id ih)
  | pairLeft head tail right child ih =>
    exact fun found => .inr ((aliases_below_seal (.pairLeft head tail right child) found).imp ih id)
  | pairRight head tail left child ih =>
    exact fun found => .inr ((aliases_below_seal (.pairRight head tail left child) found).imp id ih)
  | first child ih => exact fun found => .inr (ih (aliases_below_seal (.first child) found))
  | second child ih => exact fun found => .inr (ih (aliases_below_seal (.second child) found))
  | pathAbstract child ih => exact fun found => .inr (ih (aliases_below_seal (.pathAbstract child) found))
  | pathLower family high body child ih =>
    exact fun found => .inr ((aliases_below_seal (.pathLower family high body child) found).imp ih id)
  | pathUpper family low body child ih =>
    exact fun found => .inr ((aliases_below_seal (.pathUpper family low body child) found).imp id
      (fun rest => rest.imp ih id))
  | pathBody family low high child ih =>
    exact fun found => .inr ((aliases_below_seal (.pathBody family low high child) found).imp id
      (fun rest => rest.imp id ih))
  | pathApply position child ih =>
    exact fun found => .inr (ih (aliases_below_seal (.pathApply position child) found))
  | glueBase formed part child ih =>
    exact fun found => .inr ((aliases_below_seal (.glueBase formed part child) found).imp ih id)
  | gluePart formed base child ih =>
    exact fun found => .inr ((aliases_below_seal (.gluePart formed base child) found).imp id ih)
  | unglue child ih => exact fun found => .inr (ih (aliases_below_seal (.unglue child) found))
  | composeCap family guards walls child ih =>
    exact fun found => .inr ((aliases_below_seal (.composeCap family guards walls child) found).imp ih id)
  | @composeWall _ _ _ _ _ family cap guards before after index child others ih =>
    intro found
    have below : sealOccurs host cap ∨ ∃ i, sealOccurs host (before i) :=
      aliases_below_seal (.composeWall family cap guards index child others) found
    refine .inr (below.imp id ?_)
    rintro ⟨row, located⟩
    by_cases active : row = index
    · subst row
      exact ⟨index, ih located⟩
    · exact ⟨row, others row active ▸ located⟩

/-- Reflect the alias at the representative exhibiting the seal.
The new representative admits a compatible self-quotation at the
transported occurrence, so the actual written seal can be recovered. -/
theorem QuotientScriptStep.checkedNameAlias_reconstructsSeal {first next : ScriptClass scope decls}
    (alias : QuotientScriptStep (checkedNameAliasRules host) first next)
    (marked : WrittenEmptySealed host first) :
    ∃ target : CutSource scope decls,
      scriptClass target = next ∧ ContextStep (writtenEmptySealRules host) target target := by
  obtain ⟨_, before, source, inserted, _, sourceClass⟩ := marked
  obtain ⟨target, actual, targetClass⟩ :=
    (QuotientScriptStep.atRepresentative (checkedNameAliasRules_replay host) source next).mp
      (sourceClass.symm ▸ alias)
  have located := sealOccurs_preserved_by_alias actual (sealOccurs_of_step inserted)
  exact ⟨target, targetClass, sealOccurs_self located⟩

theorem QuotientScriptStep.checkedNameAlias_preserves_writtenEmptySeal {first next : ScriptClass scope decls}
    (alias : QuotientScriptStep (checkedNameAliasRules host) first next)
    (marked : WrittenEmptySealed host first) : WrittenEmptySealed host next := by
  obtain ⟨target, targetClass, same⟩ := alias.checkedNameAlias_reconstructsSeal marked
  exact ⟨scriptClass target, target, target, same, rfl, targetClass⟩

/-- All actual name aliases are retained in the combined directed
calculus, including at classes with an existing seal. -/
theorem QuotientScriptStep.checkedNameAlias_into_sealedEmpty {first next : ScriptClass scope decls}
    (alias : QuotientScriptStep (checkedNameAliasRules host) first next) :
    checkedAliasesWithOrientedEmpty host first next :=
  .inl ⟨QuotientScriptStep.weakenRoots (fun localStep => Or.inr localStep) alias,
    alias.checkedNameAlias_preserves_writtenEmptySeal⟩

theorem ContextStep.checkedNameAlias_into_sealedEmpty {first next : CutSource scope decls}
    (alias : ContextStep (checkedNameAliasRules host) first next) :
    checkedAliasesWithOrientedEmpty host (scriptClass first) (scriptClass next) :=
  QuotientScriptStep.checkedNameAlias_into_sealedEmpty ⟨first, next, alias, rfl, rfl⟩

/-- The existing generated alias conversion embeds, in both
directions, into the combined sealed calculus. -/
theorem checkedNameAlias_conversion_into_sealedEmpty {first next : ScriptClass scope decls}
    (conversion : ScriptClassConversion (checkedNameAliasRules host) first next) :
    SimpleFunctions.ReductionPath
      (fun a b => checkedAliasesWithOrientedEmpty host a b ∨ checkedAliasesWithOrientedEmpty host b a)
      first next :=
  conversion.lift id (fun edge => .single
    (edge.imp QuotientScriptStep.checkedNameAlias_into_sealedEmpty QuotientScriptStep.checkedNameAlias_into_sealedEmpty))

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

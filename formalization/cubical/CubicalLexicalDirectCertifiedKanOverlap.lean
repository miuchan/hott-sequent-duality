import CubicalLexicalDirectScriptComputations

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open CutBoundary (FullWall fullWallTarget)
open Russell.UATransport (intervalProduct)
open DependentPaths (endpointSite)
open SimpleFunctions (ReductionPath ReductionJoin)

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
variable {host : Host}

private theorem checkedAscriptions_of_operandJoin {rule : RootRelation} (sound : RootSound rule host)
    (includeAlias : ∀ {before after : CutSource scope decls},
      AscriptionAliasRoot host writtenFormationRank before after → rule.moves before after)
    {leftCode rightCode : Expr .formation count scope.dimensionCount} {goal : ExpectedType context}
    {leftMetadata rightMetadata : Option (ExpectedType.StandardPathHead goal)}
    (leftAt : Forms host scope decls leftCode ⟨goal, leftMetadata⟩)
    (rightAt : Forms host scope decls rightCode ⟨goal, rightMetadata⟩)
    {left right : CutSource scope decls} {reading : SurfaceReading scope}
    (checked : Derives host (.ascribeBuilt leftCode left) reading)
    (operandJoin : ScriptJoin rule left right) :
    ScriptJoin rule (.ascribeBuilt leftCode left) (.ascribeBuilt rightCode right) := by
  obtain ⟨leftNormal, rightNormal, leftPath, rightPath, scripts⟩ := operandJoin
  have leftAscribed : ContextSteps rule (.ascribeBuilt leftCode left) (.ascribeBuilt leftCode leftNormal) :=
    leftPath.lift (CutSource.ascribeBuilt leftCode) (fun move => .single (.ascribeBuilt leftCode move))
  have rightAscribed : ContextSteps rule (.ascribeBuilt rightCode right) (.ascribeBuilt rightCode rightNormal) :=
    rightPath.lift (CutSource.ascribeBuilt rightCode) (fun move => .single (.ascribeBuilt rightCode move))
  obtain ⟨_, moved, _⟩ := (leftAscribed.toEquality sound).transport checked
  obtain ⟨_, _, operand, chosen⟩ := Derives.ascribed_operand leftAt moved
  obtain ⟨first, next, firstPath, nextPath, same⟩ :=
    checkedAscriptions_scriptJoin includeAlias leftAt rightAt operand chosen scripts
  exact ⟨first, next, leftAscribed.trans firstPath, rightAscribed.trans nextPath, same⟩

/-- The selected full wall terms may be compared before adding the two
distinct written annotations. Recheck the actual transported operand
and reuse the chosen comparison at the common goal. -/
theorem fullWall_ascription_of_operandJoin {rule : RootRelation}
    (sound : RootSound rule host)
    {line : Lexical.TypeReading (intervalProduct context)}
    {leftFace rightFace : WrittenFace scope}
    {leftWall : CutSource (.dimension (.face scope leftFace.interpret.face))
      (decls.faceExtension leftFace.interpret.face).dimensionExtension}
    {rightWall : CutSource (.dimension (.face scope rightFace.interpret.face))
      (decls.faceExtension rightFace.interpret.face).dimensionExtension}
    {leftCode rightCode : Expr .formation count (scope.dimensionCount + 1)}
    {leftMetadata : Option (ExpectedType.StandardPathHead
      ⟨_, .pull line.expected.form leftFace.interpret.includeInterval⟩)}
    {rightMetadata : Option (ExpectedType.StandardPathHead
      ⟨_, .pull line.expected.form rightFace.interpret.includeInterval⟩)}
    (leftAt : Forms host (.dimension (.face scope leftFace.interpret.face))
      (decls.faceExtension leftFace.interpret.face).dimensionExtension leftCode
      ⟨⟨_, .pull line.expected.form leftFace.interpret.includeInterval⟩, leftMetadata⟩)
    (rightAt : Forms host (.dimension (.face scope rightFace.interpret.face))
      (decls.faceExtension rightFace.interpret.face).dimensionExtension rightCode
      ⟨⟨_, .pull line.expected.form rightFace.interpret.includeInterval⟩, rightMetadata⟩)
    {reading : SurfaceReading (.dimension (.face scope leftFace.interpret.face))}
    {selected : SurfaceAt (.dimension (.face scope leftFace.interpret.face))
      (.pull line.expected.form leftFace.interpret.includeInterval)}
    (checked : Derives host leftWall reading)
    (chosen : reading.coerce host.lexical.conversions
      (.pull line.expected.form leftFace.interpret.includeInterval) = some selected)
    (includeAlias : ∀ {before after : CutSource (.dimension (.face scope leftFace.interpret.face))
      (decls.faceExtension leftFace.interpret.face).dimensionExtension},
      AscriptionAliasRoot host writtenFormationRank before after → rule.moves before after)
    (face : rightFace = leftFace) (join : ScriptJoin rule leftWall (face ▸ rightWall)) :
    ScriptJoin rule (.ascribeBuilt leftCode leftWall)
      (face ▸ (.ascribeBuilt rightCode rightWall : CutSource (.dimension (.face scope rightFace.interpret.face))
        (decls.faceExtension rightFace.interpret.face).dimensionExtension)) := by
  subst rightFace
  exact checkedAscriptions_of_operandJoin sound includeAlias leftAt rightAt (.ascribeBuilt leftAt checked chosen) join

section Kan

variable {arity : Nat} {family : Expr .formation count (scope.dimensionCount + 1)}
variable {cap : CutSource scope decls} {guards : Fin arity → WrittenFace scope}
variable {walls : ∀ i, WallSource (decls := decls) guards i}

/-- A join of the original whole wall terms lifts through both
checked annotations and the actual upper cut. The local proof needs
soundness and alias steps only in the relation used to join the walls. -/
theorem kanFull_principal_scriptJoin_using_wall_joins {rule : RootRelation}
    (sound : RootSound rule host)
    (includeAlias : ∀ {localContext : Presheaf.{0}} {localCount : Nat}
      {localScope : Telescope localContext localCount} {localDecls : VariableDeclarations localScope}
      {before after : CutSource localScope localDecls},
      AscriptionAliasRoot host writtenFormationRank before after → rule.moves before after)
    (wallJoins : ∀ i j, (fullI : FullWall (guards i)) → (fullJ : FullWall (guards j)) →
      ScriptJoin rule (walls i) ((fullWall_guards_eq fullJ fullI) ▸ walls j))
    {left right : CutSource scope decls}
    (first : PrincipalRoot host (.compose family cap guards walls) left)
    (next : PrincipalRoot host (.compose family cap guards walls) right) :
    ScriptJoin rule left right := by
  cases first with
  | kanFull firstFamily capAt wallsAt condition i fullI wallI upperI offeredI =>
    cases next with
    | kanFull nextFamily _ _ _ j fullJ wallJ upperJ _ =>
      have sameLine := Option.some.inj (firstFamily.accepts.symm.trans nextFamily.accepts)
      cases sameLine
      obtain ⟨accepted⟩ := (PrincipalRoot.kanFull firstFamily capAt wallsAt condition i fullI wallI upperI offeredI).exact
      refine fullWallTargets_scriptJoin_of_lines_using sound includeAlias fullI fullJ upperI upperJ accepted.targetAt ?_
      intro face
      exact fullWall_ascription_of_operandJoin sound wallI wallJ (wallsAt i) (condition.wallsChecked i)
        includeAlias face (wallJoins i j fullI fullJ)

/-- Specialize the wall-join theorem to the full directed script
calculus when the supplied host validates its annotation steps. -/
theorem kanFull_principal_scriptJoin_from_walls
    (annotationSound : RootSound annotationRules host)
    (wallJoins : ∀ i j, (fullI : FullWall (guards i)) → (fullJ : FullWall (guards j)) →
      ScriptJoin (scriptComputationRules host) (walls i) ((fullWall_guards_eq fullJ fullI) ▸ walls j))
    {left right : CutSource scope decls}
    (first : PrincipalRoot host (.compose family cap guards walls) left)
    (next : PrincipalRoot host (.compose family cap guards walls) right) :
    ScriptJoin (scriptComputationRules host) left right :=
  kanFull_principal_scriptJoin_using_wall_joins (scriptComputation_sound host annotationSound)
    (fun alias => .inl (.inr alias)) wallJoins first next

end Kan

abbrev ScriptBelow (scope : Telescope context count) (decls : VariableDeclarations scope) (bound : Nat) :=
  { value : ScriptClass scope decls // scriptClassWeight value < bound }

def ScriptStepBelowFor (rule : RootRelation) {bound : Nat} (first next : ScriptBelow scope decls bound) : Prop :=
  QuotientScriptStep rule first.val next.val

abbrev ScriptStepBelow (host : Host) {bound : Nat} (first next : ScriptBelow scope decls bound) : Prop :=
  ScriptStepBelowFor (scriptComputationRules host) first next

/-- A source zigzag whose endpoints and every intermediate term
are strictly lighter than the enclosing source. -/
def ScriptConversionBelowFor (rule : RootRelation) (bound : Nat) (first next : ScriptClass scope decls) : Prop :=
  ∃ (firstSmall : scriptClassWeight first < bound) (nextSmall : scriptClassWeight next < bound),
    ReductionPath (fun left right : ScriptBelow scope decls bound =>
      ScriptStepBelowFor rule left right ∨ ScriptStepBelowFor rule right left)
      ⟨first, firstSmall⟩ ⟨next, nextSmall⟩

abbrev ScriptConversionBelow (host : Host) (bound : Nat) (first next : ScriptClass scope decls) : Prop :=
  ScriptConversionBelowFor (scriptComputationRules host) bound first next

def ScriptLocalPeaksBelowFor (rule : RootRelation) (bound : Nat) : Prop :=
  ∀ {source first next : ScriptBelow scope decls bound},
    ScriptStepBelowFor rule source first → ScriptStepBelowFor rule source next →
      ReductionJoin (ScriptStepBelowFor rule) first next

abbrev ScriptLocalPeaksBelow (host : Host) (bound : Nat) : Prop :=
  ScriptLocalPeaksBelowFor (scope := scope) (decls := decls) (scriptComputationRules host) bound

private theorem directedPathBelow_for {rule : RootRelation}
    (weight : ∀ {first next : ScriptClass scope decls}, QuotientScriptStep rule first next →
      scriptClassWeight next ≤ scriptClassWeight first)
    {first next : ScriptClass scope decls} (path : ReductionPath (QuotientScriptStep rule) first next)
    {bound : Nat} (small : scriptClassWeight first < bound) :
    ∃ remains : scriptClassWeight next < bound,
      ReductionPath (ScriptStepBelowFor rule) ⟨first, small⟩ ⟨next, remains⟩ := by
  induction path with
  | refl => exact ⟨small, .refl _⟩
  | @more start middle finish edge _ ih =>
    have middleSmall : scriptClassWeight middle < bound := Nat.lt_of_le_of_lt (weight edge) small
    obtain ⟨remains, rest⟩ := ih middleSmall
    have firstStep : ScriptStepBelowFor rule (⟨start, small⟩ : ScriptBelow scope decls bound) ⟨middle, middleSmall⟩ := edge
    exact ⟨remains, .more firstStep rest⟩

private theorem directedPathBelow {first next : ScriptClass scope decls}
    (path : ReductionPath (QuotientScriptStep (scriptComputationRules host)) first next)
    {bound : Nat} (small : scriptClassWeight first < bound) :
    ∃ remains : scriptClassWeight next < bound,
      ReductionPath (ScriptStepBelow host) ⟨first, small⟩ ⟨next, remains⟩ :=
  directedPathBelow_for QuotientScriptStep.computationWeight_le path small

/-- A lower local-confluence proof may return ordinary directed paths.
The structural weight cannot increase, so the paths stay below the bound. -/
theorem scriptLocalPeaksBelowFor_of_unrestricted {rule : RootRelation} {bound : Nat}
    (weight : ∀ {first next : ScriptClass scope decls}, QuotientScriptStep rule first next →
      scriptClassWeight next ≤ scriptClassWeight first)
    (peaks : ∀ {source first next : ScriptClass scope decls}, scriptClassWeight source < bound →
      QuotientScriptStep rule source first → QuotientScriptStep rule source next →
      ReductionJoin (QuotientScriptStep rule) first next) :
    ScriptLocalPeaksBelowFor (scope := scope) (decls := decls) rule bound := by
  intro source first next a b
  obtain ⟨common, fromFirst, fromNext⟩ := peaks source.property a b
  obtain ⟨small, firstPath⟩ := directedPathBelow_for weight fromFirst first.property
  obtain ⟨_, nextPath⟩ := directedPathBelow_for weight fromNext next.property
  exact ⟨⟨common, small⟩, firstPath, nextPath⟩

theorem scriptLocalPeaksBelow_of_unrestricted {bound : Nat}
    (peaks : ∀ {source first next : ScriptClass scope decls}, scriptClassWeight source < bound →
      QuotientScriptStep (scriptComputationRules host) source first →
      QuotientScriptStep (scriptComputationRules host) source next →
      ReductionJoin (QuotientScriptStep (scriptComputationRules host)) first next) :
    ScriptLocalPeaksBelow (scope := scope) (decls := decls) host bound :=
  scriptLocalPeaksBelowFor_of_unrestricted QuotientScriptStep.computationWeight_le peaks

abbrev SourceBelow (scope : Telescope context count) (decls : VariableDeclarations scope) (bound : Nat) :=
  { value : CutSource scope decls // value.reductionWeight < bound }

def SourceConversionBelow (rule : RootRelation) (bound : Nat) (first next : CutSource scope decls) : Prop :=
  ∃ (firstSmall : first.reductionWeight < bound) (nextSmall : next.reductionWeight < bound),
    ReductionPath (fun left right : SourceBelow scope decls bound =>
      ContextStep rule left.val right.val ∨ ContextStep rule right.val left.val)
      ⟨first, firstSmall⟩ ⟨next, nextSmall⟩

private theorem reverseDirectedBelow {rule : RootRelation} {bound : Nat} {first next : ScriptBelow scope decls bound}
    (path : ReductionPath (ScriptStepBelowFor rule) first next) :
    ReductionPath (fun left right => ScriptStepBelowFor rule left right ∨ ScriptStepBelowFor rule right left) next first := by
  induction path with
  | refl => exact .refl _
  | more edge _ ih => exact ih.trans (.single (.inr edge))

/-- Translate checked raw edges independently to directed paths on
scripts. Backward edges use the reversed path. Weight cannot increase,
so every replacement path stays inside the same constructor bound. -/
theorem SourceConversionBelow.toScriptConversion {rule : RootRelation} {bound : Nat}
    (replay : ∀ {left right : CutSource scope decls}, ContextStep rule left right →
      ReductionPath (QuotientScriptStep (scriptComputationRules host)) (scriptClass left) (scriptClass right))
    {first next : CutSource scope decls} (path : SourceConversionBelow rule bound first next) :
    ScriptConversionBelow host bound (scriptClass first) (scriptClass next) := by
  obtain ⟨firstSmall, nextSmall, steps⟩ := path
  refine ⟨firstSmall, nextSmall, ?_⟩
  apply steps.lift (fun term => (⟨scriptClass term.val, term.property⟩ : ScriptBelow scope decls bound))
  intro left right edge
  rcases edge with forward | backward
  · obtain ⟨_, moved⟩ := directedPathBelow (replay forward) left.property
    exact moved.lift id (fun step => .single (.inl step))
  · obtain ⟨_, moved⟩ := directedPathBelow (replay backward) right.property
    exact reverseDirectedBelow moved

theorem SourceConversionBelow.canonicalMixed_to_script {bound : Nat}
    {first next : CutSource scope decls}
    (path : SourceConversionBelow (mixedSourceRules (canonicalSourceWithFusionBridge host)) bound first next) :
    ScriptConversionBelow host bound (scriptClass first) (scriptClass next) := by
  apply path.toScriptConversion
  intro before after edge
  have prior : ReductionPath (QuotientScriptStep (mixedSourceRules (canonicalSourceWithFusionBridge host)))
      (scriptClass before) (scriptClass after) := .single ⟨before, after, edge, rfl, rfl⟩
  obtain ⟨_, moved, reached⟩ := canonicalMixed_path_replays prior rfl
  exact reached ▸ moved.lift scriptClass (fun step => .single ⟨_, _, step, rfl, rfl⟩)

private theorem joinOfZigzag {A : Type u} {step : A → A → Prop}
    (terminates : WellFounded (fun next first => step first next))
    (peaks : ∀ {source first next}, step source first → step source next → ReductionJoin step first next)
    {first next : A} (path : ReductionPath (fun left right => step left right ∨ step right left) first next) :
    ReductionJoin step first next := by
  induction path with
  | refl source => exact ⟨source, .refl _, .refl _⟩
  | more edge _ ih =>
    obtain ⟨common, fromMiddle, fromNext⟩ := ih
    rcases edge with forward | backward
    · exact ⟨common, .more forward fromMiddle, fromNext⟩
    · obtain ⟨joined, fromFirst, fromCommon⟩ :=
        ReductionPath.newman terminates peaks (.single backward) fromMiddle
      exact ⟨joined, fromFirst, fromNext.trans fromCommon⟩

theorem QuotientScriptStep.weakenRoots {old extended : RootRelation}
    (embed : ∀ {localContext : Presheaf.{0}} {n : Nat} {localScope : Telescope localContext n}
      {localDecls : VariableDeclarations localScope} {before after : CutSource localScope localDecls},
        old.moves before after → extended.moves before after)
    {first next : ScriptClass scope decls} (move : QuotientScriptStep old first next) :
    QuotientScriptStep extended first next := by
  obtain ⟨before, after, step, starts, ends⟩ := move
  exact ⟨before, after, step.weakenRoots embed, starts, ends⟩

theorem ScriptConversionBelowFor.join {rule : RootRelation} {bound : Nat} {first next : CutSource scope decls}
    (replay : RootScriptReplay rule)
    (terminates : WellFounded (fun next first : ScriptClass scope decls => QuotientScriptStep rule first next))
    (peaks : ScriptLocalPeaksBelowFor (scope := scope) (decls := decls) rule bound)
    (converted : ScriptConversionBelowFor rule bound (scriptClass first) (scriptClass next)) :
    ScriptJoin rule first next := by
  obtain ⟨_, _, zigzag⟩ := converted
  obtain ⟨common, fromFirst, fromNext⟩ := joinOfZigzag (InvImage.wf Subtype.val terminates) peaks zigzag
  apply (ScriptJoin.iff_quotientJoin replay first next).mpr
  exact ⟨common.val, fromFirst.lift Subtype.val (fun edge => .single edge),
    fromNext.lift Subtype.val (fun edge => .single edge)⟩

theorem ScriptConversionBelow.join_using {rule : RootRelation} {bound : Nat} {first next : CutSource scope decls}
    (embed : ∀ {localContext : Presheaf.{0}} {n : Nat} {localScope : Telescope localContext n}
      {localDecls : VariableDeclarations localScope} {before after : CutSource localScope localDecls},
        (scriptComputationRules host).moves before after → rule.moves before after)
    (replay : RootScriptReplay rule)
    (terminates : WellFounded (fun next first : ScriptClass scope decls => QuotientScriptStep rule first next))
    (peaks : ScriptLocalPeaksBelowFor (scope := scope) (decls := decls) rule bound)
    (converted : ScriptConversionBelow host bound (scriptClass first) (scriptClass next)) :
    ScriptJoin rule first next := by
  obtain ⟨firstSmall, nextSmall, zigzag⟩ := converted
  have restricted : ReductionPath
      (fun a b : ScriptBelow scope decls bound => ScriptStepBelowFor rule a b ∨ ScriptStepBelowFor rule b a)
      ⟨scriptClass first, firstSmall⟩ ⟨scriptClass next, nextSmall⟩ := by
    apply zigzag.lift id
    intro a b step
    exact .single (step.imp (fun move => QuotientScriptStep.weakenRoots embed move)
      (fun move => QuotientScriptStep.weakenRoots embed move))
  exact ScriptConversionBelowFor.join replay terminates peaks ⟨firstSmall, nextSmall, restricted⟩

theorem ScriptConversionBelow.join {bound : Nat} {first next : CutSource scope decls}
    (peaks : ScriptLocalPeaksBelow (scope := scope) (decls := decls) host bound)
    (converted : ScriptConversionBelow host bound (scriptClass first) (scriptClass next)) :
    ScriptJoin (scriptComputationRules host) first next :=
  converted.join_using (fun move => move) (scriptComputationReplay host)
    (scriptComputation_stronglyNormalizing host) peaks

theorem ScriptConversionBelowFor.of_join {rule : RootRelation} {bound : Nat} {first next : CutSource scope decls}
    (weight : ∀ {source target : ScriptClass scope decls}, QuotientScriptStep rule source target →
      scriptClassWeight target ≤ scriptClassWeight source)
    (firstSmall : first.reductionWeight < bound) (nextSmall : next.reductionWeight < bound)
    (joined : ScriptJoin rule first next) :
    ScriptConversionBelowFor rule bound (scriptClass first) (scriptClass next) := by
  obtain ⟨_, leftPath, rightPath⟩ := joined.quotient
  obtain ⟨_, leftBelow⟩ := directedPathBelow_for weight leftPath firstSmall
  obtain ⟨_, rightBelow⟩ := directedPathBelow_for weight rightPath nextSmall
  refine ⟨firstSmall, nextSmall, ?_⟩
  exact (leftBelow.lift id (fun step => .single (.inl step))).trans (reverseDirectedBelow rightBelow)

theorem ScriptConversionBelow.of_join {bound : Nat} {first next : CutSource scope decls}
    (firstSmall : first.reductionWeight < bound) (nextSmall : next.reductionWeight < bound)
    (joined : ScriptJoin (scriptComputationRules host) first next) :
    ScriptConversionBelow host bound (scriptClass first) (scriptClass next) :=
  ScriptConversionBelowFor.of_join QuotientScriptStep.computationWeight_le firstSmall nextSmall joined

section KanConversion

variable {arity : Nat} {family : Expr .formation count (scope.dimensionCount + 1)}
variable {cap : CutSource scope decls} {guards : Fin arity → WrittenFace scope}
variable {walls : ∀ i, WallSource (decls := decls) guards i}

/-- Under the smaller critical-pair induction hypothesis, the
bounded syntactic premise and directed joinability of the original
wall terms are equivalent. Full faces identify their actual wall scopes. -/
theorem kanFull_wall_conversion_iff_join
    {i j : Fin arity} (fullI : FullWall (guards i)) (fullJ : FullWall (guards j))
    (lower : ScriptLocalPeaksBelow (scope := .dimension (.face scope (guards i).interpret.face))
      (decls := (decls.faceExtension (guards i).interpret.face).dimensionExtension)
      host (.compose family cap guards walls : CutSource scope decls).reductionWeight) :
    ScriptConversionBelow host (.compose family cap guards walls : CutSource scope decls).reductionWeight
      (scriptClass (walls i)) (scriptClass ((fullWall_guards_eq fullJ fullI) ▸ walls j)) ↔
    ScriptJoin (scriptComputationRules host) (walls i) ((fullWall_guards_eq fullJ fullI) ▸ walls j) := by
  refine ⟨fun converted => converted.join lower, ?_⟩
  intro joined
  have firstSmall := wall_reductionWeight_lt family cap guards walls i
  have recodedSmall : ((fullWall_guards_eq fullJ fullI) ▸ walls j :
      CutSource (.dimension (.face scope (guards i).interpret.face))
        (decls.faceExtension (guards i).interpret.face).dimensionExtension).reductionWeight <
      (.compose family cap guards walls : CutSource scope decls).reductionWeight := by
    have weights {first next : WrittenFace scope} (same : first = next)
        (term : CutSource (.dimension (.face scope first.interpret.face))
          (decls.faceExtension first.interpret.face).dimensionExtension) :
        ((same ▸ term : CutSource (.dimension (.face scope next.interpret.face))
          (decls.faceExtension next.interpret.face).dimensionExtension)).reductionWeight =
          term.reductionWeight := by
      cases same
      rfl
    rw [weights]
    exact wall_reductionWeight_lt family cap guards walls j
  exact ScriptConversionBelow.of_join firstSmall recodedSmall joined

/-- The critical-pair induction step: use actual lower source
conversions at the full walls, then build the checked annotations
and lift both joining paths through the upper Kan cuts. -/
theorem kanFull_principal_scriptJoin_from_bounded_conversion
    (annotationSound : RootSound annotationRules host)
    (lower : ∀ i, ScriptLocalPeaksBelow (scope := .dimension (.face scope (guards i).interpret.face))
      (decls := (decls.faceExtension (guards i).interpret.face).dimensionExtension)
      host (.compose family cap guards walls : CutSource scope decls).reductionWeight)
    (overlaps : ∀ i j, (fullI : FullWall (guards i)) → (fullJ : FullWall (guards j)) →
      ScriptConversionBelow host (.compose family cap guards walls : CutSource scope decls).reductionWeight
        (scriptClass (walls i)) (scriptClass ((fullWall_guards_eq fullJ fullI) ▸ walls j)))
    {left right : CutSource scope decls}
    (first : PrincipalRoot host (.compose family cap guards walls) left)
    (next : PrincipalRoot host (.compose family cap guards walls) right) :
    ScriptJoin (scriptComputationRules host) left right :=
  kanFull_principal_scriptJoin_from_walls annotationSound
    (fun i j fullI fullJ => (overlaps i j fullI fullJ).join (lower i)) first next

theorem kanFull_principal_scriptJoin_from_written_conversion
    (annotationSound : RootSound annotationRules host)
    (lower : ∀ i, ScriptLocalPeaksBelow (scope := .dimension (.face scope (guards i).interpret.face))
      (decls := (decls.faceExtension (guards i).interpret.face).dimensionExtension)
      host (.compose family cap guards walls : CutSource scope decls).reductionWeight)
    (overlaps : ∀ i j, (fullI : FullWall (guards i)) → (fullJ : FullWall (guards j)) →
      SourceConversionBelow (mixedSourceRules (canonicalSourceWithFusionBridge host))
        (.compose family cap guards walls : CutSource scope decls).reductionWeight
        (walls i) ((fullWall_guards_eq fullJ fullI) ▸ walls j))
    {left right : CutSource scope decls}
    (first : PrincipalRoot host (.compose family cap guards walls) left)
    (next : PrincipalRoot host (.compose family cap guards walls) right) :
    ScriptJoin (scriptComputationRules host) left right :=
  kanFull_principal_scriptJoin_from_bounded_conversion annotationSound lower
    (fun i j fullI fullJ => (overlaps i j fullI fullJ).canonicalMixed_to_script) first next

end KanConversion

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

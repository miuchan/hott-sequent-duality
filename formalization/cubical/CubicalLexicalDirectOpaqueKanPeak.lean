import CubicalLexicalDirectCertifiedKanOverlap
import CubicalLexicalDirectCheckedAliasReduction
import CubicalLexicalDirectOrientedEmptyAliases

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.OpaqueKanExample

open CutBoundary (FullWall KanOperands KanPremises fullWallTarget upperWallCut upperWallFrame)
open DependentPaths (endpointSite)
open FormationCompiler (Derivation)
open PathConfluenceObstruction (eqIso registry)
open PresheafNat (terminal fibrantNat)
open Russell.UATransport (intervalProduct intervalEndpoint)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionJoin)

private abbrev site := Telescope.empty terminal
private abbrev declarations := VariableDeclarations.default site
private def face : WrittenFace site := .ofScoped site .top
private def guards (_ : Fin 2) : WrittenFace site := face
private abbrev wallScope := Telescope.dimension (.face site face.interpret.face)

private theorem full : FullWall face := by
  intro d point
  change ((WrittenFace.ofScoped site .top).interpret).face.holds point
  rw [WrittenFace.interpret_scoped]
  change (site.quoteExpression point .top).val.erase.holds [] = true
  change (NeutralSpines.DimensionCode.ofExpression BoundSides.Dimension.top).val.erase.eval
    ([].contains : CCHMGeometry.Literal → Bool) = true
  rw [NeutralSpines.DimensionCode.ofExpression_eval]
  rfl

private def family : Small (intervalProduct terminal) :=
  fibrantNat.reindex (⟨fun _ => (), fun _ _ => rfl⟩ : Map (intervalProduct terminal) terminal)

private def ambient : Lexical.TypeReading (intervalProduct terminal) :=
  ⟨⟨family, .given family⟩, none⟩

private def capGoal : ExpectedType terminal :=
  ⟨_, .pull ambient.expected.form (endpointSite terminal false)⟩

private def wallGoal : ExpectedType (intervalProduct face.interpret.face.context) :=
  ⟨_, .pull ambient.expected.form face.interpret.includeInterval⟩

private def upperGoal : ExpectedType terminal :=
  ⟨_, .pull ambient.expected.form (endpointSite terminal true)⟩

private def cut := upperWallCut declarations face full

private def comparison := upperWallFrame declarations face full family

private def capSection : Section capGoal.type :=
  ⟨⟨fun point => ⟨point, (7 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def wholeWall : Section wallGoal.type :=
  ⟨⟨fun point => ⟨point, (7 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def capRaw (scope : Telescope terminal count) : SurfaceReading scope :=
  .ofDecorated (.given capGoal.form capSection)

private def wallRaw (scope : Telescope (intervalProduct face.interpret.face.context) count) : SurfaceReading scope :=
  .ofDecorated (.given wallGoal.form wholeWall)

private def request : ConversionRequirement :=
  ⟨⟨terminal, _, _, .pull wallGoal.form cut.geometry.map, upperGoal.form⟩, comparison.identityIso⟩

private noncomputable def conversions : Conversions :=
  ConversionRequirement.install (fun _ : Unit => request) registry

private def hasNestedPull : {context : Presheaf.{0}} → {type : Small context} → Derivation context type → Bool
  | _, _, .pull (.pull _ _) _ => true
  | _, _, _ => false

private theorem shallowIdentityQuery {context : Presheaf.{0}} {type : Small context}
    (form target : Derivation context type) (shallow : hasNestedPull form = false) :
    conversions.query form target = some (FibrantIso.identity type) := by
  let key : ConversionKey := ⟨context, type, type, form, target⟩
  have absent (_ : Unit) : request.key ≠ key := by
    intro same
    have check := congrArg (fun key => hasNestedPull key.source) same
    change true = hasNestedPull form at check
    rw [shallow] at check
    cases check
  have retained := ConversionRequirement.install_retains (fun _ : Unit => request) registry key absent
  change conversions.query form target = registry.query form target at retained
  rw [retained]
  classical
  change (if same : type = type then some (eqIso same) else none) = _
  exact dite_eq_left rfl

private theorem identityQuery {context : Presheaf.{0}} {type : Small context} (form : Derivation context type)
    (shallow : hasNestedPull form = false) :
    conversions.query form form = some (FibrantIso.identity type) :=
  shallowIdentityQuery form form shallow

private noncomputable def namedGoal {localContext : Presheaf.{0}} (goal : ExpectedType localContext)
    (context : Presheaf.{0}) : Option (ExpectedType context) := by
  classical
  exact if exactSite : context = localContext then some (exactSite.symm ▸ goal) else none

private noncomputable def offerType {context : Presheaf.{0}} {count : Nat}
    (_ : Telescope context count) (label : Nat) : Option (ExpectedType context) :=
  if label = 0 then namedGoal ambient.expected context
  else if label = 1 then namedGoal wallGoal context
  else namedGoal upperGoal context

private noncomputable def offerTerm {context : Presheaf.{0}} {count : Nat} (scope : Telescope context count)
    (label : Nat) : Option (SurfaceReading scope) := by
  classical
  by_cases cap : label = 7
  · by_cases exactSite : context = terminal
    · subst context
      exact some (capRaw scope)
    · exact none
  · by_cases exactSite : context = intervalProduct face.interpret.face.context
    · subst context
      exact some (wallRaw scope)
    · exact none

private noncomputable def boundaryTest {context : Presheaf.{0}} {arity : Nat}
    (faces : Fin arity → DependentKan.Exterior context) (ambient : DependentPaths.Ambient context) :
    DependentKan.BoundaryCheck faces ambient := by
  classical
  exact ⟨fun cap walls => decide (DependentKan.Valid faces cap walls), fun _ _ => Iff.of_eq decide_eq_true_eq⟩

private noncomputable def host : Host where
  lexical :=
    { conversions := conversions
      typeName := offerType
      termName := offerTerm
      pathHead _ := none
      pathBoundary _ := none
      glueBoundary _ := none
      kanBoundary faces ambient := some (boundaryTest faces ambient) }
  name _ _ := none
  meaning _ _ _ := none
  extension := fun {_context} {_count} _ {_part} {_base} _ _ => none

private def capChecked : SurfaceAt site capGoal.form :=
  ⟨_, .convert capGoal.form (FibrantIso.identity _) (capRaw site).term, rfl⟩

private def wallChecked : SurfaceAt wallScope wallGoal.form :=
  ⟨_, .convert wallGoal.form (FibrantIso.identity _) (wallRaw wallScope).term, rfl⟩

private def operands : KanOperands site :=
  ⟨2, guards, fun _ => wallRaw wallScope⟩

private theorem fits : DependentKan.Valid operands.faces capChecked.member (fun _ => wallChecked.member) := by
  constructor
  · intro d index point
    rfl
  · intro d first next point onFirst onNext
    rfl

private noncomputable def accepted : KanPremises host.lexical ambient (capRaw site) operands where
  lower := capChecked
  walls _ := wallChecked
  capChecked := ((capRaw site).coerce_exact conversions capGoal.form capChecked).mpr
    ⟨FibrantIso.identity _, identityQuery capGoal.form rfl, rfl⟩
  wallsChecked _ := ((wallRaw wallScope).coerce_exact conversions wallGoal.form wallChecked).mpr
    ⟨FibrantIso.identity _, identityQuery wallGoal.form rfl, rfl⟩
  boundary := boundaryTest operands.faces ambient.expected.type
  offered := rfl
  fits := fits

private def walls (i : Fin 2) : WallSource (decls := declarations) guards i := .name (8 + i.val)
private abbrev cap : CutSource site declarations := .name 7
private abbrev source := CutSource.compose (.name 0) cap guards walls
private abbrev branch (i : Fin 2) :=
  fullWallTarget (guards i) full (walls i) (.name 1) (.name 2)

private theorem chosenBranch (i : Fin 2) : PrincipalRoot host source (branch i) := by
  refine .kanFull ?_ ?_ ?_ accepted i full (wallMetadata := none) (upperMetadata := none) ?_ ?_ ?_
  · exact .typeName (by classical simp [host, offerType, namedGoal, ambient])
  · exact .name (by classical simp [host, offerTerm])
  · intro j
    have notCap : 8 + j.val ≠ 7 := by omega
    exact .name (by classical simp [host, offerTerm, notCap, guards])
  · exact .typeName (by classical simp [host, offerType, namedGoal, wallGoal, guards])
  · exact .typeName (by classical simp [host, offerType, namedGoal, upperGoal])
  · exact ConversionRequirement.install_satisfies (fun _ : Unit => request) registry
      (ConversionRequirement.singleton_coherent request) ()

private noncomputable def atInhabited (context : Presheaf.{0}) (entry : Option (Nat × Nat)) : Option (Nat × Nat) := by
  classical
  exact if Nonempty (context.At 0) then entry else none

private theorem atInhabited_some {context : Presheaf.{0}} {entry : Option (Nat × Nat)} {label cuts : Nat}
    (found : atInhabited context entry = some (label, cuts)) :
    Nonempty (context.At 0) ∧ entry = some (label, cuts) := by
  classical
  by_cases live : Nonempty (context.At 0)
  · exact ⟨live, by simpa only [atInhabited, ite_eq_left live] using found⟩
  · simp [atInhabited, live] at found

/-- The footprint of these passive branches remembers the opaque
name and the number of explicit cuts. It is defined only when the
term's context and the context under every cut have a vertex. -/
private noncomputable def footprint : {context : Presheaf.{0}} → {count : Nat} →
    {scope : Telescope context count} → {decls : VariableDeclarations scope} → CutSource scope decls → Option (Nat × Nat)
  | context, _, _, _, .name label => atInhabited context (some (label, 0))
  | _, _, _, _, .ascribeBuilt _ body => footprint body
  | _, _, _, _, .cut ctx body => atInhabited ctx.new ((footprint body).map fun entry => (entry.1, entry.2 + 1))
  | _, _, _, _, _ => none

private theorem footprint_live {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {term : CutSource scope decls} {label cuts : Nat}
    (found : footprint term = some (label, cuts)) : Nonempty (context.At 0) := by
  induction term with
  | name _ => exact (atInhabited_some found).1
  | ascribeBuilt _ _ body => exact body found
  | cut _ _ _ => exact (atInhabited_some found).1
  | _ => cases found

private theorem footprint_cut {ctx : Lexical.SubstitutionContext} {term : CutSource ctx.source ctx.sourceDecls}
    {label cuts : Nat} (found : footprint (.cut ctx term) = some (label, cuts)) :
    ∃ prior, cuts = prior + 1 ∧ footprint term = some (label, prior) := by
  obtain ⟨⟨leaf, earlier⟩, termFound, selected⟩ := Option.map_eq_some_iff.mp (atInhabited_some found).2
  have aligns : (leaf, earlier + 1) = (label, cuts) := selected
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj aligns
  exact ⟨_, rfl, termFound⟩

private theorem footprint_stagedCuts {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {first : Lexical.SubstitutionContext}
    {replacement : LexicalSubstitution first.m first.target.dimensionCount count scope.dimensionCount}
    {geometry : LexicalSubstitution.Geometry first.target scope replacement}
    {body : CutSource first.source first.sourceDecls} {label cuts : Nat}
    (found : footprint (stagedCuts scope decls geometry body) = some (label, cuts)) (atMostOne : cuts ≤ 1) : False := by
  obtain ⟨_, rfl, inside⟩ := footprint_cut found
  obtain ⟨_, rfl, _⟩ := footprint_cut inside
  omega

private theorem ScriptEquivalent.footprint_eq {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {first next : CutSource scope decls}
    (scripts : ScriptEquivalent first next) : footprint first = footprint next := by
  induction scripts with
  | refl _ => rfl
  | symm _ same => exact same.symm
  | trans _ _ first next => exact first.trans next
  | ascribeBuilt _ _ same => exact same
  | cut ctx written geometry _ _ same =>
    change atInhabited ctx.new (Option.map _ _) = atInhabited ctx.new (Option.map _ _)
    exact congrArg (fun value : Option (Nat × Nat) =>
      atInhabited ctx.new (value.map fun entry => (entry.1, entry.2 + 1))) same
  | _ => rfl

private def DeclinesPath (host : Host) : Prop :=
  ∀ {context : Presheaf.{0}} (ambient : DependentPaths.Ambient context), host.lexical.pathBoundary ambient = none

private theorem declared_requires_path {receiver : Host} (declines : DeclinesPath receiver)
    {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
    {family : Expr .formation count (scope.dimensionCount + 1)} {lower upper target : CutSource scope decls}
    {body : CutSource scope.dimension decls.dimensionExtension} {position : BoundSides.Dimension scope.dimensionCount}
    (move : PrincipalRoot receiver (.pathApply (.pathAt family lower upper body) position) target) : False := by
  cases move with
  | declaredPath _ _ _ _ boundary _ | endpoint _ _ _ _ boundary _ _ _ _ =>
    have offered := boundary.offered
    rw [declines] at offered
    cases offered

private theorem no_repair {receiver : Host} (declines : DeclinesPath receiver)
    {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
    {first next : CutSource scope decls} (step : (scriptEndpointRepairRules receiver).moves first next) : False := by
  obtain ⟨_, repair, _⟩ := step
  cases repair with
  | toEndpoint fork _ | toBeta fork _ => exact declared_requires_path declines fork.betaStep

private theorem rootFootprint {receiver : Host} (declines : DeclinesPath receiver)
    {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
    {first next : CutSource scope decls} (step : (scriptComputationsWithEmpty receiver).moves first next)
    {label cuts : Nat} (found : footprint first = some (label, cuts)) (atMostOne : cuts ≤ 1) :
    footprint next = some (label, cuts) := by
  rcases step with (((((((principal | fusion) | repair) | identity) | identityFusion) | alias) | annotation) | empty)
  · cases principal <;> cases found
  · cases fusion with
    | type _ _ => exact (footprint_stagedCuts found atMostOne).elim
    | code _ _ => cases found
  · exact (no_repair declines repair).elim
  · cases identity
    exact found
  · cases identityFusion with
    | bridge erased fused =>
      cases erased
      cases fused
      exact (footprint_stagedCuts found atMostOne).elim
  · cases alias
    exact found
  · cases annotation <;> first | exact found | cases found
  · cases empty with
    | equation empty _ _ _ => exact ((footprint_live found).elim (fun site => empty site)).elim

private theorem contextualFootprint {receiver : Host} (declines : DeclinesPath receiver)
    {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
    {first next : CutSource scope decls} (step : ContextStep (scriptComputationsWithEmpty receiver) first next)
    {label cuts : Nat} (found : footprint first = some (label, cuts)) (atMostOne : cuts ≤ 1) :
    footprint next = some (label, cuts) := by
  induction step generalizing cuts with
  | root move => exact rootFootprint declines move found atMostOne
  | ascribeBuilt _ _ ih => exact ih found atMostOne
  | cut ctx _ ih =>
    have live := footprint_live found
    obtain ⟨_, rfl, source⟩ := footprint_cut found
    have target := ih source (by omega)
    simp only [footprint, target, Option.map_some, atInhabited, ite_eq_left live]
  | _ => cases found

private theorem pathFootprint {receiver : Host} (declines : DeclinesPath receiver)
    {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
    {first next : CutSource scope decls} (steps : ContextSteps (scriptComputationsWithEmpty receiver) first next)
    {label cuts : Nat} (found : footprint first = some (label, cuts)) (atMostOne : cuts ≤ 1) :
    footprint next = some (label, cuts) := by
  induction steps with
  | refl => exact found
  | more move _ ih => exact ih (contextualFootprint declines move found atMostOne)

private theorem branchFootprint (i : Fin 2) : footprint (branch i) = some (8 + i.val, 1) := by
  have baseLive : Nonempty (terminal.At 0) := ⟨()⟩
  have faceLive : Nonempty ((intervalProduct face.interpret.face.context).At 0) :=
    ⟨(⟨(), full ()⟩, intervalEndpoint false)⟩
  simp only [branch, fullWallTarget, guards, walls, footprint, atInhabited, upperWallCut, ite_eq_left baseLive,
    ite_eq_left faceLive, Option.map_some]

theorem fullWalls_selectedSection_eq :
    (accepted.walls (0 : Fin 2)).member = (accepted.walls (1 : Fin 2)).member :=
  rfl

/-- Both genuine full-face contractions are accepted and preserve
the same native reading. Their distinct opaque wall names survive
every directed script computation, including checked empty faces. -/
theorem accepted_opaque_wall_peak :
    (∃ reading, eliminate host source = some reading) ∧
    PrincipalRoot host source (branch 0) ∧ PrincipalRoot host source (branch 1) ∧
    observe host (branch 0) = observe host (branch 1) ∧
    ¬ ScriptJoin (scriptComputationsWithEmpty host) (branch 0) (branch 1) := by
  have left := chosenBranch 0
  have right := chosenBranch 1
  obtain ⟨accepted⟩ := left.exact
  refine ⟨⟨_, accepted.sourceAt.accepts⟩, left, right, left.toEquality.observe_eq.symm.trans right.toEquality.observe_eq, ?_⟩
  rintro ⟨first, next, leftPath, rightPath, equivalent⟩
  have declines : DeclinesPath host := fun _ => rfl
  have firstLeaf := pathFootprint declines leftPath (branchFootprint 0) (by decide)
  have nextLeaf := pathFootprint declines rightPath (branchFootprint 1) (by decide)
  have same := ScriptEquivalent.footprint_eq equivalent
  rw [firstLeaf, nextLeaf] at same
  have labels : 8 = 9 := congrArg Prod.fst (Option.some.inj same)
  cases labels

/-- The accepted source has two nonjoining directed successors
in the actual script quotient, even with typed empty-face equations. -/
theorem accepted_opaque_wall_quotient_peak :
    QuotientScriptStep (scriptComputationsWithEmpty host) (scriptClass source) (scriptClass (branch 0)) ∧
    QuotientScriptStep (scriptComputationsWithEmpty host) (scriptClass source) (scriptClass (branch 1)) ∧
    ¬ ReductionJoin (QuotientScriptStep (scriptComputationsWithEmpty host))
      (scriptClass (branch 0)) (scriptClass (branch 1)) := by
  have project (i : Fin 2) :
      QuotientScriptStep (scriptComputationsWithEmpty host) (scriptClass source) (scriptClass (branch i)) := by
    refine ⟨source, branch i, ?_, rfl, rfl⟩
    have chosen := chosenBranch i
    exact .root (.inl (.inl (.inl (.inl (.inl (.inl (.inl chosen)))))))
  refine ⟨project 0, project 1, fun joined => accepted_opaque_wall_peak.2.2.2.2 ?_⟩
  exact (ScriptJoin.iff_quotientJoin (scriptComputationsWithEmpty_replay host) _ _).mpr joined

private theorem opaqueWallAt (j : Fin 2) : Derives host (walls j) (wallRaw wallScope) := by
  have notCap : 8 + j.val ≠ 7 := by omega
  exact .name (by classical simp [host, offerTerm, notCap, guards])

private theorem aliasWallSteps (i : Fin 2) :
    ContextSteps (checkedWithNameAliasRules host) (walls i) (walls 0) := by
  by_cases first : i = 0
  · subst i
    exact .refl _
  · have smaller : 8 < 8 + i.val := by
      have positive : 0 < i.val := Nat.pos_of_ne_zero (fun none => first (Fin.ext none))
      omega
    exact .single (.root (.inr (.alias smaller (opaqueWallAt i) (opaqueWallAt 0) rfl)))

private theorem aliasWallJoin (i j : Fin 2) (first : FullWall (guards i)) (next : FullWall (guards j)) :
    ScriptJoin (checkedWithNameAliasRules host) (walls i) ((fullWall_guards_eq next first) ▸ walls j) := by
  change ScriptJoin (checkedWithNameAliasRules host) (walls i) (walls j)
  exact ⟨walls 0, walls 0, aliasWallSteps i, aliasWallSteps j, .refl _⟩

/-- The identical opaque pair from the negative result now has a
written full-wall certificate below the weight of the enclosing Kan
term. The related principal targets join in the strongly normalizing
checked relation with aliases. -/
theorem accepted_opaque_wall_peak_joins_by_alias :
    ScriptConversionBelowFor (checkedWithNameAliasRules host) source.reductionWeight
      (scriptClass (walls 0)) (scriptClass (walls 1)) ∧
    ReductionJoin (QuotientScriptStep (checkedWithNameAliasRules host))
      (scriptClass (branch 0)) (scriptClass (branch 1)) := by
  refine ⟨ScriptConversionBelowFor.of_join QuotientScriptStep.checkedNameAliasWeight_le
      (wall_reductionWeight_lt _ _ _ _ 0) (wall_reductionWeight_lt _ _ _ _ 1) (aliasWallJoin 0 1 full full), ?_⟩
  exact (kanFull_principal_scriptJoin_using_wall_joins (checkedWithNameAliasRules_sound host)
    (fun alias => .inl (.inl (.inl (.inr alias)))) aliasWallJoin (chosenBranch 0) (chosenBranch 1)).quotient

/-- Both full-wall contractions and their actual nested alias join
are retained in the same oriented calculus that repairs the empty
endpoint example. The branch containing an upper cut is a passive
name spine, so it has no introduced empty quotation. -/
theorem accepted_opaque_wall_oriented_alias_peak :
    checkedAliasesWithOrientedEmpty host (scriptClass source) (scriptClass (branch 0)) ∧
    checkedAliasesWithOrientedEmpty host (scriptClass source) (scriptClass (branch 1)) ∧
    ReductionJoin (checkedAliasesWithOrientedEmpty host) (scriptClass (branch 0)) (scriptClass (branch 1)) := by
  have closed : source.SourceCutFree := ⟨True.intro, fun _ => True.intro⟩
  have unguided (i : Fin 2) :
      checkedAliasesWithOrientedEmpty host (scriptClass source) (scriptClass (branch i)) := by
    have selected : (checkedWithNameAliasRules host).moves source (branch i) :=
      .inl (checkedScriptWithCutRepair_includesPrincipal host (chosenBranch i))
    exact .inl ⟨⟨source, branch i, .root selected, rfl, rfl⟩,
      fun mark => (sourceCutFree_unsealed closed mark).elim⟩
  have wallChange : ContextStep (checkedNameAliasRules host) (walls 1) (walls 0) :=
    .root (.alias (by decide) (opaqueWallAt 1) (opaqueWallAt 0) rfl)
  have changed : ContextStep (checkedNameAliasRules host) (branch 1) (branch 0) :=
    .ascribeBuilt _ (.cut _ (.ascribeBuilt _ wallChange))
  exact ⟨unguided 0, unguided 1, _, .refl _, .single (changed.checkedNameAlias_passive_into_orientedEmpty rfl)⟩

namespace Positive

private abbrev wallDecls := (declarations.faceExtension face.interpret.face).dimensionExtension
private abbrev bare : CutSource wallScope wallDecls := .name 8
private abbrev wrapped : CutSource wallScope wallDecls := .ascribeBuilt (.name 1) bare

private theorem bareAt : Derives host bare (wallRaw wallScope) :=
  .name (by classical simp [host, offerTerm])

private theorem wallTypeAt : Forms host wallScope wallDecls (.name (kind := .formation) 1) ⟨wallGoal, none⟩ :=
  .typeName (by classical simp [host, offerType, namedGoal, wallGoal])

private theorem wrappedAt : Derives host wrapped (.ofDecorated wallChecked.term) :=
  .ascribeBuilt wallTypeAt bareAt (accepted.wallsChecked (0 : Fin 2))

private theorem realWallStep : IdentityAscriptionRoot host wrapped bare :=
  .erase (checked := ⟨wholeWall, (wallRaw wallScope).term, rfl⟩) wallTypeAt bareAt (identityQuery wallGoal.form rfl)

private noncomputable def typedRules : RootRelation :=
  withAscriptionAliases (withIdentityAscriptions (principalRules host) host) host writtenFormationRank

private theorem typedSound : RootSound typedRules host :=
  withAscriptionAliases_sound writtenFormationRank (withIdentityAscriptions_sound (principalRules_sound host))

private theorem liftedRoot {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {left right : CutSource scope decls}
    (move : typedRules.moves left right) : (scriptComputationRules host).moves left right := by
  rcases move with (principal | identity) | alias
  · exact .inl (.inl (.inl (.inl (.inl (.inl principal)))))
  · exact .inl (.inl (.inl (.inr identity)))
  · exact .inl (.inr alias)

private theorem liftJoin {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {left right : CutSource scope decls}
    (joined : ScriptJoin typedRules left right) : ScriptJoin (scriptComputationRules host) left right := by
  obtain ⟨first, next, fromFirst, fromNext, scripts⟩ := joined
  exact ⟨first, next,
    fromFirst.lift id (fun move => .single (move.weakenRoots (fun root => liftedRoot root))),
    fromNext.lift id (fun move => .single (move.weakenRoots (fun root => liftedRoot root))), scripts⟩

private def inputs (i : Fin 2) : WallSource (decls := declarations) guards i :=
  Fin.cases (motive := fun i => WallSource (decls := declarations) guards i) wrapped (fun _ => bare) i

private def reads (i : Fin 2) : SurfaceReading (.dimension (.face site (guards i).interpret.face)) :=
  Fin.cases (motive := fun i => SurfaceReading (.dimension (.face site (guards i).interpret.face)))
    (.ofDecorated wallChecked.term) (fun _ => wallRaw wallScope) i

private theorem inputAt (i : Fin 2) : Derives host (inputs i) (reads i) :=
  Fin.cases (motive := fun j => Derives host (inputs j) (reads j)) wrappedAt (fun _ => bareAt) i

private def selectedTwice : SurfaceAt wallScope wallGoal.form :=
  ⟨_, .convert wallGoal.form (FibrantIso.identity _) wallChecked.term, rfl⟩

private def positiveOperands : KanOperands site :=
  ⟨2, guards, reads⟩

private def selections (i : Fin 2) : positiveOperands.Checked ambient.expected.form i :=
  Fin.cases (motive := fun j => positiveOperands.Checked ambient.expected.form j)
    selectedTwice (fun _ => wallChecked) i

private theorem selections_coerce (i : Fin 2) :
    positiveOperands.checkAt conversions ambient.expected.form i = some (selections i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact ((SurfaceReading.ofDecorated wallChecked.term).coerce_exact _ wallGoal.form selectedTwice).mpr
      ⟨FibrantIso.identity _, identityQuery wallGoal.form rfl, rfl⟩
  · exact accepted.wallsChecked (Fin.succ j)

private theorem selections_member (i : Fin 2) : (selections i).member = wallChecked.member := by
  refine Fin.cases ?_ (fun _ => rfl) i
  apply section_eq_of_member
  exact Map.equal_of_apply_eq (fun _ => rfl)

private noncomputable def accepts : KanPremises host.lexical ambient (capRaw site) positiveOperands where
  lower := capChecked
  walls := selections
  capChecked := accepted.capChecked
  wallsChecked := selections_coerce
  boundary := boundaryTest positiveOperands.faces ambient.expected.type
  offered := rfl
  fits := by
    have sameWall : (fun i : Fin 2 => (selections i).member) = fun _ => wallChecked.member := funext selections_member
    exact sameWall.symm ▸ fits

private abbrev source := CutSource.compose (.name 0) cap guards inputs
private abbrev branch (i : Fin 2) := fullWallTarget (guards i) full (inputs i) (.name 1) (.name 2)

private theorem contracts (i : Fin 2) : PrincipalRoot host source (branch i) := by
  refine .kanFull ?_ ?_ inputAt accepts i full (wallMetadata := none) (upperMetadata := none) ?_ ?_ ?_
  · exact .typeName (by classical simp [host, offerType, namedGoal, ambient])
  · exact .name (by classical simp [host, offerTerm])
  · exact wallTypeAt
  · exact .typeName (by classical simp [host, offerType, namedGoal, upperGoal])
  · exact ConversionRequirement.install_satisfies (fun _ : Unit => request) registry
      (ConversionRequirement.singleton_coherent request) ()

private theorem wallReduces (i : Fin 2) : ContextSteps typedRules (inputs i) bare :=
  Fin.cases (motive := fun j => ContextSteps typedRules (inputs j) bare)
    (.single (.root (.inl (.inr realWallStep)))) (fun _ => .refl _) i

private theorem joinsWalls (i j : Fin 2) (fullI : FullWall (guards i)) (fullJ : FullWall (guards j)) :
    ScriptJoin typedRules (inputs i) ((fullWall_guards_eq fullJ fullI) ▸ inputs j) := by
  change ScriptJoin typedRules (inputs i) (inputs j)
  exact ⟨bare, bare, wallReduces i, wallReduces j, .refl _⟩

/-- The distinct, actually accepted full walls agree by one
identity-ascription contraction. The checked wall-join theorem
replays this contraction through the actual upper Kan cut. -/
theorem accepted_distinct_wall_classes_join :
    (∃ read, eliminate host source = some read) ∧
    scriptClass wrapped ≠ scriptClass bare ∧
    PrincipalRoot host source (branch 0) ∧ PrincipalRoot host source (branch 1) ∧
    ScriptJoin (scriptComputationRules host) (branch 0) (branch 1) := by
  obtain ⟨acceptedSource⟩ := (contracts 0).exact
  refine ⟨⟨_, acceptedSource.sourceAt.accepts⟩, ?_, contracts 0, contracts 1, ?_⟩
  · intro same
    have weights := congrArg scriptClassWeight same
    change 2 = 1 at weights
    cases weights
  · exact liftJoin (kanFull_principal_scriptJoin_using_wall_joins typedSound (fun alias => .inr alias)
      joinsWalls (contracts 0) (contracts 1))

/-- This positive overlap also carries a genuine conversion
certificate under the weight of its enclosing Kan term. -/
theorem accepted_wall_conversion_below :
    ScriptConversionBelow host source.reductionWeight (scriptClass wrapped) (scriptClass bare) :=
  ScriptConversionBelow.of_join (by decide) (by decide) (liftJoin (joinsWalls 0 1 full full))

end Positive

section HeterogeneousWalls

private def alternateWall (scope : Telescope (intervalProduct face.interpret.face.context) count) :
    SurfaceReading scope :=
  .ofDecorated (.given (.given wallGoal.type) wholeWall)

private noncomputable def offerHeterogeneousTerm {context : Presheaf.{0}} {count : Nat}
    (scope : Telescope context count) (label : Nat) : Option (SurfaceReading scope) := by
  classical
  by_cases alternate : label = 9
  · by_cases exactSite : context = intervalProduct face.interpret.face.context
    · subst context
      exact some (alternateWall scope)
    · exact none
  · exact offerTerm scope label

private noncomputable def heterogeneousHost : Host :=
  { host with lexical := { host.lexical with termName := offerHeterogeneousTerm } }

private def inferredGivenTag {context : Presheaf.{0}} (read : InferredMember context) : Bool :=
  match read.formation with
  | .given _ => true
  | _ => false

private abbrev usesGivenFormation {context : Presheaf.{0}} {scope : Telescope context count}
    (read : SurfaceReading scope) := inferredGivenTag read.inferredMember

private theorem offers_are_pulled {context : Presheaf.{0}} {scope : Telescope context count}
    {label : Nat} {read : SurfaceReading scope} (found : offerTerm scope label = some read) :
    usesGivenFormation read = false := by
  unfold offerTerm at found
  split at found
  · split at found
    · rename_i exactSite
      subst context
      cases Option.some.inj found
      rfl
    · cases found
  · split at found
    · rename_i exactSite
      subst context
      cases Option.some.inj found
      rfl
    · cases found

private theorem heterogeneous_name_tag {c : Presheaf.{0}} {s : Telescope c count}
    {ds : VariableDeclarations s} {label : Nat} {read : SurfaceReading s}
    (checked : Derives heterogeneousHost (decls := ds) (.name label) read) :
    usesGivenFormation read = decide (label = 9) := by
  have found := checked.accepts
  change offerHeterogeneousTerm s label = some read at found
  unfold offerHeterogeneousTerm at found
  split at found
  · rename_i equal
    split at found
    · rename_i exactSite
      subst c
      cases Option.some.inj found
      simp [equal]
      rfl
    · cases found
  · rename_i other
    simp only [decide_eq_false_iff_not.mpr other]
    exact offers_are_pulled found

private theorem name_tag_preserved {c : Presheaf.{0}} {s : Telescope c count}
    {ds : VariableDeclarations s} {before after : Nat}
    (alias : CheckedNameAliasRoot heterogeneousHost (.name (decls := ds) before) (.name after)) :
    decide (before = 9) = decide (after = 9) := by
  cases alias with
  | alias _ first next same =>
    exact (heterogeneous_name_tag first).symm.trans
      ((congrArg inferredGivenTag same).trans (heterogeneous_name_tag next))

private def heterogeneousForm (i : Fin 2) : Derivation _ wallGoal.type :=
  if i.val = 1 then .given wallGoal.type else wallGoal.form

private def heterogeneousSide (i : Fin 2) : SurfaceReading wallScope :=
  .ofDecorated (.given (heterogeneousForm i) wholeWall)

private def heterogeneousOperands : KanOperands site :=
  ⟨2, guards, heterogeneousSide⟩

private def heterogeneousChecked (i : Fin 2) : heterogeneousOperands.Checked ambient.expected.form i :=
  ⟨convert (FibrantIso.identity _) wholeWall,
    .convert wallGoal.form (FibrantIso.identity _) (heterogeneousSide i).term, rfl⟩

private noncomputable def heterogeneousPremises :
    KanPremises heterogeneousHost.lexical ambient (capRaw site) heterogeneousOperands where
  lower := capChecked
  walls := heterogeneousChecked
  capChecked := accepted.capChecked
  wallsChecked i := by
    change (heterogeneousSide i).coerce conversions wallGoal.form = some (heterogeneousChecked i)
    have shallow : hasNestedPull (heterogeneousForm i) = false := by
      unfold heterogeneousForm
      split <;> rfl
    apply ((heterogeneousSide i).coerce_exact conversions wallGoal.form (heterogeneousChecked i)).mpr
    exact ⟨FibrantIso.identity _, shallowIdentityQuery (heterogeneousForm i) wallGoal.form shallow, rfl⟩
  boundary := accepted.boundary
  offered := rfl
  fits := fits

private theorem heterogeneous_branch (i : Fin 2) : PrincipalRoot heterogeneousHost source (branch i) := by
  refine .kanFull ?_ ?_ ?_ heterogeneousPremises i full (wallMetadata := none) (upperMetadata := none) ?_ ?_ ?_
  · exact .typeName (by classical simp [heterogeneousHost, host, offerType, namedGoal, ambient])
  · exact .name (by classical simp [heterogeneousHost, offerHeterogeneousTerm, offerTerm])
  · intro j
    have isNine : 8 + j.val = 9 ↔ j.val = 1 := by omega
    have notCap : 8 + j.val ≠ 7 := by omega
    exact .name (by
      classical
      change offerHeterogeneousTerm wallScope (8 + j.val) = some (heterogeneousSide j)
      by_cases alternate : j.val = 1
      · simp [offerHeterogeneousTerm, heterogeneousSide, heterogeneousForm, alternate, alternateWall]
      · have label : 8 + j.val ≠ 9 := fun found => alternate (isNine.mp found)
        simp [offerHeterogeneousTerm, heterogeneousSide, heterogeneousForm, label, alternate, offerTerm, notCap, wallRaw])
  · exact .typeName (by classical simp [heterogeneousHost, host, offerType, namedGoal, wallGoal, guards])
  · exact .typeName (by classical simp [heterogeneousHost, host, offerType, namedGoal, upperGoal])
  · exact ConversionRequirement.install_satisfies (fun _ : Unit => request) registry
      (ConversionRequirement.singleton_coherent request) ()

/-- A checked two-wall box in which the two raw derivations are
different (given versus pulled) but both coerce to the same complete
section at the required wall formation. Every permitted primitive alias
preserves the distinction between the two original labels. -/
theorem heterogeneous_wall_peak :
    ∃ writtenHost : Host,
      PrincipalRoot writtenHost source (branch 0) ∧ PrincipalRoot writtenHost source (branch 1) ∧
      observe writtenHost (branch 0) = observe writtenHost (branch 1) ∧
      (∀ {ctx : Presheaf.{0}} (ambient : DependentPaths.Ambient ctx), writtenHost.lexical.pathBoundary ambient = none) ∧
      (∀ {ctx : Presheaf.{0}} {n} {s : Telescope ctx n} {ds : VariableDeclarations s} {i j : Nat},
        CheckedNameAliasRoot writtenHost (.name (decls := ds) i) (.name j) → decide (i = 9) = decide (j = 9)) := by
  have first := heterogeneous_branch 0
  have next := heterogeneous_branch 1
  exact ⟨heterogeneousHost, first, next, first.toEquality.observe_eq.symm.trans next.toEquality.observe_eq, fun _ => rfl, name_tag_preserved⟩

end HeterogeneousWalls

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.OpaqueKanExample

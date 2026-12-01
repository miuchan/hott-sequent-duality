import CubicalLexicalFormationCatalogue
import CubicalLexicalOrdinarySubstitutionRules

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical

open FormationCompiler (Comparison Derivation)
open PresheafNat (terminal)
open ScheduledRussellProducts (Small)

private theorem factorSection {root old new : Presheaf.{0}} {closed : Small root} {localType : Small new}
    (outer : Map old root) (inner : Map new old)
    (comparison : Comparison localType closed (inner.thenMap outer))
    (first : Section (closed.reindex outer)) (next : Section localType)
    (projects : ∀ {d : Nat} (site : new.At d),
      comparison.map.value.apply (next.member.apply site) =
        (closed.family.reindexFamilyMap outer).value.apply (first.member.apply (inner.apply site))) :
    Section.Compares (Comparison.factor outer inner comparison) first next := by
  intro d site
  let value := next.member.apply site
  let factor := Comparison.factor outer inner comparison
  apply (closed.family.reindexLift outer).ext
  · exact (factor.map.over value).trans
      ((congrArg inner.apply (next.indexed site)).trans (first.indexed (inner.apply site)).symm)
  · change (closed.family.reindexFamilyMap outer).value.apply
      ((closed.family.reindexLift outer).lift (inner.apply value.1) (comparison.map.value.apply value)
        (comparison.map.over value)) = _
    exact ((closed.family.reindexLift outer).lift_value _ _ _).trans (projects site)

/-- A term entry carries its actual closed type, section, formation and
native source-rule tree over the empty terminal telescope. -/
abbrev ClosedTermCatalogue := Nat → Option (SurfaceReading (Telescope.empty terminal))

namespace ClosedTermCatalogue

private def terminalMap (context : Presheaf.{0}) : Map context terminal := ⟨fun _ => (), fun _ _ => rfl⟩

/-- The actual closed proof is pulled to the chosen telescope. The
structural pull is eliminated in the decorated proof, retaining its
original rule tree and the exact literal pulled formation. -/
def instantiate (closed : SurfaceReading (Telescope.empty terminal)) {context : Presheaf.{0}}
    (scope : Telescope context count) : SurfaceReading scope :=
  closed.pull scope (terminalMap context)

theorem instantiate_reading (closed : SurfaceReading (Telescope.empty terminal)) {context : Presheaf.{0}}
    (scope : Telescope context count) :
    (instantiate closed scope).inferredMember = ⟨_, closed.member.pull (terminalMap context), .pull closed.formation (terminalMap context)⟩ :=
  closed.pull_reading scope (terminalMap context)

theorem instantiate_tree (closed : SurfaceReading (Telescope.empty terminal)) {context : Presheaf.{0}}
    (scope : Telescope context count) : (instantiate closed scope).term.ruleTree = closed.term.ruleTree :=
  closed.pull_tree scope (terminalMap context)

theorem instantiate_formation (closed : SurfaceReading (Telescope.empty terminal)) {context : Presheaf.{0}}
    (scope : Telescope context count) : (instantiate closed scope).formation = .pull closed.formation (terminalMap context) :=
  ParameterDecorated.pull_formation closed.term scope (terminalMap context)

/-- Exposing a product head of a closed name preserves its availability
and the native derivation tree in every telescope. -/
theorem instantiate_product_head (closed : SurfaceReading (Telescope.empty terminal)) {context : Presheaf.{0}}
    (scope : Telescope context count) :
    (∃ body, closed.formation.ordinaryEtaShape = .function body) →
      ∃ head, (instantiate closed scope).productHead = some head ∧ head.term.ruleTree = closed.term.ruleTree := by
  intro shape
  have available : (instantiate closed scope).productHead.isSome = true := by
    apply ((instantiate closed scope).productHead_available).mpr
    rw [instantiate_formation]
    exact shape
  obtain ⟨head, picked⟩ := Option.isSome_iff_exists.mp available
  exact ⟨head, picked, ((instantiate closed scope).productHead_tree picked).trans (instantiate_tree closed scope)⟩

/-- Exposing a sum head of a closed name preserves its availability
and the native derivation tree in every telescope. -/
theorem instantiate_sum_head (closed : SurfaceReading (Telescope.empty terminal)) {context : Presheaf.{0}}
    (scope : Telescope context count) :
    (∃ first second, closed.formation.ordinaryEtaShape = .pair first second) →
      ∃ head, (instantiate closed scope).sumHead = some head ∧ head.term.ruleTree = closed.term.ruleTree := by
  intro shape
  have available : (instantiate closed scope).sumHead.isSome = true := by
    apply ((instantiate closed scope).sumHead_available).mpr
    rw [instantiate_formation]
    exact shape
  obtain ⟨head, picked⟩ := Option.isSome_iff_exists.mp available
  exact ⟨head, picked, ((instantiate closed scope).sumHead_tree picked).trans (instantiate_tree closed scope)⟩

/-- The same catalogue can also expose each entry's closed declared
formation through the existing closed type lookup. -/
def types (catalogue : ClosedTermCatalogue) : ClosedTypeCatalogue :=
  fun label => (catalogue label).map (fun closed => ⟨closed.type, closed.formation⟩)

def comparison (closed : SurfaceReading (Telescope.empty terminal)) {old new : Presheaf.{0}}
    (source : Telescope old n) (target : Telescope new m) (change : Map new old) :
    Comparison (instantiate closed target).type (instantiate closed source).type change :=
  Comparison.factor (terminalMap old) change (Comparison.canonical closed.type (terminalMap new))

theorem instantiate_compares (closed : SurfaceReading (Telescope.empty terminal)) {old new : Presheaf.{0}}
    (source : Telescope old n) (target : Telescope new m) (change : Map new old) :
    Section.Compares (comparison closed source target change) (instantiate closed source).member (instantiate closed target).member := by
  apply factorSection (terminalMap old) change (Comparison.canonical closed.type (terminalMap new))
  intro d site
  exact (Section.recover_value (Comparison.canonical closed.type (terminalMap new))
    (closed.member.along (terminalMap new)) site).trans
      (Section.recover_value (Comparison.canonical closed.type (terminalMap old))
        (closed.member.along (terminalMap old)) (change.apply site)).symm

def lookup (catalogue : ClosedTermCatalogue) {context : Presheaf.{0}} {count : Nat}
    (scope : Telescope context count) (label : Nat) : Option (SurfaceReading scope) :=
  (catalogue label).map (fun closed => instantiate closed scope)

/-- The term and type tables instantiated from the same entry expose
the same declared formation, including the literal terminal pull. -/
theorem lookup_type_exact (catalogue : ClosedTermCatalogue) {context : Presheaf.{0}}
    (scope : Telescope context count) {label : Nat} {read : SurfaceReading scope}
    (accepted : catalogue.lookup scope label = some read) :
    catalogue.types.lookup scope label = some ⟨read.type, read.formation⟩ := by
  obtain ⟨closed, assigned, rfl⟩ := Option.map_eq_some_iff.mp accepted
  apply Option.map_eq_some_iff.mpr
  have typed : catalogue.types label = some ⟨closed.type, closed.formation⟩ := by simp only [types, assigned, Option.map_some]
  refine ⟨⟨closed.type, closed.formation⟩, typed, ?_⟩
  change (⟨_, .pull closed.formation (terminalMap context)⟩ : ExpectedType context) =
    ⟨(instantiate closed scope).type, (instantiate closed scope).formation⟩
  rw [instantiate_formation]
  rfl

def install (catalogue : ClosedTermCatalogue) (host : LexicalHost) : LexicalHost :=
  { host with termName := catalogue.lookup }

/-- A successful closed-name lookup gives the exact target synthesis
and section comparison for every mixed substitution, independently
of any conversion registry or other host lookup. -/
theorem lookupReplay (catalogue : ClosedTermCatalogue) (sourceHost targetHost : LexicalHost) (ctx : SubstitutionContext)
    {label : Nat} {original : SurfaceReading ctx.source}
    (accepted : (catalogue.install sourceHost).termName ctx.source label = some original) :
    Nonempty (RecheckedSynthesis (catalogue.install targetHost) ctx (.name label) original) := by
  obtain ⟨closed, selected, rfl⟩ := Option.map_eq_some_iff.mp accepted
  have picked := congrArg (Option.map (fun entry => instantiate entry ctx.target)) selected
  exact ⟨⟨instantiate closed ctx.target, .name picked,
    comparison closed ctx.source ctx.target ctx.geometry.map, instantiate_compares closed ctx.source ctx.target ctx.geometry.map⟩⟩

/-- The `ReplayRules.name` field holds for any chosen admissibility
predicate when the two hosts use the common closed term catalogue. -/
theorem nameReplay (catalogue : ClosedTermCatalogue) (sourceHost targetHost : LexicalHost)
    {admissible : SubstitutionContext → Prop} (ctx : SubstitutionContext) (_allowed : admissible ctx)
    {label : Nat} {original : SurfaceReading ctx.source}
    (accepted : (catalogue.install sourceHost).termName ctx.source label = some original) :
    Nonempty (RecheckedSynthesis (catalogue.install targetHost) ctx (.name label) original) :=
  catalogue.lookupReplay sourceHost targetHost ctx accepted

end ClosedTermCatalogue

/-- A lexical variable can be replayed with any independently
synthesized replacement whose comparison projects to the actual field
in the geometry. Reindexing then factors through the declared variable
family in the full source telescope. -/
def variableReplayFromProjection (host : LexicalHost) (ctx : SubstitutionContext) (index : Fin ctx.n)
    (target : SurfaceReading ctx.target)
    (accepted : Synthesizes host ctx.target ctx.targetDecls (ctx.written.variable index) target)
    (comparison : Comparison target.type (ctx.source.field index).type
      (ctx.geometry.map.thenMap (ctx.source.field index).parameter))
    (projects : ∀ {d : Nat} (site : ctx.new.At d),
      comparison.map.value.apply (target.member.member.apply site) = (ctx.source.field index).member.apply (ctx.geometry.map.apply site)) :
    RecheckedSynthesis host ctx (.variable index) (ctx.sourceDecls.readVariable index) := by
  let field := ctx.source.field index
  refine ⟨target, accepted, Comparison.factor field.parameter ctx.geometry.map comparison, ?_⟩
  have member := ctx.sourceDecls.readVariable_member index
  rw [member]
  apply factorSection field.parameter ctx.geometry.map comparison
  intro d site
  exact (projects site).trans ((field.type.family.reindexLift field.parameter).lift_value
    (ctx.geometry.map.apply site) (field.member.apply (ctx.geometry.map.apply site)) (field.atParameter (ctx.geometry.map.apply site))).symm

namespace TermCatalogueExample

open PresheafNat (fibrantNat)
open Russell.UATransport (intervalProduct intervalEndpoint)
open BoundSides (Dimension)

private abbrev source := Telescope.dimension (Telescope.term (.empty terminal) fibrantNat)
private abbrev target := Telescope.dimension (Telescope.empty terminal)
private abbrev empty := Telescope.empty terminal

private def seven : Section fibrantNat :=
  ⟨⟨fun _ => ⟨(), (7 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def numeral : SurfaceReading empty := .ofDecorated (.given (.given fibrantNat) seven)

private def pairBody := fibrantNat.reindex (ClosedTermCatalogue.terminalMap fibrantNat.family.total)

private def nine : Section (pairBody.reindex seven.member) :=
  ⟨⟨fun _ => ⟨(), (9 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def closedPair : SurfaceReading empty :=
  .ofDecorated (.pair (.given pairBody) numeral.term (.given (.pull (.given pairBody) seven.member) nine))

private def catalogue : ClosedTermCatalogue
  | 7 => some numeral
  | 9 => some closedPair
  | _ => none

private def reject : LexicalHost where
  conversions := ⟨fun _ _ => none⟩
  typeName _ _ := none
  termName _ _ := none
  pathHead _ := none
  pathBoundary _ := none
  glueBoundary _ := none
  kanBoundary _ _ := none

private def host := catalogue.install (catalogue.types.install reject)
private def negative : Dimension 1 := .literal 0 false

private def written : LexicalSubstitution 1 1 0 1 :=
  ⟨fun _ => .name 7, fun _ => negative⟩

private def ordinary : Map (intervalProduct terminal) fibrantNat.family.total :=
  (forgetDimension terminal).thenMap seven.member

private def actual : Map (intervalProduct terminal) (intervalProduct fibrantNat.family.total) :=
  MixedSubstitution.pairDimension ordinary (DependentPaths.scopedPosition target negative)

private def geometry : LexicalSubstitution.Geometry source target written :=
  .ofMap actual (fun index => by
    change Fin 1 at index
    have only : index = 0 := Subsingleton.elim _ _
    subst index
    exact Map.equal_of_apply_eq fun _ => rfl)

private def ctx : SubstitutionContext :=
  ⟨source, target, written, geometry, VariableDeclarations.default source, VariableDeclarations.default target⟩

private def sourceName := ClosedTermCatalogue.instantiate numeral source
private def targetName := ClosedTermCatalogue.instantiate numeral target

/-- The source term and dimension binders are really specialized to
seven and the reversed target coordinate. Both name occurrences are
accepted independently without using any conversion query. -/
theorem name_replays_in_signed_context :
    ctx.geometry.map.apply (d := 0) ((), intervalEndpoint false) = (⟨(), (7 : Nat)⟩, intervalEndpoint true) ∧
    synthesizeWithDeclarations host ctx.source ctx.sourceDecls (.name 7) = some sourceName ∧
    ∃ moved : RecheckedSynthesis host ctx (.name 7) sourceName,
      synthesizeWithDeclarations host ctx.target ctx.targetDecls ((.name 7 : ctx.SourceTerm).subst ctx.written) = some moved.reading := by
  have initial : Synthesizes host ctx.source ctx.sourceDecls (.name 7) sourceName := .name rfl
  obtain ⟨moved⟩ := catalogue.lookupReplay (catalogue.types.install reject) (catalogue.types.install reject)
    ctx (label := 7) (original := sourceName) rfl
  exact ⟨rfl, (synthesize_iff host _ _ _ _).mpr initial, moved, moved.accepts⟩

private def atIndex : Fin ctx.n := ⟨0, by decide⟩

private def variableMove : RecheckedSynthesis host ctx (.variable atIndex) (ctx.sourceDecls.readVariable atIndex) := by
  let comparison := Comparison.canonical fibrantNat (ClosedTermCatalogue.terminalMap (intervalProduct terminal))
  refine variableReplayFromProjection host ctx atIndex targetName (.name rfl) comparison ?_
  intro d point
  exact Section.recover_value comparison (seven.along (ClosedTermCatalogue.terminalMap (intervalProduct terminal))) point

/-- The variable premise itself is inhabited in the same nonidentity
mixed specialization. Its substituted numeral is the literal section
read by the target checker and the geometry's projected binder. -/
theorem variable_replays_to_catalogue_seven :
    synthesizeWithDeclarations host ctx.source ctx.sourceDecls (.variable atIndex) = some (ctx.sourceDecls.readVariable atIndex) ∧
    synthesizeWithDeclarations host ctx.target ctx.targetDecls ((.variable atIndex : ctx.SourceTerm).subst ctx.written) =
      some targetName ∧
    Section.Compares variableMove.comparison (ctx.sourceDecls.readVariable atIndex).member targetName.member :=
  ⟨(synthesize_iff host _ _ _ _).mpr (.variable _ atIndex), variableMove.accepts, variableMove.agrees⟩


/-- The rule-shaped variable premise holds for every source field of
the concrete nonidentity mixed context. -/
theorem variable_rule_in_signed_context (index : Fin ctx.n) :
    Nonempty (RecheckedSynthesis host ctx (.variable index) (ctx.sourceDecls.readVariable index)) := by
  change Fin 1 at index
  have same : index = atIndex := @Subsingleton.elim (Fin 1) _ index atIndex
  subst index
  exact ⟨variableMove⟩

/-- The genuine dependent second projection is accepted at both
presentations of the closed native pair. Both checkers expose the
written pair head below the terminal pull, preserving its rule tree. -/
theorem signed_pair_projection_heads :
    ∃ (first : SurfaceReading.SumHead ctx.source) (next : SurfaceReading.SumHead ctx.target),
      synthesizeWithDeclarations host ctx.source ctx.sourceDecls (.second (.name 9)) = some first.secondExact ∧
      synthesizeWithDeclarations host ctx.target ctx.targetDecls
        ((.second (.name 9) : ctx.SourceTerm).subst ctx.written) = some next.secondExact ∧
      first.term.ruleTree = .node .pair [.node .leaf [], .node .leaf []] ∧
      next.term.ruleTree = .node .pair [.node .leaf [], .node .leaf []] := by
  let firstRead := ClosedTermCatalogue.instantiate closedPair source
  let nextRead := ClosedTermCatalogue.instantiate closedPair target
  have shape : ∃ first second, closedPair.formation.ordinaryEtaShape = .pair first second := ⟨_, _, rfl⟩
  obtain ⟨first, pickedFirst, firstTree⟩ := ClosedTermCatalogue.instantiate_sum_head closedPair source shape
  obtain ⟨next, pickedNext, nextTree⟩ := ClosedTermCatalogue.instantiate_sum_head closedPair target shape
  have firstAt : Synthesizes host ctx.source ctx.sourceDecls (.name 9) firstRead := .name rfl
  have nextAt : Synthesizes host ctx.target ctx.targetDecls (.name 9) nextRead := .name rfl
  have firstProjection : Synthesizes host ctx.source ctx.sourceDecls (.second (.name 9)) first.secondExact :=
    .second firstAt ((firstRead.second_exact _).mpr ⟨first, pickedFirst, rfl⟩)
  have nextProjection : Synthesizes host ctx.target ctx.targetDecls (.second (.name 9)) next.secondExact :=
    .second nextAt ((nextRead.second_exact _).mpr ⟨next, pickedNext, rfl⟩)
  exact ⟨first, next, (synthesize_iff host _ _ _ _).mpr firstProjection, (synthesize_iff host _ _ _ _).mpr nextProjection,
    firstTree.trans rfl, nextTree.trans rfl⟩

end TermCatalogueExample

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical

import CubicalLexicalDirectPreparedCutReadback
import CubicalLexicalDirectDerivedParameters
import CubicalLexicalDirectCheckedNormalForms
import CubicalLexicalDirectCriticalPeaks
import CubicalLexicalWrittenInlining

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct

open FormationCompiler (Comparison Derivation)
open ScheduledRussellProducts (Small)
open Lexical (SubstitutionContext RecheckedSynthesis)
open CutSource
open SimpleFunctions (ReductionJoin)

/-- A declared name is resolved once over the external parameters.
Local telescopes read that same declaration by reindexing. -/
structure AnchoredNames (parameters : Presheaf.{0}) where
  project : ∀ {context : Presheaf.{0}} {n : Nat}, Telescope context n → Map context parameters
  types : Nat → Option (ExpectedType parameters)
  terms : Nat → Option (InferredMember parameters)
  codes : Nat → Option (Map parameters russellUniverse.{0})

namespace AnchoredNames

variable {parameters : Presheaf.{0}} (names : AnchoredNames parameters)
variable {context : Presheaf.{0}} {scope : Telescope context n} {decls : VariableDeclarations scope}

def install (host : Host) : Host :=
  { host with
    lexical := { host.lexical with
      typeName := fun scope label => (names.types label).map fun type =>
        ⟨_, .pull type.form (names.project scope)⟩
      termName := fun scope label => (names.terms label).map fun term =>
        .ofDecorated (.given (.pull term.formation (names.project scope)) (term.member.pull (names.project scope))) }
    name := fun scope label => (names.codes label).map (names.project scope).thenMap }

def OverParameters (ctx : SubstitutionContext) : Prop :=
  ctx.geometry.map.thenMap (names.project ctx.source) = names.project ctx.target

private def atScope (scope : Telescope context n) (term : InferredMember parameters) : SurfaceReading scope :=
  .ofDecorated (.given (.pull term.formation (names.project scope)) (term.member.pull (names.project scope)))

private theorem atScope_at (host : Host) (scope : Telescope context n) {label : Nat}
    {term : InferredMember parameters} (found : names.terms label = some term) :
    (names.install host).lexical.termName scope label = some (names.atScope scope term) := by
  simp [install, atScope, found]

private theorem anchoredType (ctx : SubstitutionContext) (over : names.OverParameters ctx) (type : Small parameters) :
    (type.reindex (names.project ctx.source)).reindex ctx.geometry.map = type.reindex (names.project ctx.target) :=
  (type.reindex_compose (names.project ctx.source) ctx.geometry.map).trans (congrArg type.reindex over)

private theorem anchoredSection (ctx : SubstitutionContext) (over : names.OverParameters ctx)
    {type : Small parameters} (member : Section type) :
    HEq ((member.pull (names.project ctx.source)).pull ctx.geometry.map) (member.pull (names.project ctx.target)) :=
  (pulledSections_compose member (names.project ctx.source) ctx.geometry.map).trans
    (Sigma.mk.inj (congrArg (fun map => (⟨_, member.pull map⟩ : (ty : Small ctx.new) × Section ty)) over)).2

private def pullComparison {old new : Presheaf.{0}} {type : Small old} {next : Small new} {change : Map new old}
    (same : type.reindex change = next) : Comparison next type change :=
  same ▸ Comparison.canonical type change

private theorem pullComparison_compares {old new : Presheaf.{0}} {type : Small old} {next : Small new}
    {change : Map new old} (same : type.reindex change = next) (first : Section type) (last : Section next)
    (reads : HEq (first.pull change) last) : Section.Compares (pullComparison same) first last := by
  cases same
  cases eq_of_heq reads
  exact Section.recover_compares (Comparison.canonical _ _) first

theorem code_replays (host : Host) (ctx : SubstitutionContext) (over : names.OverParameters ctx)
    {label : Nat} {code : Map ctx.old russellUniverse.{0}}
    (found : (names.install host).name ctx.source label = some code) :
    (names.install host).name ctx.target label = some (ctx.geometry.map.thenMap code) := by
  obtain ⟨closed, registered, rfl⟩ := Option.map_eq_some_iff.mp found
  change (names.codes label).map (names.project ctx.target).thenMap =
    some (ctx.geometry.map.thenMap ((names.project ctx.source).thenMap closed))
  rw [registered]
  apply congrArg some
  apply Map.equal_of_apply_eq
  intro d site
  exact congrArg closed.apply (congrArg (fun map : Map ctx.new parameters => map.apply site) over).symm

theorem type_replays (host : Host) (ctx : SubstitutionContext) (over : names.OverParameters ctx)
    {label : Nat} {formed : ExpectedType ctx.old}
    (found : (names.install host).lexical.typeName ctx.source label = some formed) :
    ∃ target, (names.install host).lexical.typeName ctx.target label = some target ∧
      Nonempty (Comparison target.type formed.type ctx.geometry.map) := by
  obtain ⟨closed, registered, rfl⟩ := Option.map_eq_some_iff.mp found
  exact ⟨⟨_, .pull closed.form (names.project ctx.target)⟩, by simp [install, registered],
    ⟨pullComparison (names.anchoredType ctx over closed.type)⟩⟩

theorem term_replays (host : Host) (ctx : SubstitutionContext) (over : names.OverParameters ctx)
    {label : Nat} {source : SurfaceReading ctx.source}
    (found : (names.install host).lexical.termName ctx.source label = some source) :
    Nonempty (RecheckedSynthesis (names.install host).lexical ctx (.name label) source) := by
  obtain ⟨closed, registered, rfl⟩ := Option.map_eq_some_iff.mp found
  let target := names.atScope ctx.target closed
  let same := names.anchoredType ctx over closed.type
  let comp := pullComparison same
  exact ⟨⟨target, .name (names.atScope_at host ctx.target registered), comp,
    pullComparison_compares same _ _ (names.anchoredSection ctx over closed.member)⟩⟩

/-- The entire spine consists of cuts over the same parameter base,
ending in the originally resolved name. -/
inductive Spine (label : Nat) :
    {c : Presheaf.{0}} → {k : Nat} → {s : Telescope c k} → {ds : VariableDeclarations s} → CutSource s ds → Prop
  | name : Spine label (.name label)
  | cut {ctx : SubstitutionContext} {body : CutSource ctx.source ctx.sourceDecls} :
      names.OverParameters ctx → Spine label body → Spine label (.cut ctx body)

private theorem pull_heq {old new : Presheaf.{0}} {first next : Small old} (same : first = next)
    {left : Section first} {right : Section next} (reads : HEq left right) (map : Map new old) :
    HEq (left.pull map) (right.pull map) := by
  cases same
  cases eq_of_heq reads
  rfl

theorem Spine.reads {label : Nat} {source : CutSource scope decls} (spine : names.Spine label source)
    (host : Host) {term : InferredMember parameters} (found : names.terms label = some term) :
    ∃ reading, Derives (names.install host) source reading ∧
      reading.type = (names.atScope scope term).type ∧ HEq reading.member (names.atScope scope term).member := by
  induction spine with
  | name => exact ⟨_, .name (names.atScope_at host _ found), rfl, HEq.rfl⟩
  | @cut ctx body commute inner ih =>
    obtain ⟨previous, checked, same, agrees⟩ := ih
    exact ⟨previous.pull ctx.target ctx.geometry.map, .cut checked,
      (congrArg (fun value => value.reindex ctx.geometry.map) same).trans (names.anchoredType ctx commute term.type),
      (pull_heq same agrees ctx.geometry.map).trans (names.anchoredSection ctx commute term.member)⟩

/-- Conversion can choose by small carrier and its Kan operation.
This condition identifies queries at different derivation trees of
the same small family. It permits nonidentity conversions. -/
def CarrierConversions (registry : Conversions) : Prop :=
  ∀ {c : Presheaf.{0}} {A B : Small c} (first next : Derivation c A) (goal : Derivation c B),
    registry.query first goal = registry.query next goal

private theorem coerce_agrees {before after : SurfaceReading scope}
    {registry : Conversions} (stable : CarrierConversions registry)
    (same : before.type = after.type) (agrees : HEq before.member after.member)
    {goalType : Small context} (goal : Derivation context goalType) {left : SurfaceAt scope goal}
    (chosen : before.coerce registry goal = some left) :
    ∃ right : SurfaceAt scope goal, after.coerce registry goal = some right ∧ left.member = right.member := by
  cases before with
  | mk firstType firstMember firstTerm =>
    cases after with
    | mk nextType nextMember nextTerm =>
      dsimp only at same agrees
      cases same
      cases eq_of_heq agrees
      obtain ⟨iso, offered, rfl⟩ := (SurfaceReading.coerce_exact _ _ _ _).mp chosen
      exact ⟨_, (SurfaceReading.coerce_exact _ _ _ _).mpr ⟨iso,
        (stable firstTerm.read.formation nextTerm.read.formation goal).symm.trans offered, rfl⟩, rfl⟩

/-- Replacing an entire anchored name spine preserves the section
at the actual written goal and retains both typing derivations. -/
theorem Spine.replacement {label : Nat} {source : CutSource scope decls} (spine : names.Spine label source)
    {host : Host} (stable : CarrierConversions host.lexical.conversions)
    {term : InferredMember parameters} (found : names.terms label = some term)
    {written : Expr .formation n scope.dimensionCount} {reading : SurfaceReading scope}
    (checked : Derives (names.install host) (.ascribeBuilt written source) reading) :
    ContextualEquality (names.install host) (.ascribeBuilt written source) (.ascribeBuilt written (.name label)) := by
  obtain ⟨before, beforeAt, same, agrees⟩ := spine.reads names host found
  cases checked with
  | ascribeBuilt formed sourceAt chosen =>
    have unique := Option.some.inj (beforeAt.accepts.symm.trans sourceAt.accepts)
    cases unique
    obtain ⟨right, rightAt, exactRead⟩ := coerce_agrees stable same agrees _ chosen
    have named := Derives.name (decls := decls) (names.atScope_at host scope found)
    exact (ContextualEquality.iff_inferredMember_eq (.ascribeBuilt formed beforeAt chosen)
      (.ascribeBuilt formed named rightAt)).mpr (by
        simp only [SurfaceReading.ofDecorated_inferredMember, SurfaceAt.literalReading, exactRead])

theorem Spine.registered {label : Nat} {source : CutSource scope decls} (spine : names.Spine label source)
    {host : Host} {reading : SurfaceReading scope} (checked : Derives (names.install host) source reading) :
    ∃ term, names.terms label = some term := by
  induction spine with
  | name =>
    cases checked with
    | name found =>
      obtain ⟨term, registered, _⟩ := Option.map_eq_some_iff.mp found
      exact ⟨term, registered⟩
  | cut _ _ ih =>
    have evaluated := checked.accepts
    simp only [eliminate, Option.map_eq_some_iff] at evaluated
    obtain ⟨prior, accepted, _⟩ := evaluated
    exact ih (eliminate_reflects _ _ prior accepted)

private theorem Spine.ascribed_registered {label : Nat} {source : CutSource scope decls}
    (spine : names.Spine label source) {host : Host} {type : Expr .formation n scope.dimensionCount}
    {reading : SurfaceReading scope} (checked : Derives (names.install host) (.ascribeBuilt type source) reading) :
    ∃ term, names.terms label = some term := by
  cases checked with
  | ascribeBuilt _ bodyAt _ => exact spine.registered names bodyAt

inductive EraseRoot (host : Host) :
    {c : Presheaf.{0}} → {k : Nat} → {s : Telescope c k} → {ds : VariableDeclarations s} →
    CutSource s ds → CutSource s ds → Prop
  | erase {c : Presheaf.{0}} {k : Nat} {s : Telescope c k} {ds : VariableDeclarations s}
      {body : CutSource s ds} {type : Expr .formation k s.dimensionCount}
      {label : Nat} {reading : SurfaceReading s}
      (spine : names.Spine label body) (nonempty : 1 < body.reductionWeight)
      (checked : Derives (names.install host) (.ascribeBuilt type body) reading) :
      EraseRoot host (.ascribeBuilt type body) (.ascribeBuilt type (.name label))

def eraseRules (host : Host) : RootRelation := ⟨names.EraseRoot host⟩

theorem eraseRules_sound {host : Host} (stable : CarrierConversions host.lexical.conversions) :
    RootSound (names.eraseRules host) (names.install host) := by
  intro _ _ _ _ _ _ move
  cases move with
  | erase spine _ checked =>
    obtain ⟨_, found⟩ := spine.ascribed_registered names checked
    exact spine.replacement names stable found checked

theorem eraseRules_decrease (host : Host) : RootDecreasing (names.eraseRules host) := by
  intro _ _ _ _ _ _ move
  cases move with
  | erase _ nonempty _ =>
    simp only [reductionWeight]
    omega

/-- Decidable tests are only needed for the actual substitutions
carried by a name spine. No comparisons of term values are made. -/
abbrev ParameterTests := ∀ ctx : SubstitutionContext, Decidable (names.OverParameters ctx)

private def readSpine (tests : names.ParameterTests) :
    {c : Presheaf.{0}} → {k : Nat} → {s : Telescope c k} → {ds : VariableDeclarations s} →
    (source : CutSource s ds) → Option { label : Nat // names.Spine label source }
  | _, _, _, _, .name label => some ⟨label, .name⟩
  | _, _, _, _, .cut ctx body =>
    if over : names.OverParameters ctx then
      (readSpine tests body).map (fun child => ⟨child.val, .cut over child.property⟩)
    else none
  | _, _, _, _, _ => none

private theorem readSpine_exact (tests : names.ParameterTests) {source : CutSource scope decls} {label : Nat}
    (spine : names.Spine label source) :
    names.readSpine tests source = some ⟨label, spine⟩ := by
  induction spine with
  | name => rfl
  | cut over _ ih => simp only [readSpine, dite_eq_left over, ih, Option.map_some]

theorem erase_root_target_unique {host : Host} {source first next : CutSource scope decls}
    (left : names.EraseRoot host source first) (right : names.EraseRoot host source next) :
    first = next := by
  classical
  let tests : names.ParameterTests := fun _ => Classical.propDecidable _
  cases left with
  | erase spine _ _ =>
    cases right with
    | erase alternative _ _ =>
      have same := Option.some.inj ((names.readSpine_exact tests spine).symm.trans
        (names.readSpine_exact tests alternative))
      cases congrArg Subtype.val same
      rfl

private theorem readSpine_none_on_step {host : Host} (tests : names.ParameterTests)
    {first next : CutSource scope decls} (step : ContextStep (names.eraseRules host) first next) :
    names.readSpine tests first = none := by
  induction step
  case root move => cases move; rfl
  case cut ctx _ ih => simp [readSpine, ih]
  all_goals rfl

theorem erase_rootPeaks (host : Host) : RootContextPeaks (names.eraseRules host) := by
  classical
  let tests : names.ParameterTests := fun _ => Classical.propDecidable _
  intro _ _ _ _ _ _ _ first competing
  cases first with
  | erase spine _ _ =>
    cases competing with
    | root second =>
      have same := names.erase_root_target_unique (.erase spine ‹_› ‹_›) second
      cases same
      exact ⟨_, .refl _, .refl _⟩
    | ascribeBuilt _ inner =>
      have impossible := names.readSpine_none_on_step tests inner
      rw [names.readSpine_exact tests spine] at impossible
      cases impossible

theorem erase_confluent {host : Host} {first left right : CutSource scope decls}
    (leftSteps : ContextSteps (names.eraseRules host) first left)
    (rightSteps : ContextSteps (names.eraseRules host) first right) :
    ReductionJoin (ContextStep (names.eraseRules host)) left right :=
  ContextSteps.confluent_of_rootPeaks (names.erase_rootPeaks host)
    (ContextStep.stronglyNormalizing (names.eraseRules_decrease host)) leftSteps rightSteps

private def select (host : Host) (tests : names.ParameterTests) :
    {c : Presheaf.{0}} → {k : Nat} → {s : Telescope c k} → {ds : VariableDeclarations s} →
    (source : CutSource s ds) → Option {target : CutSource s ds // (names.eraseRules host).moves source target}
  | _, _, _, _, .ascribeBuilt type body =>
    if nonempty : 1 < body.reductionWeight then
      match names.readSpine tests body with
      | none => none
      | some read => do
        let check ← (eliminate (names.install host) (.ascribeBuilt type body)).attach
        let accepted := eliminate_reflects (names.install host) _ check.val check.property
        return ⟨.ascribeBuilt type (.name read.val), .erase read.property nonempty accepted⟩
    else none
  | _, _, _, _, _ => none

def selector (host : Host) (tests : names.ParameterTests) : RootSelector (names.eraseRules host) where
  next := names.select host tests
  exhausted _ missing _ moves := by
    cases moves with
    | erase spine nonempty checked =>
      simp [select, nonempty, names.readSpine_exact tests spine, checked.accepts] at missing

def normalize (host : Host) (tests : names.ParameterTests) (source : CutSource scope decls) :
    FinishedReduction (names.eraseRules host) source :=
  normalizeWith (names.selector host tests) (names.eraseRules_decrease host) source

theorem normalize_observation {host : Host} (stable : CarrierConversions host.lexical.conversions)
    (tests : names.ParameterTests) (source : CutSource scope decls) :
    observe (names.install host) (names.normalize host tests source).normal =
      observe (names.install host) source :=
  ((names.normalize host tests source).path.toEquality (names.eraseRules_sound stable)).observe_eq.symm

@[instance_reducible] def terminalTests (names : AnchoredNames PresheafNat.terminal) : names.ParameterTests :=
  fun _ => .isTrue (Map.equal_of_apply_eq fun _ => @Subsingleton.elim PUnit inferInstance _ _)

@[instance_reducible] def finiteParameterTest (ctx : SubstitutionContext) (sites : FiniteGenerators ctx.new)
    (tests : ∀ site ∈ sites.sites, DecidableEq (parameters.At site.1)) : Decidable (names.OverParameters ctx) := by
  let first := ctx.geometry.map.thenMap (names.project ctx.source)
  let next := names.project ctx.target
  let checked := sites.sites.attach.all fun site =>
    @decide _ (tests site.val site.property (first.apply site.val.2) (next.apply site.val.2))
  have exact : checked = true ↔ names.OverParameters ctx := by
    rw [OverParameters, sites.maps_eq_iff]
    simp only [checked, List.all_eq_true, decide_eq_true_eq]
    exact ⟨fun yes site listed => yes ⟨site, listed⟩ (List.mem_attach _ _),
      fun all site _ => all site.val site.property⟩
  exact decidable_of_iff _ exact

theorem inline_spine {host : Host} (stable : CarrierConversions host.lexical.conversions)
    {source : WrittenCut n scope.dimensionCount} {first : CutSource scope decls} {label : Nat}
    (sourceAt : WrittenCut.lower (names.install host) scope decls source = some first)
    (spine : names.Spine label first)
    (proposalAt : WrittenCut.lower (names.install host) scope decls (WrittenCut.inlineCuts source).val = some (.name label))
    {type : Expr .formation n scope.dimensionCount} {reading : SurfaceReading scope}
    (checked : Derives (names.install host) (.ascribeBuilt type first) reading)
    (generators : FiniteGenerators context)
    (tests : (expected : Lexical.TypeReading context) → Forms (names.install host) scope decls type expected →
      WrittenCut.GeneratorFibreTests generators expected.expected.type) :
    WrittenCut.inlineChecked (names.install host) scope decls type source generators tests = some (WrittenCut.inlineCuts source) := by
  obtain ⟨_, found⟩ := spine.ascribed_registered names checked
  have agrees := spine.replacement names stable found checked
  obtain ⟨actual, actualAt, _⟩ := agrees.transport checked
  exact (WrittenCut.inlineChecked_exact source generators tests).mpr
    ⟨first, .name label, sourceAt, proposalAt, ⟨reading, checked⟩, ⟨actual, actualAt⟩, agrees⟩

end AnchoredNames

namespace AnchoredNameExample

open PresheafNat (terminal fibrantNat)
open PathConfluenceObstruction (registry eqIso)

private abbrev root := Telescope.empty terminal
private abbrev declarations := VariableDeclarations.default root

private def natural : ExpectedType terminal := ⟨fibrantNat, .given fibrantNat⟩

private def value : Section fibrantNat :=
  ⟨⟨fun site => ⟨site, (7 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def signature : AnchoredNames terminal where
  project _ := ⟨fun _ => (), fun _ _ => rfl⟩
  types label := if label = 0 then some natural else none
  terms label := if label = 1 then some ⟨_, value, natural.form⟩ else none
  codes _ := none

private noncomputable def baseHost : Host where
  lexical := {
    conversions := registry
    typeName _ _ := none
    termName _ _ := none
    pathHead _ := none
    pathBoundary _ := none
    glueBoundary _ := none
    kanBoundary _ _ := none }
  name _ _ := none
  meaning _ _ _ := none
  extension {_} {_} _ {_} {_} _ _ := none

private noncomputable abbrev host := signature.install baseHost
private abbrev type : Expr .formation 0 0 := .name 0
private abbrev written : WrittenCut 0 0 := .dimensionCut .bottom (.dimensionCut .top (.name 1))
private abbrev outer := SubstitutionContext.singleDimension declarations .bottom
private abbrev inner := SubstitutionContext.singleDimension outer.sourceDecls .top
private abbrev original : CutSource root declarations := .cut outer (.cut inner (.name 1))

private def goal : Lexical.TypeReading terminal :=
  ⟨⟨_, .pull natural.form (signature.project root)⟩, none⟩

private theorem goalAt : Forms host root declarations type goal := .typeName rfl

@[instance_reducible] private def equalityAt (expected : Lexical.TypeReading terminal)
    (checked : Forms host root declarations type expected) :
    WrittenCut.GeneratorFibreTests FiniteGenerators.terminal expected.expected.type := by
  have same := Option.some.inj (goalAt.accepts.symm.trans checked.accepts)
  subst expected
  exact fun _ _ => Nat.decEq

/-- Both signs of an actual written dimension cut can be erased at
one checked type without looking up the name at a new declaration. -/
theorem inlines_signed_cuts :
    (WrittenCut.inlineCuts written).val = .name 1 ∧
    WrittenCut.inlineChecked host root declarations type written FiniteGenerators.terminal equalityAt =
      some (WrittenCut.inlineCuts written) := by
  have spine : signature.Spine 1 original :=
    .cut (@of_decide_eq_true _ (signature.terminalTests outer) rfl)
      (.cut (@of_decide_eq_true _ (signature.terminalTests inner) rfl) .name)
  have stable : AnchoredNames.CarrierConversions baseHost.lexical.conversions := fun _ _ _ => rfl
  obtain ⟨read, readAt, readType, _⟩ :=
    spine.reads signature baseHost (term := ⟨_, value, natural.form⟩) (by rfl)
  have typesMatch : read.type = goal.expected.type := readType
  let selected : SurfaceAt root goal.expected.form :=
    ⟨_, .convert goal.expected.form (eqIso typesMatch) read.term, rfl⟩
  have query : host.lexical.conversions.query read.formation goal.expected.form = some (eqIso typesMatch) := by
    classical
    change (if same : read.type = goal.expected.type then some (eqIso same) else none) = _
    exact dite_eq_left typesMatch
  have selectedAt : read.coerce host.lexical.conversions goal.expected.form = some selected :=
    (read.coerce_exact _ _ _).mpr ⟨_, query, rfl⟩
  have checked := Derives.ascribeBuilt goalAt readAt selectedAt
  exact ⟨rfl, signature.inline_spine stable (first := original) rfl spine rfl checked _ equalityAt⟩

end AnchoredNameExample

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct

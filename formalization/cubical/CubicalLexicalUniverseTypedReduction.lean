import CubicalLexicalUniverseReduction
import CubicalLexicalRegistryExtension

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct

open DependentPaths (Ambient Endpoints endpointSite pathType)
open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)

/-- Formation observations retain the whole native fibrant type.
A code observation retains the whole map into the Russell universe. -/
def Kind.Observation (kind : Kind) (context : Presheaf.{0}) : Type 1 :=
  match kind with
  | .formation => Small context
  | .code => Map context russellUniverse.{0}

def Kind.observe (kind : Kind) (result : kind.Result context) : kind.Observation context :=
  match kind with
  | .formation => result.expected.type
  | .code => result.code

theorem decodeQuote_native (host : Host) {context : Presheaf.{0}} {scope : Telescope context count}
    (declarations : VariableDeclarations scope) (written : Expr .formation count scope.dimensionCount) :
    (infer host scope declarations (.decode (.quote written))).map Kind.formation.observe =
      (infer host scope declarations written).map Kind.formation.observe := by
  rw [infer, infer]
  cases infer host scope declarations written with
  | none => rfl
  | some result =>
    exact congrArg some (Reading.fromFormation result).decodes

theorem quoteDecode_native (host : Host) {context : Presheaf.{0}} {scope : Telescope context count}
    (declarations : VariableDeclarations scope) (written : Expr .code count scope.dimensionCount) :
    (infer host scope declarations (.quote (.decode written))).map Kind.code.observe =
      (infer host scope declarations written).map Kind.code.observe := by
  rw [infer, infer]
  cases infer host scope declarations written with
  | none => rfl
  | some result =>
    exact congrArg some (Russell.classify_decodeFibrant result.code)

theorem Kind.type_eq_of_observe_eq (kind : Kind) {context : Presheaf.{0}}
    {first next : kind.Result context} (same : kind.observe first = kind.observe next) :
    (kind.formed first).expected.type = (kind.formed next).expected.type := by
  cases kind with
  | formation => exact same
  | code => exact first.decodes.symm.trans ((congrArg Russell.decodeFibrant same).trans next.decodes)

theorem Forms.contract_decodeQuote {host : Host} {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {written : Expr .formation count scope.dimensionCount}
    {old : Lexical.TypeReading context}
    (checked : Forms host scope decls (.decode (.quote written)) old) :
    ∃ result, Forms host scope decls written result ∧ old.expected.type = result.expected.type := by
  have equality := decodeQuote_native host decls written
  rw [checked.accepts] at equality
  cases accepted : infer host scope decls written with
  | none => simp [accepted] at equality
  | some result =>
    refine ⟨result, (infer_iff host scope decls written result).mp accepted, ?_⟩
    rw [accepted] at equality
    exact Option.some.inj equality

theorem Forms.contract_quoteDecode {host : Host} {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {written : Expr .code count scope.dimensionCount} {old : Reading context}
    (checked : Forms host scope decls (.quote (.decode written)) old) :
    ∃ result, Forms host scope decls written result ∧ old.code = result.code := by
  have equality := quoteDecode_native host decls written
  rw [checked.accepts] at equality
  cases accepted : infer host scope decls written with
  | none => simp [accepted] at equality
  | some result =>
    refine ⟨result, (infer_iff host scope decls written result).mp accepted, ?_⟩
    rw [accepted] at equality
    exact Option.some.inj equality

def pathEndpoint (family : Lexical.TypeReading (Russell.UATransport.intervalProduct context))
    (side : Bool) : Lexical.TypeReading context :=
  ⟨⟨_, .pull family.expected.form (endpointSite context side)⟩, none⟩

theorem endpointTypeEquality {first next : Lexical.TypeReading (Russell.UATransport.intervalProduct context)}
    (same : first.expected.type = next.expected.type) (side : Bool) :
    (pathEndpoint first side).expected.type = (pathEndpoint next side).expected.type :=
  congrArg (fun family => family.reindex (endpointSite context side)) same

/-- An endpoint whose checker selected a conversion from an actual
synthesis, with the certificate at the exact selected formation. -/
structure ConvertedEndpoint (host : LexicalHost) {context : Presheaf.{0}} (scope : Telescope context count)
    (decls : VariableDeclarations scope) (term : LexicalTerm count scope.dimensionCount)
    (goal : Lexical.TypeReading context) where
  reading : SurfaceReading scope
  synth : Lexical.Synthesizes host scope decls term reading
  iso : FibrantIso reading.type goal.expected.type
  chosen : host.conversions.query reading.formation goal.expected.form = some iso

namespace ConvertedEndpoint

variable {host : LexicalHost} {context : Presheaf.{0}} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {term : LexicalTerm count scope.dimensionCount}
variable {goal : Lexical.TypeReading context}

def checked (endpt : ConvertedEndpoint host scope decls term goal) : SurfaceAt scope goal.expected.form :=
  ⟨convert endpt.iso endpt.reading.member, .convert goal.expected.form endpt.iso endpt.reading.term, rfl⟩

theorem checks (endpt : ConvertedEndpoint host scope decls term goal) :
    Lexical.Checks host scope decls term goal endpt.checked :=
  .convert endpt.synth endpt.chosen

private theorem convert_retarget {first middle next : Small context} (same : middle = next)
    (iso : FibrantIso first middle) (member : Section first) :
    convert (same ▸ iso : FibrantIso first next) member = (same ▸ convert iso member : Section next) := by
  subst next
  rfl

end ConvertedEndpoint

theorem pathType_transport {context : Presheaf.{0}} {first next : Ambient context} (same : first = next)
    (old : Endpoints first) (new : Endpoints next)
    (boundary : ∀ side, (congrArg (fun family => family.reindex (endpointSite context side)) same ▸ old side :
      Section (next.reindex (endpointSite context side))) = new side) :
    pathType old = pathType new := by
  subst next
  rw [show old = new from funext boundary]

def Host.withConversions (host : Host) (conversions : Conversions) : Host :=
  { host with lexical := { host.lexical with conversions := conversions } }

theorem Forms.extendRegistry {host : Host} {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {kind : Kind} {written : Expr kind count scope.dimensionCount}
    {result : kind.Result context} (formed : Forms host scope decls written result) {registry : Conversions}
    (preservesRegistry : host.lexical.conversions.Extends registry) :
    Forms (host.withConversions registry) scope decls written result := by
  have keeps := Lexical.registry_extension_preserves_judgments host.lexical registry preservesRegistry
  induction formed with
  | typeName found => exact .typeName found
  | codeName found => exact .codeName found
  | pi _ _ first second => exact .pi first second
  | sigma _ _ first second => exact .sigma first second
  | path _ lower upper line => exact .path line (keeps.checking lower) (keeps.checking upper)
  | observe synthesis offered => exact .observe (keeps.synthesis synthesis) offered
  | quote _ body => exact .quote body
  | decode _ body => exact .decode body
  | glue _ _ checked offered first second => exact .glue first second (keeps.checking checked) offered

namespace ConvertedEndpoint

variable {host : LexicalHost} {context : Presheaf.{0}} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {term : LexicalTerm count scope.dimensionCount}
variable {goal next : Lexical.TypeReading context}

def observation (endpt : ConvertedEndpoint host scope decls term goal)
    (same : goal.expected.type = next.expected.type) : ConversionObservation :=
  let result : Section next.expected.type := same ▸ endpt.checked.member
  ⟨⟨context, endpt.reading.type, next.expected.type, endpt.reading.formation, next.expected.form⟩,
    endpt.reading.member, result⟩

theorem recheck_observation {target : LexicalHost}
    (endpt : ConvertedEndpoint host scope decls term goal)
    (keeps : Lexical.PreservesJudgments host target) (same : goal.expected.type = next.expected.type)
    {I : Type u} {requests : I → ConversionObservation}
    (solved : ConversionObservation.Satisfied requests target.conversions) (atPosition : I)
    (written : requests atPosition = endpt.observation same) :
    ∃ result : SurfaceAt scope next.expected.form, Lexical.Checks target scope decls term next result ∧
      result.member = (same ▸ endpt.checked.member : Section next.expected.type) := by
  have answer := solved atPosition
  rw [written] at answer
  obtain ⟨iso, chosen, computes⟩ := answer
  exact ⟨⟨convert iso endpt.reading.member, .convert next.expected.form iso endpt.reading.term, rfl⟩,
    .convert (keeps.synthesis endpt.synth) chosen, computes⟩

end ConvertedEndpoint

section Path

variable {host : Host} {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {kind : Kind}
variable {first next : kind.Result (Russell.UATransport.intervalProduct context)}
variable {lo hi : LexicalTerm count scope.dimensionCount}
variable (same : kind.observe first = kind.observe next)
variable (lower : ConvertedEndpoint host.lexical scope decls lo (pathEndpoint (kind.formed first) false))
variable (upper : ConvertedEndpoint host.lexical scope decls hi (pathEndpoint (kind.formed first) true))

def pathRequests : Bool → ConversionObservation
  | false => lower.observation (endpointTypeEquality (kind.type_eq_of_observe_eq same) false)
  | true => upper.observation (endpointTypeEquality (kind.type_eq_of_observe_eq same) true)

/-- Rebuilding a surrounding Path retargets the actual checked endpoint
sections at the two new formations. The extension keeps the old
derivation and accepts the new one with the same native type or code. -/
theorem path_rewrite_with_registry
    {written reduced : Expr kind count (scope.dimensionCount + 1)}
    (oldFamily : Forms host scope.dimension decls.dimensionExtension written first)
    (newFamily : Forms host scope.dimension decls.dimensionExtension reduced next)
    (compatible : ConversionObservation.Compatible (pathRequests same lower upper))
    (oldAnswers : ConversionObservation.OldAnswersAgree (pathRequests same lower upper) host.lexical.conversions) :
    let registry := ConversionObservation.augment (pathRequests same lower upper) host.lexical.conversions compatible
    let target := host.withConversions registry
    let original := kind.path first lower.checked upper.checked
    Forms target scope decls (.path written lo hi) original ∧
      ∃ result, Forms target scope decls (.path reduced lo hi) result ∧ kind.observe original = kind.observe result := by
  let requests := pathRequests same lower upper
  let registry := ConversionObservation.augment requests host.lexical.conversions compatible
  let target := host.withConversions registry
  have preservesRegistry := ConversionObservation.augment_extends requests host.lexical.conversions compatible
  have keeps : Lexical.PreservesJudgments host.lexical target.lexical :=
    Lexical.registry_extension_preserves_judgments host.lexical registry preservesRegistry
  have satisfies : ConversionObservation.Satisfied requests target.lexical.conversions :=
    ConversionObservation.augment_satisfies requests host.lexical.conversions compatible oldAnswers
  let sameType := kind.type_eq_of_observe_eq same
  obtain ⟨low, lowChecked, lowExact⟩ := lower.recheck_observation keeps
    (endpointTypeEquality sameType false) satisfies false rfl
  obtain ⟨high, highChecked, highExact⟩ := upper.recheck_observation keeps
    (endpointTypeEquality sameType true) satisfies true rfl
  let oldEnds : Endpoints (kind.formed first).expected.type := fun
    | false => lower.checked.member
    | true => upper.checked.member
  let newEnds : Endpoints (kind.formed next).expected.type := fun
    | false => low.member
    | true => high.member
  have pathsEqual : pathType oldEnds = pathType newEnds := by
    apply pathType_transport sameType
    intro side
    cases side
    · exact lowExact.symm
    · exact highExact.symm
  refine ⟨(Forms.path oldFamily lower.checks upper.checks).extendRegistry preservesRegistry,
    kind.path next low high, .path (newFamily.extendRegistry preservesRegistry) lowChecked highChecked, ?_⟩
  cases kind
  · exact pathsEqual
  · exact congrArg (fun type : Small context => type.classify) pathsEqual

end Path

namespace TypedReductionExample

open PresheafNat (terminal fibrantNat)
open Russell.UATransport (intervalProduct)
open PathConfluenceObstruction (registry eqIso)

private def natural {context : Presheaf.{0}} : Small context :=
  fibrantNat.reindex ⟨fun _ => (), fun _ _ => rfl⟩

private def formedNat (context : Presheaf.{0}) : Lexical.TypeReading context :=
  ⟨⟨natural, .given natural⟩, none⟩

private def opened (context : Presheaf.{0}) := Reading.fromFormation (formedNat (intervalProduct context))
private def before (context : Presheaf.{0}) := decoded (opened context)
private def after (context : Presheaf.{0}) := formedNat (intervalProduct context)

private def termAt (scope : Telescope context count) (side : Bool) : SurfaceReading scope :=
  let native : Section fibrantNat :=
    ⟨⟨fun site => ⟨site, if side then (1 : Nat) else (0 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
  let read := opened context
  let family : Section read.formed.expected.type := native.pull ⟨fun _ => (), fun _ _ => rfl⟩
  let literal : Section read.asType.type := cast (congrArg Section read.decodes.symm) family
  .ofDecorated (.given (pathEndpoint (before context) side).expected.form (literal.pull (endpointSite context side)))

private def isDecodedEndpoint {context : Presheaf.{0}} {type : Small context}
    (form : Derivation context type) : Bool :=
  match form with
  | .pull (.universeTerm _) _ => true
  | _ => false

private noncomputable def onlyDecoded : Conversions where
  query first next := if isDecodedEndpoint next then registry.query first next else none

private noncomputable def host : Host where
  lexical := {
    conversions := onlyDecoded
    typeName {context} {_} _ _ := some (formedNat context).expected
    termName scope name := some (termAt scope (name == 1))
    pathHead _ := none
    pathBoundary _ := none
    glueBoundary _ := none
    kanBoundary _ _ := none
  }
  name _ _ := none
  meaning _ _ _ := none
  extension {_} {_} _ {_} {_} _ _ := none

private abbrev root := Telescope.empty terminal
private def decls := VariableDeclarations.default root
private def endpoint (side : Bool) : ConvertedEndpoint host.lexical root decls (.name (if side then 1 else 0))
    (pathEndpoint (before terminal) side) where
  reading := termAt root side
  synth := .name (by cases side <;> rfl)
  iso := eqIso rfl
  chosen := by
    have ordinary : registry.query (termAt root side).formation (pathEndpoint (before terminal) side).expected.form =
        some (eqIso rfl) := by
      classical
      change (if same : (pathEndpoint (before terminal) side).expected.type =
          (pathEndpoint (before terminal) side).expected.type then some (eqIso same) else none) = _
      rw [dite_eq_left rfl]
      rfl
    exact ordinary

private theorem formsBefore : Forms host root.dimension decls.dimensionExtension
    (.decode (.quote (.name 0))) (before terminal) :=
  .decode (.quote (.typeName rfl))

private theorem formsAfter : Forms host root.dimension decls.dimensionExtension (.name (kind := .formation) 0) (after terminal) :=
  .typeName rfl

private def redex : Expr .formation 0 root.dimensionCount := .path (.decode (.quote (.name 0))) (.name 0) (.name 1)
private def reduct : Expr .formation 0 root.dimensionCount := .path (.name 0) (.name 0) (.name 1)

private theorem endpointRejected :
    Lexical.checkWithDeclarations host.lexical root decls (.name 0) (pathEndpoint (after terminal) false) = none := by
  rw [Lexical.checkWithDeclarations]
  · have known : Lexical.synthesizeWithDeclarations host.lexical root decls (.name 0) = some (termAt root false) :=
      (Lexical.synthesize_iff _ _ _ _ _).mpr (.name rfl)
    rw [known]
    rfl
  all_goals
    intros
    contradiction

/-- A deterministic host may accept both endpoints only at their
literal decoded formations. Contracting the family in context can
then change acceptance even though the root native payload is equal. -/
theorem path_contract_needs_new_queries :
    UniverseReduction.Step redex reduct ∧ (infer host root decls redex).isSome ∧
      infer host root decls reduct = none := by
  refine ⟨.pathFamily _ _ (.decodeQuote _), ?_, ?_⟩
  · have accepted : infer host root decls redex =
        some (Kind.formation.path (before terminal) (endpoint false).checked (endpoint true).checked) :=
      (Forms.path formsBefore (endpoint false).checks (endpoint true).checks).accepts
    rw [accepted]
    rfl
  · have family := formsAfter.accepts
    rw [reduct]
    erw [infer.eq_def]
    dsimp only
    erw [family]
    simp only [Kind.formed, Option.bind_eq_bind, Option.bind]
    change (Lexical.checkWithDeclarations host.lexical root decls (.name 0) (pathEndpoint (after terminal) false)).bind _ = none
    rw [endpointRejected]
    rfl

private theorem ambientEq : (before terminal).expected.type = (after terminal).expected.type :=
  (opened terminal).decodes

private theorem solves_at (side : Bool) :
    ConversionObservation.Satisfied
      (fun _ : Unit => (endpoint side).observation (endpointTypeEquality ambientEq side)) registry := by
  intro _
  let same := endpointTypeEquality ambientEq side
  let iso := eqIso same
  refine ⟨iso, ?_, ConvertedEndpoint.convert_retarget same _ _⟩
  classical
  change (if equality : (pathEndpoint (before terminal) side).expected.type =
      (pathEndpoint (after terminal) side).expected.type then some (eqIso equality) else none) = some iso
  rw [dite_eq_left same]

private theorem solved :
    ConversionObservation.Satisfied (pathRequests
      (kind := .formation) (first := before terminal) (next := after terminal)
      ambientEq (endpoint false) (endpoint true)) registry := by
  intro side
  cases side
  · exact solves_at false ()
  · exact solves_at true ()

/-- Adding compatible queries restores actual checking of both sides,
preserves all prior lookups, and retains the entire native Path type. -/
theorem path_contract_accepts_after_augmentation :
    ∃ more : Conversions, host.lexical.conversions.Extends more ∧
      ∃ first last : Lexical.TypeReading terminal,
        infer (host.withConversions more) root decls redex = some first ∧
        infer (host.withConversions more) root decls reduct = some last ∧
        first.expected.type = last.expected.type := by
  let requests := pathRequests (kind := .formation) (first := before terminal) (next := after terminal)
    ambientEq (endpoint false) (endpoint true)
  have agreement : ConversionObservation.OldAnswersAgree requests host.lexical.conversions := by
    intro key answer chosen i atKey
    cases i <;> subst key <;> change none = some answer at chosen <;> contradiction
  have compatible := ConversionObservation.compatible_of_satisfied requests solved
  obtain ⟨original, last, reduced, equalType⟩ :=
    path_rewrite_with_registry (kind := .formation) (first := before terminal) (next := after terminal)
      ambientEq (endpoint false) (endpoint true) formsBefore formsAfter compatible agreement
  exact ⟨_, ConversionObservation.augment_extends requests _ compatible, _, last,
    original.accepts, reduced.accepts, equalType⟩

end TypedReductionExample

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct

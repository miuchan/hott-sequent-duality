import CubicalLexicalDirectUniverse
import CubicalLexicalReplayContext
import CubicalLexicalDirectGlueReplay

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct

open ScheduledRussellProducts (Small)
open BoundSides (Dimension)
open FormationCompiler (Comparison Derivation)
open DependentPaths (Ambient endpointSite endpointComparison declaredPathComparison)
open Lexical (SubstitutionContext RecheckedSynthesis)
open Russell (decodeFibrant)

/-- Strict transport uses equality of the entire natural code map.
The resulting comparison is the pullback comparison on the actual
decoded family, including its chosen Kan operation. -/
def compareExactCode {old new : Presheaf.{0}} (change : Map new old)
    {first : Map old russellUniverse.{0}} {next : Map new russellUniverse.{0}}
    (codes : next = change.thenMap first) :
    Comparison (decodeFibrant next) (decodeFibrant first) change :=
  let same := (congrArg decodeFibrant codes).trans (DependentRussell.reuse_substitute first change)
  cast (congrArg (fun type : Small new => Comparison type (decodeFibrant first) change) same.symm)
    (Comparison.canonical (decodeFibrant first) change)

theorem compareExactCode_rebuild {old new : Presheaf.{0}} (change : Map new old)
    (code : Map old russellUniverse.{0}) :
    compareExactCode change (first := code) (next := change.thenMap code) rfl =
      ((DependentRussell.form code).rebuild change).comparison :=
  rfl

/-- A comparison of the selected small presentations can be used for
the native universe-term formulations of the same whole codes. -/
def compareDecoding {old new : Presheaf.{0}} (change : Map new old) (first : Reading old) (next : Reading new)
    (comparison : Comparison next.formed.expected.type first.formed.expected.type change) :
    Comparison (decoded next).expected.type (decoded first).expected.type change :=
  cast (congrArg (fun type : Small new => Comparison type (decodeFibrant first.code) change) next.decodes.symm)
    (cast (congrArg (fun type : Small old => Comparison next.formed.expected.type type change) first.decodes.symm)
      comparison)

/-- Code equality here is literal, including the underlying Kan
choice. A Cartesian comparison suffices for replay when this stronger
equality between selected presentations is unavailable. -/
theorem code_pull_iff_selected_type {old new : Presheaf.{0}} (change : Map new old)
    (first : Reading old) (next : Reading new) :
    next.code = change.thenMap first.code ↔
      next.formed.expected.type = first.formed.expected.type.reindex change := by
  constructor
  · intro codes
    exact next.decodes.symm.trans ((congrArg decodeFibrant codes).trans
      ((DependentRussell.reuse_substitute first.code change).trans
        (congrArg (fun type : Small old => type.reindex change) first.decodes)))
  · intro types
    exact next.quote_exact.symm.trans ((congrArg (fun type : Small new => type.classify) types).trans
      ((DependentRussell.quote_substitute first.formed.expected.form change).trans
        (congrArg change.thenMap first.quote_exact)))

/-- The actual rechecked carrier sections yield equal observed
code maps when the meaning chosen in the target commutes with the
carrier comparison. -/
theorem observedCode_along {old new : Presheaf.{0}} {carrier : Small old} {nextCarrier : Small new}
    {change : Map new old} (comparison : Comparison nextCarrier carrier change)
    (first : Section carrier) (next : Section nextCarrier) (agrees : Section.Compares comparison first next)
    (meaning : Map carrier.family.total russellUniverse.{0}) (nextMeaning : Map nextCarrier.family.total russellUniverse.{0})
    (meanings : nextMeaning = comparison.map.value.thenMap meaning) :
    (Reading.fromCarrier next nextMeaning).code = change.thenMap (Reading.fromCarrier first meaning).code := by
  apply Map.equal_of_apply_eq
  intro d site
  change nextMeaning.apply (next.member.apply site) = meaning.apply (first.member.apply (change.apply site))
  rw [meanings]
  exact congrArg meaning.apply (agrees site)

/-- Replay keeps the normal rule-selected presentation at its
actual scope, together with the full dependent comparison. -/
structure Rechecked (host : Host) (ctx : SubstitutionContext) {kind : Kind}
    (written : Expr kind ctx.n ctx.source.dimensionCount) (first : kind.Result ctx.old) where
  result : kind.Result ctx.new
  forms : Forms host ctx.target ctx.targetDecls (written.subst ctx.written) result
  compares : Comparison (kind.formed result).expected.type (kind.formed first).expected.type ctx.geometry.map

theorem Rechecked.accepts {host : Host} {ctx : SubstitutionContext} {kind : Kind}
    {written : Expr kind ctx.n ctx.source.dimensionCount} {first : kind.Result ctx.old}
    (moved : Rechecked host ctx written first) :
    infer host ctx.target ctx.targetDecls (written.subst ctx.written) = some moved.result :=
  moved.forms.accepts

theorem Rechecked.uniqueTarget {host : Host} {ctx : SubstitutionContext} {kind : Kind}
    {written : Expr kind ctx.n ctx.source.dimensionCount} {first : kind.Result ctx.old}
    (moved : Rechecked host ctx written first) {independent : kind.Result ctx.new}
    (actual : Forms host ctx.target ctx.targetDecls (written.subst ctx.written) independent) :
    moved.result = independent :=
  Option.some.inj (moved.accepts.symm.trans actual.accepts)

/-- Quotation keeps the formation and its complete comparison on
both sides while classifying the selected fibrant types. -/
def Rechecked.quote {host : Host} {ctx : SubstitutionContext}
    {written : Expr .formation ctx.n ctx.source.dimensionCount} {first : Lexical.TypeReading ctx.old}
    (moved : Rechecked host ctx written first) : Rechecked host ctx (.quote written) (Reading.fromFormation first) :=
  ⟨Reading.fromFormation moved.result, .quote moved.forms, moved.compares⟩

/-- Decoding uses the actual code read by the target expression and
changes the type presentation to the literal universe-term rule. -/
def Rechecked.decode {host : Host} {ctx : SubstitutionContext}
    {written : Expr .code ctx.n ctx.source.dimensionCount} {first : Reading ctx.old}
    (moved : Rechecked host ctx written first) : Rechecked host ctx (.decode written) (decoded first) :=
  ⟨decoded moved.result, .decode moved.forms, compareDecoding ctx.geometry.map first moved.result moved.compares⟩

theorem Rechecked.decode_formation {host : Host} {ctx : SubstitutionContext}
    {written : Expr .code ctx.n ctx.source.dimensionCount} {first : Reading ctx.old}
    (moved : Rechecked host ctx written first) :
    moved.decode.result.expected.form = .universeTerm moved.result.code :=
  rfl

theorem Rechecked.quote_formed {host : Host} {ctx : SubstitutionContext}
    {written : Expr .formation ctx.n ctx.source.dimensionCount} {first : Lexical.TypeReading ctx.old}
    (moved : Rechecked host ctx written first) :
    moved.quote.result.formed = moved.result :=
  rfl

theorem Rechecked.quote_decode_code {host : Host} {ctx : SubstitutionContext}
    {written : Expr .code ctx.n ctx.source.dimensionCount} {first : Reading ctx.old}
    (moved : Rechecked host ctx written first) :
    moved.decode.quote.result.code = moved.result.code :=
  DependentRussell.quote_reuse moved.result.code

theorem Rechecked.decode_quote_type {host : Host} {ctx : SubstitutionContext}
    {written : Expr .formation ctx.n ctx.source.dimensionCount} {first : Lexical.TypeReading ctx.old}
    (moved : Rechecked host ctx written first) :
    moved.quote.decode.result.expected.type = moved.result.expected.type :=
  DependentRussell.reuse_quote moved.result.expected.form

def Expr.containsGlue : Expr kind n d → Prop
  | .name _ | .observe _ _ => False
  | .pi first next | .sigma first next => first.containsGlue ∨ next.containsGlue
  | .path family _ _ => family.containsGlue
  | .quote type => type.containsGlue
  | .decode code => code.containsGlue
  | .glue _ _ _ _ _ => True

/-- Primitive declarations and ordinary term premises are relative to
the two actual hosts. Structured formation, quotation and decoding
are replayed by the theorem below. -/
structure ReplayRules (sourceHost targetHost : Host) where
  admissible : SubstitutionContext → Prop
  typeName : ∀ (ctx : SubstitutionContext), admissible ctx →
    ∀ {label : Nat} {first : ExpectedType ctx.old},
      sourceHost.lexical.typeName ctx.source label = some first →
      ∃ next, targetHost.lexical.typeName ctx.target label = some next ∧
        Nonempty (Comparison next.type first.type ctx.geometry.map)
  codeName : ∀ (ctx : SubstitutionContext), admissible ctx →
    ∀ {label : Nat} {code : Map ctx.old russellUniverse.{0}},
      sourceHost.name ctx.source label = some code →
      targetHost.name ctx.target label = some (ctx.geometry.map.thenMap code)
  binder : ∀ (ctx : SubstitutionContext), admissible ctx →
    ∀ {first : ExpectedType ctx.old} {next : ExpectedType ctx.new}
      (comparison : Comparison next.type first.type ctx.geometry.map),
      admissible (ctx.termBinder first.form next.form comparison)
  dimension : ∀ (ctx : SubstitutionContext), admissible ctx → admissible ctx.dimensionBinder
  observe : ∀ (ctx : SubstitutionContext), admissible ctx →
    ∀ {term : ctx.SourceTerm} {label : Nat} {first : SurfaceReading ctx.source}
      {meaning : Map first.type.family.total russellUniverse.{0}},
      Lexical.Synthesizes sourceHost.lexical ctx.source ctx.sourceDecls term first →
      sourceHost.meaning ctx.source first.type label = some meaning →
      ∃ moved : RecheckedSynthesis targetHost.lexical ctx term first,
        targetHost.meaning ctx.target moved.reading.type label = some (moved.comparison.map.value.thenMap meaning)
  endpoint : ∀ (ctx : SubstitutionContext), admissible ctx →
    ∀ {family : Ambient ctx.old} {nextFamily : Ambient ctx.new}
      (form : Derivation _ family) (nextForm : Derivation _ nextFamily)
      (comparison : Comparison nextFamily family ctx.dimensionBinder.geometry.map)
      (side : Bool) {term : ctx.SourceTerm}
      {first : SurfaceAt ctx.source (.pull form (endpointSite ctx.old side))},
      Lexical.Checks sourceHost.lexical ctx.source ctx.sourceDecls term ⟨⟨_, .pull form (endpointSite ctx.old side)⟩, none⟩ first →
      ∃ next : SurfaceAt ctx.target (.pull nextForm (endpointSite ctx.new side)),
        Lexical.Checks targetHost.lexical ctx.target ctx.targetDecls (term.subst ctx.written)
          ⟨⟨_, .pull nextForm (endpointSite ctx.new side)⟩, none⟩ next ∧
        Section.Compares (endpointComparison ctx.geometry.map comparison side) first.member next.member

/-- The new face-local function and its chosen extension, after both
child formations have independently rechecked. The last two fields
state the compatibility of these actual data with their source data. -/
structure GluePremisesAcross (host : Host) (ctx : SubstitutionContext) (guard : Dimension ctx.source.dimensionCount)
    (first : LexicalGlueSource.Reading ctx.source guard)
    (nextBase : Lexical.TypeReading ctx.new) (nextPart : Lexical.TypeReading (ctx.directGlueFace guard).new)
    (baseCmp : Comparison nextBase.expected.type first.base.expected.type ctx.geometry.map)
    (partCmp : Comparison nextPart.expected.type first.part.expected.type (ctx.directGlueFace guard).geometry.map)
    (written : ctx.SourceTerm) (label : Nat) where
  forward : SurfaceAt (ctx.directGlueFace guard).target
    (LexicalGlueSource.forwardGoal (LexicalGlueSource.exterior ctx.target (guard.subst ctx.written.dimension))
      nextBase.expected nextPart.expected).expected.form
  extension : Data.FibreExtension (data := Data.fullFibreData (LexicalGlueSource.forwardMap forward.member))
    (cof := Cofibrations.original)
  checked : Lexical.Checks host.lexical (ctx.directGlueFace guard).target (ctx.directGlueFace guard).targetDecls
    (written.subst ctx.written)
    (LexicalGlueSource.forwardGoal (LexicalGlueSource.exterior ctx.target (guard.subst ctx.written.dimension))
      nextBase.expected nextPart.expected) forward
  offered : host.extension (ctx.directGlueFace guard).target (LexicalGlueSource.forwardMap forward.member) label =
    some extension
  forwardSquare : GlueForwardSquare ctx guard first ⟨nextBase, nextPart, forward, extension⟩ baseCmp partCmp
  preserves : Data.GlueComparison.PreservesFibreExtension
    (glueRawComparison ctx guard first ⟨nextBase, nextPart, forward, extension⟩ baseCmp partCmp forwardSquare)
    (⟨nextBase, nextPart, forward, extension⟩ : LexicalGlueSource.Reading ctx.target
      (guard.subst ctx.written.dimension)).formation.extension first.formation.extension

namespace GluePremisesAcross

variable {host : Host} {ctx : SubstitutionContext} {guard : Dimension ctx.source.dimensionCount}
variable {first : LexicalGlueSource.Reading ctx.source guard}
variable {nextBase : Lexical.TypeReading ctx.new} {nextPart : Lexical.TypeReading (ctx.directGlueFace guard).new}
variable {baseCmp : Comparison nextBase.expected.type first.base.expected.type ctx.geometry.map}
variable {partCmp : Comparison nextPart.expected.type first.part.expected.type (ctx.directGlueFace guard).geometry.map}
variable {written : ctx.SourceTerm} {label : Nat}
variable (moved : GluePremisesAcross host ctx guard first nextBase nextPart baseCmp partCmp written label)

def reading : LexicalGlueSource.Reading ctx.target (guard.subst ctx.written.dimension) :=
  ⟨nextBase, nextPart, moved.forward, moved.extension⟩

def comparison : Comparison moved.reading.asType.expected.type first.asType.expected.type ctx.geometry.map :=
  compareGlue ctx guard first moved.reading baseCmp partCmp moved.forwardSquare moved.preserves

end GluePremisesAcross

/-- Local evidence for the additional written Glue formation rule. The
callback receives the recursively rechecked families and must supply
only checking and comparison of the forward function and extension. -/
structure GlueReplayRules (sourceHost targetHost : Host) (admissible : SubstitutionContext → Prop) : Type where
  face : ∀ (ctx : SubstitutionContext), admissible ctx → (guard : Dimension ctx.source.dimensionCount) →
    admissible (ctx.directGlueFace guard)
  forward : ∀ (ctx : SubstitutionContext), admissible ctx → (guard : Dimension ctx.source.dimensionCount) →
    ∀ (first : LexicalGlueSource.Reading ctx.source guard)
      {nextBase : Lexical.TypeReading ctx.new} {nextPart : Lexical.TypeReading (ctx.directGlueFace guard).new},
      (baseCmp : Comparison nextBase.expected.type first.base.expected.type ctx.geometry.map) →
      (partCmp : Comparison nextPart.expected.type first.part.expected.type (ctx.directGlueFace guard).geometry.map) →
      ∀ {written : ctx.SourceTerm} {label : Nat},
        Lexical.Checks sourceHost.lexical (ctx.directGlueFace guard).source (ctx.directGlueFace guard).sourceDecls written
          (LexicalGlueSource.forwardGoal (LexicalGlueSource.exterior ctx.source guard) first.base.expected first.part.expected)
          first.forward →
        sourceHost.extension (ctx.directGlueFace guard).source (LexicalGlueSource.forwardMap first.forward.member) label =
          some first.extension →
        Nonempty (GluePremisesAcross targetHost ctx guard first nextBase nextPart baseCmp partCmp written label)

private theorem recheckBelow {sourceHost targetHost : Host} (rules : ReplayRules sourceHost targetHost)
    (gluePolicy : Option (GlueReplayRules sourceHost targetHost rules.admissible)) (limit : Nat) :
    ∀ (ctx : SubstitutionContext), rules.admissible ctx →
      ∀ {kind : Kind} {written : Expr kind ctx.n ctx.source.dimensionCount} {first : kind.Result ctx.old},
        Forms sourceHost ctx.source ctx.sourceDecls written first → written.weight < limit → (gluePolicy.isSome = true ∨ ¬ written.containsGlue) →
        Nonempty (Rechecked targetHost ctx written first) := by
  induction limit with
  | zero =>
    intro ctx allowed kind written first formed size supported
    exact (Nat.not_lt_zero _ size).elim
  | succ limit recursive =>
    intro ctx allowed kind written first formed size supported
    cases formed with
    | typeName found =>
      obtain ⟨next, accepted, ⟨compare⟩⟩ := rules.typeName ctx allowed found
      exact ⟨⟨⟨next, none⟩, .typeName accepted, compare⟩⟩
    | codeName found =>
      let accepted := rules.codeName ctx allowed found
      exact ⟨⟨_, .codeName accepted, compareExactCode ctx.geometry.map rfl⟩⟩
    | pi headAt tailAt =>
      rename_i firstHead firstTail domain codomain
      have domainSize := Nat.lt_of_le_of_lt (Nat.le_add_right domain.weight codomain.weight) (Nat.lt_of_succ_lt_succ size)
      obtain ⟨head⟩ := recursive ctx allowed headAt domainSize (supported.imp id (fun glueFree glue => glueFree (.inl glue)))
      let under := ctx.termBinder (kind.formed firstHead).expected.form (kind.formed head.result).expected.form head.compares
      have tailSize := Nat.lt_of_le_of_lt (Nat.le_add_left codomain.weight domain.weight) (Nat.lt_of_succ_lt_succ size)
      obtain ⟨tail⟩ := recursive under (rules.binder ctx allowed
        (first := (kind.formed firstHead).expected) (next := (kind.formed head.result).expected) head.compares) tailAt tailSize
        (supported.imp id (fun glueFree glue => glueFree (.inr glue)))
      have comparison : Comparison (kind.formed (kind.pi head.result tail.result)).expected.type
          (kind.formed (kind.pi firstHead firstTail)).expected.type ctx.geometry.map := by
        cases kind <;> exact head.compares.pi tail.compares
      exact ⟨⟨_, .pi head.forms tail.forms, comparison⟩⟩
    | sigma headAt tailAt =>
      rename_i firstHead firstTail domain codomain
      have domainSize := Nat.lt_of_le_of_lt (Nat.le_add_right domain.weight codomain.weight) (Nat.lt_of_succ_lt_succ size)
      obtain ⟨head⟩ := recursive ctx allowed headAt domainSize (supported.imp id (fun glueFree glue => glueFree (.inl glue)))
      let under := ctx.termBinder (kind.formed firstHead).expected.form (kind.formed head.result).expected.form head.compares
      have tailSize := Nat.lt_of_le_of_lt (Nat.le_add_left codomain.weight domain.weight) (Nat.lt_of_succ_lt_succ size)
      obtain ⟨tail⟩ := recursive under (rules.binder ctx allowed
        (first := (kind.formed firstHead).expected) (next := (kind.formed head.result).expected) head.compares) tailAt tailSize
        (supported.imp id (fun glueFree glue => glueFree (.inr glue)))
      have comparison : Comparison (kind.formed (kind.sigma head.result tail.result)).expected.type
          (kind.formed (kind.sigma firstHead firstTail)).expected.type ctx.geometry.map := by
        cases kind <;> exact head.compares.sigma tail.compares
      exact ⟨⟨_, .sigma head.forms tail.forms, comparison⟩⟩
    | path line lowAt highAt =>
      rename_i lower upper opened family low high
      have childSize : family.weight < limit := Nat.lt_of_succ_lt_succ size
      obtain ⟨moved⟩ := recursive ctx.dimensionBinder (rules.dimension ctx allowed) line childSize supported
      let oldForm := (kind.formed opened).expected.form
      let newForm := (kind.formed moved.result).expected.form
      obtain ⟨newLow, lowerAt, lowerAgrees⟩ := rules.endpoint ctx allowed oldForm newForm moved.compares false lowAt
      obtain ⟨newHigh, upperAt, upperAgrees⟩ := rules.endpoint ctx allowed oldForm newForm moved.compares true highAt
      let firstEnds := Lexical.checkedEndpoints oldForm low high
      let nextEnds := Lexical.checkedEndpoints newForm newLow newHigh
      have endpoints : ∀ side, Section.Compares (endpointComparison ctx.geometry.map moved.compares side)
          (firstEnds side) (nextEnds side)
        | false => lowerAgrees
        | true => upperAgrees
      have composition : Comparison (kind.formed (kind.path moved.result newLow newHigh)).expected.type
          (kind.formed (kind.path opened low high)).expected.type ctx.geometry.map := by
        cases kind <;> exact declaredPathComparison ctx.geometry.map moved.compares firstEnds nextEnds endpoints
      exact ⟨⟨_, .path moved.forms lowerAt upperAt, composition⟩⟩
    | observe synthesis offered =>
      rename_i term label reading meaning
      obtain ⟨moved, accepted⟩ := rules.observe ctx allowed synthesis offered
      let nextMeaning := moved.comparison.map.value.thenMap meaning
      let next := Reading.fromCarrier moved.reading.member nextMeaning
      have commute : next.code = ctx.geometry.map.thenMap (Reading.fromCarrier reading.member meaning).code :=
        observedCode_along moved.comparison reading.member moved.reading.member moved.agrees meaning nextMeaning rfl
      exact ⟨⟨next, .observe moved.synthesizes accepted, compareExactCode ctx.geometry.map commute⟩⟩
    | quote formed =>
      obtain ⟨moved⟩ := recursive ctx allowed formed (Nat.lt_of_succ_lt_succ size) supported
      exact ⟨moved.quote⟩
    | decode formed =>
      obtain ⟨moved⟩ := recursive ctx allowed formed (Nat.lt_of_succ_lt_succ size) supported
      exact ⟨moved.decode⟩
    | glue baseAt partAt checked offered =>
      rename_i label guard base part forward reading
      cases gluePolicy with
      | none =>
        rcases supported with absent | glueFree
        · cases absent
        · exact (glueFree True.intro).elim
      | some glue =>
        have baseSize := Nat.lt_of_le_of_lt (Nat.le_add_right base.weight part.weight) (Nat.lt_of_succ_lt_succ size)
        obtain ⟨movedBase⟩ := recursive ctx allowed baseAt baseSize (.inl rfl)
        let localCtx := ctx.directGlueFace guard
        have partSize := Nat.lt_of_le_of_lt (Nat.le_add_left part.weight base.weight) (Nat.lt_of_succ_lt_succ size)
        obtain ⟨movedPart⟩ := recursive localCtx (glue.face ctx allowed guard) partAt partSize (.inl rfl)
        obtain ⟨moved⟩ := glue.forward ctx allowed guard reading movedBase.compares movedPart.compares checked offered
        exact ⟨⟨moved.reading.asType, .glue movedBase.forms movedPart.forms moved.checked moved.offered,
          moved.comparison⟩⟩

/-- Mutually sorted replay for direct lexical formations and universe
codes, including nested decode and quote, dependent binders and Path.
The Glue formation rule has a separate forward-map extension inquiry. -/
theorem recheck {sourceHost targetHost : Host} (rules : ReplayRules sourceHost targetHost)
    (ctx : SubstitutionContext) (allowed : rules.admissible ctx)
    {kind : Kind} {written : Expr kind ctx.n ctx.source.dimensionCount} {first : kind.Result ctx.old}
    (formed : Forms sourceHost ctx.source ctx.sourceDecls written first) (glueFree : ¬ written.containsGlue) :
    Nonempty (Rechecked targetHost ctx written first) :=
  recheckBelow rules none (written.weight + 1) ctx allowed formed (Nat.lt_succ_self _) (.inr glueFree)

/-- Recheck every type or code expression. Written Glue recurses into
the base and face-local types before checking the actual mapped
function and extension. -/
theorem recheckWithGlue {sourceHost targetHost : Host} (rules : ReplayRules sourceHost targetHost)
    (glue : GlueReplayRules sourceHost targetHost rules.admissible)
    (ctx : SubstitutionContext) (allowed : rules.admissible ctx)
    {kind : Kind} {written : Expr kind ctx.n ctx.source.dimensionCount} {first : kind.Result ctx.old}
    (formed : Forms sourceHost ctx.source ctx.sourceDecls written first) :
    Nonempty (Rechecked targetHost ctx written first) :=
  recheckBelow rules (some glue) (written.weight + 1) ctx allowed formed (Nat.lt_succ_self _) (.inl rfl)

namespace DirectUniverseReplayExample

open PresheafNat (terminal fibrantNat)
open BoundSides (Dimension)
open Russell.UATransport (intervalEndpoint)

private def namedCode (context : Presheaf.{0}) : Map context russellUniverse.{0} :=
  (⟨fun _ => (), fun _ _ => rfl⟩ : Map context terminal).thenMap fibrantNat.classify

private def host : Host where
  lexical :=
    { conversions := ⟨fun _ _ => none⟩
      typeName _ _ := none
      termName _ _ := none
      pathHead _ := none
      pathBoundary _ := none
      glueBoundary _ := none
      kanBoundary _ _ := none }
  name {context} {_count} _ label := if label = 0 then some (namedCode context) else none
  meaning _ _ _ := none
  extension := fun {_context} {_count} _ {_part} {_base} _ _ => none

private theorem noTermChecks (fuel : Nat) :
    ∀ {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count} {decls : VariableDeclarations scope}
      {written : LexicalTerm count scope.dimensionCount} {goal : Lexical.TypeReading context}
      {actual : SurfaceAt scope goal.expected.form},
      Lexical.Checks host.lexical scope decls written goal actual → written.weight < fuel → False := by
  induction fuel with
  | zero =>
    intro context count scope decls written goal actual checked size
    exact Nat.not_lt_zero _ size
  | succ fuel earlier =>
    intro context count scope decls written goal actual checked size
    cases checked with
    | lambda _ bodyAt => exact earlier bodyAt (Nat.lt_of_succ_lt_succ size)
    | pair _ firstAt secondAt =>
      apply earlier firstAt
      simp only [LexicalTerm.weight] at size
      exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_of_succ_lt_succ size)
    | pathAbstract _ _ denied _ => contradiction
    | glue _ _ _ denied _ => contradiction
    | convert _ denied => contradiction

private def rules : ReplayRules host host where
  admissible _ := True
  typeName := by
    intro ctx _ label first offered
    contradiction
  codeName := by
    intro ctx _ label code offered
    change (if label = 0 then some (namedCode ctx.old) else none) = some code at offered
    by_cases active : label = 0
    · subst label
      simp only [ite_true, Option.some.injEq] at offered
      cases offered
      rfl
    · simp [active] at offered
  binder := by
    intro ctx _ first next comparison
    exact True.intro
  dimension _ _ := True.intro
  observe := by
    intro ctx _ term label first meaning synthesized offered
    contradiction
  endpoint := by
    intro ctx _ first next firstForm nextForm comparison side term original checked
    exact (noTermChecks _ checked (Nat.lt_succ_self _)).elim

private abbrev root := Telescope.empty terminal
private abbrev source := Telescope.dimension (.term root fibrantNat)
private abbrev target := Telescope.dimension root

private def reverse : Dimension target.dimensionCount := .literal ⟨0, by decide⟩ false

private def writtenChange : LexicalSubstitution 1 source.dimensionCount 0 target.dimensionCount :=
  ⟨fun _ => .name 7, fun _ => reverse⟩

private def geometry : LexicalSubstitution.Geometry source target writtenChange :=
  .ofMap (MixedSubstitution.pairDimension
    ⟨fun site => ⟨site.1, (7 : Nat)⟩, fun _ _ => rfl⟩
    (DependentPaths.scopedPosition target reverse)) (fun index => by
      change Fin 1 at index
      have zero : index = 0 := Subsingleton.elim _ _
      subst index
      exact Map.equal_of_apply_eq fun _ => rfl)

private def ctx : SubstitutionContext :=
  ⟨source, target, writtenChange, geometry, .default source, .default target⟩

private def structured : Expr .code 1 source.dimensionCount := .sigma (.name 0) (.pi (.name 0) (.name 0))

private theorem codeAt {context : Presheaf.{0}} {scope : Telescope context count} (decls : VariableDeclarations scope) :
    Forms host scope decls (.name (kind := .code) 0) (Reading.fromCode (namedCode context)) :=
  .codeName rfl

theorem signedCoordinates : geometry.map.apply (d := 0) ((), intervalEndpoint false) =
    (⟨(), (7 : Nat)⟩, intervalEndpoint true) :=
  rfl

/-- Whole-code decoding and quotation recheck after a mixed cut
with a value assignment and signed dimension reversal. The actual
target code retains the chosen nested Sigma and Pi presentations
until the explicit decode step. -/
theorem signedStructuredRoundTrip :
    ∃ (first : Reading ctx.old) (moved : Rechecked host ctx structured first),
      infer host ctx.source ctx.sourceDecls (.quote (.decode structured)) = some (Reading.fromFormation (decoded first)) ∧
      infer host ctx.target ctx.targetDecls ((.quote (.decode structured) : Expr .code 1 source.dimensionCount).subst writtenChange) =
        some moved.decode.quote.result ∧
      moved.result.formed.expected.form.ordinaryEtaShape = .pair .opaqueHead (.function .opaqueHead) ∧
      moved.decode.result.expected.form = .universeTerm moved.result.code ∧
      moved.decode.quote.result.code = moved.result.code := by
  have initial : ∃ first, Forms host ctx.source ctx.sourceDecls structured first :=
    ⟨_, .sigma (codeAt _) (.pi (codeAt _) (codeAt _))⟩
  obtain ⟨first, written⟩ := initial
  obtain ⟨moved⟩ := recheck rules ctx True.intro written (by simp [structured, Expr.containsGlue])
  have target : ∃ actual, Forms host ctx.target ctx.targetDecls (structured.subst writtenChange) actual ∧
      actual.formed.expected.form.ordinaryEtaShape = .pair .opaqueHead (.function .opaqueHead) :=
    ⟨_, .sigma (codeAt _) (.pi (codeAt _) (codeAt _)), rfl⟩
  obtain ⟨actual, formedTarget, shape⟩ := target
  exact ⟨first, moved, (Forms.quote (Forms.decode written)).accepts, moved.decode.quote.accepts,
    (congrArg (fun reading : Reading ctx.new => reading.formed.expected.form.ordinaryEtaShape)
      (moved.uniqueTarget formedTarget)).trans shape, moved.decode_formation, moved.quote_decode_code⟩

end DirectUniverseReplayExample

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct

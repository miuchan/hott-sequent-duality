import CubicalPreparedPrincipalCoverage

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct

open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)

namespace FormationPreparation

/-- Literal preservation of one sort of accepted formation programs. -/
def KeepsReading (host : Host) (kind : Kind) : Prop :=
  ∀ {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {vars : VariableDeclarations scope}
    {written : Expr kind n scope.dimensionCount} {read : kind.Result c},
    Forms host scope vars written read → Forms host scope vars (UniverseReduction.normalize written) read

/-- Detect the constructor of a formation independently of its type index. -/
def hasUniverseHead {c : Presheaf.{0}} {A : Small c} : Derivation c A → Bool
  | .universeTerm _ => true
  | _ => false

/-- Exact formation preparation forces quotation followed by decoding
to preserve every accepted formation reading, including its presentation. -/
theorem decodeQuote_fixed {host : Host} (keeps : KeepsReading host .formation)
    {c : Presheaf.{0}} {scope : Telescope c n} {vars : VariableDeclarations scope}
    {written : Expr .formation n scope.dimensionCount} {read : Lexical.TypeReading c}
    (accepted : Forms host scope vars written read) : decoded (Reading.fromFormation read) = read := by
  have before := (keeps (.decode (.quote accepted))).accepts
  have after := (keeps accepted).accepts
  rw [(UniverseReduction.Step.decodeQuote written).normalize_eq, after] at before
  exact (Option.some.inj before).symm

/-- Exact code preparation forces the other round trip to preserve its
complete code reading, including the retained formation presentation. -/
theorem quoteDecode_fixed {host : Host} (keeps : KeepsReading host .code)
    {c : Presheaf.{0}} {scope : Telescope c n} {vars : VariableDeclarations scope}
    {written : Expr .code n scope.dimensionCount} {read : Reading c}
    (accepted : Forms host scope vars written read) : Reading.fromFormation (decoded read) = read := by
  have before := (keeps (.quote (.decode accepted))).accepts
  have after := (keeps accepted).accepts
  rw [(UniverseReduction.Step.quoteDecode written).normalize_eq, after] at before
  exact (Option.some.inj before).symm

/-- The two primitive presentation equations suffice for literal
rechecking. The dependent constructor cases keep their original
types, binder declarations, endpoint checks, and Glue extension. -/
structure LiteralRoundTrips (host : Host) : Prop where
  decodeQuote : ∀ {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {vars : VariableDeclarations scope}
    {written : Expr .formation n scope.dimensionCount} {read : Lexical.TypeReading c},
    Forms host scope vars written read → decoded (Reading.fromFormation read) = read
  quoteDecode : ∀ {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {vars : VariableDeclarations scope}
    {written : Expr .code n scope.dimensionCount} {read : Reading c},
    Forms host scope vars written read → Reading.fromFormation (decoded read) = read

private theorem LiteralRoundTrips.smartQuote {host : Host} (roots : LiteralRoundTrips host)
    {c : Presheaf.{0}} {scope : Telescope c n} {vars : VariableDeclarations scope}
    {written : Expr .formation n scope.dimensionCount} {read : Lexical.TypeReading c}
    (accepted : Forms host scope vars written read) :
    Forms host scope vars (UniverseReduction.smartQuote written) (Reading.fromFormation read) := by
  cases written <;> try exact .quote accepted
  case decode code =>
    cases accepted with
    | decode inner =>
      rw [UniverseReduction.smartQuote, roots.quoteDecode inner]
      exact inner

private theorem LiteralRoundTrips.smartDecode {host : Host} (roots : LiteralRoundTrips host)
    {c : Presheaf.{0}} {scope : Telescope c n} {vars : VariableDeclarations scope}
    {written : Expr .code n scope.dimensionCount} {read : Reading c}
    (accepted : Forms host scope vars written read) :
    Forms host scope vars (UniverseReduction.smartDecode written) (decoded read) := by
  cases written <;> try exact .decode accepted
  case quote type =>
    cases accepted with
    | quote inner =>
      rw [UniverseReduction.smartDecode, roots.decodeQuote inner]
      exact inner

theorem LiteralRoundTrips.keepsReading {host : Host} (roots : LiteralRoundTrips host) (kind : Kind) :
    KeepsReading host kind := by
  intro c n scope vars written read accepted
  induction accepted with
  | typeName found => exact .typeName found
  | codeName found => exact .codeName found
  | pi _ _ head tail => exact .pi head tail
  | sigma _ _ head tail => exact .sigma head tail
  | path _ lower upper line => exact .path line lower upper
  | observe synthesis offered => exact .observe synthesis offered
  | quote _ formed => exact roots.smartQuote formed
  | decode _ formed => exact roots.smartDecode formed
  | glue _ _ checked offered base part => exact .glue base part checked offered

/-- Exact preparation in both sorts is equivalent to the two local
equations at genuine checked root round trips. -/
theorem both_keepsReading_iff_roundTrips (host : Host) :
    (KeepsReading host .formation ∧ KeepsReading host .code) ↔ LiteralRoundTrips host := by
  refine ⟨fun ⟨forms, codes⟩ => ⟨decodeQuote_fixed forms, quoteDecode_fixed codes⟩,
    fun roots => ⟨roots.keepsReading .formation, roots.keepsReading .code⟩⟩

private theorem sameReading {c : Presheaf.{0}} {first next : Reading c}
    (code : first.code = next.code) (formed : first.formed = next.formed) : first = next := by
  cases first
  cases next
  cases code
  cases formed
  rfl

/-- The code round trip retains the code map, and replacing its
formation by the canonical decoder is its only presentation change. -/
theorem quoteDecode_fromCode {c : Presheaf.{0}} (read : Reading c) :
    Reading.fromFormation (decoded read) = Reading.fromCode read.code := by
  exact sameReading (Russell.classify_decodeFibrant read.code) rfl

theorem quoteDecode_eq_iff_formed {c : Presheaf.{0}} (read : Reading c) :
    Reading.fromFormation (decoded read) = read ↔ read.formed = decoded read := by
  constructor
  · intro same
    exact (congrArg Reading.formed same).symm
  · intro same
    rw [quoteDecode_fromCode]
    exact sameReading rfl same.symm

theorem decodeQuote_eq_iff_decoder {c : Presheaf.{0}} (read : Lexical.TypeReading c) :
    decoded (Reading.fromFormation read) = read ↔
      ∃ code : Map c russellUniverse.{0}, read = decoded (Reading.fromCode code) := by
  constructor
  · intro same
    exact ⟨(Reading.fromFormation read).code, same.symm⟩
  · rintro ⟨code, rfl⟩
    rw [quoteDecode_fromCode]
    rfl

/-- A successful observed code round trip rechecks exactly. Its
actual synthesized section and chosen meaning are reused unchanged. -/
theorem observed_roundTrip_exact {host : Host} {c : Presheaf.{0}} {scope : Telescope c n}
    {vars : VariableDeclarations scope} {term : LexicalTerm n scope.dimensionCount}
    {label : Nat} {read : SurfaceReading scope} {meaning : Map read.type.family.total russellUniverse.{0}}
    (synthesized : Lexical.Synthesizes host.lexical scope vars term read)
    (offered : host.meaning scope read.type label = some meaning) :
    let written : Expr .code n scope.dimensionCount := .observe term label
    let code := Reading.fromCarrier read.member meaning
    UniverseReduction.Step (.quote (.decode written)) written ∧
      Forms host scope vars (.quote (.decode written)) code ∧
      Forms host scope vars (UniverseReduction.normalize (.quote (.decode written))) code := by
  dsimp only
  have accepted := Forms.observe synthesized offered
  have roundTrip := Forms.quote (Forms.decode accepted)
  rw [quoteDecode_fromCode] at roundTrip
  exact ⟨.quoteDecode _, roundTrip, accepted⟩

theorem keepsReading_excludes_nonUniverseFormation {host : Host} (keeps : KeepsReading host .formation)
    {c : Presheaf.{0}} {scope : Telescope c n} {vars : VariableDeclarations scope}
    {written : Expr .formation n scope.dimensionCount} {read : Lexical.TypeReading c}
    (accepted : Forms host scope vars written read) : hasUniverseHead read.expected.form = true :=
  congrArg (fun value : Lexical.TypeReading c => hasUniverseHead value.expected.form)
    (decodeQuote_fixed keeps accepted).symm

/-- The obstruction survives the native unit and composition quotient.
The code decoder uses a universe-term formation at the exact same
fibrant carrier, with all chosen Kan data preserved. -/
theorem decodeQuote_changes_ordinary_name {host : Host} {c : Presheaf.{0}} {scope : Telescope c n}
    {vars : VariableDeclarations scope} {label : Nat} {A : Small c}
    (found : host.lexical.typeName scope label = some ⟨A, .given A⟩) :
    let written : Expr .formation n scope.dimensionCount := .name label
    let ordinary : Lexical.TypeReading c := ⟨⟨A, .given A⟩, none⟩
    let decodedName := decoded (Reading.fromFormation ordinary)
    UniverseReduction.Step (.decode (.quote written)) written ∧
      Forms host scope vars (.decode (.quote written)) decodedName ∧
      Forms host scope vars (UniverseReduction.normalize (.decode (.quote written))) ordinary ∧
      decodedName.expected.type = ordinary.expected.type ∧
      (⟨decodedName.expected.type, decodedName.expected.form.unital⟩ : ExpectedType c) ≠
        ⟨ordinary.expected.type, ordinary.expected.form.unital⟩ := by
  dsimp only
  let reading : Lexical.TypeReading c := ⟨⟨A, .given A⟩, none⟩
  refine ⟨.decodeQuote _, .decode (.quote (.typeName found)), .typeName found,
    (Reading.fromFormation reading).asType_exact, ?_⟩
  intro same
  have tags := congrArg (fun value : ExpectedType c => hasUniverseHead value.form) same
  change true = false at tags
  contradiction

end FormationPreparation

namespace CutSource

theorem PrincipalPreparationAgreement.excludes_nonUniverseFormation {host : Host}
    (agreement : PrincipalPreparationAgreement host)
    {c : Presheaf.{0}} {scope : Telescope c n} {vars : VariableDeclarations scope}
    {written : Expr .formation n scope.dimensionCount} {read : Lexical.TypeReading c}
    (accepted : Forms host scope vars written read) :
    FormationPreparation.hasUniverseHead read.expected.form = true :=
  FormationPreparation.keepsReading_excludes_nonUniverseFormation agreement.formation accepted

theorem no_principalPreparationAgreement_of_given_name {host : Host} {c : Presheaf.{0}}
    {scope : Telescope c n} {label : Nat} {A : Small c}
    (found : host.lexical.typeName scope label = some ⟨A, .given A⟩) : ¬ PrincipalPreparationAgreement host := by
  intro agreement
  have accepted : Forms host scope (VariableDeclarations.default scope)
      (.name (kind := .formation) label) ⟨⟨A, .given A⟩, none⟩ := .typeName found
  have shape := agreement.excludes_nonUniverseFormation accepted
  change false = true at shape
  contradiction

end CutSource

namespace FormationPreparation.AcceptanceExample

open PresheafNat (terminal fibrantNat)
open PathConfluenceObstruction (eqIso)
open CutSource

private def terminalMap (c : Presheaf.{0}) : Map c terminal :=
  ⟨fun _ => (), fun _ _ => rfl⟩

private def smallNat (c : Presheaf.{0}) : Small c := fibrantNat.reindex (terminalMap c)

private def ordinary (c : Presheaf.{0}) : Lexical.TypeReading c := ⟨⟨smallNat c, .given (smallNat c)⟩, none⟩

private def numeral : Section fibrantNat :=
  ⟨⟨fun site => ⟨site, (0 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def supplied {c : Presheaf.{0}} (scope : Telescope c n) : SurfaceReading scope :=
  .ofDecorated (.given (ordinary c).expected.form (numeral.pull (terminalMap c)))

/-- Permit ordinary equality conversions only when the *unital*
checking goal uses a universe decoder. -/
noncomputable def registry : Conversions where
  query source target :=
    if hasUniverseHead target.unital then PathConfluenceObstruction.registry.query source target else none

theorem registry_stable : registry.RespectsUnital := by
  intro c before after source source' target target' _ targetEq
  change target.unital = target'.unital at targetEq
  unfold registry
  simp only [targetEq, PathConfluenceObstruction.registry]

noncomputable def host : Host where
  lexical := {
    conversions := registry
    typeName {c} {_} _ _ := some (ordinary c).expected
    termName scope _ := some (supplied scope)
    pathHead _ := none
    pathBoundary _ := none
    glueBoundary _ := none
    kanBoundary _ _ := none
  }
  name _ _ := none
  meaning _ _ _ := none
  extension {_} {_} _ {_} {_} _ _ := none

abbrev scope := Telescope.empty terminal

def variables : VariableDeclarations scope := VariableDeclarations.default scope

def source : CutSource scope variables := .ascribeBuilt (.decode (.quote (.name 0))) (.name 0)

private theorem ordinary_forms : Forms host scope variables (.name (kind := .formation) 0) (ordinary terminal) :=
  .typeName rfl

theorem original_accepted : ∃ read, Derives host source read := by
  let read := Reading.fromFormation (ordinary terminal)
  let goal := (decoded read).expected.form
  let same : (ordinary terminal).expected.type = read.asType.type := read.asType_exact.symm
  let iso := eqIso same
  have query : registry.query (supplied scope).formation goal = some iso := by
    classical
    change (if same : (ordinary terminal).expected.type = read.asType.type then some (eqIso same) else none) = _
    rw [dite_eq_left same]
  let body : SurfaceAt scope goal :=
    ⟨convert iso (supplied scope).member, .convert goal iso (supplied scope).term, rfl⟩
  refine ⟨_, .ascribeBuilt (body := body) (.decode (.quote ordinary_forms)) (.name rfl) ?_⟩
  exact ((supplied scope).coerce_exact host.lexical.conversions goal body).mpr ⟨iso, query, rfl⟩

theorem prepared_rejected : eliminateUnital host (CodeExposurePrincipalOrigin.presented source) = none := by
  change eliminateWith host unitalReading (.ascribeBuilt (.name 0) (.name 0) : CutSource scope variables) = none
  rw [eliminateWith, ordinary_forms.accepts, eliminateWith]
  rfl

/-- Even a registry satisfying the native unital compatibility law can
lose an accepted ascription during unrestricted annotation preparation. -/
theorem ascription_preparation_changes_acceptance :
    host.lexical.conversions.RespectsUnital ∧ (∃ read, Derives host source read) ∧
      eliminateUnital host (CodeExposurePrincipalOrigin.presented source) = none :=
  ⟨registry_stable, original_accepted, prepared_rejected⟩

end FormationPreparation.AcceptanceExample

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct

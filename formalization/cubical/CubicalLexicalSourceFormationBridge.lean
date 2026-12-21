import CubicalLexicalRussellCodes
import CubicalLexicalJudgmentAdequacy

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell

open DependentPaths (endpointSite)

/-- A source judgment for the separate Russell code sort. Its ordinary
quote, carrier and endpoint premises are lexical source derivations,
with the previously checked binder used as the actual dependent scope. -/
inductive FormsCode (host : Host) : {context : Presheaf.{0}} → {count : Nat} →
    (scope : Telescope context count) → VariableDeclarations scope → Code count scope.dimensionCount → Reading context → Prop
  | name {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {declarations : VariableDeclarations scope} {label} {code : Map context russellUniverse.{0}}
      (declared : host.name scope label = some code) :
      FormsCode host scope declarations (.name label) (Reading.fromCode code)
  | quote {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {declarations : VariableDeclarations scope} {type : LexicalType count scope.dimensionCount}
      {formed : Lexical.TypeReading context}
      (source : Lexical.Forms host.lexical scope declarations type formed) :
      FormsCode host scope declarations (.quote type) (Reading.fromFormation formed)
  | observe {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {declarations : VariableDeclarations scope} {term : LexicalTerm count scope.dimensionCount}
      {label} {read : SurfaceReading scope} {meaning : Map read.type.family.total russellUniverse.{0}}
      (source : Lexical.Synthesizes host.lexical scope declarations term read)
      (declared : host.meaning scope read.type label = some meaning) :
      FormsCode host scope declarations (.observe term label) (Reading.fromCarrier read.member meaning)
  | pi {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {declarations : VariableDeclarations scope} {domain codomain} {head tail}
      (first : FormsCode host scope declarations domain head)
      (second : FormsCode host (.term scope head.formed.expected.type)
        (declarations.termExtension head.formed.expected.form) codomain tail) :
      FormsCode host scope declarations (.pi domain codomain) (head.pi tail)
  | sigma {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {declarations : VariableDeclarations scope} {domain codomain} {head tail}
      (first : FormsCode host scope declarations domain head)
      (second : FormsCode host (.term scope head.formed.expected.type)
        (declarations.termExtension head.formed.expected.form) codomain tail) :
      FormsCode host scope declarations (.sigma domain codomain) (head.sigma tail)
  | path {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {declarations : VariableDeclarations scope} {family lower upper} {opened}
      {low : SurfaceAt scope (.pull opened.formed.expected.form (endpointSite context false))}
      {high : SurfaceAt scope (.pull opened.formed.expected.form (endpointSite context true))}
      (line : FormsCode host (.dimension scope) declarations.dimensionExtension family opened)
      (lowerEndpoint : Lexical.Checks host.lexical scope declarations lower
        ⟨⟨_, .pull opened.formed.expected.form (endpointSite context false)⟩, none⟩ low)
      (upperEndpoint : Lexical.Checks host.lexical scope declarations upper
        ⟨⟨_, .pull opened.formed.expected.form (endpointSite context true)⟩, none⟩ high) :
      FormsCode host scope declarations (.path family lower upper) (Reading.path opened low high)

private theorem synthesize_to_formsCode (host : Host) {context : Presheaf.{0}} {count : Nat}
    (scope : Telescope context count) (declarations : VariableDeclarations scope)
    (source : Code count scope.dimensionCount) (read : Reading context)
    (accepted : synthesize host scope declarations source = some read) :
    FormsCode host scope declarations source read := by
  cases written : source with
  | name label =>
    rw [written] at accepted
    obtain ⟨code, declared, rfl⟩ := (synthesize_name_exact host declarations label read).mp accepted
    exact .name declared
  | quote type =>
    rw [written] at accepted
    obtain ⟨formed, found, rfl⟩ := (synthesize_quote_exact host declarations type read).mp accepted
    exact .quote ((Lexical.inferType_iff host.lexical scope declarations type formed).mp found)
  | observe term label =>
    rw [written] at accepted
    obtain ⟨carrier, found, interpretation, declared, rfl⟩ := (synthesize_observed_exact host declarations term label read).mp accepted
    exact .observe ((Lexical.synthesize_iff host.lexical scope declarations term carrier).mp found) declared
  | pi domain codomain =>
    rw [written] at accepted
    obtain ⟨head, first, tail, second, rfl⟩ := (synthesize_pi_exact host declarations domain codomain read).mp accepted
    exact .pi (synthesize_to_formsCode host scope declarations domain head first)
      (synthesize_to_formsCode host (.term scope head.formed.expected.type)
        (declarations.termExtension head.formed.expected.form) codomain tail second)
  | sigma domain codomain =>
    rw [written] at accepted
    obtain ⟨head, first, tail, second, rfl⟩ := (synthesize_sigma_exact host declarations domain codomain read).mp accepted
    exact .sigma (synthesize_to_formsCode host scope declarations domain head first)
      (synthesize_to_formsCode host (.term scope head.formed.expected.type)
        (declarations.termExtension head.formed.expected.form) codomain tail second)
  | path family lower upper =>
    rw [written] at accepted
    obtain ⟨opened, line, low, atLower, high, atUpper, rfl⟩ := (synthesize_path_exact host declarations family lower upper read).mp accepted
    exact .path (synthesize_to_formsCode host (.dimension scope) declarations.dimensionExtension family opened line)
      ((Lexical.check_iff host.lexical scope declarations _ _ _).mp atLower)
      ((Lexical.check_iff host.lexical scope declarations _ _ _).mp atUpper)
termination_by source.weight
decreasing_by
  all_goals simp_wf
  all_goals subst source
  all_goals try simp only [Code.weight]
  all_goals
    first
    | exact Nat.lt_succ_self _
    | exact Nat.lt_succ_of_le (Nat.le_add_left _ _)
    | exact Nat.lt_succ_of_le (Nat.le_add_right _ _)

private theorem formsCode_to_synthesize (host : Host) {context : Presheaf.{0}} {count : Nat}
    {scope : Telescope context count} {declarations : VariableDeclarations scope}
    {source : Code count scope.dimensionCount} {read : Reading context}
    (formed : FormsCode host scope declarations source read) : synthesize host scope declarations source = some read := by
  induction formed with
  | name declared => exact (synthesize_name_exact host _ _ _).mpr ⟨_, declared, rfl⟩
  | quote checked => exact (synthesize_quote_exact host _ _ _).mpr ⟨_, (Lexical.inferType_iff host.lexical _ _ _ _).mpr checked, rfl⟩
  | observe checked declared =>
    exact (synthesize_observed_exact host _ _ _ _).mpr ⟨_, (Lexical.synthesize_iff host.lexical _ _ _ _).mpr checked, _, declared, rfl⟩
  | pi _ _ domain codomain => exact (synthesize_pi_exact host _ _ _ _).mpr ⟨_, domain, _, codomain, rfl⟩
  | sigma _ _ domain codomain => exact (synthesize_sigma_exact host _ _ _ _).mpr ⟨_, domain, _, codomain, rfl⟩
  | path _ lower upper line =>
    exact (synthesize_path_exact host _ _ _ _ _).mpr ⟨_, line, _, (Lexical.check_iff host.lexical _ _ _ _ _).mpr lower,
      _, (Lexical.check_iff host.lexical _ _ _ _ _).mpr upper, rfl⟩

/-- Success and failure of source code formation agree exactly with the
code checker on the whole reading, including its chosen fibrant type. -/
theorem synthesize_iff_formsCode (host : Host) {context : Presheaf.{0}} {count : Nat}
    (scope : Telescope context count) (declarations : VariableDeclarations scope)
    (source : Code count scope.dimensionCount) (read : Reading context) :
    synthesize host scope declarations source = some read ↔ FormsCode host scope declarations source read :=
  ⟨synthesize_to_formsCode host scope declarations source read, formsCode_to_synthesize host⟩

/-- Check an ordinary source term at the constructor presentation of a
Russell code and return it at the literal native decoded formation. -/
inductive ChecksUse (host : Host) {context : Presheaf.{0}} {count : Nat}
    (scope : Telescope context count) (declarations : VariableDeclarations scope) :
    Code count scope.dimensionCount → LexicalTerm count scope.dimensionCount → CheckedUse scope → Prop
  | decode {code term} {reading : Reading context} {checked : SurfaceAt scope reading.formed.expected.form}
      (formed : FormsCode host scope declarations code reading)
      (body : Lexical.Checks host.lexical scope declarations term reading.formed checked) :
      ChecksUse host scope declarations code term ⟨reading, reading.atDecodedFormation checked⟩

/-- The source use rule reflects both the code formation and checking
at the actual lexical presentation, with the exact decoded result. -/
theorem checkUse_iff (host : Host) {context : Presheaf.{0}} {count : Nat}
    (scope : Telescope context count) (declarations : VariableDeclarations scope)
    (code : Code count scope.dimensionCount) (term : LexicalTerm count scope.dimensionCount) (result : CheckedUse scope) :
    checkUse host declarations code term = some result ↔ ChecksUse host scope declarations code term result := by
  constructor
  · intro accepted
    obtain ⟨reading, formed, checked, body, rfl⟩ := (checkUse_exact host declarations code term result).mp accepted
    exact .decode ((synthesize_iff_formsCode host scope declarations code reading).mp formed)
      ((Lexical.check_iff host.lexical scope declarations term reading.formed checked).mp body)
  · intro derived
    cases derived with
    | decode formed body =>
      exact (checkUse_exact host declarations code term _).mpr ⟨_, (synthesize_iff_formsCode host scope declarations code _).mpr formed,
        _, (Lexical.check_iff host.lexical scope declarations term _ _).mpr body, rfl⟩

/-- A name may provide genuine Russell code syntax at an actual lexical
scope. Any declared code is checked using the supplied declaration policy. -/
abbrev CodeNames := ∀ {context : Presheaf.{0}} {count : Nat} (scope : Telescope context count),
  Nat → Option (Code count scope.dimensionCount)

abbrev DeclarationPolicy := ∀ {context : Presheaf.{0}} {count : Nat} (scope : Telescope context count),
  VariableDeclarations scope

namespace CodeNames

/-- Put the literal decoded type of each accepted code into the existing
lexical type-name rule. Missing code names delegate to the original host. -/
def install (catalogue : CodeNames) (host : Host) (policy : DeclarationPolicy) : LexicalHost :=
  let lookup {context : Presheaf.{0}} {count : Nat} (scope : Telescope context count) (label : Nat) : Option (ExpectedType context) :=
    match catalogue scope label with
    | some code => (synthesize host scope (policy scope) code).map Reading.asType
    | none => host.lexical.typeName scope label
  { host.lexical with typeName := lookup }

variable (catalogue : CodeNames) (host : Host) (policy : DeclarationPolicy)
variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
variable {label : Nat} {code : Code count scope.dimensionCount}

private theorem installed_name (selected : catalogue scope label = some code) :
    (catalogue.install host policy).typeName scope label = (synthesize host scope (policy scope) code).map Reading.asType := by
  unfold install
  change (match catalogue scope label with
    | some written => (synthesize host scope (policy scope) written).map Reading.asType
    | none => host.lexical.typeName scope label) = _
  rw [selected]

/-- The existing type checker reads the actual Russell decoding of a
named code. An unsuccessful code formation gives literal failure. -/
theorem inferType_exact (declarations : VariableDeclarations scope) (selected : catalogue scope label = some code) :
    Lexical.inferTypeWithDeclarations (catalogue.install host policy) scope declarations (.name label) =
      (synthesize host scope (policy scope) code).map (fun read => ⟨read.asType, none⟩) := by
  rw [Lexical.inferTypeWithDeclarations.eq_def]
  change (do
    let expected ← (catalogue.install host policy).typeName scope label
    pure (⟨expected, none⟩ : Lexical.TypeReading context)) = _
  rw [installed_name catalogue host policy selected]
  cases synthesize host scope (policy scope) code <;> rfl

/-- A code-equipped name has an ordinary lexical formation derivation
exactly when its assigned code has a source derivation, with the exact
native decoded formation as the result of the existing lexical rule. -/
theorem forms_iff (declarations : VariableDeclarations scope) (selected : catalogue scope label = some code)
    (result : Lexical.TypeReading context) :
    Lexical.Forms (catalogue.install host policy) scope declarations (.name label) result ↔
      ∃ reading, FormsCode host scope (policy scope) code reading ∧ (⟨reading.asType, none⟩ : Lexical.TypeReading context) = result := by
  rw [← Lexical.inferType_iff (catalogue.install host policy) scope declarations _ result,
    inferType_exact catalogue host policy declarations selected, Option.map_eq_some_iff]
  constructor
  · rintro ⟨reading, accepted, rfl⟩
    exact ⟨reading, (synthesize_iff_formsCode host scope (policy scope) code reading).mp accepted, rfl⟩
  · rintro ⟨reading, formed, rfl⟩
    exact ⟨reading, (synthesize_iff_formsCode host scope (policy scope) code reading).mpr formed, rfl⟩

end CodeNames

namespace Example

open PresheafNat (terminal fibrantNat)

private def natIn (context : Presheaf.{0}) : ExpectedType context :=
  let terminalMap : Map context terminal := ⟨fun _ => (), fun _ _ => rfl⟩
  ⟨fibrantNat.reindex terminalMap, .pull (.given fibrantNat) terminalMap⟩

private def lexicalHost : LexicalHost where
  conversions := ⟨fun _ _ => none⟩
  typeName {context} {_} _ label := if label = 0 then some (natIn context) else none
  termName _ _ := none
  pathHead _ := none
  pathBoundary _ := none
  glueBoundary _ := none
  kanBoundary _ _ := none

private def host : Host := ⟨lexicalHost, fun _ _ => none, fun _ _ _ => none⟩
private abbrev root := Telescope.empty terminal
private abbrev policy : DeclarationPolicy := fun scope => VariableDeclarations.default scope

private def nestedCode (count dims : Nat) : Code count dims :=
  .pi (.quote (.name 0)) (.sigma (.quote (.name 0)) (.quote (.name 0)))

private def catalogue : CodeNames := fun scope label =>
  if label = 7 then some (nestedCode _ scope.dimensionCount)
  else if label = 8 then some (.quote (.name 1))
  else none

private def extendedHost := catalogue.install host policy
private def natCode (context : Presheaf.{0}) : Reading context := Reading.fromFormation ⟨natIn context, none⟩

private def nestedReading (context : Presheaf.{0}) : Reading context :=
  let head := natCode context
  let left := natCode head.formed.expected.type.family.total
  let right := natCode left.formed.expected.type.family.total
  head.pi (left.sigma right)

private theorem quoteNat {context : Presheaf.{0}} {scope : Telescope context count} (decl : VariableDeclarations scope) :
    FormsCode host scope decl (.quote (.name 0)) (natCode context) :=
  .quote (.name rfl)

private theorem nestedForms {context : Presheaf.{0}} {scope : Telescope context count} (decl : VariableDeclarations scope) :
    FormsCode host scope decl (nestedCode count scope.dimensionCount) (nestedReading context) :=
  .pi (quoteNat decl) (.sigma (quoteNat _) (quoteNat _))

private theorem decoded {context : Presheaf.{0}} {scope : Telescope context count} (decl : VariableDeclarations scope) :
    Lexical.Forms extendedHost scope decl (.name 7) ⟨(nestedReading context).asType, none⟩ := by
  apply (catalogue.forms_iff host policy decl (label := 7) (code := nestedCode count scope.dimensionCount) rfl _).mpr
  exact ⟨nestedReading context, nestedForms _, rfl⟩

/-- The existing lexical sum rule accepts two nested Russell codes,
with the dependent copy checked in the actual decoded domain binder. -/
theorem decoded_code_forms_lexical_sum :
    let first := (nestedReading terminal).asType
    let second := (nestedReading first.type.family.total).asType
    Lexical.inferTypeWithDeclarations extendedHost root (policy root) (.sigma (.name 7) (.name 7)) =
      some ⟨⟨first.type.sigma second.type, .sigma first.form second.form⟩, none⟩ := by
  let first := (nestedReading terminal).asType
  let second := (nestedReading first.type.family.total).asType
  have firstFormed : Lexical.Forms extendedHost root (policy root) (.name 7) ⟨first, none⟩ := decoded (policy root)
  have secondFormed : Lexical.Forms extendedHost (.term root first.type) ((policy root).termExtension first.form)
      (.name 7) ⟨second, none⟩ := decoded ((policy root).termExtension first.form)
  exact (Lexical.inferType_iff extendedHost root (policy root) _ _).mpr (.sigma firstFormed secondFormed)

/-- An assigned code that fails quotation also fails as a lexical type
name. A catalogue assignment is checked before exposing its decoded type. -/
theorem rejected_code_name :
    Lexical.inferTypeWithDeclarations extendedHost root (policy root) (.name 8) = none := by
  change Lexical.inferTypeWithDeclarations (catalogue.install host policy) root (policy root) (.name 8) = none
  rw [catalogue.inferType_exact host policy (policy root) (label := 8) (code := .quote (.name 1)) rfl]
  have absent : synthesize host root (policy root) (.quote (.name 1)) = none := by
    rw [synthesize.eq_def]
    change (Lexical.inferTypeWithDeclarations lexicalHost root (policy root) (.name 1)).map Reading.fromFormation = none
    rw [Lexical.inferTypeWithDeclarations.eq_def]
    rfl
  simp only [absent, Option.map_none]

end Example

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell

import CubicalSignatureKaposiKovacsDisplayedProgressive

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCodeScopes

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax
open SignatureKaposiKovacsDisplayedLocalCodes (Locals CheckedCode)
open SignatureKaposiKovacsDisplayedCompilationTrace (Trace State)
open SignatureKaposiKovacsDisplayedLocalCompiler
  (OtherCodes CodeIdentities Step compileField decoded decoded_isSome selectCode evaluatedCode)
open SignatureKaposiKovacsDisplayedCodeIdentityCompiler (fromCodes)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe Rules ValueOver fieldValue genericValue)
open SignatureKaposiKovacsDisplayedExternal (arguments retain sourceDomain)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureLargeFormations (Formed)

universe u

variable {host : Host.{u}} {scope : Scope.{u}} {P Q : Context.{u}} {over : Map P scope.total}

/-- Each saved reading is a typed code witness at one actual scope. -/
abbrev Readings (host : Host.{u}) := List (OtherCodes host)

private noncomputable def atCode (env : Environment host over) (source : RawTerm) : OtherCodes host := by
  classical
  exact Trace.atScope over fun requested =>
    if exactSource : source = requested then
      (env.codes source).map (cast (congrArg (fun term => CheckedCode host over term) exactSource))
    else none

theorem atCode_here (env : Environment host over) (source : RawTerm) :
    atCode env source env.locals source = env.codes source := by
  unfold atCode
  rw [Trace.atScope_here, dite_eq_left rfl]
  cases env.codes source <;> rfl

noncomputable def withReadings (readings : Readings host) (fallback : OtherCodes host) :
    ∀ {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}, Locals host over →
      (source : RawTerm) → Option (CheckedCode host over source) :=
  fun {_ _ _} locals source =>
    match readings with
    | [] => fallback locals source
    | first :: rest => (first locals source).orElse fun _ => withReadings rest fallback locals source

/-- Local variables are selected by the native lexical table, so
only compound code expressions need an entry in the reader. -/
noncomputable def record (env : Environment host over) : RawTerm → Readings host
  | .variable _ => []
  | source => [atCode env source]

/-- Collect the actual code queries made by the source type recipe.
The domains are checked in exactly the same lifted contexts as in
the scoped type reader. No product predicate is added to the table. -/
noncomputable def collect : ∀ {scope : Scope.{u}} {written : RawType} {type : TypeForm scope.total},
    Recipe host scope written type → ∀ {P Q : Context.{u}} {over : Map P scope.total},
      Environment host over → ValueOver type over Q → Readings host
  | _, _, _, .universeType _, _, _, _, _, _ => []
  | _, _, _, .decoded (token := token) _, _, _, _, env, _ => record env token
  | _, _, _, .identity (first := first) (next := next) _ _, _, _, _, env, _ =>
    record env first ++ record env next
  | scope, _, _, .positive (token := token) (code := code) (codomain := codomain) read tail, _, _, _, env, value =>
    let argument := Rules.ordinaryArgument value
    match (rules host).decoded read env argument with
    | none => record env token
    | some predicate =>
      let extended := (rules host).enterPositive read env argument predicate
      record env token ++ collect tail extended
        (genericValue (scope := scope.decoded code) codomain (predicate.projection.thenMap argument.value))
  | scope, _, _, .external (domain := domain) (codomain := codomain) read tail, _, _, over, env, value =>
    let retained := retain scope domain (value.prior.thenMap over)
    let prior := (arguments scope domain (value.prior.thenMap over)).family.projection.thenMap value.prior
    let extended := (rules host).enterExternal read env prior retained.value (Map.equal_of_apply_eq retained.over)
    collect tail extended (genericValue (scope := scope.underExternal domain) codomain retained.value)

private theorem select_recorded (env : Environment host over) (source : RawTerm) (fallback : OtherCodes host)
    {chosen : CheckedCode host over source} (found : selectCode env.reader env.locals source = some chosen) :
    selectCode (withReadings (record env source) fallback) env.locals source = some chosen := by
  cases source with
  | «variable» index => exact found
  | _ =>
    change (atCode env _ env.locals _).orElse _ = some chosen
    rw [atCode_here]
    change env.reader env.locals _ = some chosen at found
    rw [Environment.reader, Trace.atScope_here] at found
    rw [found]
    rfl

/-- Local code domains and local code-identity endpoints cannot
shadow the terminal compound query. The recipe may have any mix
and number of product binders. -/
def LocalDomains : ∀ {scope : Scope.{u}} {written : RawType} {type : TypeForm scope.total},
    Recipe host scope written type → Prop
  | _, _, _, .universeType _ => True
  | _, _, _, .decoded _ => True
  | _, _, _, .identity (first := first) (next := next) _ _ =>
    (∃ index, first = .variable index) ∧ (∃ index, next = .variable index)
  | _, _, _, .positive (token := token) _ tail => (∃ index, token = .variable index) ∧ LocalDomains tail
  | _, _, _, .external _ tail => LocalDomains tail

private theorem decoded_recorded (env : Environment host over) (fallback : OtherCodes host)
    {source : RawTerm} {code : Term scope.total russellUniverse.{u}}
    (checked : RawTerm.code host scope source = some code) (value : ValueOver (.decoded code) over Q)
    {actual : Formed Q} (found : decoded env.reader env.locals checked value = some actual) :
    decoded (withReadings (record env source) fallback) env.locals checked value = some actual := by
  have present := Option.isSome_of_eq_some found
  obtain ⟨chosen, selected⟩ := Option.isSome_iff_exists.mp
    ((decoded_isSome env.reader env.locals checked value) ▸ present)
  have saved := select_recorded env source fallback selected
  unfold decoded evaluatedCode at found ⊢
  rw [saved]
  rw [selected] at found
  exact found

/-- For local product domains, native replay of a successful scoped
field succeeds on the same display at every recursive binder. The
only compound reading is the terminal decoding and cannot conflict
with a previous native variable lookup. -/
theorem localDomains_replay {written : RawType} {type : TypeForm scope.total}
    (recipe : Recipe host scope written type) (localDomains : LocalDomains recipe)
    (env : Environment host over) (fallback : OtherCodes host) (value : ValueOver type over Q)
    {actual : Formed Q}
    (success : (rules host).display recipe env value = some actual) :
    let reader : OtherCodes host := withReadings (collect recipe env value) fallback
    (SignatureKaposiKovacsDisplayedLocalCompiler.rules reader (fromCodes reader)).display
      recipe env.locals value = some actual := by
  induction recipe generalizing P Q with
  | universeType => exact success
  | decoded checked => exact decoded_recorded _ _ _ _ success
  | @identity scope first next a b firstRead nextRead =>
    obtain ⟨⟨firstIndex, rfl⟩, ⟨nextIndex, rfl⟩⟩ := localDomains
    exact success
  | @positive scope token body code codomain read tail ih =>
    obtain ⟨⟨index, rfl⟩, recursive⟩ := localDomains
    let argument := Rules.ordinaryArgument value
    cases query : (rules host).decoded read env argument with
    | none =>
      rw (config := { transparency := .default }) [Rules.display] at success
      change (match (rules host).decoded read env argument with
        | none => none
        | some _ => _) = some actual at success
      rw [query] at success
      cases success
    | some predicate =>
      let carried := (rules host).enterPositive read env argument predicate
      let bodyValue := genericValue (scope := scope.decoded code) codomain (predicate.projection.thenMap argument.value)
      have active : (rules host).decoded read env (Rules.ordinaryArgument value) = some predicate := query
      rw (config := { transparency := .default }) [Rules.display, active] at success
      obtain ⟨result, bodyAccepted, resultEq⟩ := Option.map_eq_some_iff.mp success
      have nested := ih recursive carried bodyValue bodyAccepted
      dsimp only
      rw (config := { transparency := .default }) [collect, active]
      change (SignatureKaposiKovacsDisplayedLocalCompiler.rules
        (withReadings (collect tail carried bodyValue) fallback)
        (fromCodes (withReadings (collect tail carried bodyValue) fallback))).display
        (.positive read tail) env.locals value = some actual
      have selects : (SignatureKaposiKovacsDisplayedLocalCompiler.rules
          (withReadings (collect tail carried bodyValue) fallback)
          (fromCodes (withReadings (collect tail carried bodyValue) fallback))).decoded read env.locals
          (Rules.ordinaryArgument value) = some predicate := active
      rw (config := { transparency := .default }) [Rules.display, selects]
      exact Option.map_eq_some_iff.mpr ⟨result, nested, resultEq⟩
  | @external scope token body domain codomain domainRead tail ih =>
    let retained := retain scope domain (value.prior.thenMap over)
    let prior := (arguments scope domain (value.prior.thenMap over)).family.projection.thenMap value.prior
    let carried := (rules host).enterExternal domainRead env prior retained.value (Map.equal_of_apply_eq retained.over)
    let bodyValue := genericValue (scope := scope.underExternal domain) codomain retained.value
    rw (config := { transparency := .default }) [Rules.display] at success
    obtain ⟨result, accepted, resultEq⟩ := Option.map_eq_some_iff.mp success
    have nested := ih localDomains carried bodyValue accepted
    dsimp only
    rw (config := { transparency := .default }) [collect, Rules.display]
    exact Option.map_eq_some_iff.mpr ⟨result, nested, resultEq⟩

/-- A product with one decoded body has one scoped atomic reading.
Replaying that retained query generates exactly the same field,
without an extra agreement obligation. -/
theorem external_decode_replay (env : Environment host over) (fallback : OtherCodes host)
    {domain : Fibrant.{u+1,u} scope.base} {domainToken : Nat}
    (domainRead : host.external.type scope.base domainToken = some domain)
    {source : RawTerm} {code : Term (scope.underExternal domain).total russellUniverse.{u}}
    (checked : RawTerm.code host (scope.underExternal domain) source = some code)
    (value : ValueOver (.externalProduct (sourceDomain scope domain) (.decoded code)) over Q)
    {actual : Formed Q}
    (success : (rules host).display (.external domainRead (.decoded checked)) env value = some actual) :
    let reader : OtherCodes host := withReadings
      (collect (.external domainRead (.decoded checked)) env value) fallback
    (SignatureKaposiKovacsDisplayedLocalCompiler.rules reader (fromCodes reader)).display
      (.external domainRead (.decoded checked)) env.locals value = some actual :=
  localDomains_replay (.external domainRead (.decoded checked)) True.intro env fallback value success

open SignatureKaposiKovacsDisplayedUniverse (universeDisplay)

private theorem universe_display_compare :
    universeDisplay scope over = Rules.universePredicate (fieldValue .universeType over) := by
  have code : SignatureKaposiKovacsDisplayedUniverse.fieldCode scope over =
      (fieldValue (.universeType (Γ := scope.total)) over).value.thenMap
        (⟨fun point => point.2, fun _ _ => rfl⟩ :
          Map (TypeForm.universeType (Γ := scope.total)).formed.total russellUniverse.{u}) :=
    Map.equal_of_apply_eq fun _ => rfl
  exact congrArg (fun code => Formed.large (SignatureKaposiKovacsDisplayedRules.predicatesFor code)) code

theorem localDomains_field {written : RawType} {type : TypeForm scope.total}
    (recipe : Recipe host scope written type) (domains : LocalDomains recipe)
    (env : Environment host over) (fallback : OtherCodes host) {actual : Formed
      (SignatureKaposiKovacsDisplayedTelescope.FieldContext type over)}
    (success : (rules host).display recipe env (fieldValue type over) = some actual) :
    let reader : OtherCodes host := withReadings (collect recipe env (fieldValue type over)) fallback
    ∃ field : Step (host := host) type over,
      compileField reader (fromCodes reader) env.locals recipe = some field ∧ field.family = actual := by
  have replayed := localDomains_replay recipe domains env fallback (fieldValue type over) success
  cases recipe with
  | universeType =>
    exact ⟨⟨_, env.locals.bindUniverse⟩, rfl, universe_display_compare.trans (Option.some.inj success)⟩
  | _ =>
    refine ⟨⟨actual, env.locals.bind actual none⟩, ?_, rfl⟩
    simp only [compileField, replayed, Option.map_some]

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCodeScopes

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCompilationTrace.State

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax
open SignatureKaposiKovacsDisplayedLocalCodes (Locals)
open SignatureKaposiKovacsDisplayedLocalCompiler (OtherCodes Step compileField)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe fieldValue)
open SignatureKaposiKovacsDisplayedCodeIdentityCompiler (fromCodes)
open SignatureKaposiKovacsDisplayedCodeScopes (collect withReadings LocalDomains localDomains_field)
open SignatureKaposiKovacsDisplayedExternal (sourceDomain)
open SignatureLexicalTypeClosure (TypeForm)

universe u

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
  {locals : Locals host over} (state : State locals) (fallback : OtherCodes host) {written : RawType}
  (selected : state.ScopedField fallback written)

noncomputable abbrev retainedReader : OtherCodes host :=
  withReadings (collect (Recipe.ofDerives selected.native) (state.scopedEnvironment fallback)
    (fieldValue selected.type state.compiled.display.total.erase)) (state.reader fallback)

/-- Replay a scoped field through the ordinary trace compiler using
the retained typed readings. Check that replay generates the precise
family selected by the selected reader before appending it. -/
noncomputable def adopt : Option (State locals) := by
  classical
  exact match found : compileField (state.retainedReader fallback selected) (fromCodes (state.retainedReader fallback selected))
      state.compiled.locals (Recipe.ofDerives selected.native) with
  | none => none
  | some actual =>
    if actual.family = selected.family then
      some (state.installWith (state.retainedReader fallback selected) (fromCodes (state.retainedReader fallback selected)) selected.native found)
    else none

theorem adopt_iff :
    (state.adopt fallback selected).isSome ↔
      ∃ field : Step (host := host) selected.type state.compiled.display.total.erase,
        compileField (state.retainedReader fallback selected) (fromCodes (state.retainedReader fallback selected))
          state.compiled.locals (Recipe.ofDerives selected.native) = some field ∧ field.family = selected.family := by
  classical
  unfold adopt
  split
  · rename_i missing
    constructor
    · intro impossible; cases impossible
    · rintro ⟨_, accepted, _⟩
      cases missing.symm.trans accepted
  · rename_i field observed
    by_cases agrees : field.family = selected.family
    · rw [ite_eq_left agrees]
      exact ⟨fun _ => ⟨field, observed, agrees⟩, fun _ => rfl⟩
    · rw [ite_eq_right agrees]
      constructor
      · intro impossible; cases impossible
      · rintro ⟨_, accepted, same⟩
        cases Option.some.inj (observed.symm.trans accepted)
        exact (agrees same).elim

theorem adopt_written {next : State locals} (accepted : state.adopt fallback selected = some next) :
    next.written = state.written ++ [written] := by
  unfold adopt at accepted
  split at accepted
  · cases accepted
  · split at accepted
    · cases Option.some.inj accepted
      rfl
    · cases accepted

noncomputable def advanceScoped (written : RawType) : Option (State locals) :=
  (state.readScoped fallback written).bind (state.adopt fallback)

theorem advanceScoped_written (written : RawType) {next : State locals}
    (accepted : state.advanceScoped fallback written = some next) :
    next.written = state.written ++ [written] := by
  obtain ⟨field, _, installed⟩ := Option.bind_eq_some_iff.mp accepted
  exact state.adopt_written fallback field installed

theorem advanceScoped_source (written : RawType) {next : State locals}
    (accepted : state.advanceScoped fallback written = some next) :
    checkSignature host scope (state.written ++ [written]) = some next.fields.finish := by
  obtain ⟨field, _, installed⟩ := Option.bind_eq_some_iff.mp accepted
  rw [← state.adopt_written fallback field installed]
  exact next.fields.checks

/-- Try the current-scope reader first. When detection requires a
lifted binder, collect and replay its actual scoped readings, so the
installed field is available to later declarations in the same trace. -/
noncomputable def advanceWithScopes (written : RawType) : Option (State locals) :=
  (state.advance fallback written).orElse fun _ => state.advanceScoped fallback written

theorem advanceWithScopes_written (written : RawType) {next : State locals}
    (accepted : state.advanceWithScopes fallback written = some next) :
    next.written = state.written ++ [written] := by
  unfold advanceWithScopes at accepted
  cases ordinary : state.advance fallback written with
  | none =>
    rw [ordinary] at accepted
    exact state.advanceScoped_written fallback written accepted
  | some seen =>
    rw [ordinary] at accepted
    change some seen = some next at accepted
    cases Option.some.inj accepted
    exact state.advance_written fallback written ordinary

theorem advanceWithScopes_of_scoped (written : RawType)
    (success : (state.advanceScoped fallback written).isSome) :
    (state.advanceWithScopes fallback written).isSome := by
  unfold advanceWithScopes
  cases state.advance fallback written with
  | none => exact success
  | some _ => rfl

noncomputable def runWithScopes (fallback : OtherCodes host) : State locals → RawSignature → Option (State locals)
  | state, [] => some state
  | state, first :: rest => (state.advanceWithScopes fallback first).bind (fun next => runWithScopes fallback next rest)

theorem runWithScopes_written (written : RawSignature) {next : State locals}
    (accepted : runWithScopes fallback state written = some next) :
    next.written = state.written ++ written := by
  induction written generalizing state with
  | nil =>
    cases Option.some.inj accepted
    exact (List.append_nil _).symm
  | cons first rest ih =>
    obtain ⟨selected, firstRead, suffix⟩ := Option.bind_eq_some_iff.mp accepted
    rw [ih selected suffix, state.advanceWithScopes_written fallback first firstRead]
    exact List.append_assoc _ _ _

theorem runWithScopes_source (written : RawSignature) {next : State locals}
    (accepted : runWithScopes fallback state written = some next) :
    checkSignature host scope (state.written ++ written) = some next.fields.finish := by
  rw [← runWithScopes_written state fallback written accepted]
  exact next.fields.checks

/-- A successful scoped field with local product domains and identity
endpoints is installed with its actual display and valuation. -/
theorem adopt_localDomains (domains : LocalDomains (Recipe.ofDerives selected.native)) :
    (state.adopt fallback selected).isSome :=
  (state.adopt_iff fallback selected).mpr (localDomains_field _ domains
    (state.scopedEnvironment fallback) (state.reader fallback) selected.generated)

theorem advanceScoped_localDomains (native : state.readScoped fallback written = some selected)
    (domains : LocalDomains (Recipe.ofDerives selected.native)) :
    (state.advanceScoped fallback written).isSome := by
  unfold advanceScoped
  rw [native, Option.bind_some]
  exact state.adopt_localDomains fallback selected domains

/-- The one-query external body can always be appended after
successful scoped reading. Its typed source data determines both
the replay and the chosen display. -/
theorem adopt_external_decode {domain : Fibrant.{u+1,u} state.fields.finish.base} {token : Nat}
    (domainRead : host.external.type state.fields.finish.base token = some domain)
    {source : RawTerm}
    {code : Term (state.fields.finish.underExternal domain).total russellUniverse.{u}}
    (body : RawTerm.code host (state.fields.finish.underExternal domain) source = some code)
    (selected : state.ScopedField fallback (.externalProduct token (.decode source))) :
    (state.adopt fallback selected).isSome := by
  let exactRecipe := Recipe.external domainRead (Recipe.decoded body)
  obtain ⟨inferred, sourceProof, result, displayed⟩ := selected
  have same := Option.some.inj (((RawType.elaborate_iff host).mpr sourceProof).symm.trans exactRecipe.source_replay)
  subst inferred
  have recipeEq : Recipe.ofDerives sourceProof = exactRecipe := eq_of_heq (Recipe.source_unique _ _)
  let selected : state.ScopedField fallback (.externalProduct token (.decode source)) :=
    ⟨.externalProduct (sourceDomain state.fields.finish domain) (.decoded code), sourceProof, result, displayed⟩
  change (state.adopt fallback selected).isSome = true
  exact state.adopt_localDomains fallback selected (recipeEq.symm ▸ True.intro)

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCompilationTrace.State

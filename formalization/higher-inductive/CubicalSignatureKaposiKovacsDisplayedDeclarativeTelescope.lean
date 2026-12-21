import CubicalSignatureKaposiKovacsDisplayedProgressiveRecursive
import CubicalSignatureKaposiKovacsDeclarativeTelescope

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedDeclarativeTelescope

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedRecursiveArgument (tryLiftAtCompatible)
open SignatureKaposiKovacsDisplayedSmallIdentity (LiftedMember)
open SignatureKaposiKovacsDisplayedProofMotive (opened eraseOpening motiveSource reflexiveSource readReflexiveMethod)
open SignatureKaposiKovacsDisplayedMotiveHistory (Entry)
open SignatureKaposiKovacsDisplayedReflexiveMethodSource (MethodSource)

open SignatureKaposiKovacsDisplayedPathProduct (compile_exact coordinates entered pathSource reader readPath shape)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType RawSignature checkSignature)
open SignatureKaposiKovacsBinding (Fields)
open SignatureLargeFormations (Formed)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsDeclarativeTelescope (TypeDerives SignatureDerives type_elaborate_iff signature_elaborate_iff)
open SignatureKaposiKovacsDisplayedLocalCodes (Locals CheckedCode)
open SignatureKaposiKovacsDisplayedLocalCompiler (CodeIdentities OtherCodes Step compileField noCodeIdentities selectCode)
open SignatureKaposiKovacsDisplayedCodeIdentityCompiler (fromCodes)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe Rules fieldValue)
open SignatureKaposiKovacsDisplayedTelescope (FieldContext)
open SignatureKaposiKovacsDisplayedUniverse (universeDisplay)
open SignatureKaposiKovacsDisplayedCodeScopes (LocalDomains)
open SignatureKaposiKovacsDisplayedCompilationTrace (State)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}

/-- Extract the same source recipe from a derivation whose term premises
    use the complete native declarative judgment. -/
def recipeOf {written : RawType} {type : TypeForm scope.total} (typed : TypeDerives host scope written type) :
    Recipe host scope written type :=
  Recipe.ofDerives ((RawType.elaborate_iff host).mp (type_elaborate_iff.mpr typed))

/-- A field display requires the atomic readings of its source recipe in the
    actual recursively opened environments. Universe fields use their
    designated predicate fibration. -/
def FieldReads (reader : OtherCodes host) (identities : CodeIdentities host) (locals : Locals host over)
    {written : RawType} {type : TypeForm scope.total} (recipe : Recipe host scope written type) :
    Formed (FieldContext type over) → Prop :=
  match recipe with
  | .universeType _ => fun family => universeDisplay scope over = family
  | selected => fun family =>
    (SignatureKaposiKovacsDisplayedLocalCompiler.rules reader identities).Reads selected locals (fieldValue type over) family

theorem fieldReads_iff (reader : OtherCodes host) (identities : CodeIdentities host) (locals : Locals host over)
    {written : RawType} {type : TypeForm scope.total} (recipe : Recipe host scope written type)
    (family : Formed (FieldContext type over)) :
    FieldReads reader identities locals recipe family ↔
      ∃ field : Step (host := host) type over, compileField reader identities locals recipe = some field ∧ field.family = family := by
  cases recipe with
  | universeType =>
    constructor
    · intro chosen
      exact ⟨_, rfl, chosen⟩
    · rintro ⟨field, read, rfl⟩
      cases Option.some.inj read
      rfl
  | _ =>
    rw [FieldReads]
    dsimp only
    rw (config := { transparency := .default }) [← Rules.display_exact, compileField] <;>
      try (intro impossible; cases impossible)
    constructor
    · intro found
      exact ⟨_, Option.map_eq_some_iff.mpr ⟨family, found, rfl⟩, rfl⟩
    · rintro ⟨field, found, rfl⟩
      obtain ⟨selected, read, exactField⟩ := Option.map_eq_some_iff.mp found
      cases exactField
      exact read
    all_goals
      intro impossible
      cases impossible

section Prefix

variable {locals : Locals host over} (state : State locals) (fallback : OtherCodes host)

/-- Read one declaration relative to the chosen readers at the actual
    accepted prefix. Its recipe and every atomic display are typed. -/
def DirectReady (reader : OtherCodes host) (identities : CodeIdentities host) (written : RawType) : Prop :=
  ∃ (type : TypeForm state.fields.finish.total) (typed : TypeDerives host state.fields.finish written type)
    (family : Formed (FieldContext type state.compiled.display.total.erase)),
      FieldReads reader identities state.compiled.locals (recipeOf typed) family

theorem directReady_iff (reader : OtherCodes host) (identities : CodeIdentities host) (written : RawType) :
    DirectReady state reader identities written ↔ (state.advanceUsing reader identities written).isSome := by
  rw [state.advanceUsing_iff]
  constructor
  · rintro ⟨type, typed, family, fields⟩
    obtain ⟨actual, found, _⟩ := (fieldReads_iff reader identities _ _ _).mp fields
    exact ⟨type, (RawType.elaborate_iff host).mp (type_elaborate_iff.mpr typed), Option.isSome_of_eq_some found⟩
  · rintro ⟨type, native, selected⟩
    obtain ⟨field, found⟩ := Option.isSome_iff_exists.mp selected
    let typed := type_elaborate_iff.mp ((RawType.elaborate_iff host).mpr native)
    exact ⟨type, typed, field.family, (fieldReads_iff reader identities _ _ _).mpr ⟨field, found, rfl⟩⟩

abbrev ScopedReads {written : RawType} {type : TypeForm state.fields.finish.total}
    (typed : TypeDerives host state.fields.finish written type)
    (family : Formed (FieldContext type state.compiled.display.total.erase)) : Prop :=
  (SignatureKaposiKovacsDisplayedCodeScopes.rules host).Reads (recipeOf typed)
    (state.scopedEnvironment fallback) (fieldValue type state.compiled.display.total.erase) family

def scopedFieldOf {written : RawType} {type : TypeForm state.fields.finish.total}
    {typed : TypeDerives host state.fields.finish written type}
    {family : Formed (FieldContext type state.compiled.display.total.erase)}
    (read : ScopedReads state fallback typed family) : state.ScopedField fallback written :=
  ⟨type, _, family, (Rules.display_exact _ _ _ _ _).mpr read⟩

/-- A scoped candidate must generate the same family when its selected local
    readings are replayed for installation in the actual trace. -/
def ScopedReady (written : RawType) : Prop :=
  ∃ (type : TypeForm state.fields.finish.total) (typed : TypeDerives host state.fields.finish written type)
    (family : Formed (FieldContext type state.compiled.display.total.erase))
    (reads : ScopedReads state fallback typed family),
      let reader : OtherCodes host := state.retainedReader fallback (scopedFieldOf state fallback reads)
      FieldReads reader (fromCodes reader) state.compiled.locals (recipeOf typed) family

theorem scopedReady_iff (written : RawType) :
    ScopedReady state fallback written ↔ (state.advanceScoped fallback written).isSome := by
  constructor
  · rintro ⟨type, typed, family, reads, replay⟩
    let field := scopedFieldOf state fallback reads
    have adopted := (state.adopt_iff fallback field).mpr ((fieldReads_iff _ _ _ _ _).mp replay)
    unfold State.advanceScoped
    rw [state.readScoped_replay fallback field, Option.bind_some]
    exact adopted
  · intro success
    obtain ⟨result, accepted⟩ := Option.isSome_iff_exists.mp success
    obtain ⟨selected, _, installed⟩ := Option.bind_eq_some_iff.mp accepted
    let typed := type_elaborate_iff.mp ((RawType.elaborate_iff host).mpr selected.native)
    have reads : ScopedReads state fallback typed selected.family :=
      (Rules.display_exact _ _ _ _ _).mp selected.generated
    let field := scopedFieldOf state fallback reads
    have same : field = selected := by cases selected; rfl
    have installedField : state.adopt fallback field = some result := same.symm ▸ installed
    exact ⟨selected.type, typed, selected.family, reads,
      (fieldReads_iff _ _ _ _ _).mpr ((state.adopt_iff fallback field).mp (Option.isSome_of_eq_some installedField))⟩

/-- If the scoped recipe has local domains, the previous replay theorem
    supplies the installation agreement. -/
theorem scopedReady_of_localDomains {written : RawType} {type : TypeForm state.fields.finish.total}
    (typed : TypeDerives host state.fields.finish written type)
    {family : Formed (FieldContext type state.compiled.display.total.erase)}
    (reads : ScopedReads state fallback typed family) (domains : LocalDomains (recipeOf typed)) :
    ScopedReady state fallback written := by
  apply (scopedReady_iff state fallback written).mpr
  exact state.advanceScoped_localDomains fallback (scopedFieldOf state fallback reads)
    (state.readScoped_replay fallback (scopedFieldOf state fallback reads)) domains

private theorem directReady_installs (reader : OtherCodes host) (identities : CodeIdentities host)
    {written : RawType} (reads : DirectReady state reader identities written)
    (motive : Option (Entry host state.compiled.display.total.erase written)) :
    (state.advanceUsing reader identities written motive).isSome := by
  obtain ⟨type, typed, family, selected⟩ := reads
  obtain ⟨field, found, _⟩ := (fieldReads_iff reader identities _ _ _).mp selected
  exact Option.isSome_of_eq_some (state.advanceUsing_replay reader identities
    ((RawType.elaborate_iff host).mp (type_elaborate_iff.mpr typed)) found motive)

/-- A reflexive-method field depends on an actual checked annotation,
    point, its lift, and the computed open and reflexive method readings. -/
def MethodReadyAt (slot : Nat) (typeSource pointSource : RawTerm) : Prop :=
  ∃ (annotation : CheckedCode host state.compiled.display.total.erase typeSource)
    (selected : Reading host state.compiled.display.total.erase pointSource)
    (point : LiftedMember state.compiled.display.total.erase annotation.code annotation.witness host pointSource)
    (body : CheckedCode host (scope := opened annotation point) (eraseOpening annotation point) (motiveSource slot))
    (code : CheckedCode host state.compiled.display.total.erase (reflexiveSource slot typeSource pointSource)),
      state.accepted.codeExpression typeSource = some annotation ∧
      state.accepted.memberExpression pointSource = some selected ∧
      tryLiftAtCompatible annotation selected = some point ∧
      readReflexiveMethod ⟨state.compiled.locals, state.accepted.codeExpression⟩ state.accepted.roots
        state.accepted.members annotation point (slot := slot) = some (body, code)

theorem methodReadyAt_iff (slot : Nat) (typeSource pointSource : RawTerm) :
    MethodReadyAt state slot typeSource pointSource ↔ (state.advanceMotiveMethodAt slot typeSource pointSource).isSome := by
  constructor
  · rintro ⟨annotation, selected, point, body, code, annotationAt, selectedAt, pointAt, methodAt⟩
    rw [state.advanceMotiveMethodAt_replays annotationAt selectedAt pointAt methodAt]
    have seen : selectCode (state.motiveMethodReader code) state.compiled.locals
        (reflexiveSource slot typeSource pointSource) = some code :=
      state.motiveMethodReader_here code
    have direct := (directReady_iff state (state.motiveMethodReader code) noCodeIdentities _).mpr
      (state.advanceUsing_decoded (state.motiveMethodReader code) noCodeIdentities seen)
    exact directReady_installs state _ _ direct (some (Entry.ofBody annotation point body))
  · intro success
    obtain ⟨next, accepted⟩ := Option.isSome_iff_exists.mp success
    unfold State.advanceMotiveMethodAt at accepted
    obtain ⟨annotation, annotationAt, tail⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨selected, selectedAt, tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨point, pointAt, tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨⟨body, code⟩, methodAt, _⟩ := Option.bind_eq_some_iff.mp tail
    exact ⟨annotation, selected, point, body, code, annotationAt, selectedAt, pointAt, methodAt⟩

def MethodReady (written : RawType) : Prop :=
  ∃ (shape : MethodSource written), MethodReadyAt state shape.slot shape.typeSource shape.pointSource

theorem methodReady_iff (written : RawType) :
    MethodReady state written ↔ (state.advanceMotiveMethod written).isSome := by
  constructor
  · rintro ⟨shape, typed⟩
    unfold State.advanceMotiveMethod
    rw [shape.parse_replays]
    exact (methodReadyAt_iff state _ _ _).mp typed
  · intro success
    unfold State.advanceMotiveMethod at success
    split at success
    · cases success
    · rename_i shape _
      exact ⟨shape, (methodReadyAt_iff state _ _ _).mpr success⟩

/-- The path-product field exposes its native code and displayed identity
    reading in the actual generic first binder. -/
def PathReadyAt (typeSlot pointSlot : Nat) : Prop :=
  ∃ (annotation : CheckedCode host state.compiled.display.total.erase (.variable typeSlot))
    (native : Term (state.fields.finish.decoded annotation.code).total russellUniverse.{u})
    (point : Reading host state.compiled.display.total.erase (.variable pointSlot))
    (observed : CheckedCode host (entered annotation native) (pathSource typeSlot pointSlot)),
      state.compiled.locals typeSlot = some annotation ∧
      RawTerm.code host (state.fields.finish.decoded annotation.code) (pathSource typeSlot pointSlot) = some native ∧
      state.accepted.memberExpression (.variable pointSlot) = some point ∧
      readPath annotation point (coordinates annotation native) = some observed

theorem pathReadyAt_iff (typeSlot pointSlot : Nat) :
    PathReadyAt state typeSlot pointSlot ↔ (state.advancePathProductAt typeSlot pointSlot).isSome := by
  constructor
  · rintro ⟨annotation, native, point, observed, annotationAt, nativeAt, pointAt, pathAt⟩
    rw [state.advancePathProductAt_replay annotationAt nativeAt pointAt pathAt]
    let recipe := (shape annotation native nativeAt).recipe
    apply (state.advanceUsing_iff _ _ _).mpr
    refine ⟨_, recipe.derives, ?_⟩
    rw (config := { transparency := .default }) [recipe.ofDerives_replay recipe.derives]
    exact Option.isSome_of_eq_some (compile_exact annotation native observed state.compiled.locals annotationAt nativeAt)
  · intro success
    obtain ⟨next, accepted⟩ := Option.isSome_iff_exists.mp success
    unfold State.advancePathProductAt at accepted
    obtain ⟨annotation, annotationAt, tail⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨native, nativeAt, tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨point, pointAt, tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨observed, pathAt, _⟩ := Option.bind_eq_some_iff.mp tail
    exact ⟨annotation, native, point, observed, annotationAt, nativeAt, pointAt, pathAt⟩

def PathReady (written : RawType) : Prop :=
  ∃ typeSlot pointSlot, SignatureKaposiKovacsDisplayedPathProduct.written typeSlot pointSlot = written ∧ PathReadyAt state typeSlot pointSlot

theorem pathReady_iff (written : RawType) :
    PathReady state written ↔ (state.advancePathProduct written).isSome := by
  constructor
  · rintro ⟨typeSlot, pointSlot, rfl, typed⟩
    rw [state.advancePathProduct_at]
    exact (pathReadyAt_iff state _ _).mp typed
  · intro success
    unfold State.advancePathProduct at success
    split at success
    · cases success
    · rename_i shape _
      exact ⟨shape.val.1, shape.val.2, shape.property, (pathReadyAt_iff state _ _).mpr success⟩

/-- Each constructor specifies the local typed data for one of the actual
    compiler branches. Their priority affects which state is installed. -/
inductive Ready (written : RawType) : Prop where
  | method : MethodReady state written → Ready written
  | ordinary : DirectReady state (state.reader (state.recursiveReader fallback))
      (state.identities (state.recursiveReader fallback)) written → Ready written
  | opened : ScopedReady state (state.recursiveReader fallback) written → Ready written
  | recursive : DirectReady state (state.recursiveReader fallback) (fromCodes (state.recursiveReader fallback)) written →
      Ready written
  | path : PathReady state written → Ready written

private theorem orElse_isSome_iff {α : Type _} (first : Option α) (later : Unit → Option α) :
    (first.orElse later).isSome ↔ first.isSome ∨ (later ()).isSome := by
  cases first <;> simp

/-- Local availability is exact across all five routes. It does not assert
    that a later witness can override an earlier successful route. -/
theorem ready_iff (written : RawType) :
    Ready state fallback written ↔ (state.advanceRecursive fallback written).isSome := by
  unfold State.advanceRecursive State.advanceWithScopes State.advance
  dsimp only
  simp only [orElse_isSome_iff, ← methodReady_iff, ← pathReady_iff, ← directReady_iff, ← scopedReady_iff]
  constructor
  · intro ready
    cases ready with
    | method found => exact Or.inl found
    | ordinary found => exact Or.inr (Or.inl (Or.inl found))
    | opened found => exact Or.inr (Or.inl (Or.inr found))
    | recursive found => exact Or.inr (Or.inr (Or.inl found))
    | path found => exact Or.inr (Or.inr (Or.inr found))
  · rintro (found | ((found | found) | (found | found)))
    · exact .method found
    · exact .ordinary found
    · exact .opened found
    · exact .recursive found
    · exact .path found

theorem Ready.advances {written : RawType} (ready : Ready state fallback written) :
    (state.advanceRecursive fallback written).isSome :=
  (ready_iff state fallback written).mp ready

/-- A selected checked code supplies the ordinary decoded-field predicate
    to the recursive reader at the actual prefix. -/
theorem Ready.ofDecoded {source : RawTerm} {code : CheckedCode host state.compiled.display.total.erase source}
    (seen : selectCode (state.recursiveReader fallback) state.compiled.locals source = some code) :
    Ready state fallback (.decode source) :=
  .recursive ((directReady_iff state _ _ _).mpr (state.advanceUsing_decoded _ _ seen))

/-- The driver's ordered alternatives, flattened without changing their
    first-success semantics. -/
inductive Branch where
  | method
  | ordinary
  | opened
  | recursive
  | path

def Branch.readiness (written : RawType) : Branch → Prop
  | .method => MethodReady state written
  | .ordinary => DirectReady state (state.reader (state.recursiveReader fallback))
      (state.identities (state.recursiveReader fallback)) written
  | .opened => ScopedReady state (state.recursiveReader fallback) written
  | .recursive => DirectReady state (state.recursiveReader fallback) (fromCodes (state.recursiveReader fallback)) written
  | .path => PathReady state written

def Branch.install (written : RawType) : Branch → Option (State locals)
  | .method => state.advanceMotiveMethod written
  | .ordinary => state.advance (state.recursiveReader fallback) written
  | .opened => state.advanceScoped (state.recursiveReader fallback) written
  | .recursive => state.advanceUsing (state.recursiveReader fallback) (fromCodes (state.recursiveReader fallback)) written
  | .path => state.advancePathProduct written

theorem Branch.install_iff (written : RawType) (branch : Branch) :
    Branch.readiness state fallback written branch ↔ (Branch.install state fallback written branch).isSome := by
  cases branch with
  | method => exact methodReady_iff state written
  | ordinary => exact directReady_iff state _ _ written
  | opened => exact scopedReady_iff state _ written
  | recursive => exact directReady_iff state _ _ written
  | path => exact pathReady_iff state written

/-- The installed state is determined by the local typed evidence for
    that branch. The proof of availability supplies the local readback. -/
def Branch.installed {written : RawType} {branch : Branch}
    (evidence : Branch.readiness state fallback written branch) : State locals :=
  (Branch.install state fallback written branch).get ((Branch.install_iff state fallback written branch).mp evidence)

/-- The earlier alternatives are excluded using their typed branch
    predicates, and the chosen alternative supplies its own exact state. -/
inductive FirstChoice (written : RawType) : List Branch → State locals → Prop where
  | here {first : Branch} {later : List Branch} (evidence : Branch.readiness state fallback written first) :
      FirstChoice written (first :: later) (Branch.installed state fallback evidence)
  | later {first : Branch} {remaining : List Branch} {next : State locals}
      (earlier : ¬ Branch.readiness state fallback written first) (choice : FirstChoice written remaining next) :
      FirstChoice written (first :: remaining) next

private def tryBranches (written : RawType) : List Branch → Option (State locals)
  | [] => none
  | first :: rest => (Branch.install state fallback written first).orElse (fun _ => tryBranches written rest)

private theorem firstChoice_exact (written : RawType) (branches : List Branch) {next : State locals} :
    FirstChoice state fallback written branches next ↔ tryBranches state fallback written branches = some next := by
  constructor
  · intro selected
    induction selected with
    | here evidence =>
      have writtenAt := (Option.some_get ((Branch.install_iff state fallback written _).mp evidence)).symm
      rw [tryBranches, writtenAt]
      rfl
    | later earlier _ ih =>
      have unavailable := Option.not_isSome_iff_eq_none.mp
        (fun yes => earlier ((Branch.install_iff state fallback written _).mpr yes))
      rw [tryBranches, unavailable]
      exact ih
  · induction branches with
    | nil =>
      intro impossible
      cases impossible
    | cons first rest ih =>
      intro found
      rw [tryBranches] at found
      cases branchRead : Branch.install state fallback written first with
      | none =>
        rw [branchRead] at found
        exact .later
          (fun ready => (Option.not_isSome_iff_eq_none.mpr branchRead) ((Branch.install_iff state fallback written first).mp ready))
          (ih found)
      | some selected =>
        rw [branchRead] at found
        have evidence : Branch.readiness state fallback written first :=
          (Branch.install_iff state fallback written first).mpr (Option.isSome_of_eq_some branchRead)
        have exactResult : Branch.installed state fallback evidence = next :=
          (Option.get_of_eq_some ((Branch.install_iff state fallback written first).mp evidence) branchRead).trans
            (Option.some.inj found)
        exact exactResult ▸ FirstChoice.here evidence

def priority : List Branch := [.method, .ordinary, .opened, .recursive, .path]

private theorem orElse_assoc {A : Type _} (first : Option A) (second third : Unit → Option A) :
    (first.orElse second).orElse third = first.orElse (fun _ => (second ()).orElse third) := by
  cases first <;> rfl

private theorem orElse_no_more {A : Type _} (first : Option A) :
    first.orElse (fun _ => none) = first := by
  cases first <;> rfl

theorem branch_order (written : RawType) :
    tryBranches state fallback written priority = state.advanceRecursive fallback written := by
  simp only [priority, tryBranches, Branch.install, State.advanceRecursive, State.advanceWithScopes,
    orElse_assoc, orElse_no_more]

/-- A chosen field includes the compiler's precedence between its
    independently typed alternatives. -/
def ChosenField (written : RawType) (next : State locals) : Prop :=
  FirstChoice state fallback written priority next

theorem chosenField_exact {written : RawType} {next : State locals} :
    ChosenField state fallback written next ↔ state.advanceRecursive fallback written = some next := by
  unfold ChosenField
  rw [firstChoice_exact, branch_order]

end Prefix

/-- Checking source concatenation uses exactly the native scope obtained
    from the prefix. -/
theorem checkSignature_append (host : Host.{u}) (scope : Scope.{u}) (earlier suffix : RawSignature) :
    checkSignature host scope (earlier ++ suffix) =
      (checkSignature host scope earlier).bind (fun current => checkSignature host current suffix) := by
  induction earlier generalizing scope with
  | nil => rfl
  | cons first rest ih =>
    simp only [List.cons_append, checkSignature, Option.bind_eq_bind, Option.bind_assoc, ih]

section Suffix

variable {locals : Locals host over} (state : State locals) (fallback : OtherCodes host)

theorem runRecursive_suffix_source {written : RawSignature} {next : State locals}
    (accepted : State.runRecursive fallback state written = some next) :
    checkSignature host state.fields.finish written = some next.fields.finish := by
  have checked := state.runRecursive_source fallback written accepted
  rw [checkSignature_append, state.fields.checks, Option.bind_some] at checked
  exact checked

theorem runRecursive_native_derives {written : RawSignature} {next : State locals}
    (accepted : State.runRecursive fallback state written = some next) :
    SignatureDerives host state.fields.finish written next.fields.finish :=
  signature_elaborate_iff.mp (runRecursive_suffix_source state fallback accepted)

theorem advanceRecursive_finish {written : RawType} {type : TypeForm state.fields.finish.total}
    (typed : TypeDerives host state.fields.finish written type) {next : State locals}
    (accepted : state.advanceRecursive fallback written = some next) :
    next.fields.finish = state.fields.finish.bind type := by
  have checked : checkSignature host state.fields.finish [written] = some next.fields.finish :=
    runRecursive_suffix_source state fallback (written := [written]) (by
      rw [State.runRecursive, accepted]
      rfl)
  rw [checkSignature, type_elaborate_iff.mpr typed] at checked
  exact (Option.some.inj checked).symm

/-- The whole displayed telescope follows the selected state at each actual
    prefix. Each field is justified by its local typed branch certificate. -/
def Telescope (fallback : OtherCodes host) : State locals → RawSignature → State locals → Prop
  | state, [], finish => state = finish
  | state, first :: rest, finish =>
    ∃ next, ChosenField state fallback first next ∧ Telescope fallback next rest finish

/-- The independent ordered certificate determines the complete actual
    compiler result, including the selected displayed history. -/
theorem telescope_exact {fallback : OtherCodes host} {state finish : State locals} {written : RawSignature} :
    Telescope fallback state written finish ↔ State.runRecursive fallback state written = some finish := by
  induction written generalizing state with
  | nil => exact ⟨congrArg some, Option.some.inj⟩
  | cons first rest ih =>
    rw [Telescope, State.runRecursive, Option.bind_eq_some_iff]
    exact exists_congr (fun next => and_congr (chosenField_exact state fallback) ih)

theorem Telescope.native {fallback : OtherCodes host} {state finish : State locals} {written : RawSignature}
    (certificate : Telescope fallback state written finish) :
    finish.written = state.written ++ written ∧
      SignatureDerives host state.fields.finish written finish.fields.finish :=
  let accepted := telescope_exact.mp certificate
  ⟨state.runRecursive_written fallback written accepted, runRecursive_native_derives state fallback accepted⟩

theorem Telescope.exact_native_finish {fallback : OtherCodes host} {state finish : State locals} {written : RawSignature}
    (certificate : Telescope fallback state written finish) {expected : Scope.{u}}
    (native : SignatureDerives host state.fields.finish written expected) :
    finish.fields.finish = expected :=
  Option.some.inj ((runRecursive_suffix_source state fallback (telescope_exact.mp certificate)).symm.trans
    (signature_elaborate_iff.mpr native))

/-- The choice of an earlier successful compiler branch can affect the
    displayed state available to subsequent fields. This certificate
    makes the suffix valid at every installed prefix with the exact
    written and native scopes prescribed by the current field. -/
def ReadySuffix (fallback : OtherCodes host) : State locals → RawSignature → Scope.{u} → Prop
  | state, [], finish => finish = state.fields.finish
  | state, first :: rest, finish =>
    ∃ (type : TypeForm state.fields.finish.total),
      TypeDerives host state.fields.finish first type ∧ Ready state fallback first ∧
        ∀ next : State locals, next.written = state.written ++ [first] →
          next.fields.finish = state.fields.finish.bind type → ReadySuffix fallback next rest finish

/-- Realize a certified whole suffix by the actual prioritized recursive
    driver, with the native final scope fixed by the certificate. -/
theorem ReadySuffix.realize {state : State locals} {fallback : OtherCodes host}
    {written : RawSignature} {finish : Scope.{u}} (ready : ReadySuffix fallback state written finish) :
    ∃ next, State.runRecursive fallback state written = some next ∧ next.fields.finish = finish := by
  induction written generalizing state with
  | nil => exact ⟨state, rfl, ready.symm⟩
  | cons first rest ih =>
    obtain ⟨type, typed, field, suffix⟩ := ready
    obtain ⟨selected, accepted⟩ := Option.isSome_iff_exists.mp field.advances
    have scopeAt := advanceRecursive_finish state fallback typed accepted
    obtain ⟨next, done, exactScope⟩ := ih (suffix selected (state.advanceRecursive_written fallback first accepted) scopeAt)
    exact ⟨next, Option.bind_eq_some_iff.mpr ⟨selected, accepted, done⟩, exactScope⟩

theorem ReadySuffix.compiles {state : State locals} {fallback : OtherCodes host}
    {written : RawSignature} {finish : Scope.{u}} (ready : ReadySuffix fallback state written finish) :
    ∃ next, State.runRecursive fallback state written = some next ∧
      next.written = state.written ++ written ∧ next.fields.finish = finish ∧
      SignatureDerives host state.fields.finish written finish := by
  obtain ⟨next, accepted, exactScope⟩ := ready.realize
  exact ⟨next, accepted, state.runRecursive_written fallback written accepted, exactScope,
    exactScope ▸ runRecursive_native_derives state fallback accepted⟩

end Suffix

end

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedDeclarativeTelescope

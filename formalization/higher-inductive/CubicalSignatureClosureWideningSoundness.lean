import CubicalSignatureClosureWidening

namespace NatCubical.Glue.Sections.SignatureClosureWideningSoundness

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open DeclarativeRaw.Named (Names)
open SignatureIdentityCompiler (Context)
open SignatureSurface (MemberAt Synthesized)
open SignatureLexicalTypeClosure (Value)
open SignatureCompleteSignature (Locals)
open SignatureIntrinsicBoundaries (Symbolic Realizes)
open SignatureSymbolicClosures (Closure Template Assignment Captures Bindings)
open SignatureNestedInheritedOperands (widen widen_evaluates)

universe m u

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq}
  {New Label : Type m} {new : Table SortLabel VarLabel Token New Label}
  (fresh : Table.Checked sorts new)

set_option hygiene false in
local notation "Before" => earlier.compiled.headers
set_option hygiene false in
local notation "Joined" => Table.appendChecked earlier.table new sorts (Before) fresh

variable {X Y : Diagram.{m,m,m} J}
  {oldRows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((Before).signature.profile C) X}
  {joinedRows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((Joined).signature.profile C) Y}
  (map : DiagramMap X Y)
  (carries : DemandInterpretation.Map oldRows
    (OperationReindex.records (Joined).signature (Sum.inl : earlier.Root → earlier.Root ⊕ New) joinedRows) map)

section MappedRows

variable {scope : DemandScope.{m,m,m} J} {names : Names VarLabel scope.Variable}

include carries in
/-- Map the actual evaluation of the old expression along the row
map, then read the same expression under its inherited operation tags. -/
theorem evaluates {i d} (term : Symbolic (Before) names i d) (values : scope.Env X)
    {cube : (X.carrier i).At d}
    (read : DemandTerm.Eval oldRows values (term.code.lower C) cube) :
    DemandTerm.Eval joinedRows (values.map map) ((widen fresh term).code.lower C) ((map.component i).apply cube) :=
  (widen_evaluates fresh joinedRows term (values.map map) ((map.component i).apply cube)).mp (read.map carries)

variable {source : DemandScope.{m,m,m} J} {entry : Assignment (Before) names source}
  {captured : source.Env X} {values : scope.Env X}

include carries in
/-- Every captured expression moves along the same row map at its
own typed slot. -/
theorem captures (read : Captures (Before) names entry oldRows captured values) :
    Captures (Joined) names (SignatureClosureWidening.assignment fresh entry)
      joinedRows (captured.map map) (values.map map) := by
  intro slot
  exact evaluates fresh map carries (entry slot) values (read slot)

theorem map_bindValue (values : scope.Env X) {i d} (argument : (X.carrier i).At d) :
    (values.bindValue argument).map map = (values.map map).bindValue ((map.component i).apply argument) := by
  funext slot
  cases slot <;> rfl

end MappedRows

section NativeObservations

variable {oldDomains : Signature.Domains (Before).signature} {joinedDomains : Signature.Domains (Joined).signature}
  (original : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} oldDomains oldRows)
  (joined : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} joinedDomains joinedRows)
  (Γ : Context.{u})

/-- An old observed native value is read at its literal image in the
joined model. Only this direction is needed for ordinary results. -/
def Forwards : Prop :=
  ∀ {i d} (core : Synthesized Γ) {cube : (X.carrier i).At d},
    (original.host Γ).operand core cube → (joined.host Γ).operand core ((map.component i).apply cube)

/-- At a positive binder, the target argument admitted by the native
host must come from an argument observed in the original model. -/
def BackwardAt (i : J.Obj) (d : Nat) : Prop :=
  ∀ {code : Map Γ russellUniverse.{u}} (member : MemberAt code) {cube : (Y.carrier i).At d},
    (joined.host Γ).operand (.member code member) cube →
      ∃ native : (X.carrier i).At d, (original.host Γ).operand (.member code member) native ∧
        (map.component i).apply native = cube

abbrev Backwards : Prop :=
  ∀ i d, BackwardAt fresh map original joined Γ i d

/-- If the source host can read a member admitted by the target, its
image is forced by the target host's exact, single-valued read. -/
theorem backwardAt_of_coverage (forward : Forwards fresh map original joined Γ)
    (i : J.Obj) (d : Nat)
    (covered : ∀ {code : Map Γ russellUniverse.{u}} (member : MemberAt code) {cube : (Y.carrier i).At d},
      (joined.host Γ).operand (.member code member) cube →
      ((original.host Γ).read (i := i) (d := d) (.member code member)).isSome) :
    BackwardAt fresh map original joined Γ i d := by
  intro code member cube observed
  have present := covered member observed
  let source := ((original.host Γ).read (i := i) (d := d) (.member code member)).get present
  have atSource := ((original.host Γ).read_exact (.member code member) source).mp (Option.some_get present).symm
  have mapped := ((joined.host Γ).read_exact _ _).mpr (forward _ atSource)
  have requested := ((joined.host Γ).read_exact _ _).mpr observed
  exact ⟨source, atSource, Option.some.inj (mapped.symm.trans requested)⟩

/-- The positive cut must use the same checked native member in both
models. Other host operations are irrelevant to this comparison. -/
def MemberChecks : Prop :=
  ∀ {source expected : Map Γ russellUniverse.{u}} (member : MemberAt source) {selected : MemberAt expected},
    joined.localCompiler.identity.member member = some selected →
      original.localCompiler.identity.member member = some selected

theorem memberChecks_of_identity (same : joined.localCompiler.identity = original.localCompiler.identity) :
    MemberChecks fresh original joined Γ := by
  intro source expected member selected checked
  exact same ▸ checked

variable {scope : DemandScope.{m,m,m} J} {names : Names VarLabel scope.Variable}
  {i : J.Obj} {d : Nat} {value : Value Γ}

include carries in
theorem ordinary_interprets (forward : Forwards fresh map original joined Γ)
    (term : Symbolic (Before) names i d) (values : scope.Env X)
    (read : Realizes (Before) names original Γ values term value) :
    Realizes (Joined) names joined Γ (values.map map) (widen fresh term) value := by
  obtain ⟨cube, evaluated, core, erased, observed⟩ := read
  exact ⟨_, evaluates fresh map carries term values evaluated, core, erased, forward core observed⟩

/-- Backward observation is required only at the positive binders
that occur in the represented function. -/
def PositiveRequirements : ∀ {scope : DemandScope.{m,m,m} J} {names : Names VarLabel scope.Variable},
    Template (Before) scope names → Prop
  | _, _, .ordinary _ => True
  | _, _, .positive i d _ body =>
    MemberChecks fresh original joined Γ ∧ BackwardAt fresh map original joined Γ i d ∧ PositiveRequirements body
  | _, _, .external available branches =>
    ∀ token (chosen : available token), PositiveRequirements (branches token chosen)
  | _, _, .externalSmall available branches =>
    ∀ token (chosen : available token), PositiveRequirements (branches token chosen)

theorem forallTemplates (checks : MemberChecks fresh original joined Γ)
    (backward : Backwards fresh map original joined Γ) (body : Template (Before) scope names) :
    PositiveRequirements fresh map original joined Γ body := by
  induction body with
  | ordinary => exact True.intro
  | positive i d _ _ tail => exact ⟨checks, backward i d, tail⟩
  | external _ _ each => exact each
  | externalSmall _ _ each => exact each

variable (external : SignatureExternalProducts.Host.{u})

include carries in
theorem template_interprets (forward : Forwards fresh map original joined Γ)
    {scope : DemandScope.{m,m,m} J} {names : Names VarLabel scope.Variable}
    (body : Template (Before) scope names) (values : scope.Env X) (value : Value Γ)
    (positive : PositiveRequirements fresh map original joined Γ body)
    (read : Template.Interprets (Before) original external Γ body values value) :
    Template.Interprets (Joined) joined external Γ (SignatureClosureWidening.template fresh body) (values.map map) value := by
  induction body generalizing value with
  | ordinary term => exact ordinary_interprets fresh map carries original joined Γ forward term values read
  | positive i d opened body ih =>
    obtain ⟨checks, backward, supports⟩ := positive
    obtain ⟨function, pending, opens⟩ := read
    refine ⟨function, pending, ?_⟩
    intro code member checked cube converted observed
    obtain ⟨native, atSource, agrees⟩ := backward member observed
    rw [← agrees, ← map_bindValue map values native]
    exact ih (values.bindValue native) (function.instantiate checked) supports
      (opens code member checked native (checks member converted) atSource)
  | external available branches ih =>
    obtain ⟨function, pending, opens⟩ := read
    refine ⟨function, pending, ?_⟩
    intro token chosen argument found
    exact ih token chosen values (function.instantiate argument) (positive token chosen) (opens token chosen argument found)
  | externalSmall available branches ih =>
    obtain ⟨function, pending, opens⟩ := read
    refine ⟨function, pending, ?_⟩
    intro token chosen argument found
    exact ih token chosen values (function.instantiate argument) (positive token chosen) (opens token chosen argument found)

def ClosureRequirements {scope : DemandScope.{m,m,m} J} {names : Names VarLabel scope.Variable} :
    Closure (Before) names → Prop
  | .direct _ => True
  | .capture body _ => PositiveRequirements fresh map original joined Γ body

theorem forallClosures (checks : MemberChecks fresh original joined Γ)
    (backward : Backwards fresh map original joined Γ) (body : Closure (Before) names) :
    ClosureRequirements fresh map original joined Γ body := by
  cases body with
  | direct => exact True.intro
  | capture body _ => exact forallTemplates fresh map original joined Γ checks backward body

include carries in
theorem closure_interprets (forward : Forwards fresh map original joined Γ)
    {closure : Closure (Before) names} (values : scope.Env X)
    (positive : ClosureRequirements fresh map original joined Γ closure)
    (read : Closure.Interprets (Before) names original external Γ values closure value) :
    Closure.Interprets (Joined) names joined external Γ (values.map map) (SignatureClosureWidening.closure fresh closure) value := by
  cases closure with
  | direct term => exact ordinary_interprets fresh map carries original joined Γ forward term values read
  | capture body entry =>
    obtain ⟨captured, represented, opened⟩ := read
    exact ⟨captured.map map, captures fresh map carries represented,
      template_interprets fresh map carries original joined Γ external forward body captured value positive opened⟩

include carries in
theorem bindings_interprets (forward : Forwards fresh map original joined Γ)
    (entries : List (Option (Closure (Before) names))) (values : scope.Env X) (lexical : Locals Γ)
    (positive : ∀ (index : Nat) entry, entries[index]? = some (some entry) → ClosureRequirements fresh map original joined Γ entry)
    (read : Bindings (Before) names original external Γ values entries lexical) :
    Bindings (Joined) names joined external Γ (values.map map) (SignatureClosureWidening.stack fresh entries) lexical := by
  intro index closure found
  rw [SignatureClosureWidening.stack_lookup] at found
  obtain ⟨old, lookedUp, widened⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨entry, present, exactEntry⟩ := Option.map_eq_some_iff.mp widened
  cases present
  cases exactEntry
  obtain ⟨actual, nativeAt, semanticAt⟩ := read index entry lookedUp
  exact ⟨actual, nativeAt, closure_interprets fresh map carries original joined Γ external forward values
    (positive index entry lookedUp) semanticAt⟩

end NativeObservations

end NatCubical.Glue.Sections.SignatureClosureWideningSoundness

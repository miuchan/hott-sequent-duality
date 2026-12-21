import CubicalSignatureConstructorApplications
import CubicalPrincipalMatchingLexicalCompiler

namespace NatCubical.Glue.Sections.SignatureSymbolicClosures

open PrincipalMatching PrincipalMatching.DecodedConstructors
open PrincipalMatching.DecodedConstructors.ProfileCompiler
open SignatureIdentityCompiler SignatureSurface SignatureLexicalTypeClosure
open SignatureCompleteSignature (Locals fullHost termAdapter)
open SignatureLexicalBoundaryLowering (HeadNames Denotes)
open SignatureIntrinsicBoundaries (Symbolic Local Extension IsExtension Compiles Compatible Related Realizes Numbering)
open SignatureNestedInfinitary (Resolved)
open InfinitaryOperands (Slot)
open BoundSides (CubeSub)
open SignatureConstructorApplications (UnarySection)
open SignatureLargeApplication (Over)
open DeclarativeRaw.Named (Names)

universe m u

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root RootLabel : Type m}
  {table : Table SortLabel VarLabel Token Root RootLabel} {sorts : Names SortLabel J.Obj}
  (header : Table.Checked sorts table) {source target : DemandScope.{m,m,m} J}
  (sourceNames : Names VarLabel source.Variable) (targetNames : Names VarLabel target.Variable)

set_option hygiene false in
local notation "Sig" => header.signature

/-- A capture assigns a typed symbolic expression to each variable of
the opened body. Destination variables have their own scope and names. -/
abbrev Assignment (source : DemandScope.{m,m,m} J) :=
  ∀ slot : source.Variable, Symbolic header targetNames (source.sort slot) (source.cube slot)

namespace Assignment

variable {header targetNames}

def code (entry : Assignment header targetNames source) : Signature.Code.Substitution (Sig) source target :=
  fun slot => (entry slot).code

/-- Insert a single checked parameter into the capture, preserving
every original captured expression. -/
def push {i d} (entry : Assignment header targetNames source) (argument : Symbolic header targetNames i d) :
    Assignment header targetNames (source.bindValue i d)
  | .inl _ => argument
  | .inr slot => entry slot

end Assignment

variable (entry : Assignment header targetNames source)

private def substituteTerm : Independent.Term (J := J) table → Independent.Term (J := J) table
  | .var token =>
    match sourceNames.lookup token with
    | none => .var token
    | some slot => (entry slot).term
  | .restrict d e sub body => .restrict d e sub (substituteTerm body)
  | .project i j arrow body => .project i j arrow (substituteTerm body)
  | .call label args => .call label (fun ref slot => substituteTerm (args ref slot))

private theorem substitute_reads (written : Independent.Term (J := J) table) {i d}
    {body : Signature.Code (Sig) source i d}
    (read : DeclarativeRaw.Named.Reads sourceNames (written.lower header) body) :
    DeclarativeRaw.Named.Reads targetNames ((substituteTerm header sourceNames targetNames entry written).lower header)
      (body.substitute entry.code) := by
  induction written generalizing i d with
  | var token =>
    cases read with
    | var _ name named =>
      have resolved := (sourceNames.exact token name).mpr named
      simp only [substituteTerm, resolved, Signature.Code.substitute]
      exact (entry name).read
  | restrict d e sub written ih =>
    cases read with
    | restrict _ child => exact .restrict sub (ih child)
  | project i j arrow written ih =>
    cases read with
    | project _ child => exact .project arrow (ih child)
  | call label args ih =>
    cases read with
    | call ref children =>
      exact .call ref fun slot => ih (header.rawReference ref) ((header.inputFit ref.val).decode slot) (children slot)

/-- Cut a checked open body against its captured symbolic arguments.
The named raw derivation is rebuilt for the same typed substitution. -/
noncomputable def cut {i d} (body : Symbolic header sourceNames i d) : Symbolic header targetNames i d :=
  ⟨substituteTerm header sourceNames targetNames entry body.term, body.code.substitute entry.code,
    substitute_reads header sourceNames targetNames entry body.term body.read⟩

/-- A variable read is replaced by the captured expression at exactly
the address determined by the original name scope. -/
theorem cut_variable (token : VarLabel) (slot : source.Variable) (named : sourceNames.denotes token slot) :
    cut header sourceNames targetNames entry (Symbolic.ofVariable token slot named) = entry slot := by
  have found := (sourceNames.exact token slot).mpr named
  simp only [cut, Symbolic.ofVariable, substituteTerm, found, Signature.Code.substitute]
  rfl

private theorem substitute_compose {middle : DemandScope.{m,m,m} J}
    (intoMiddle : Signature.Code.Substitution (Sig) source middle)
    (intoTarget : Signature.Code.Substitution (Sig) middle target) {i d}
    (code : Signature.Code (Sig) source i d) :
    (code.substitute intoMiddle).substitute intoTarget =
      code.substitute (fun slot => (intoMiddle slot).substitute intoTarget) := by
  induction code with
  | var slot => rfl
  | restrict sub _ ih => exact congrArg (Signature.Code.restrict sub) ih
  | project arrow _ ih => exact congrArg (Signature.Code.project arrow) ih
  | apply op _ ih => exact congrArg (Signature.Code.apply op) (funext ih)

/-- Executing two typed cuts has the same checked body as composing
their captures before substituting. -/
theorem cut_compose_code {middle : DemandScope.{m,m,m} J} (middleNames : Names VarLabel middle.Variable)
    (first : Assignment header middleNames source) (next : Assignment header targetNames middle)
    {i d} (body : Symbolic header sourceNames i d) :
    (cut header middleNames targetNames next (cut header sourceNames middleNames first body)).code =
      (cut header sourceNames targetNames
        (fun slot => cut header middleNames targetNames next (first slot)) body).code :=
  substitute_compose header first.code next.code body.code

section CutEvaluation

variable {Y : Diagram.{m,m,m} J}
  (rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((Sig).profile C) Y)
  (old : source.Env Y) (current : target.Env Y)

def Captures : Prop :=
  ∀ slot, DemandTerm.Eval rows current ((entry slot).code.lower C) (old slot)

theorem cut_evaluates {i d} (body : Symbolic header sourceNames i d) {actual : (Y.carrier i).At d}
    (captured : Captures header targetNames entry rows old current)
    (evaluated : DemandTerm.Eval rows old (body.code.lower C) actual) :
    DemandTerm.Eval rows current ((cut header sourceNames targetNames entry body).code.lower C) actual := by
  change DemandTerm.Eval rows current ((body.code.substitute entry.code).lower C) actual
  rw [Signature.Code.lower_substitute]
  exact evaluated.substitutePositive captured

theorem cut_evaluates_iff {i d} (body : Symbolic header sourceNames i d) (actual : (Y.carrier i).At d)
    (functional : LedgerIteration.TargetEvaluation.Functional rows)
    (captured : Captures header targetNames entry rows old current) :
    DemandTerm.Eval rows current ((cut header sourceNames targetNames entry body).code.lower C) actual ↔
      DemandTerm.Eval rows old (body.code.lower C) actual :=
  Signature.Code.substitution_evaluates_iff rows functional entry.code body.code captured actual

end CutEvaluation

/-- The ordinary body of a function may itself open another positive or
external binder. The finite stage of application is separate from the
shape of the remaining function. -/
inductive Template : (scope : DemandScope.{m,m,m} J) → Names VarLabel scope.Variable → Type (m+1) where
  | ordinary {scope names i d} (term : Symbolic header names i d) : Template scope names
  | positive {scope names} (i : J.Obj) (d : Nat)
      (opened : Names VarLabel (scope.bindValue i d).Variable)
      (body : Template (scope.bindValue i d) opened) : Template scope names
  | external {scope names} (available : Nat → Prop)
      (branches : ∀ token, available token → Template scope names) : Template scope names
  | externalSmall {scope names} (available : Nat → Prop)
      (branches : ∀ token, available token → Template scope names) : Template scope names

/-- Partial application retains the unopened body and a typed capture,
without applying substitutions underneath any unconsumed binder. -/
inductive Closure where
  | direct {i d} (term : Symbolic header targetNames i d)
  | capture {scope : DemandScope.{m,m,m} J} {names : Names VarLabel scope.Variable}
      (template : Template header scope names) (entry : Assignment header targetNames scope)

namespace Closure

variable {header targetNames}

noncomputable def readback : Closure header targetNames → Option (Local header targetNames)
  | .direct term => some ⟨_, _, term⟩
  | .capture (.ordinary term) entry => some ⟨_, _, cut header _ targetNames entry term⟩
  | .capture (.positive _ _ _ _) _ => none
  | .capture (.external _ _) _ => none
  | .capture (.externalSmall _ _) _ => none

inductive Positive : Closure header targetNames → Local header targetNames → Closure header targetNames → Prop where
  | step {scope : DemandScope.{m,m,m} J} {names : Names VarLabel scope.Variable}
      {i d} {opened : Names VarLabel (scope.bindValue i d).Variable}
      (body : Template header (scope.bindValue i d) opened) (entry : Assignment header targetNames scope)
      (argument : Symbolic header targetNames i d) :
      Positive (.capture (.positive i d opened body : Template header scope names) entry)
        ⟨i, d, argument⟩ (.capture body (entry.push argument))

inductive External : Closure header targetNames → Nat → Closure header targetNames → Prop where
  | step {scope : DemandScope.{m,m,m} J} {names : Names VarLabel scope.Variable}
      {available : Nat → Prop} {branches : ∀ token, available token → Template header scope names} {token : Nat}
      (entry : Assignment header targetNames scope) (chosen : available token) :
      External (.capture (.external available branches) entry) token (.capture (branches token chosen) entry)

inductive ExternalSmall : Closure header targetNames → Nat → Closure header targetNames → Prop where
  | step {scope : DemandScope.{m,m,m} J} {names : Names VarLabel scope.Variable}
      {available : Nat → Prop} {branches : ∀ token, available token → Template header scope names} {token : Nat}
      (entry : Assignment header targetNames scope) (chosen : available token) :
      ExternalSmall (.capture (.externalSmall available branches) entry) token (.capture (branches token chosen) entry)

end Closure

/-- Apply a checked small external product to the argument selected by
the native external host. The function is already at its lexical value. -/
noncomputable def nativeSmallApply {Γ : Context.{u}} (external : SignatureExternalProducts.Host.{u})
    (function : Value Γ) (token : Nat) : Option (Value Γ) := do
  let .member code sectionValue ← function.eraseCore | none
  let head ← external.product Γ code
  let argument ← external.argument Γ head.product.domain token
  return .core (head.apply sectionValue argument)

/-- Retain the native member and the actual product selected by the
external host at that member's code. -/
structure SmallExternalSection (external : SignatureExternalProducts.Host.{u}) (Γ : Context.{u}) where
  code : Map Γ russellUniverse.{u}
  function : MemberAt code
  native : Value Γ
  erased : native.eraseCore = some (.member code function)
  head : SignatureExternalProducts.ProductHead code
  resolves : external.product Γ code = some head

namespace SmallExternalSection

variable {external : SignatureExternalProducts.Host.{u}} {Γ : Context.{u}}
  (sectionValue : SmallExternalSection external Γ)

abbrev Argument := SignatureExternalProducts.Argument sectionValue.head.product.domain

def instantiate (argument : sectionValue.Argument) : Value Γ :=
  .core (sectionValue.head.apply sectionValue.function argument)

theorem applies (token : Nat) (result : Value Γ) :
    nativeSmallApply external sectionValue.native token = some result ↔
      ∃ argument : sectionValue.Argument,
        external.argument Γ sectionValue.head.product.domain token = some argument ∧
          result = sectionValue.instantiate argument := by
  unfold nativeSmallApply
  rw [sectionValue.erased]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [sectionValue.resolves, Option.bind_some]
  constructor
  · intro accepted
    obtain ⟨argument, selected, same⟩ := Option.bind_eq_some_iff.mp accepted
    exact ⟨argument, selected, (Option.some.inj same).symm⟩
  · rintro ⟨argument, selected, rfl⟩
    exact Option.bind_eq_some_iff.mpr ⟨argument, selected, rfl⟩

end SmallExternalSection

section Interpretation

variable {domains : Signature.Domains (Sig)} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((Sig).profile C) Y}
  (environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows)
  (external : SignatureExternalProducts.Host.{u}) (Γ : Context.{u})

/-- A checked external closure over its original parameter context. -/
structure ExternalSection (Γ : Context.{u}) where
  base : Context.{u}
  parameter : Map Γ base
  domain : Fibrant.{u+1,u} base
  body : TypeForm domain.family.total
  function : Term Γ (TypeForm.externalProduct domain body).formed.total
  over : Over (TypeForm.externalProduct domain body).formed.projection parameter function

namespace ExternalSection

variable {Γ} (closure : ExternalSection Γ)

def value : Value Γ :=
  .bound ⟨closure.base, .externalProduct closure.domain closure.body, closure.parameter⟩ closure.function closure.over

abbrev Argument := SignatureExternalProducts.Argument (closure.domain.reindex closure.parameter)

noncomputable def instantiate (argument : closure.Argument) : Value Γ :=
  Value.applyAt closure.parameter closure.body closure.function closure.over
    (SignatureLargeApplication.externalArgument closure.parameter closure.domain argument)
    (SignatureLargeApplication.externalArgument_at closure.parameter closure.domain argument)

theorem applies (external : SignatureExternalProducts.Host.{u}) (token : Nat) (result : Value Γ) :
    Value.externalLargeApply external closure.value token = some result ↔
      ∃ (argument : closure.Argument), external.argument Γ (closure.domain.reindex closure.parameter) token = some argument ∧
        result = closure.instantiate argument :=
  Value.externalLargeApply_product_iff external closure.parameter closure.domain closure.body closure.function closure.over token result

end ExternalSection

namespace Template

/-- Interpret an open body before choosing any of the actual arguments.
For a positive binder the actual lexical closure is a typed section,
and its instantiated value is compared under the extended valuation. -/
def Interprets : ∀ {scope : DemandScope.{m,m,m} J} {names : Names VarLabel scope.Variable},
    Template header scope names → scope.Env Y → Value Γ → Prop
  | _, _, .ordinary term, values, result => Realizes header _ environment Γ values term result
  | _, _, .positive i d _ body, values, pending =>
    ∃ closure : UnarySection Γ, pending = closure.value ∧
      ∀ (actual : Map Γ russellUniverse.{u}) (member : MemberAt actual) (checked : closure.CheckedArgument)
        (cube : (Y.carrier i).At d),
        environment.localCompiler.identity.member member = some checked →
        (environment.host Γ).operand (.member actual member) cube →
        Interprets body (values.bindValue cube) (closure.instantiate checked)
  | _, _, .external available branches, values, pending =>
    ∃ closure : ExternalSection Γ, pending = closure.value ∧
      ∀ (token : Nat) (chosen : available token) (argument : closure.Argument),
        external.argument Γ (closure.domain.reindex closure.parameter) token = some argument →
        Interprets (branches token chosen) values (closure.instantiate argument)
  | _, _, .externalSmall available branches, values, pending =>
    ∃ closure : SmallExternalSection external Γ, pending = closure.native ∧
      ∀ (token : Nat) (chosen : available token) (argument : closure.Argument),
        external.argument Γ closure.head.product.domain token = some argument →
        Interprets (branches token chosen) values (closure.instantiate argument)

end Template

namespace Closure

variable (current : target.Env Y)

/-- A closure stores a single typed capture, including when it has
only consumed an initial segment of its arguments. -/
def Interprets : Closure header targetNames → Value Γ → Prop
  | .direct term, actual => Realizes header targetNames environment Γ current term actual
  | .capture template assignment, actual =>
    ∃ captured, Captures header targetNames assignment rows captured current ∧
      Template.Interprets header environment external Γ template captured actual

variable {header targetNames environment external Γ current}

theorem readback_sound {closure : Closure header targetNames} {actual : Value Γ}
    (agrees : Interprets header targetNames environment external Γ current closure actual)
    {body : Local header targetNames} (finished : closure.readback = some body) :
    Realizes header targetNames environment Γ current body.2.2 actual := by
  cases closure with
  | direct term =>
    cases Option.some.inj finished
    exact agrees
  | capture template assignment =>
    cases template with
    | ordinary term =>
      cases Option.some.inj finished
      obtain ⟨captured, captures, cube, evaluated, lexical⟩ := agrees
      exact ⟨cube, cut_evaluates _ _ _ _ _ _ _ term captures evaluated, lexical⟩
    | positive => cases finished
    | external => cases finished
    | externalSmall => cases finished

theorem Positive.interprets {function next : Closure header targetNames} {argument : Local header targetNames}
    (cut : Positive function argument next)
    {fn arg result : Value Γ}
    (funRead : Interprets header targetNames environment external Γ current function fn)
    (argRead : Realizes header targetNames environment Γ current argument.2.2 arg)
    (applied : Value.positiveApply environment.localCompiler.identity fn arg = some result) :
    Interprets header targetNames environment external Γ current next result := by
  cases cut with
  | step body assignment argument =>
    obtain ⟨captured, captures, closure, rfl, operates⟩ := funRead
    obtain ⟨cube, evaluated, core, erased, denoted⟩ := argRead
    obtain ⟨actual, member, checked, argAt, converted, rfl⟩ := (closure.applies _ _ _).mp applied
    have agrees := Option.some.inj (erased.symm.trans argAt)
    refine ⟨captured.bindValue cube, ?_, operates actual member checked cube converted (agrees ▸ denoted)⟩
    intro slot
    cases slot with
    | inl => exact evaluated
    | inr name => exact captures name

theorem External.interprets {function next : Closure header targetNames} {token : Nat}
    (cut : External function token next)
    {fn result : Value Γ}
    (funRead : Interprets header targetNames environment external Γ current function fn)
    (applied : Value.externalLargeApply external fn token = some result) :
    Interprets header targetNames environment external Γ current next result := by
  cases cut with
  | step assignment chosen =>
    obtain ⟨captured, captures, closure, rfl, operates⟩ := funRead
    obtain ⟨argument, read, rfl⟩ := (closure.applies external _ _).mp applied
    exact ⟨captured, captures, operates _ chosen argument read⟩

theorem ExternalSmall.interprets {function next : Closure header targetNames} {token : Nat}
    (cut : ExternalSmall function token next)
    {fn result : Value Γ}
    (funRead : Interprets header targetNames environment external Γ current function fn)
    (applied : nativeSmallApply external fn token = some result) :
    Interprets header targetNames environment external Γ current next result := by
  cases cut with
  | step assignment chosen =>
    obtain ⟨captured, captures, closure, rfl, operates⟩ := funRead
    obtain ⟨argument, read, rfl⟩ := (closure.applies _ _).mp applied
    exact ⟨captured, captures, operates _ chosen argument read⟩

end Closure

end Interpretation

section Dispatcher

variable (registry : HeadResolution.Registry header.interleaved)
  (heads : HeadNames header registry) (base : Extension header targetNames registry)

set_option hygiene false in
local notation "LexRaw" => SignatureCompleteTerms.Raw registry

set_option hygiene false in
local notation "Stack" => List (Option (Closure header targetNames))

set_option hygiene false in
local notation "Visible" => List (Option (Local header targetNames))

/-- Only ordinary values enter the first-order boundary context. The
dispatcher still retains every function-valued entry at its old index. -/
noncomputable def visible (entries : Stack) : Visible :=
  entries.map fun stored => stored.bind Closure.readback

/-- The dispatcher follows the original lexical let and application
rules. An ordinary intrinsic reading can close a leaf of the dispatcher. -/
inductive Dispatches : Stack → LexRaw → Closure header targetNames → Prop where
  | localVar {entries index closure} (found : entries[index]? = some (some closure)) :
      Dispatches entries (.localVar index) closure
  | letE {entries bound body closure next}
      (binding : Dispatches entries bound closure)
      (proceeds : Dispatches (some closure :: entries) body next) :
      Dispatches entries (.letE bound body) next
  | letUnrepresented {entries bound body next}
      (proceeds : Dispatches (none :: entries) body next) :
      Dispatches entries (.letE bound body) next
  | positiveApply {entries function argument closure operand normal next}
      (fn : Dispatches entries function closure)
      (arg : Dispatches entries argument operand)
      (read : operand.readback = some normal)
      (step : Closure.Positive closure normal next) :
      Dispatches entries (.positiveApply function argument) next
  | externalApply {entries function token closure next}
      (fn : Dispatches entries function closure)
      (step : Closure.ExternalSmall closure token next) :
      Dispatches entries (.externalApply function token) next
  | externalLargeApply {entries function token closure next}
      (fn : Dispatches entries function closure)
      (step : Closure.External closure token next) :
      Dispatches entries (.externalLargeApply function token) next

  | call {entries head labels}
      {arguments : ∀ selected : Resolved registry head labels, Slot selected.val → LexRaw}
      (selected : Resolved registry head labels) (found : registry.check head labels = some selected)
      {closures : Slot selected.val → Closure header targetNames}
      (terms : ∀ slot : Slot selected.val,
        Symbolic header targetNames ((header.signature.head selected.val).inputs.scope.sort slot)
          ((header.signature.head selected.val).inputs.scope.cube slot))
      (children : ∀ slot, Dispatches entries (arguments selected slot) (closures slot))
      (reads : ∀ slot, (closures slot).readback = some ⟨_, _, terms slot⟩) :
      Dispatches entries (.call head labels arguments) (.direct (Symbolic.call heads selected terms))
  | finiteCall {entries head labels count} {arguments : Fin count → LexRaw}
      (selected : Resolved registry head labels) (found : registry.check head labels = some selected)
      (numbering : Numbering header selected.val count) {closures : Slot selected.val → Closure header targetNames}
      (terms : ∀ slot : Slot selected.val,
        Symbolic header targetNames ((header.signature.head selected.val).inputs.scope.sort slot)
          ((header.signature.head selected.val).inputs.scope.cube slot))
      (children : ∀ slot, Dispatches entries (arguments (numbering.2 ▸ numbering.1.number slot)) (closures slot))
      (reads : ∀ slot, (closures slot).readback = some ⟨_, _, terms slot⟩) :
      Dispatches entries (.finiteCall head labels count arguments) (.direct (Symbolic.call heads selected terms))
  | refl {entries point closure i d} {term : Symbolic header targetNames i d}
      (body : Dispatches entries point closure) (read : closure.readback = some ⟨i, d, term⟩) :
      Dispatches entries (.refl point) (.direct term.refl)
  | ordinary {entries source i d} {term : Symbolic header targetNames i d}
      (read : Compiles header targetNames registry heads base (visible header targetNames entries) source term) :
      Dispatches entries source (.direct term)

/-- The proof-producing normalization keeps partially applied functions
available for subsequent lexical operations. -/
structure Normalized (entries : Stack) (source : LexRaw) where
  value : Closure header targetNames
  derives : Dispatches header targetNames registry heads base entries source value

noncomputable def normalize (entries : Stack) (source : LexRaw) :
    Option (Normalized header targetNames registry heads base entries source) := by
  classical
  exact if witnessed : Nonempty (Normalized header targetNames registry heads base entries source)
    then some (Classical.choice witnessed) else none

theorem normalize_iff (entries : Stack) (source : LexRaw) :
    (normalize header targetNames registry heads base entries source).isSome ↔
      Nonempty (Normalized header targetNames registry heads base entries source) := by
  classical
  unfold normalize
  split <;> simp_all

abbrev Openings := Visible → Option Stack

variable (openings : Openings header targetNames)

/-- Keep the old extension rules and add readback through the exact
closure stack assigned to the original visible scope. -/
def withClosures : Extension header targetNames registry :=
  fun locals source {i d} term => base locals source term ∨
    ∃ entries closure, openings locals = some entries ∧
      visible header targetNames entries = locals ∧
      Dispatches header targetNames registry heads base entries source closure ∧
      closure.readback = some ⟨i, d, term⟩

namespace Dispatches

variable {header targetNames registry heads base openings}

theorem compiles {entries : Stack} {source : LexRaw} {closure : Closure header targetNames}
    (dispatched : Dispatches header targetNames registry heads base entries source closure)
    {locals : Visible} (opened : openings locals = some entries)
    (same : visible header targetNames entries = locals) {i d} {term : Symbolic header targetNames i d}
    (ordinary : closure.readback = some ⟨i, d, term⟩) (supported : IsExtension header registry source) :
    Compiles header targetNames registry heads (withClosures header targetNames registry heads base openings) locals source term :=
  .extension supported (.inr ⟨entries, closure, opened, same, dispatched, ordinary⟩)

end Dispatches

section Evaluation

variable {domains : Signature.Domains (Sig)} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((Sig).profile C) Y}
  (environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows)
  (external : SignatureExternalProducts.Host.{u})
  (full : LedgerIteration.FullTarget rows (domains.templates C))
  (supplier : SignatureCompleteTerms.Supplier registry environment Value)
  (Γ : Context.{u}) (current : target.Env Y)

set_option hygiene false in
local notation "Check" => (fullHost registry environment external full supplier).term Γ

/-- Relate the original positions of the lexical checker to their
symbolic values, including the typed sections at function positions. -/
def Bindings (entries : Stack) (lexical : Locals Γ) : Prop :=
  ∀ (index : Nat) (closure : Closure header targetNames), entries[index]? = some (some closure) →
    ∃ actual, lexical[index]? = some actual ∧
      Closure.Interprets header targetNames environment external Γ current closure actual

namespace Bindings

variable {header targetNames environment external Γ current}

theorem push {entries : Stack} {lexical : Locals Γ}
    (related : Bindings header targetNames environment external Γ current entries lexical)
    (entry : Option (Closure header targetNames)) (actual : Value Γ)
    (agrees : ∀ closure, entry = some closure →
      Closure.Interprets header targetNames environment external Γ current closure actual) :
    Bindings header targetNames environment external Γ current (entry :: entries) (actual :: lexical) := by
  intro index closure found
  cases index with
  | zero => exact ⟨actual, rfl, agrees closure (Option.some.inj found)⟩
  | succ index => exact related index closure found

theorem visible_related {entries : Stack} {lexical : Locals Γ}
    (agrees : Bindings header targetNames environment external Γ current entries lexical) :
    Related header targetNames environment Γ current (visible header targetNames entries) lexical := by
  intro index ordinary found
  simp only [visible, List.getElem?_map] at found
  obtain ⟨entry, stored, read⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨closure, closed, readback⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨value, lookup, interprets⟩ := agrees index closure (closed ▸ stored)
  exact ⟨value, lookup, Closure.readback_sound interprets readback⟩

end Bindings

private theorem aligns {i d} {term : Symbolic header targetNames i d} {lexical : Value Γ}
    {expected : (Y.carrier i).At d}
    (realized : Realizes header targetNames environment Γ current term lexical)
    (denoted : Denotes header environment lexical expected) :
    DemandTerm.Eval rows current (term.code.lower C) expected := by
  obtain ⟨cube, evaluated, core, erased, operand⟩ := realized
  obtain ⟨sameCore, sameErased, sameOperand⟩ := denoted
  have same := Option.some.inj (sameErased.symm.trans erased)
  subst sameCore
  have given : (environment.host Γ).read (i := i) (d := d) core = some cube :=
    ((environment.host Γ).read_exact _ _).mpr operand
  have targetRead : (environment.host Γ).read (i := i) (d := d) core = some expected :=
    ((environment.host Γ).read_exact _ _).mpr sameOperand
  exact Option.some.inj (given.symm.trans targetRead) ▸ evaluated

namespace Dispatches

variable {header targetNames registry heads base environment external full supplier Γ current}

/-- The dispatcher is sound for the actual accepted lexical terms,
including applications whose result is still a closure. -/
theorem interprets (laws : Compatible header targetNames registry base environment external full supplier Γ current)
    {entries : Stack} {source : LexRaw} {closure : Closure header targetNames}
    (dispatched : Dispatches header targetNames registry heads base entries source closure)
    {lexical : Locals Γ} {result : Value Γ}
    (related : Bindings header targetNames environment external Γ current entries lexical)
    (checked : Check lexical source = some result) :
    Closure.Interprets header targetNames environment external Γ current closure result := by
  induction dispatched generalizing lexical result with
  | localVar found =>
    obtain ⟨actual, read, agrees⟩ := related _ _ found
    have same : actual = result := Option.some.inj (read.symm.trans checked)
    exact same ▸ agrees
  | letE _ _ bindingIH bodyIH =>
    obtain ⟨bound, boundAt, bodyAt⟩ :=
      (SignatureCompleteTerms.let_iff registry environment external full supplier _ _ _ _).mp checked
    exact bodyIH (related.push _ bound (fun _ same => Option.some.inj same ▸ bindingIH related boundAt)) bodyAt
  | letUnrepresented _ bodyIH =>
    obtain ⟨bound, _, bodyAt⟩ :=
      (SignatureCompleteTerms.let_iff registry environment external full supplier _ _ _ _).mp checked
    exact bodyIH (related.push none bound (fun _ no => by cases no)) bodyAt
  | positiveApply _ _ read step fnIH argIH =>
    obtain ⟨fn, arg, fnRead, argRead, applied⟩ :=
      (SignatureCompleteTerms.positive_apply_iff registry environment external full supplier _ _ _ _).mp checked
    exact step.interprets (fnIH related fnRead) (Closure.readback_sound (argIH related argRead) read) applied
  | externalApply _ step fnIH =>
    change SignatureCompleteTerms.elaborate _ _ _ _ _ _ _ _ (.externalApply _ _) = _ at checked
    rw [SignatureCompleteTerms.elaborate_apply] at checked
    simp only [Option.bind_eq_bind, Option.bind_assoc] at checked
    change (Check lexical _).bind (fun fn => nativeSmallApply external fn _) = some result at checked
    obtain ⟨fn, fnRead, applied⟩ := Option.bind_eq_some_iff.mp checked
    exact step.interprets (fnIH related fnRead) applied
  | externalLargeApply _ step fnIH =>
    obtain ⟨fn, fnRead, applied⟩ :=
      (SignatureCompleteTerms.external_large_apply_iff registry environment external full supplier _ _ _ _).mp checked
    exact step.interprets (fnIH related fnRead) applied

  | call selected found terms _ reads childIH =>
    change SignatureCompleteTerms.elaborate _ _ _ _ _ _ _ _ (.call _ _ _) = _ at checked
    rw [SignatureCompleteTerms.elaborate_call, found] at checked
    obtain ⟨certificate, _, resultAt⟩ := Option.map_eq_some_iff.mp checked
    subst result
    let row := (certificate.row full).val
    have inputs (slot : Slot selected.val) : DemandTerm.Eval rows current ((terms slot).code.lower C) (rows.input row slot) := by
      obtain ⟨core, coreAt, typed⟩ := certificate.typed slot
      obtain ⟨argument, readArg, erased⟩ := Option.bind_eq_some_iff.mp coreAt
      have argumentRead := Closure.readback_sound (childIH slot related readArg) (reads slot)
      exact ((certificate.row full).property slot).symm ▸
        aligns header targetNames environment Γ current argumentRead ⟨core, erased, typed⟩
    exact ⟨rows.output row, DemandTerm.Eval.call (records := rows) (env := current)
      (fun slot => (terms slot).code.lower C) row inputs, _, rfl, laws.constructorResult _ row⟩
  | finiteCall selected found numbering terms _ reads childIH =>
    obtain ⟨row, inputs, resultAt⟩ := laws.finite selected found numbering _ _ _ checked
    subst result
    have evaluated (slot : Slot selected.val) :
        DemandTerm.Eval rows current ((terms slot).code.lower C) (rows.input row slot) := by
      obtain ⟨argument, readArg, agrees⟩ := inputs slot
      exact aligns header targetNames environment Γ current
        (Closure.readback_sound (childIH slot related readArg) (reads slot)) agrees
    exact ⟨rows.output row, DemandTerm.Eval.call (records := rows) (env := current)
      (fun slot => (terms slot).code.lower C) row evaluated, _, rfl, laws.constructorResult _ row⟩
  | refl _ read pointIH =>
    change SignatureCompleteTerms.elaborate _ _ _ _ _ _ _ _ (.refl _) = _ at checked
    rw [SignatureCompleteTerms.elaborate_refl] at checked
    obtain ⟨core, checkedChild, reflected⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨argument, readArg, erased⟩ := Option.bind_eq_some_iff.mp checkedChild
    obtain ⟨proof, reflectedCore, resultAt⟩ := Option.map_eq_some_iff.mp reflected
    obtain ⟨cube, evaluated, actual, readCore, denotes⟩ :=
      Closure.readback_sound (pointIH related readArg) read
    have same : actual = core := Option.some.inj (readCore.symm.trans erased)
    subst actual
    subst result
    exact ⟨_, .restrict CubeSub.weaken evaluated, proof, rfl, laws.reflexivity core proof _ denotes reflectedCore⟩
  | ordinary read => exact read.interprets laws related.visible_related checked

end Dispatches

/-- The additional dispatcher rule has the original lexical
denotation under exactly the typed captures of this occurrence. -/
theorem withClosures_sound (laws : Compatible header targetNames registry base environment external full supplier Γ current)
    {locals : Visible} {lexical : Locals Γ} {source : LexRaw} {i d} {term : Symbolic header targetNames i d}
    {result : Value Γ}
    (related : Related header targetNames environment Γ current locals lexical)
    (captures : ∀ entries, openings locals = some entries →
      Bindings header targetNames environment external Γ current entries lexical)
    (compiled : withClosures header targetNames registry heads base openings locals source term)
    (checked : Check lexical source = some result) :
    Realizes header targetNames environment Γ current term result := by
  rcases compiled with previous | ⟨entries, closure, opened, _, dispatch, ordinary⟩
  · exact laws.extension previous related checked
  · exact Closure.readback_sound (dispatch.interprets laws (captures entries opened) checked) ordinary

end Evaluation

end Dispatcher

end NatCubical.Glue.Sections.SignatureSymbolicClosures

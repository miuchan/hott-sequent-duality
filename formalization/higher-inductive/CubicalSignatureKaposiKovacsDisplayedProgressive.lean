import CubicalSignatureKaposiKovacsDisplayedAppend
import CubicalSignatureKaposiKovacsDisplayedTrackedOlder
import CubicalSignatureKaposiKovacsDisplayedRecursiveCodes
import CubicalSignatureKaposiKovacsDisplayedExternalSpine
import CubicalSignatureKaposiKovacsDisplayedOlderPositiveTracked
import CubicalSignatureKaposiKovacsDisplayedCodeScopes
import CubicalSignatureKaposiKovacsDisplayedMixedSpine
import CubicalSignatureKaposiKovacsDisplayedMotiveHistory

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCompilationTrace

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedTelescope
open SignatureKaposiKovacsDisplayedLocalCodes (Locals CheckedCode)
open SignatureKaposiKovacsDisplayedLocalCompiler
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsDisplayedCodeIdentityCompiler (fromCodes)
open SignatureKaposiKovacsDisplayedOlderApplication (ApplicationSource)
open SignatureKaposiKovacsDisplayedOlderPositive (Point)
open SignatureKaposiKovacsDisplayedNestedDerivedApplication (application writtenType)
open SignatureKaposiKovacsDisplayedExternalSpine (Shape apply parse parse_exact)
open SignatureKaposiKovacsDisplayedProductRecursion (fieldValue)
open SignatureKaposiKovacsDisplayedCodeScopes (Environment)
open SignatureKaposiKovacsDisplayedMotiveHistory (Entry)
open SignatureLargeFormations (Formed)
open SignatureLexicalTypeClosure (TypeForm)

universe u

variable {host : Host.{u}}

/-- Each declaration records the code and identity readers used at
its own prefix, together with the checked motive of a recognized
reflexivity method. Later fields read these through their actual
compiled suffixes. -/
inductive History : ∀ {scope : Scope.{u}} {written : RawSignature} {fields : Fields host scope written}
    {P : Context.{u}} {over : Map P scope.total}, Locals host over → Compiled fields over → Type (u+2) where
  | empty {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total} (locals : Locals host over) :
    History locals (⟨DisplayedFields.empty over, locals⟩ : Compiled (.empty scope) over)
  | extend {scope : Scope.{u}} {written : RawType} {rest : RawSignature} {formation : TypeForm scope.total}
      {checked : RawType.Derives host scope written formation} {tail : Fields host (scope.bind formation) rest}
      {P : Context.{u}} {over : Map P scope.total} {locals : Locals host over}
      (other : OtherCodes host) (identities : CodeIdentities host) (field : Step (host := host) formation over)
      (read : compileField other identities locals (Recipe.ofDerives checked) = some field)
      {next : Compiled tail (fieldErase field.family)} (suffix : History field.locals next)
      (motive : Option (Entry host over written) := none) :
    History locals (⟨DisplayedFields.extend (checked := checked) field.family next.display, next.locals⟩ :
      Compiled (.extend formation checked tail) over)

namespace History

variable {scope : Scope.{u}} {before after : RawSignature} {first : Fields host scope before}
  {P : Context.{u}} {over : Map P scope.total} {locals : Locals host over} {compiled : Compiled first over}

noncomputable def ofTrace {other : OtherCodes host} {identities : CodeIdentities host}
    (trace : Trace other identities locals compiled) : History locals compiled := by
  induction trace with
  | empty => exact .empty _
  | extend field read suffix ih => exact .extend other identities field read ih

variable (history : History locals compiled)

noncomputable def append {later : Fields host first.finish after}
    {continuation : Compiled later compiled.display.total.erase} (next : History compiled.locals continuation) :
    History locals (appendDisplay compiled.display continuation) := by
  induction history with
  | empty => exact next
  | extend other identities field read suffix motive ih => exact .extend other identities field read (ih next) motive

private abbrev Located (host : Host.{u}) (last : Scope.{u}) {P : Context.{u}} (erase : Map P last.total) :=
  (other : OtherCodes host) × (identities : CodeIdentities host) × FieldSuffix other identities last P erase

noncomputable def locate : Fin before.length → Located host first.finish compiled.display.total.erase := by
  induction history with
  | empty => exact Fin.elim0
  | @extend scope written rest type checked tail P over locals other identities field read next suffix _ ih =>
    intro index
    exact Fin.cases ⟨other, identities, ⟨⟨scope, P, over, locals, written, type, checked, field, read⟩, rest,
      tail, next.display, rfl, rfl, HEq.rfl⟩⟩ ih index

noncomputable def motiveAt (index : Fin before.length) :
    Option (Entry host (history.locate index).2.2.field.over (history.locate index).2.2.field.written) := by
  induction history with
  | empty => exact Fin.elim0 index
  | extend other identities field read suffix motive ih =>
    exact Fin.cases (motive := fun selected =>
      Option (Entry host ((History.extend other identities field read suffix motive).locate selected).2.2.field.over
        ((History.extend other identities field read suffix motive).locate selected).2.2.field.written))
      motive (fun later => ih later) index

/-- Existing motives stay at their declaration indices when a checked
suffix is appended. The heterogeneous equality records their exact
original prefix and written type. -/
theorem motiveAt_append {later : Fields host first.finish after}
    {continuation : Compiled later compiled.display.total.erase}
    (next : History compiled.locals continuation) (index : Fin before.length) :
    HEq ((history.append next).motiveAt ⟨index.val, by simp only [List.length_append]; omega⟩)
      (history.motiveAt index) := by
  induction history with
  | empty => exact Fin.elim0 index
  | extend other identities field read suffix motive ih =>
    induction index using Fin.cases with
    | zero => exact HEq.rfl
    | succ earlier => exact ih next earlier

theorem motiveAt_append_suffix {later : Fields host first.finish after}
    {continuation : Compiled later compiled.display.total.erase}
    (next : History compiled.locals continuation) (index : Fin after.length) :
    HEq ((history.append next).motiveAt ⟨index.val + before.length, by simp only [List.length_append]; omega⟩)
      (next.motiveAt index) := by
  induction history with
  | empty =>
    cases index
    exact HEq.rfl
  | extend other identities field read suffix motive ih => exact ih next

theorem locate_source (index : Fin before.length) : (history.locate index).2.2.field.written = before[index.val] := by
  induction history with
  | empty => exact Fin.elim0 index
  | extend other identities field read suffix motive ih => exact Fin.cases rfl (fun later => ih later) index

theorem locate_depth (index : Fin before.length) :
    (history.locate index).2.2.rest.length + (index.val + 1) = before.length := by
  induction history with
  | empty => exact Fin.elim0 index
  | extend other identities field read suffix motive ih =>
    exact Fin.cases rfl (fun later => congrArg Nat.succ (ih later)) index

theorem slot_depth (slot : Nat) (inRange : slot < before.length) :
    (history.locate (Trace.slotIndex slot inRange)).2.2.rest.length = slot := by
  have depth := history.locate_depth (Trace.slotIndex slot inRange)
  change (history.locate (Trace.slotIndex slot inRange)).2.2.rest.length + (before.length - (slot+1) + 1) =
    before.length at depth
  omega

noncomputable def externalCode (slot token : Nat) :
    Option (CheckedCode host compiled.display.total.erase (ApplicationSource slot token)) :=
  if inRange : slot < before.length then
    let index := Trace.slotIndex slot inRange
    let selected := (history.locate index).2.2
    match found : before[index.val] with
    | .externalProduct domain .typeUniverse =>
      let checked := selected.applyExternal ((history.locate_source index).trans found) token
      cast (congrArg (fun slot => Option (CheckedCode host compiled.display.total.erase
        (ApplicationSource slot token))) (history.slot_depth slot inRange)) checked
    | _ => none
  else none

theorem externalCode_iff_source (slot token : Nat) (inRange : slot < before.length) {domain : Nat}
    (kind : before[(Trace.slotIndex slot inRange).val] = .externalProduct domain .typeUniverse) :
    (history.externalCode slot token).isSome ↔ (RawTerm.elaborate host first.finish (ApplicationSource slot token)).isSome := by
  have depth := history.slot_depth slot inRange
  unfold externalCode
  rw [dite_eq_left inRange]
  dsimp only
  split
  · rename_i selected observed
    rw [Trace.isSome_cast (family := fun idx => CheckedCode host compiled.display.total.erase
      (ApplicationSource idx token)) depth]
    exact ((history.locate (Trace.slotIndex slot inRange)).2.2.applyExternal_iff_source
      ((history.locate_source (Trace.slotIndex slot inRange)).trans observed) token).trans (by rw [depth])
  · rename_i rejected
    exact (rejected domain kind).elim

noncomputable def nestedExternalCode (slot firstArgument nextArgument : Nat) :
    Option (CheckedCode host compiled.display.total.erase (application slot firstArgument nextArgument)) :=
  if inRange : slot < before.length then
    let index := Trace.slotIndex slot inRange
    let selected := (history.locate index).2.2
    match found : before[index.val] with
    | .externalProduct firstDomain (.externalProduct nextDomain .typeUniverse) =>
      let checked := selected.applyExternalTwice ((history.locate_source index).trans found) firstArgument nextArgument
      cast (congrArg (fun slot => Option (CheckedCode host compiled.display.total.erase
        (application slot firstArgument nextArgument))) (history.slot_depth slot inRange)) checked
    | _ => none
  else none

theorem nestedExternalCode_iff_source (slot firstArgument nextArgument : Nat) (inRange : slot < before.length)
    {firstDomain nextDomain : Nat} (kind : before[(Trace.slotIndex slot inRange).val] = writtenType firstDomain nextDomain) :
    (history.nestedExternalCode slot firstArgument nextArgument).isSome ↔
      (RawTerm.elaborate host first.finish (application slot firstArgument nextArgument)).isSome := by
  have depth := history.slot_depth slot inRange
  unfold nestedExternalCode
  rw [dite_eq_left inRange]
  dsimp only
  split
  · rename_i firstDomain nextDomain observed
    rw [Trace.isSome_cast (family := fun idx => CheckedCode host compiled.display.total.erase
      (application idx firstArgument nextArgument)) depth]
    exact ((history.locate (Trace.slotIndex slot inRange)).2.2.applyExternalTwice_iff_source
      ((history.locate_source (Trace.slotIndex slot inRange)).trans observed) firstArgument nextArgument).trans
      (by rw [depth])
  · rename_i rejected
    exact (rejected firstDomain nextDomain kind).elim

/-- Select a recorded function and run its actual accepted telescope
against the entire external application spine. -/
noncomputable def externalSpineCode (slot : Nat) (tokens : List Nat) :
    Option (CheckedCode host compiled.display.total.erase (apply (.variable slot) tokens)) :=
  if inRange : slot < before.length then
    let selected := (history.locate (Trace.slotIndex slot inRange)).2.2
    let checked := selected.applyExternalSpine tokens
    cast (congrArg (fun slot => Option (CheckedCode host compiled.display.total.erase
      (apply (.variable slot) tokens))) (history.slot_depth slot inRange)) checked
  else none

theorem externalSpineCode_iff_source (slot : Nat) (tokens : List Nat) (inRange : slot < before.length)
    (shape : let field := (history.locate (Trace.slotIndex slot inRange)).2.2.field
      Shape host field.scope field.written field.type) :
    (history.externalSpineCode slot tokens).isSome ↔
      (RawTerm.code host first.finish (apply (.variable slot) tokens)).isSome := by
  unfold externalSpineCode
  rw [dite_eq_left inRange]
  dsimp only
  rw [Trace.isSome_cast (family := fun idx => CheckedCode host compiled.display.total.erase
    (apply (.variable idx) tokens)) (history.slot_depth slot inRange)]
  exact ((history.locate (Trace.slotIndex slot inRange)).2.2.applyExternalSpine_iff_source shape tokens).trans
    (by rw [history.slot_depth slot inRange])

noncomputable def resolvedSpine (slot : Nat) : (tokens : List Nat) →
    Option (CheckedCode host compiled.display.total.erase (apply (.variable slot) tokens))
  | [token] => history.externalCode slot token
  | [first, next] => history.nestedExternalCode slot first next
  | tokens => history.externalSpineCode slot tokens

noncomputable def spineCode (source : RawTerm) : Option (CheckedCode host compiled.display.total.erase source) :=
  match found : parse source with
  | none => none
  | some (slot, tokens) =>
    cast (congrArg (fun term => Option (CheckedCode host compiled.display.total.erase term))
      (parse_exact source found)) (history.resolvedSpine slot tokens)

theorem parse_apply {head : RawTerm} {slot : Nat} {earlier : List Nat}
    (found : parse head = some (slot, earlier)) (tokens : List Nat) :
    parse (apply head tokens) = some (slot, earlier ++ tokens) := by
  induction tokens generalizing head earlier with
  | nil => simpa only [apply, List.append_nil] using found
  | cons first tail ih =>
    have extended : parse (.externalApply head first) = some (slot, earlier ++ [first]) := by
      simp only [parse, found, Option.map_some]
    simpa only [apply, List.append_assoc, List.singleton_append] using ih extended

theorem spineCode_at (slot : Nat) (tokens : List Nat) :
    history.spineCode (apply (.variable slot) tokens) = history.resolvedSpine slot tokens := by
  have parsed : parse (apply (.variable slot) tokens) = some (slot, tokens) :=
    parse_apply (earlier := []) rfl tokens
  unfold spineCode
  split
  · rename_i missing
    cases parsed.symm.trans missing
  · rename_i result observed
    have exactPairs := Option.some.inj (observed.symm.trans parsed)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj exactPairs
    rfl

def positiveSource (fn argument : Nat) : RawTerm := .positiveApply (.variable fn) (.variable argument)

/-- Both source slots select accepted fields in the same current
scope. Their retained predicate witnesses are compared by the
positive application rule. -/
noncomputable def positiveCode (fn argument : Nat) :
    Option (CheckedCode host compiled.display.total.erase (positiveSource fn argument)) :=
  if fnPresent : fn < before.length then
    if argumentPresent : argument < before.length then
      let fnIndex := Trace.slotIndex fn fnPresent
      let argumentIndex := Trace.slotIndex argument argumentPresent
      let selected := (history.locate fnIndex).2.2
      let point := (history.locate argumentIndex).2.2
      match fnRead : before[fnIndex.val], pointRead : before[argumentIndex.val] with
      | .positiveProduct domain .typeUniverse, .decode code =>
        let checked := selected.applyPositiveField point ((history.locate_source fnIndex).trans fnRead)
          ((history.locate_source argumentIndex).trans pointRead)
        have indices : positiveSource selected.rest.length point.rest.length = positiveSource fn argument :=
          (congrArg (fun index => positiveSource index point.rest.length) (history.slot_depth fn fnPresent)).trans
            (congrArg (positiveSource fn) (history.slot_depth argument argumentPresent))
        cast (congrArg (fun source => Option (CheckedCode host compiled.display.total.erase source)) indices) checked
      | _, _ => none
    else none
  else none

noncomputable def directCode : (source : RawTerm) → Option (CheckedCode host compiled.display.total.erase source)
  | .positiveApply (.variable fn) (.variable argument) => history.positiveCode fn argument
  | source => history.spineCode source

noncomputable def points : SignatureKaposiKovacsDisplayedMixedSpine.Points host compiled.display.total.erase :=
  fun slot =>
    if inRange : slot < before.length then
      let index := Trace.slotIndex slot inRange
      let selected := (history.locate index).2.2
      match found : before[index.val] with
      | .decode _ =>
        cast (congrArg (fun slot => Option (Point (host := host) compiled.display.total.erase slot))
          (history.slot_depth slot inRange))
          (selected.decodedPoint ((history.locate_source index).trans found))
      | _ => none
    else none

/-- Expose the exact decoded field selected by the point reader. -/
theorem points_at_decoded (slot : Nat) (present : slot < before.length) {source : RawTerm}
    (writtenAt : before[(Trace.slotIndex slot present).val] = .decode source) :
    history.points slot =
      cast (congrArg (fun index => Option (Point (host := host) compiled.display.total.erase index)) (history.slot_depth slot present))
        ((history.locate (Trace.slotIndex slot present)).2.2.decodedPoint
          ((history.locate_source (Trace.slotIndex slot present)).trans writtenAt)) := by
  unfold points
  rw [dite_eq_left present]
  dsimp only
  split
  · rename_i selected found
    cases RawType.decode.inj (found.symm.trans writtenAt)
    rfl
  · rename_i rejected
    exact (rejected source writtenAt).elim

theorem points_of_decodedPoint (slot : Nat) (present : slot < before.length) {source : RawTerm}
    (writtenAt : before[(Trace.slotIndex slot present).val] = .decode source)
    {reference : FieldSuffix (history.locate (Trace.slotIndex slot present)).1
      (history.locate (Trace.slotIndex slot present)).2.1 first.finish
      compiled.display.total.context compiled.display.total.erase}
    (selected : (history.locate (Trace.slotIndex slot present)).2.2 = reference)
    (kind : reference.field.written = .decode source) (depth : reference.rest.length = slot)
    {point : Point (host := host) compiled.display.total.erase reference.rest.length}
    (found : reference.decodedPoint kind = some point) :
    history.points slot = cast (congrArg
      (fun index => Option (Point (host := host) compiled.display.total.erase index)) depth) (some point) := by
  subst reference
  exact (history.points_at_decoded slot present writtenAt).trans
    (congrArg (cast (congrArg (fun index => Option (Point (host := host) compiled.display.total.erase index)) depth)) found)

noncomputable def mixedSpine (slot : Nat) (arguments : List SignatureKaposiKovacsDisplayedMixedSpine.Argument) :
    Option (CheckedCode host compiled.display.total.erase
      (SignatureKaposiKovacsDisplayedMixedSpine.apply (.variable slot) arguments)) :=
  if inRange : slot < before.length then
    let selected := (history.locate (Trace.slotIndex slot inRange)).2.2
    let checked := selected.applyMixedSpine history.points arguments
    cast (congrArg (fun index => Option (CheckedCode host compiled.display.total.erase
      (SignatureKaposiKovacsDisplayedMixedSpine.apply (.variable index) arguments)))
      (history.slot_depth slot inRange)) checked
  else none

noncomputable def mixedCode (source : RawTerm) : Option (CheckedCode host compiled.display.total.erase source) :=
  match found : SignatureKaposiKovacsDisplayedMixedSpine.parse source with
  | none => none
  | some (slot, arguments) =>
    cast (congrArg (fun term => Option (CheckedCode host compiled.display.total.erase term))
      (SignatureKaposiKovacsDisplayedMixedSpine.parse_exact source found)) (history.mixedSpine slot arguments)

noncomputable def currentCode (source : RawTerm) : Option (CheckedCode host compiled.display.total.erase source) :=
  (history.directCode source).orElse fun _ => history.mixedCode source

/-- Read the selected applications at the actual current scope, then
use the ordinary recursively read product and identity code rules.
Fallback is used at source forms outside these generated readers. -/
noncomputable def reader (fallback : OtherCodes host) : OtherCodes host :=
  let current : OtherCodes host := Trace.atScope compiled.display.total.erase history.currentCode
  SignatureKaposiKovacsDisplayedRecursiveCodes.read fun {_ _ _} environment source =>
    (current environment source).orElse fun _ => fallback environment source

theorem reader_external (fallback : OtherCodes host) (slot token : Nat)
    {code : CheckedCode host compiled.display.total.erase (ApplicationSource slot token)}
    (found : history.externalCode slot token = some code) :
    history.reader fallback compiled.locals (ApplicationSource slot token) = some code := by
  change history.reader fallback compiled.locals (.externalApply (.variable slot) token) = some code
  unfold reader SignatureKaposiKovacsDisplayedRecursiveCodes.read
  simp only [SignatureKaposiKovacsDisplayedRecursiveCodes.readWithMembers]
  rw [Trace.atScope_here]
  change ((history.spineCode (apply (.variable slot) [token])).orElse _).orElse _ = some code
  rw [history.spineCode_at slot [token]]
  change ((history.externalCode slot token).orElse _).orElse _ = some code
  rw [found]
  rfl

theorem reader_nested_external (fallback : OtherCodes host) (slot firstArgument nextArgument : Nat)
    {code : CheckedCode host compiled.display.total.erase (application slot firstArgument nextArgument)}
    (found : history.nestedExternalCode slot firstArgument nextArgument = some code) :
    history.reader fallback compiled.locals (application slot firstArgument nextArgument) = some code := by
  change history.reader fallback compiled.locals
    (.externalApply (.externalApply (.variable slot) firstArgument) nextArgument) = some code
  unfold reader SignatureKaposiKovacsDisplayedRecursiveCodes.read
  simp only [SignatureKaposiKovacsDisplayedRecursiveCodes.readWithMembers]
  rw [Trace.atScope_here]
  change ((history.spineCode (apply (.variable slot) [firstArgument, nextArgument])).orElse _).orElse _ = some code
  rw [history.spineCode_at slot [firstArgument, nextArgument]]
  change ((history.nestedExternalCode slot firstArgument nextArgument).orElse _).orElse _ = some code
  rw [found]
  rfl

private theorem end_apply (head : RawTerm) (first : Nat) (rest : List Nat) :
    ∃ fn token, apply head (first :: rest) = .externalApply fn token := by
  induction rest generalizing head first with
  | nil => exact ⟨head, first, rfl⟩
  | cons next tail ih => exact ih (.externalApply head first) next

theorem reader_external_spine (fallback : OtherCodes host) (slot : Nat) (first second third : Nat) (rest : List Nat)
    {code : CheckedCode host compiled.display.total.erase (apply (.variable slot) (first :: second :: third :: rest))}
    (found : history.externalSpineCode slot (first :: second :: third :: rest) = some code) :
    history.reader fallback compiled.locals (apply (.variable slot) (first :: second :: third :: rest)) = some code := by
  let source := apply (.variable slot) (first :: second :: third :: rest)
  let current : OtherCodes host := Trace.atScope compiled.display.total.erase history.currentCode
  have readAtExternal {term : RawTerm} (form : ∃ fn token, term = .externalApply fn token) :
      current compiled.locals term = (history.spineCode term).orElse (fun _ => history.mixedCode term) := by
    obtain ⟨fn, token, rfl⟩ := form
    exact Trace.atScope_here history.currentCode compiled.locals (.externalApply fn token)
  have lowersAtExternal {term : RawTerm} (form : ∃ fn token, term = .externalApply fn token) :
      history.reader fallback compiled.locals term =
        (current compiled.locals term).orElse (fun _ => fallback compiled.locals term) := by
    obtain ⟨fn, token, rfl⟩ := form
    rfl
  change history.reader fallback compiled.locals source = some code
  rw [lowersAtExternal (end_apply (.variable slot) first (second :: third :: rest))]
  rw [readAtExternal (end_apply (.variable slot) first (second :: third :: rest)), history.spineCode_at]
  change ((history.externalSpineCode slot (first :: second :: third :: rest)).orElse _).orElse _ = some code
  rw [found]
  rfl

theorem reader_positive (fallback : OtherCodes host) (fn argument : Nat)
    {code : CheckedCode host compiled.display.total.erase (positiveSource fn argument)}
    (found : history.positiveCode fn argument = some code) :
    history.reader fallback compiled.locals (positiveSource fn argument) = some code := by
  change history.reader fallback compiled.locals (.positiveApply (.variable fn) (.variable argument)) = some code
  unfold reader SignatureKaposiKovacsDisplayedRecursiveCodes.read
  simp only [SignatureKaposiKovacsDisplayedRecursiveCodes.readWithMembers]
  rw [Trace.atScope_here]
  change ((history.positiveCode fn argument).orElse _).orElse _ = some code
  rw [found]
  rfl

theorem reader_mixed_spine (fallback : OtherCodes host) {source : RawTerm}
    {code : CheckedCode host compiled.display.total.erase source}
    (application :
      (∃ fn n, source = .externalApply fn n) ∨ (∃ fn argument, source = .positiveApply fn argument))
    (missed : history.directCode source = none)
    (found : history.mixedCode source = some code) :
    history.reader fallback compiled.locals source = some code := by
  let current : OtherCodes host := Trace.atScope compiled.display.total.erase history.currentCode
  have terminal :
      history.reader fallback compiled.locals source =
        (current compiled.locals source).orElse fun _ => fallback compiled.locals source := by
    rcases application with ⟨fn, n, rfl⟩ | ⟨fn, argument, rfl⟩ <;> rfl
  rw [terminal]
  change (Trace.atScope compiled.display.total.erase history.currentCode compiled.locals source).orElse _ = _
  rw [Trace.atScope_here, currentCode, missed]
  change (history.mixedCode source).orElse _ = some code
  rw [found]
  rfl

/-- A recursive operand reader can extend the current code reader.
An application outside the directly resolved cases is delegated at
the same actual displayed prefix. -/
theorem reader_application_fallback (fallback : OtherCodes host) {source : RawTerm}
    (application :
      (∃ fn n, source = .externalApply fn n) ∨ (∃ fn argument, source = .positiveApply fn argument))
    (missed : history.currentCode source = none) :
    history.reader fallback compiled.locals source = fallback compiled.locals source := by
  have terminal :
      history.reader fallback compiled.locals source =
        (Trace.atScope compiled.display.total.erase history.currentCode compiled.locals source).orElse
          fun _ => fallback compiled.locals source := by
    rcases application with ⟨fn, n, rfl⟩ | ⟨fn, argument, rfl⟩ <;> rfl
  rw [terminal, Trace.atScope_here, missed]
  rfl

end History

section Driver

variable {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total} (locals : Locals host over)

structure State where
  written : RawSignature
  fields : Fields host scope written
  compiled : Compiled fields over
  accepted : History locals compiled

namespace State

def empty : State locals :=
  ⟨[], .empty scope, ⟨.empty over, locals⟩, .empty locals⟩

variable {locals} (state : State locals)

noncomputable abbrev reader (fallback : OtherCodes host) : OtherCodes host :=
  state.accepted.reader fallback

noncomputable abbrev identities (fallback : OtherCodes host) : CodeIdentities host :=
  fromCodes (state.reader fallback)

noncomputable def scopedEnvironment (fallback : OtherCodes host) : Environment host state.compiled.display.total.erase :=
  ⟨state.compiled.locals, state.reader fallback state.compiled.locals⟩

/-- A field checked with the scoped environment. It retains the native
formation and the exact generated display for that formation. -/
structure ScopedField (fallback : OtherCodes host) (written : RawType) where
  type : TypeForm state.fields.finish.total
  native : RawType.Derives host state.fields.finish written type
  family : Formed (FieldContext type state.compiled.display.total.erase)
  generated : (SignatureKaposiKovacsDisplayedCodeScopes.rules host).display (Recipe.ofDerives native)
    (state.scopedEnvironment fallback) (fieldValue type state.compiled.display.total.erase) = some family

/-- Check a raw field against the actual accepted prefix while carrying
its already computed compound code expressions under the binders
entered by the recursive type reader. -/
noncomputable def readScoped (fallback : OtherCodes host) (written : RawType) :
    Option (state.ScopedField fallback written) :=
  match checked : RawType.elaborate host state.fields.finish written with
  | none => none
  | some type =>
    let native := (RawType.elaborate_iff host).mp checked
    match generated : (SignatureKaposiKovacsDisplayedCodeScopes.rules host).display (Recipe.ofDerives native)
        (state.scopedEnvironment fallback) (fieldValue type state.compiled.display.total.erase) with
    | none => none
    | some family => some ⟨type, native, family, generated⟩

theorem readScoped_replay (fallback : OtherCodes host) {written : RawType} (field : state.ScopedField fallback written) :
    state.readScoped fallback written = some field := by
  have exactSource := (RawType.elaborate_iff host).mpr field.native
  unfold readScoped
  split
  · rename_i missing
    cases exactSource.symm.trans missing
  · rename_i type inferred
    have typeEq := Option.some.inj (inferred.symm.trans exactSource)
    subst type
    dsimp only
    split
    · rename_i missing
      cases field.generated.symm.trans missing
    · rename_i chosen exactDisplay
      have datum := Option.some.inj (exactDisplay.symm.trans field.generated)
      cases field
      cases datum
      rfl

/-- Install the field returned by the native and displayed checks,
keeping the original declaration trace. -/
noncomputable def installWith (reader : OtherCodes host) (identities : CodeIdentities host)
    {written : RawType} {type : TypeForm state.fields.finish.total}
    (source : RawType.Derives host state.fields.finish written type)
    {field : Step (host := host) type state.compiled.display.total.erase}
    (accepted : compileField reader identities state.compiled.locals (Recipe.ofDerives source) = some field)
    (motive : Option (Entry host state.compiled.display.total.erase written) := none) : State locals :=
  let fields := Fields.extend type source (.empty _)
  let display := DisplayedFields.extend (checked := source) field.family (.empty (fieldErase field.family))
  let continuation : Compiled fields state.compiled.display.total.erase := ⟨display, field.locals⟩
  let next : History state.compiled.locals continuation :=
    .extend reader identities field accepted (.empty field.locals) motive
  ⟨state.written ++ [written], appendFields state.fields fields, appendDisplay state.compiled.display continuation,
    state.accepted.append next⟩

theorem installWith_motiveAt (reader : OtherCodes host) (identities : CodeIdentities host)
    {written : RawType} {type : TypeForm state.fields.finish.total}
    (source : RawType.Derives host state.fields.finish written type)
    {field : Step (host := host) type state.compiled.display.total.erase}
    (accepted : compileField reader identities state.compiled.locals (Recipe.ofDerives source) = some field)
    (motive : Option (Entry host state.compiled.display.total.erase written)) :
    HEq ((state.installWith reader identities source accepted motive).accepted.motiveAt
      ⟨state.written.length, by simp [installWith]⟩) motive := by
  let newField := History.extend reader identities field accepted (.empty field.locals) motive
  have recovered := state.accepted.motiveAt_append_suffix newField 0
  change HEq ((state.accepted.append newField).motiveAt
    ⟨state.written.length, by simp⟩) motive
  have selected : (⟨state.written.length, by simp⟩ : Fin (state.written ++ [written]).length) =
      ⟨(0 : Fin [written].length).val + state.written.length, by simp⟩ :=
    Fin.ext (Nat.zero_add _).symm
  rw [selected]
  exact recovered

noncomputable abbrev install (fallback : OtherCodes host) {written : RawType} {type : TypeForm state.fields.finish.total}
    (source : RawType.Derives host state.fields.finish written type)
    {field : Step (host := host) type state.compiled.display.total.erase}
    (accepted : compileField (state.reader fallback) (state.identities fallback)
      state.compiled.locals (Recipe.ofDerives source) = some field) : State locals :=
  state.installWith (state.reader fallback) (state.identities fallback) source accepted

/-- Check one raw declaration with the selected displayed readers
and retain the native checker output in the original trace. -/
noncomputable def advanceUsing (reader : OtherCodes host) (identities : CodeIdentities host)
    (written : RawType) (motive : Option (Entry host state.compiled.display.total.erase written) := none) :
    Option (State locals) :=
  match checked : RawType.elaborate host state.fields.finish written with
  | none => none
  | some _ =>
    let source := (RawType.elaborate_iff host).mp checked
    match accepted : compileField reader identities state.compiled.locals (Recipe.ofDerives source) with
    | none => none
    | some _ => some (state.installWith reader identities source accepted motive)

noncomputable def advance (fallback : OtherCodes host) (written : RawType) : Option (State locals) :=
  state.advanceUsing (state.reader fallback) (state.identities fallback) written

theorem advanceUsing_replay (reader : OtherCodes host) (identities : CodeIdentities host)
    {written : RawType} {type : TypeForm state.fields.finish.total}
    (source : RawType.Derives host state.fields.finish written type)
    {field : Step (host := host) type state.compiled.display.total.erase}
    (accepted : compileField reader identities state.compiled.locals (Recipe.ofDerives source) = some field)
    (motive : Option (Entry host state.compiled.display.total.erase written) := none) :
    state.advanceUsing reader identities written motive = some (state.installWith reader identities source accepted motive) := by
  have exactSource := (RawType.elaborate_iff host).mpr source
  unfold advanceUsing
  split
  · rename_i missing
    cases exactSource.symm.trans missing
  · rename_i found exactFound
    have same := Option.some.inj (exactFound.symm.trans exactSource)
    subst found
    dsimp only
    split
    · rename_i missing
      cases accepted.symm.trans missing
    · rename_i chosen result
      have sameField := Option.some.inj (result.symm.trans accepted)
      subst chosen
      rfl

theorem advance_replay (fallback : OtherCodes host) {written : RawType} {type : TypeForm state.fields.finish.total}
    (source : RawType.Derives host state.fields.finish written type)
    {field : Step (host := host) type state.compiled.display.total.erase}
    (accepted : compileField (state.reader fallback) (state.identities fallback)
      state.compiled.locals (Recipe.ofDerives source) = some field) :
    state.advance fallback written = some (state.install fallback source accepted) :=
  state.advanceUsing_replay _ _ source accepted

theorem advanceUsing_iff (reader : OtherCodes host) (identities : CodeIdentities host) (written : RawType) :
    (state.advanceUsing reader identities written).isSome ↔
      ∃ (type : TypeForm state.fields.finish.total) (source : RawType.Derives host state.fields.finish written type),
        (compileField reader identities state.compiled.locals (Recipe.ofDerives source)).isSome := by
  constructor
  · intro accepted
    unfold advanceUsing at accepted
    split at accepted
    · cases accepted
    · rename_i type checked
      dsimp only at accepted
      split at accepted
      · cases accepted
      · rename_i field fieldRead
        exact ⟨type, (RawType.elaborate_iff host).mp checked, Option.isSome_of_eq_some fieldRead⟩
  · rintro ⟨type, source, accepted⟩
    obtain ⟨field, found⟩ := Option.isSome_iff_exists.mp accepted
    exact Option.isSome_of_eq_some (state.advanceUsing_replay reader identities source found)

theorem advance_iff (fallback : OtherCodes host) (written : RawType) :
    (state.advance fallback written).isSome ↔
      ∃ (type : TypeForm state.fields.finish.total) (source : RawType.Derives host state.fields.finish written type),
        (compileField (state.reader fallback) (state.identities fallback)
          state.compiled.locals (Recipe.ofDerives source)).isSome :=
  state.advanceUsing_iff _ _ written

/-- The actual code reading of the current prefix supplies the
predicate for the next decoded declaration. -/
theorem advanceUsing_decoded (reader : OtherCodes host) (identities : CodeIdentities host) {source : RawTerm}
    {code : CheckedCode host state.compiled.display.total.erase source}
    (found : selectCode reader state.compiled.locals source = some code) :
    (state.advanceUsing reader identities (.decode source)).isSome := by
  let checked := Recipe.decoded code.checked
  have sourceRecipe : Recipe.ofDerives checked.derives = checked :=
    eq_of_heq (Recipe.source_unique _ _)
  apply (state.advanceUsing_iff reader identities (.decode source)).mpr
  refine ⟨.decoded code.code, checked.derives, ?_⟩
  rw (config := { transparency := .default }) [sourceRecipe]
  change ((decoded reader state.compiled.locals code.checked _).map _).isSome = true
  rw [Option.isSome_map, decoded_isSome, found]
  rfl

theorem advance_decoded (fallback : OtherCodes host) {source : RawTerm}
    {code : CheckedCode host state.compiled.display.total.erase source}
    (found : selectCode (state.reader fallback) state.compiled.locals source = some code) :
    (state.advance fallback (.decode source)).isSome :=
  state.advanceUsing_decoded _ _ found

theorem advanceUsing_written (reader : OtherCodes host) (identities : CodeIdentities host) (written : RawType)
    {motive : Option (Entry host state.compiled.display.total.erase written)}
    {next : State locals} (accepted : state.advanceUsing reader identities written motive = some next) :
    next.written = state.written ++ [written] := by
  unfold advanceUsing at accepted
  split at accepted
  · cases accepted
  · dsimp only at accepted
    split at accepted
    · cases accepted
    · cases Option.some.inj accepted
      rfl

theorem advance_written (fallback : OtherCodes host) (written : RawType) {next : State locals}
    (accepted : state.advance fallback written = some next) :
    next.written = state.written ++ [written] :=
  state.advanceUsing_written _ _ written accepted

noncomputable def run (fallback : OtherCodes host) : State locals → RawSignature → Option (State locals)
  | state, [] => some state
  | state, written :: rest => (state.advance fallback written).bind (fun next => run fallback next rest)

theorem run_written (fallback : OtherCodes host) (written : RawSignature) {next : State locals}
    (accepted : run fallback state written = some next) : next.written = state.written ++ written := by
  induction written generalizing state with
  | nil =>
    cases Option.some.inj accepted
    exact (List.append_nil _).symm
  | cons first rest ih =>
    obtain ⟨selected, firstRead, suffix⟩ := Option.bind_eq_some_iff.mp accepted
    rw [ih selected suffix, state.advance_written fallback first firstRead]
    exact List.append_assoc _ _ _

theorem run_source (fallback : OtherCodes host) (written : RawSignature) {next : State locals}
    (accepted : run fallback state written = some next) :
    checkSignature host scope (state.written ++ written) = some next.fields.finish := by
  rw [← run_written state fallback written accepted]
  exact next.fields.checks

end State
end Driver
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCompilationTrace

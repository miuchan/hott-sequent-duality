import CubicalSignatureSymbolicProjectionApplications
import CubicalSignatureStructuralInheritedMethod

namespace NatCubical.Glue.Sections.SignatureSymbolicClosures

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler
open LedgerIteration
open SignatureIdentityCompiler (Context)
open SignatureLexicalTypeClosure (Value)
open SignatureCompleteSignature (Locals termAdapter)
open SignatureLexicalBoundaryLowering (HeadNames Denotes)
open SignatureIntrinsicBoundaries (Extension Local Related Realizes CompatibleWithOutput CoreOutputCoherence
  FiniteOutputCoherence FiniteOutputCoherenceWhen finiteOutputCoherenceWhen_noFinite)
open SignatureGeneratedComputations (Child NoFiniteCall)
open InfinitaryOperands (Slot)
open BoundSides (CubeSub)
open DeclarativeRaw.Named (Names)

universe m u

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m}
  {table : Table SortLabel VarLabel Token Root Label} {sorts : Names SortLabel J.Obj}
  {header : Table.Checked sorts table} {target : DemandScope.{m,m,m} J}
  {targetNames : Names VarLabel target.Variable}
  {registry : HeadResolution.Registry header.interleaved}
  {heads : HeadNames header registry} {base : Extension header targetNames registry}
  {domains : Signature.Domains header.signature} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (header.signature.profile C) Y}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget rows (domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}
  {Γ : Context.{u}} {current : target.Env Y}

set_option hygiene false in
local notation "Check" =>
  SignatureCompleteTerms.elaborateWithOutput registry environment external full supplier
    (termAdapter environment.localCompiler.identity external) output Γ

private theorem alignObservation {i d} {term : SignatureIntrinsicBoundaries.Symbolic header targetNames i d}
    {lexical : Value Γ} {expected : (Y.carrier i).At d}
    (realized : Realizes header targetNames environment Γ current term lexical)
    (denoted : Denotes header environment lexical expected) :
    DemandTerm.Eval rows current (term.code.lower C) expected := by
  obtain ⟨cube, evaluated, core, erased, operand⟩ := realized
  obtain ⟨sameCore, sameErased, sameOperand⟩ := denoted
  cases Option.some.inj (sameErased.symm.trans erased)
  have first := ((environment.host Γ).read_exact _ _).mpr operand
  have next := ((environment.host Γ).read_exact _ _).mpr sameOperand
  exact Option.some.inj (first.symm.trans next) ▸ evaluated

/-- Replay symbolic closure cuts in an allowed grammar, using the same
source edges as the native output-aware lexical checker. -/
theorem Dispatches.interpretsWithOutputOn
    (laws : CoreOutputCoherence (Γ := Γ) full output external supplier current base)
    {allows : SignatureCompleteTerms.Raw registry → Prop}
    (descendant : ∀ {parent child}, Child parent child → allows parent → allows child)
    (finite : FiniteOutputCoherenceWhen (Γ := Γ) full output external supplier allows)
    {entries : List (Option (Closure header targetNames))} {source : SignatureCompleteTerms.Raw registry}
    {closure : Closure header targetNames}
    (dispatched : Dispatches header targetNames registry heads base entries source closure)
    (allowed : allows source)
    {lexical : Locals Γ} {result : Value Γ}
    (related : Bindings header targetNames environment external Γ current entries lexical)
    (checked : Check lexical source = some result) :
    Closure.Interprets header targetNames environment external Γ current closure result := by
  induction dispatched generalizing lexical result with
  | localVar found =>
    obtain ⟨actual, read, agrees⟩ := related _ _ found
    exact Option.some.inj (read.symm.trans checked) ▸ agrees
  | letE _ _ bindingIH bodyIH =>
    simp only [SignatureCompleteTerms.elaborateWithOutput, Option.bind_eq_bind, Option.bind_eq_some_iff] at checked
    obtain ⟨bound, boundAt, bodyAt⟩ := checked
    exact bodyIH (descendant .letBody allowed)
      (related.push _ bound (fun _ same =>
        Option.some.inj same ▸ bindingIH (descendant .letValue allowed) related boundAt)) bodyAt
  | letUnrepresented _ bodyIH =>
    simp only [SignatureCompleteTerms.elaborateWithOutput, Option.bind_eq_bind, Option.bind_eq_some_iff] at checked
    obtain ⟨bound, _, bodyAt⟩ := checked
    exact bodyIH (descendant .letBody allowed) (related.push none bound (fun _ no => by cases no)) bodyAt
  | positiveApply _ _ read step fnIH argIH =>
    simp only [SignatureCompleteTerms.elaborateWithOutput, Option.bind_eq_bind, Option.bind_eq_some_iff] at checked
    obtain ⟨fn, fnRead, arg, argRead, applied⟩ := checked
    exact step.interprets (fnIH (descendant .positiveFunction allowed) related fnRead)
      (Closure.readback_sound (argIH (descendant .positiveArgument allowed) related argRead) read) applied
  | externalApply _ step fnIH =>
    rw [SignatureCompleteTerms.elaborateWithOutput] at checked
    simp only [Option.bind_eq_bind, Option.bind_assoc] at checked
    change (Check lexical _).bind (fun fn => nativeSmallApply external fn _) = some result at checked
    obtain ⟨fn, fnRead, applied⟩ := Option.bind_eq_some_iff.mp checked
    exact step.interprets (fnIH (descendant .externalFunction allowed) related fnRead) applied
  | externalLargeApply _ step fnIH =>
    simp only [SignatureCompleteTerms.elaborateWithOutput, Option.bind_eq_bind, Option.bind_eq_some_iff] at checked
    obtain ⟨fn, fnRead, applied⟩ := checked
    exact step.interprets (fnIH (descendant .externalLargeFunction allowed) related fnRead) applied
  | call selected found terms _ reads childIH =>
    rw [SignatureCompleteTerms.elaborateWithOutput, found, Option.bind_some] at checked
    obtain ⟨certificate, supplied, resultAt⟩ := Option.bind_eq_some_iff.mp checked
    let row := (certificate.row full).val
    have inputs (slot : Slot selected.val) :
        DemandTerm.Eval rows current ((terms slot).code.lower C) (rows.input row slot) := by
      obtain ⟨core, coreAt, typed⟩ := certificate.typed slot
      obtain ⟨argument, readArg, erased⟩ := Option.bind_eq_some_iff.mp coreAt
      have argumentRead := Closure.readback_sound
        (childIH slot (descendant (.callArgument selected found slot) allowed) related readArg) (reads slot)
      change argument.eraseCore = some core at erased
      exact ((certificate.row full).property slot).symm ▸ alignObservation argumentRead ⟨core, erased, typed⟩
    exact ⟨rows.output row, DemandTerm.Eval.call (records := rows) (env := current)
      (fun slot => (terms slot).code.lower C) row inputs,
      laws.constructorResult selected found lexical _ certificate supplied resultAt⟩
  | finiteCall selected found numbering terms _ reads childIH =>
    obtain ⟨row, inputs, resultAt⟩ := finite selected found numbering _ _ _ allowed checked
    have evaluated (slot : Slot selected.val) :
        DemandTerm.Eval rows current ((terms slot).code.lower C) (rows.input row slot) := by
      obtain ⟨argument, readArg, agrees⟩ := inputs slot
      exact alignObservation (Closure.readback_sound
        (childIH slot (descendant (.finiteArgument (numbering.2 ▸ numbering.1.number slot)) allowed) related readArg)
        (reads slot)) agrees
    exact ⟨rows.output row, DemandTerm.Eval.call (records := rows) (env := current)
      (fun slot => (terms slot).code.lower C) row evaluated, resultAt⟩
  | refl _ read pointIH =>
    rw [SignatureCompleteTerms.elaborateWithOutput] at checked
    obtain ⟨core, checkedChild, reflected⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨argument, readArg, erased⟩ := Option.bind_eq_some_iff.mp checkedChild
    obtain ⟨proof, reflectedCore, resultAt⟩ := Option.map_eq_some_iff.mp reflected
    obtain ⟨cube, evaluated, actual, readCore, denotes⟩ :=
      Closure.readback_sound (pointIH (descendant .reflPoint allowed) related readArg) read
    change argument.eraseCore = some core at erased
    cases Option.some.inj (readCore.symm.trans erased)
    subst result
    exact ⟨_, .restrict CubeSub.weaken evaluated, proof, rfl, laws.reflexivity core proof _ denotes reflectedCore⟩
  | ordinary read =>
    exact read.interpretsWithOutputOn laws descendant finite allowed related.visible_related checked

/-- Replay symbolic closure cuts for the unrestricted lexical checker. -/
theorem Dispatches.interpretsWithOutput
    (laws : CompatibleWithOutput (Γ := Γ) full output external supplier current base)
    {entries : List (Option (Closure header targetNames))} {source : SignatureCompleteTerms.Raw registry}
    {closure : Closure header targetNames}
    (dispatched : Dispatches header targetNames registry heads base entries source closure)
    {lexical : Locals Γ} {result : Value Γ}
    (related : Bindings header targetNames environment external Γ current entries lexical)
    (checked : Check lexical source = some result) :
    Closure.Interprets header targetNames environment external Γ current closure result :=
  dispatched.interpretsWithOutputOn laws.core (allows := fun _ => True) (fun _ _ => True.intro)
    (FiniteOutputCoherence.when full output external supplier (allows := fun _ => True) laws.finite)
    True.intro related checked

/-- A finite-free source needs only the core output laws, even when
its ordinary leaves are replayed by the intrinsic boundary compiler. -/
theorem Dispatches.interpretsWithOutputNoFinite
    (laws : CoreOutputCoherence (Γ := Γ) full output external supplier current base)
    {entries : List (Option (Closure header targetNames))} {source : SignatureCompleteTerms.Raw registry}
    {closure : Closure header targetNames}
    (dispatched : Dispatches header targetNames registry heads base entries source closure)
    (allowed : NoFiniteCall source)
    {lexical : Locals Γ} {result : Value Γ}
    (related : Bindings header targetNames environment external Γ current entries lexical)
    (checked : Check lexical source = some result) :
    Closure.Interprets header targetNames environment external Γ current closure result :=
  dispatched.interpretsWithOutputOn laws NoFiniteCall.atChild
    (finiteOutputCoherenceWhen_noFinite full output external supplier) allowed related checked

/-- The closure extension composes with base rules in the same
output-aware interpretation. Only openings actually selected by the
extension need related captures. -/
theorem withClosures_soundWithOutput
    (laws : CompatibleWithOutput (Γ := Γ) full output external supplier current base)
    {openings : Openings header targetNames} {symbolic : List (Option (Local header targetNames))}
    {lexical : Locals Γ} {source : SignatureCompleteTerms.Raw registry} {i d}
    {term : SignatureIntrinsicBoundaries.Symbolic header targetNames i d} {result : Value Γ}
    (related : Related header targetNames environment Γ current symbolic lexical)
    (captures : ∀ entries, openings symbolic = some entries →
      Bindings header targetNames environment external Γ current entries lexical)
    (compiled : withClosures header targetNames registry heads base openings symbolic source term)
    (checked : Check lexical source = some result) :
    Realizes header targetNames environment Γ current term result := by
  rcases compiled with previous | ⟨entries, closure, opened, _, dispatch, ordinary⟩
  · exact laws.extension previous related checked
  · exact Closure.readback_sound (dispatch.interpretsWithOutput laws (captures entries opened) checked) ordinary

section Captures

/-- The retained ordinary local takes precedence at its original position.
A function capture may fill an omitted position without shifting any other local. -/
noncomputable def captureStack (ordinary : List (Option (Local header targetNames)))
    (functions : Nat → Option (Closure header targetNames)) : List (Option (Closure header targetNames)) :=
  List.ofFn fun position : Fin ordinary.length =>
    match ordinary[position] with
    | some entry => some (.direct entry.2.2)
    | none => functions position.val

theorem captureStack_at {ordinary : List (Option (Local header targetNames))}
    (functions : Nat → Option (Closure header targetNames)) (index : Nat) (inside : index < ordinary.length) :
    (captureStack ordinary functions)[index]? = some
      (match ordinary[index] with
      | some entry => some (.direct entry.2.2)
      | none => functions index) := by
  simp only [captureStack, List.getElem?_ofFn, dite_eq_left inside, Fin.getElem_fin]

theorem captureStack_retained {ordinary : List (Option (Local header targetNames))}
    (functions : Nat → Option (Closure header targetNames)) (index : Nat) {entry : Local header targetNames}
    (found : ordinary[index]? = some (some entry)) :
    (captureStack ordinary functions)[index]? = some (some (.direct entry.2.2)) := by
  obtain ⟨inside, exactEntry⟩ := List.getElem?_eq_some_iff.mp found
  rw [captureStack_at functions index inside, exactEntry]

theorem captureStack_function {ordinary : List (Option (Local header targetNames))}
    (functions : Nat → Option (Closure header targetNames)) (index : Nat)
    (hole : ordinary[index]? = some none) :
    (captureStack ordinary functions)[index]? = some (functions index) := by
  obtain ⟨inside, missing⟩ := List.getElem?_eq_some_iff.mp hole
  rw [captureStack_at functions index inside, missing]

/-- A pending function is available for application while the first-order
scope remains exactly the original retained scope. -/
theorem captureStack_visible (ordinary : List (Option (Local header targetNames)))
    (functions : Nat → Option (Closure header targetNames))
    (pending : ∀ index closure, functions index = some closure → closure.readback = none) :
    visible header targetNames (captureStack ordinary functions) = ordinary := by
  apply List.ext_getElem?
  intro index
  rw [visible, List.getElem?_map]
  by_cases inside : index < ordinary.length
  · rw [captureStack_at functions index inside, List.getElem?_eq_getElem inside, Option.map_some]
    cases stored : ordinary[index] with
    | none =>
      cases chosen : functions index with
      | none => rfl
      | some closure => exact congrArg some (pending index closure chosen)
    | some entry =>
      rcases entry with ⟨i, d, term⟩
      rfl
  · simp only [captureStack, List.getElem?_ofFn, dite_eq_right inside, Option.map_none,
      List.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt inside)]

/-- Reuse the actual first-order input tuple for retained captures.
Only represented function positions require a native section interpretation. -/
theorem captureStack_bindings {ordinary : List (Option (Local header targetNames))} {lexical : Locals Γ}
    (functions : Nat → Option (Closure header targetNames))
    (related : Related header targetNames environment Γ current ordinary lexical)
    (represented : ∀ index closure, ordinary[index]? = some none → functions index = some closure →
      ∃ actual, lexical[index]? = some actual ∧
        Closure.Interprets header targetNames environment external Γ current closure actual) :
    Bindings header targetNames environment external Γ current (captureStack ordinary functions) lexical := by
  intro index closure found
  obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp found
  have bound : index < ordinary.length := by simpa only [captureStack, List.length_ofFn] using inside
  rw [captureStack_at functions index bound] at found
  cases stored : ordinary[index] with
  | none =>
    rw [stored] at found
    exact represented index closure ((List.getElem?_eq_getElem bound).trans (congrArg some stored))
      (Option.some.inj found)
  | some entry =>
    rw [stored] at found
    have exactClosure := Option.some.inj (Option.some.inj found)
    obtain ⟨actual, native, realizes⟩ := related index entry
      ((List.getElem?_eq_getElem bound).trans (congrArg some stored))
    exact ⟨actual, native, exactClosure ▸ realizes⟩

end Captures

section Projections

open SignatureSymbolicProjectionApplications

variable {sourceScope : DemandScope.{m,m,m} J} {sourceNames : Names VarLabel sourceScope.Variable}
  (assignment : Assignment header targetNames sourceScope)
  {entries : List (Option (Closure header targetNames))} {lexical : Locals Γ} {result : Value Γ}
  (laws : CompatibleWithOutput (Γ := Γ) full output external supplier current base)
  (captures : Bindings header targetNames environment external Γ current entries lexical)

include laws captures in
/-- The actual positive application of a represented diagonal section lowers
to the symbolic argument at the same grade. -/
theorem positiveProjection_realizesWithOutput {function : Nat} {written : SignatureCompleteTerms.Raw registry}
    {i d} {opened : Names VarLabel (sourceScope.bindValue i d).Variable}
    {argumentName : VarLabel} {named : opened.denotes argumentName (Sum.inl PUnit.unit)}
    {argument : SignatureIntrinsicBoundaries.Symbolic header targetNames i d}
    {operand : Closure header targetNames}
    (stored : entries[function]? = some (some
      (positiveProjection header sourceNames targetNames assignment opened argumentName named)))
    (dispatched : Dispatches header targetNames registry heads base entries written operand)
    (ordinary : operand.readback = some ⟨i, d, argument⟩)
    (checked : Check lexical (.positiveApply (.localVar function) written) = some result) :
    Realizes header targetNames environment Γ current argument result := by
  have accepted : Dispatches header targetNames registry heads base entries
      (.positiveApply (.localVar function) written)
      (positiveOutput header targetNames assignment opened argumentName named argument) :=
    .positiveApply (.localVar stored) dispatched ordinary
      (positiveProjection_steps header sourceNames targetNames assignment opened argumentName named argument)
  exact Closure.readback_sound (accepted.interpretsWithOutput laws captures checked)
    (positiveProjection_reads header targetNames assignment opened argumentName named argument)

include heads laws captures in
/-- The actual external argument is checked by the host. A represented
constant section reads its same retained captured symbol at that argument. -/
theorem externalProjection_realizesWithOutput {function token : Nat} {available : Nat → Prop}
    {slot : sourceScope.Variable} {valueName : VarLabel} {named : sourceNames.denotes valueName slot}
    (stored : entries[function]? = some (some
      (externalProjection header sourceNames targetNames assignment available slot valueName named)))
    (availableAt : available token)
    (checked : Check lexical (.externalLargeApply (.localVar function) token) = some result) :
    Realizes header targetNames environment Γ current (assignment slot) result := by
  have accepted : Dispatches header targetNames registry heads base entries
      (.externalLargeApply (.localVar function) token)
      (externalOutput header sourceNames targetNames assignment slot valueName named) :=
    .externalLargeApply (.localVar stored)
      (externalProjection_steps header sourceNames targetNames assignment available slot valueName named availableAt)
  exact Closure.readback_sound (accepted.interpretsWithOutput laws captures checked)
    (externalProjection_reads header sourceNames targetNames assignment slot valueName named)

end Projections

end NatCubical.Glue.Sections.SignatureSymbolicClosures

namespace NatCubical.Glue.Sections.SignatureOutputClosureMethods

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open LedgerIteration
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open SignatureComputationScopes (State)
open SignatureLexicalTypeClosure (Value)
open SignatureGeneratedComputations
open SignatureOutputInheritedMethodReader (Printing)
open SignatureNestedInheritedOperands (localTable lexicalTuple localTable_related structural widen)
open SignatureIntrinsicBoundaries (Local Symbolic CompatibleWithOutput Realizes)
open SignatureLexicalBoundaryLowering (HeadNames)
open SignatureOutputInferredSites (Request)
open SignatureInferredComputationAssembly (BetaSites generatedPair)
open SignatureGeneratedComputationGuards (NamesAtBeta)
open SignatureAppendedComputationGuards (variables)
open SignatureBasedJReplay (CheckedBetaWithOutput)
open SignatureCompleteTerms (Raw)
open SignatureSymbolicClosures (Closure Bindings Dispatches visible)

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq}
  (printing : Printing earlier)

set_option hygiene false in
local notation "Before" => earlier.compiled.headers
set_option hygiene false in
local notation "Registry" => printing.registry earlier

section BodyChoice

variable {scope : DemandScope.{m,m,m} J} (names : Names VarLabel scope.Variable)
  (entries : List (Option (Closure Before names))) (source : Raw Registry)

/-- A static ordinary body has a full closure derivation with exact
readback at its grade. Native profile witnesses are recovered later. -/
def SupportsBody {i : J.Obj} {d : Nat} (body : Symbolic Before names i d) : Prop :=
  ∃ closure, Dispatches Before names Registry (HeadNames.numeric Before printing.oldRoot printing.token)
    (structural printing names) entries source closure ∧ closure.readback = some ⟨i, d, body⟩

def readBody (i : J.Obj) (d : Nat) : Option {body : Symbolic Before names i d // SupportsBody printing names entries source body} := by
  classical
  exact if available : ∃ body : Symbolic Before names i d, SupportsBody printing names entries source body then
    some ⟨Classical.choose available, Classical.choose_spec available⟩
  else none

end BodyChoice

variable {Y X : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((Before).signature.profile C) Y}
  {domains : Signature.Domains (Before).signature}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget rows (domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier Registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}
  {state : State.{u} Value} {point motive method : Raw Registry} {value : Value state.context}

set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter environment.localCompiler.identity external

variable (beta : CheckedBetaWithOutput Registry environment external full supplier Adapter output
    state.locals point motive method value)
  {request : Request sorts X VarLabel state (.computation beta)} (checked : request.Checked)
  {Index : Type m} (sites : Index → Site.{m,u} (VarLabel := VarLabel) sorts Registry)
  (position : BetaSites sites) (atSite : sites position.val = checked.site)

set_option hygiene false in
local notation "Expanded" => withCompanions sites
set_option hygiene false in
local notation "Pair" => generatedPair sites position
set_option hygiene false in
local notation "Fresh" => Allocated.checked (Token := Token) Expanded
set_option hygiene false in
local notation "Joined" => Allocated.appendedHeader (Token := Token) Expanded Before

variable (spelling : NamesAtBeta (Token := Token) Expanded Pair)

set_option hygiene false in
local notation "Variables" => variables earlier Expanded Pair spelling
set_option hygiene false in
local notation "Heads" => HeadNames.numeric Before printing.oldRoot printing.token
set_option hygiene false in
local notation "Rules" => structural printing Variables

variable (entries : List (Option (Closure Before Variables)))

include atSite in
theorem actual_source : (Pair).method = method :=
  SignatureStructuralInheritedMethod.actual_source printing beta checked sites position atSite

/-- The closure compiler settles a whole method at the actual β output grade.
A pending function, or an ordinary result at a different grade, is insufficient. -/
structure Supported (source : Raw Registry) where
  closure : Closure Before Variables
  dispatch : Dispatches Before Variables Registry Heads Rules entries source closure
  body : Symbolic Before Variables (Pair).sort (Pair).degree
  readback : closure.readback = some ⟨(Pair).sort, (Pair).degree, body⟩

/-- Select a complete ordinary body at the required grade, then
recover its checked derivation at the actual native site. -/
def read : Option (Supported printing sites position spelling entries method) := by
  refine (readBody printing Variables entries method (Pair).sort (Pair).degree).map ?_
  intro chosen
  exact ⟨Classical.choose chosen.property, (Classical.choose_spec chosen.property).1,
    chosen.val, (Classical.choose_spec chosen.property).2⟩

theorem read_iff :
    (read (method := method) printing sites position spelling entries).isSome ↔
      Nonempty (Supported printing sites position spelling entries method) := by
  classical
  constructor
  · intro found
    exact ⟨(read printing sites position spelling entries).get found⟩
  · rintro ⟨witness⟩
    unfold read readBody
    have present : ∃ body, SupportsBody printing Variables entries method body :=
      ⟨witness.body, witness.closure, witness.dispatch, witness.readback⟩
    rw [dite_eq_left present]
    rfl

variable (accepted : Supported printing sites position spelling entries method)

def Supported.symbolic : Symbolic Joined Variables (Pair).sort (Pair).degree :=
  widen Fresh accepted.body

/-- The emitted raw guard is the widening of the very body selected
by the static closure check. -/
theorem read_terms :
    (read (method := method) printing sites position spelling entries).map (fun accepted => accepted.symbolic.term) =
      (readBody printing Variables entries method (Pair).sort (Pair).degree).map (fun chosen => (widen Fresh chosen.val).term) := by
  unfold read
  rw [Option.map_map]
  rfl

section Native

variable (provides : request.ProvidesInputs)

set_option hygiene false in
local notation "Valuation" => lexicalTuple printing checked sites position atSite provides
set_option hygiene false in
local notation "NativeValue" => SignatureStructuralInheritedMethod.nativeValue printing beta

/-- Evaluation of the whole closure observes the actual accepted β method
from the same output-aware checker used to form the pair. -/
theorem native_realizes
    (captures : Bindings Before Variables environment external state.context Valuation entries state.locals)
    (laws : CompatibleWithOutput (Γ := state.context) full output external supplier Valuation Rules) :
    Realizes Before Variables environment state.context Valuation accepted.body NativeValue :=
  Closure.readback_sound (accepted.dispatch.interpretsWithOutput laws captures
    (SignatureStructuralInheritedMethod.native_reads printing beta)) accepted.readback

theorem evaluates_iff
    (captures : Bindings Before Variables environment external state.context Valuation entries state.locals)
    (laws : CompatibleWithOutput (Γ := state.context) full output external supplier Valuation Rules)
    (cube : (Y.carrier (Pair).sort).At (Pair).degree) :
    DemandTerm.Eval rows Valuation (accepted.body.code.lower C) cube ↔
      (environment.host state.context).operand beta.inputs.methodValue cube := by
  obtain ⟨computed, evaluates, core, erased, observed⟩ :=
    native_realizes printing beta checked sites position atSite spelling entries accepted provides captures laws
  have coreExact := Option.some.inj (erased.symm.trans (SignatureStructuralInheritedMethod.native_erases printing beta))
  subst core
  constructor
  · intro found
    exact (TargetEvaluation.unique _ _ full.functional _ evaluates found) ▸ observed
  · intro found
    have selected := ((environment.host state.context).read_exact _ _).mpr observed
    have requested := ((environment.host state.context).read_exact _ _).mpr found
    exact Option.some.inj (selected.symm.trans requested) ▸ evaluates

/-- Additional local sections occupy only omitted lexical positions.
Their pending closures have no first-order readback until applied. -/
structure FunctionCaptures where
  functions : Nat → Option (Closure Before Variables)
  pending : ∀ index closure, functions index = some closure → closure.readback = none
  represented : ∀ index closure,
    (localTable printing checked sites position atSite spelling)[index]? = some none →
    functions index = some closure →
    ∃ actual, state.locals[index]? = some actual ∧
      Closure.Interprets Before Variables environment external state.context Valuation closure actual

variable (functions : FunctionCaptures printing beta checked sites position atSite spelling provides)

/-- Generate the exact closure stack from the ordinary trace and the
interpreted local sections, leaving every lexical index intact. -/
def capturedEntries : List (Option (Closure Before Variables)) :=
  SignatureSymbolicClosures.captureStack (localTable printing checked sites position atSite spelling) functions.functions

set_option hygiene false in
local notation "Entries" => capturedEntries printing beta checked sites position atSite spelling provides functions

theorem capturedEntries_visible :
    visible Before Variables Entries =
      localTable printing checked sites position atSite spelling :=
  SignatureSymbolicClosures.captureStack_visible _ _ functions.pending

theorem capturedEntries_bindings :
    Bindings Before Variables environment external state.context Valuation Entries state.locals :=
  SignatureSymbolicClosures.captureStack_bindings functions.functions
    (localTable_related printing checked sites position atSite spelling provides) functions.represented

theorem evaluated_captured_iff
    (methodRead : Supported printing sites position spelling Entries method)
    (laws : CompatibleWithOutput (Γ := state.context) full output external supplier Valuation Rules)
    (cube : (Y.carrier (Pair).sort).At (Pair).degree) :
    DemandTerm.Eval rows Valuation (methodRead.body.code.lower C) cube ↔
      (environment.host state.context).operand beta.inputs.methodValue cube :=
  evaluates_iff printing beta checked sites position atSite spelling Entries methodRead provides
    (capturedEntries_bindings printing beta checked sites position atSite spelling provides functions) laws cube

end Native

section Guards

variable (added : Additions (J := J) earlier.table (Allocated.table (Token := Token) Expanded))
  (domainRead : NewRead Before Fresh added sortEq Assembly.classical)
  (caller : Signature.Context (Joined).signature
    ((Joined).signature.head (Allocated.appendedOp Expanded Before (Pair).beta)).inputs)

/-- The appended guard checks precisely the inherited requirements of
the symbolic term produced by the closure compiler. -/
theorem symbolic_licensed_iff :
    (accepted.symbolic).code.Licensed
      (AdaptiveSequential.scopedAppend earlier Fresh added domainRead).scope.domains C (AdaptiveGuards.Writer caller) ↔
      SignatureNestedInheritedGuardLicensing.Requirements earlier Fresh caller accepted.body.code :=
  SignatureNestedInheritedGuardLicensing.widen_licensed_iff earlier Fresh added domainRead caller accepted.body

end Guards

section Occurrence

variable {source : Occurrence Registry}
  (reading : ReadingWithOutput environment external full supplier Adapter output state.locals source)
  {inference : Request sorts X VarLabel state reading}
  (inferred : inference.Checked) (siteAt : sites position.val = inferred.site)
  (tuple : inference.ProvidesInputs)

/-- Choose the typed captures only at an actual checked β occurrence. -/
abbrev CapturesAt : Type (m + 1) := by
  cases reading with
  | elimination => exact PUnit
  | computation beta => exact FunctionCaptures printing beta inferred sites position siteAt spelling tuple

/-- The first-order trace is always available to the located reader.
A represented function table may fill its omitted lexical positions. -/
def entriesAt (captures : Option (CapturesAt printing sites position spelling reading inferred siteAt tuple)) :
    List (Option (Closure Before Variables)) := by
  cases reading with
  | elimination => exact []
  | computation beta =>
    exact match captures with
    | none => SignatureSymbolicClosures.captureStack (localTable printing inferred sites position siteAt spelling) (fun _ => none)
    | some functions => capturedEntries printing beta inferred sites position siteAt spelling tuple functions

variable (captures : CapturesAt printing sites position spelling reading inferred siteAt tuple)

/-- An accepted occurrence keeps its actual settled closure body. -/
abbrev ReadAt : Type (m + 1) := by
  cases reading with
  | elimination => exact PEmpty
  | @computation point motive written result beta =>
    exact Supported printing sites position spelling
      (capturedEntries printing beta inferred sites position siteAt spelling tuple captures) written

/-- Dispatch from the actual native β witness and infer its exact
written method. Eliminations do not produce upper β guards. -/
def readAt : Option (ReadAt printing sites position spelling reading inferred siteAt tuple captures) := by
  cases reading with
  | elimination => exact none
  | computation beta =>
    exact read printing sites position spelling
      (capturedEntries printing beta inferred sites position siteAt spelling tuple captures)

def ReadAt.symbolic (accepted : ReadAt printing sites position spelling reading inferred siteAt tuple captures) :
    Symbolic Joined Variables (Pair).sort (Pair).degree := by
  cases reading with
  | elimination => exact PEmpty.elim accepted
  | computation => exact Supported.symbolic _ _ _ _ _ accepted

end Occurrence

end
end NatCubical.Glue.Sections.SignatureOutputClosureMethods

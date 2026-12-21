import CubicalSignatureGeneratedReflexiveCompanions
import CubicalSignatureAdaptiveSourceSemantics

namespace NatCubical.Glue.Sections.SignatureGeneratedComputationGuards

open PrincipalMatching PrincipalMatching.DecodedConstructors
open PrincipalMatching.DecodedConstructors.ProfileCompiler
open Independent.AppendConstruction.AdaptiveSequential
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction
open SignatureGeneratedComputations
open SignatureGeneratedReflexiveCompanions (companionSite companionSite_degree)
open DeclarativeRaw.Named (Names)
open BoundSides (CubeSub)

universe m u v

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  {registry : HeadResolution.Registry signature}
  {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj}
  (sites : Index → Site.{m,u} (VarLabel := VarLabel) sorts registry)

set_option hygiene false in
local notation "TableOf" => Allocated.table (Token := Token) sites

set_option hygiene false in
local notation "Headers" => Allocated.checked (Token := Token) sites

/-- Both operations are at actual allocated addresses. The lower
operation is forced to be the companion of the original beta site. -/
structure Pairing where
  beta : Index
  companion : Index
  point : SignatureCompleteTerms.Raw registry
  motive : SignatureCompleteTerms.Raw registry
  method : SignatureCompleteTerms.Raw registry
  source : (sites beta).source = .jBeta point motive method
  companionExact : companionSite (sites beta) source = sites companion

namespace Pairing

variable {sites} (pair : Pairing sites)

abbrev sort := (sites pair.beta).resultSort
abbrev degree := (sites pair.beta).parameter.1

theorem beta_degree : (sites pair.beta).degree = pair.degree + 1 := by
  change (sites pair.beta).source.degree pair.degree = _
  rw [pair.source]
  rfl

theorem companion_degree : (sites pair.companion).degree = pair.degree := by
  rw [← pair.companionExact, companionSite_degree, pair.beta_degree, Nat.add_sub_cancel]

theorem companion_sort : (sites pair.companion).resultSort = pair.sort :=
  (congrArg Site.resultSort pair.companionExact).symm

theorem companion_inputs : (sites pair.companion).parameters.inputs = (sites pair.beta).parameters.inputs :=
  (congrArg (fun site => site.parameters.inputs) pair.companionExact).symm

theorem inputEq :
    ((Headers).signature.head (Allocated.op sites pair.companion)).inputs =
      ((Headers).signature.head (Allocated.op sites pair.beta)).inputs := by
  rw [Allocated.head_exact, Allocated.head_exact]
  exact pair.companion_inputs

theorem outputSort :
    ((Headers).signature.head (Allocated.op sites pair.companion)).sort = pair.sort :=
  (congrArg Head.sort (Allocated.head_exact sites pair.companion)).trans pair.companion_sort

theorem outputCube :
    ((Headers).signature.head (Allocated.op sites pair.companion)).cube = pair.degree :=
  (congrArg Head.cube (Allocated.head_exact sites pair.companion)).trans pair.companion_degree

end Pairing

variable (pair : Pairing sites)

/-- A name for each written parameter, at its actual raw address. No
assumption about enumeration or decidable equality of the slots is used. -/
structure NamesAtBeta where
  names : Names VarLabel ((TableOf).rawLayout (Allocated.rawOp sites pair.beta)).Slot
  token : ∀ slot, {token : VarLabel // names.denotes token slot}

variable (naming : NamesAtBeta (Token := Token) sites pair)

set_option hygiene false in
local notation "Beta" => Allocated.op (Token := Token) sites pair.beta

set_option hygiene false in
local notation "Lower" => Allocated.op (Token := Token) sites pair.companion

set_option hygiene false in
local notation "BetaName" => Allocated.name (Token := Token) pair.beta

set_option hygiene false in
local notation "LowerName" => Allocated.name (Token := Token) pair.companion

private theorem raw_unique {name : Table.HeadName (RootLabel := Index) (Token := Token)}
    (a b : (TableOf).RawReference name) : a = b :=
  Subtype.ext (Option.some.inj (a.property.symm.trans b.property))

private theorem typed_unique {name : Table.HeadName (RootLabel := Index) (Token := Token)}
    (a b : (Headers).names.Reference name) : a = b :=
  Subtype.ext (Option.some.inj ((((Headers).names.exact name _).mpr a.property).symm.trans
    (((Headers).names.exact name _).mpr b.property)))

/-- Keep the full raw scope of the beta branch. The spelling family is
transported along the actual reference returned by the table reader. -/
def namesFor (ref : (TableOf).RawReference (BetaName)) :
    Names VarLabel ((TableOf).rawLayout ref.val).Slot :=
  raw_unique sites (Allocated.rawReference sites pair.beta) ref ▸ naming.names

/-- The scope used by the generated law is the actual typed scope of
the beta operation. -/
noncomputable def variables : Names VarLabel ((Headers).signature.head (Beta)).inputs.scope.Variable :=
  ((Headers).inputFit (Beta)).bindings (namesFor sites pair naming
    ((Headers).rawReference (Allocated.reference sites pair.beta)))

/-- Forward a typed companion parameter to the corresponding original
beta parameter. The equality comes from copying the written input
telescope, independently of the result's degree. -/
def forwarded (slot : ((Headers).signature.head (Lower)).inputs.scope.Variable) :
    ((Headers).signature.head (Beta)).inputs.scope.Variable :=
  (Pairing.inputEq (Token := Token) pair) ▸ slot

private def rawSpelling (ref : (TableOf).RawReference (BetaName)) (slot : ((TableOf).rawLayout ref.val).Slot) :
    {token : VarLabel // (namesFor sites pair naming ref).denotes token slot} := by
  have same := raw_unique sites ref (Allocated.rawReference sites pair.beta)
  subst ref
  exact naming.token slot

/-- The printed name is indexed by the actual typed beta slot. -/
noncomputable def spelling (slot : ((Headers).signature.head (Beta)).inputs.scope.Variable) :
    {token : VarLabel // (variables sites pair naming).denotes token slot} :=
  rawSpelling sites pair naming ((Headers).rawReference (Allocated.reference sites pair.beta))
    (((Headers).inputFit (Beta)).decode slot)

noncomputable def lowerToken (ref : (TableOf).RawReference (LowerName))
    (slot : ((TableOf).rawLayout ref.val).Slot) : VarLabel :=
  let selected := (Headers).rawReference (Allocated.reference sites pair.companion)
  let actual : ((TableOf).rawLayout selected.val).Slot := raw_unique sites ref selected ▸ slot
  (spelling sites pair naming (forwarded sites pair (((Headers).inputFit (Lower)).encode actual))).val

/-- The generated lower boundary is the companion applied to all the
original dependent arguments, in their actual declared slots. -/
noncomputable def lowerTerm : Independent.Term (J := J) (TableOf) :=
  .call (LowerName) (fun ref slot => .var (lowerToken sites pair naming ref slot))

private def copyCode (sig : Signature J) {first next : Arity J}
    (arity : first = next) (slot : first.scope.Variable) :
    Signature.Code sig next.scope (first.scope.sort slot) (first.scope.cube slot) := by
  subst next
  exact .var slot

private theorem copy_reads {sig : Signature J} {label : Type m} {headNames : Names label sig.Operation}
    {first next : Arity J} (arity : first = next) (slot : first.scope.Variable)
    (names : Names VarLabel next.scope.Variable) (token : VarLabel)
    (named : names.denotes token (arity ▸ slot)) :
    DeclarativeRaw.Named.Reads (heads := headNames) names (.var token) (copyCode sig arity slot) := by
  subst next
  exact .var token slot named

theorem lower_token_exact (slot : ((Headers).signature.head (Lower)).inputs.scope.Variable) :
    let ref := Allocated.reference (Token := Token) sites pair.companion
    lowerToken sites pair naming ((Headers).rawReference ref) (((Headers).inputFit (Lower)).decode slot) =
      (spelling sites pair naming (forwarded sites pair slot)).val := by
  change (spelling sites pair naming (forwarded sites pair (((Headers).inputFit (Lower)).encode
    (((Headers).inputFit (Lower)).decode slot)))).val = _
  rw [Layout.Fits.encode_decode]

private theorem forwarded_reads (slot : ((Headers).signature.head (Lower)).inputs.scope.Variable) :
    DeclarativeRaw.Named.Reads (heads := (Headers).names) (variables sites pair naming)
      (.var (spelling sites pair naming (forwarded sites pair slot)).val)
      (copyCode (Headers).signature (Pairing.inputEq (Token := Token) pair) slot) :=
  copy_reads _ _ _ _ (spelling sites pair naming (forwarded sites pair slot)).property

/-- The exact typed body emitted for the lower boundary, before
transporting the companion's result profile to the observation profile. -/
noncomputable def lowerCode :
    Signature.Code (Headers).signature ((Headers).signature.head (Beta)).inputs.scope
      ((Headers).signature.head (Lower)).sort ((Headers).signature.head (Lower)).cube :=
  .apply (Lower) (copyCode (Headers).signature (Pairing.inputEq (Token := Token) pair))

theorem lowerTerm_reads :
    DeclarativeRaw.Named.Reads (variables sites pair naming)
      ((lowerTerm sites pair naming).lower (Headers)) (lowerCode sites pair) := by
  apply DeclarativeRaw.Named.Reads.call (Allocated.reference sites pair.companion)
  intro slot
  change DeclarativeRaw.Named.Reads (variables sites pair naming)
    (.var (lowerToken sites pair naming _ _)) (copyCode (Headers).signature (Pairing.inputEq (Token := Token) pair) slot)
  exact (lower_token_exact sites pair naming slot).symm ▸ forwarded_reads sites pair naming slot

/-- The lower indexed equation is generated from the beta site and
its certified companion address. The observation is the actual false face. -/
noncomputable def lowerEquation : Independent.Equation (TableOf) pair.sort pair.degree where
  subject := BetaName
  observe := ⟨pair.sort, (sites pair.beta).degree, J.id pair.sort,
    pair.beta_degree.symm ▸ (CubeSub.close false : CubeSub (pair.degree+1) pair.degree)⟩
  names := namesFor sites pair naming
  rhs _ := lowerTerm sites pair naming

section Forwarding

variable {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J} {Y : Diagram.{m,m,m} J}

/-- The companion receives the original valuation transported along
the equality of its whole dependent input arity. -/
def forwardedInputs (input : ((Headers).signature.head (Beta)).inputs.scope.Env Y) :
    ((Headers).signature.head (Lower)).inputs.scope.Env Y :=
  (pair.inputEq (Token := Token)).symm ▸ input

private theorem copy_evaluates {sig : Signature J}
    (rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (sig.profile C) Y)
    {first next : Arity J} (arity : first = next) (env : next.scope.Env Y) (slot : first.scope.Variable)
    (actual : (Y.carrier (first.scope.sort slot)).At (first.scope.cube slot)) :
    DemandTerm.Eval rows env ((copyCode sig arity slot).lower C) actual ↔
      actual = (show first.scope.Env Y from arity.symm ▸ env) slot := by
  subst next
  exact ⟨fun read => (LedgerIteration.TargetEvaluation.inspect rows env read).symm,
    fun equal => equal.symm ▸ .var slot⟩

/-- A lower body evaluates exactly to a companion row on the original
tuple. Every retained slot is tested, without finite enumeration. -/
theorem lowerCode_evaluates_iff
    (rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((Headers).signature.profile C) Y)
    (input : ((Headers).signature.head (Beta)).inputs.scope.Env Y)
    (value : (Y.carrier ((Headers).signature.head (Lower)).sort).At ((Headers).signature.head (Lower)).cube) :
    DemandTerm.Eval rows input ((lowerCode sites pair).lower C) value ↔
      ∃ row : rows.Row (Lower),
        (∀ slot, rows.input row slot = forwardedInputs sites pair input slot) ∧ rows.output row = value := by
  let parameters := copyCode (Headers).signature (pair.inputEq (Token := Token))
  have exactParameter (slot : ((Headers).signature.head (Lower)).inputs.scope.Variable) (row : rows.Row (Lower)) :
      DemandTerm.Eval rows input ((parameters slot).lower C) (rows.input row slot) ↔
        rows.input row slot = forwardedInputs sites pair input slot :=
    copy_evaluates rows (pair.inputEq (Token := Token)) input slot (rows.input row slot)
  constructor
  · intro evaluated
    obtain ⟨row, operands, result⟩ := LedgerIteration.TargetEvaluation.inspect rows input evaluated
    exact ⟨row, fun slot => (exactParameter slot row).mp (operands slot), result⟩
  · rintro ⟨row, operands, result⟩
    exact result ▸ DemandTerm.Eval.call (records := rows) (env := input)
      (fun slot => (parameters slot).lower C) row (fun slot => (exactParameter slot row).mpr (operands slot))

end Forwarding

section Named

private def betaObservation (law : Independent.Equation (J := J) (TableOf) pair.sort pair.degree)
    (sort : law.observe.origin = pair.sort) (cube : law.observe.degree = (sites pair.beta).degree) :
    law.observe.Checked ((Headers).signature.head (Beta)).sort ((Headers).signature.head (Beta)).cube :=
  ⟨sort.trans (congrArg Head.sort (Allocated.head_exact sites pair.beta)).symm,
    cube.trans (Allocated.rank sites pair.beta)⟩

private noncomputable def checkedObservation :
    (lowerEquation sites pair naming).observe.Checked ((Headers).signature.head (Beta)).sort
      ((Headers).signature.head (Beta)).cube :=
  betaObservation sites pair (lowerEquation sites pair naming) rfl rfl

noncomputable def namedLower : DeclarativeRaw.Named.Equation VarLabel (Headers).names pair.sort pair.degree where
  subject := BetaName
  face ref :=
    congrArg (fun op => ((Headers).signature.head op).cube)
      (congrArg Subtype.val (typed_unique sites (Allocated.reference sites pair.beta) ref)) ▸
      (checkedObservation sites pair naming).restrict
  arrow ref :=
    congrArg (fun op => ((Headers).signature.head op).sort)
      (congrArg Subtype.val (typed_unique sites (Allocated.reference sites pair.beta) ref)) ▸
      (checkedObservation sites pair naming).project
  names ref := ((Headers).inputFit ref.val).bindings
    (namesFor sites pair naming ((Headers).rawReference ref))
  rhs _ := (lowerTerm sites pair naming).lower (Headers)

set_option backward.isDefEq.respectTransparency false in
theorem lowerEquation_exact (sortEq : DecidableEq J.Obj) :
    (lowerEquation sites pair naming).lower (Headers) sortEq = some (namedLower sites pair naming) := by
  unfold Independent.Equation.lower
  have selected : (Headers).names.read (lowerEquation sites pair naming).subject =
      some (Allocated.reference sites pair.beta) := (Headers).names.read_exact (Allocated.reference sites pair.beta)
  rw [selected]
  change ((lowerEquation sites pair naming).observe.check sortEq _ _).map _ = _
  have observed : (lowerEquation sites pair naming).observe.check sortEq
      ((Headers).signature.head (Allocated.reference sites pair.beta).val).sort
      ((Headers).signature.head (Allocated.reference sites pair.beta).val).cube =
        some (checkedObservation sites pair naming) :=
    Independent.Observation.check_replay _ sortEq (checkedObservation sites pair naming)
  rw [observed]
  rfl

/-- The named checker certificate is generated from the same exact
constructor application that the written equation contains. -/
noncomputable def checkedLower : (namedLower sites pair naming).Checked :=
  ⟨Allocated.reference sites pair.beta,
    (show DeclarativeRaw.Named.Checked (variables sites pair naming)
        ((lowerTerm sites pair naming).lower (Headers))
        ((Headers).signature.head (Lower)).sort ((Headers).signature.head (Lower)).cube
      from ⟨lowerCode sites pair, lowerTerm_reads sites pair naming⟩).cast
      (pair.outputSort (Token := Token)) (pair.outputCube (Token := Token))⟩

noncomputable def typedLower : Signature.Equation (Headers).signature pair.sort pair.degree :=
  Independent.HeaderInclusion.indexObservation (checkedLower sites pair naming)

end Named

section UpperFace

open SignatureIntrinsicBoundaries (Symbolic Local Extension ScopeBindings Checked Compiles)
open SignatureLexicalBoundaryLowering (HeadNames)

open SignatureNestedInfinitary (Resolved)
open InfinitaryOperands (Slot)

variable {other : InterleavedSignature J} {targetRegistry : HeadResolution.Registry other}

/-- Actual source and target lookups select a branch with the same
typed result and the same dependent input profile. -/
structure BranchAlignment (registry : HeadResolution.Registry signature)
    (targetRegistry : HeadResolution.Registry other)
    (firstHead : Nat) (firstLabels : List Nat) (nextHead : Nat) (nextLabels : List Nat) where
  first : Resolved registry firstHead firstLabels
  firstRead : registry.check firstHead firstLabels = some first
  next : Resolved targetRegistry nextHead nextLabels
  nextRead : targetRegistry.check nextHead nextLabels = some next
  profile : signature.lower.head first.val = other.lower.head next.val

namespace BranchAlignment

variable {firstHead firstLabels nextHead nextLabels}
  (branch : BranchAlignment registry targetRegistry firstHead firstLabels nextHead nextLabels)

abbrev inputs := congrArg Head.inputs branch.profile

/-- Addresses are transported along the checked retained input
profile, including their sort and cube. -/
def slot (written : Slot branch.first.val) : Slot branch.next.val :=
  Eq.ndrec (motive := fun arity : Arity J => arity.scope.Variable) written branch.inputs

def unSlot (written : Slot branch.next.val) : Slot branch.first.val :=
  Eq.ndrec (motive := fun arity : Arity J => arity.scope.Variable) written branch.inputs.symm

private theorem input_inverse {first next : Arity J} (same : first = next) (a : first.scope.Variable) :
    (same.symm ▸ (same ▸ a : next.scope.Variable) : first.scope.Variable) = a := by
  subst next
  rfl

theorem unSlot_slot (written : Slot branch.first.val) :
    branch.unSlot (branch.slot written) = written :=
  input_inverse branch.inputs written

theorem slot_unSlot (written : Slot branch.next.val) :
    branch.slot (branch.unSlot written) = written :=
  input_inverse branch.inputs.symm written

private theorem input_sort {first next : Arity J} (same : first = next) (a : first.scope.Variable) :
    next.scope.sort (same ▸ a) = first.scope.sort a := by
  subst next
  rfl

private theorem input_cube {first next : Arity J} (same : first = next) (a : first.scope.Variable) :
    next.scope.cube (same ▸ a) = first.scope.cube a := by
  subst next
  rfl

theorem slot_sort (written : Slot branch.first.val) :
    (other.lower.head branch.next.val).inputs.scope.sort (branch.slot written) =
      (signature.lower.head branch.first.val).inputs.scope.sort written :=
  input_sort branch.inputs written

theorem slot_cube (written : Slot branch.first.val) :
    (other.lower.head branch.next.val).inputs.scope.cube (branch.slot written) =
      (signature.lower.head branch.first.val).inputs.scope.cube written :=
  input_cube branch.inputs written

/-- Both finite parameter layouts are the actual retained address
families; a position may be printed differently on the target. -/
structure Finite (firstCount nextCount : Nat) where
  first : ConstructorOperands.Layout (Slot branch.first.val)
  firstSize : first.size = firstCount
  next : ConstructorOperands.Layout (Slot branch.next.val)
  nextSize : next.size = nextCount

namespace Finite

variable {branch} {firstCount nextCount : Nat} (finite : branch.Finite firstCount nextCount)

def firstSlot (position : Fin firstCount) : Slot branch.first.val :=
  finite.first.slot (Fin.cast finite.firstSize.symm position)

def nextSlot (position : Fin nextCount) : Slot branch.next.val :=
  finite.next.slot (Fin.cast finite.nextSize.symm position)

def firstIndex (slot : Slot branch.first.val) : Fin firstCount :=
  Fin.cast finite.firstSize (finite.first.number slot)

def nextIndex (slot : Slot branch.next.val) : Fin nextCount :=
  Fin.cast finite.nextSize (finite.next.number slot)

private theorem cast_ident {n : Nat} (same : n = n) (position : Fin n) : Fin.cast same position = position := rfl

theorem firstSlot_firstIndex (slot : Slot branch.first.val) :
    finite.firstSlot (finite.firstIndex slot) = slot := by
  simp only [firstSlot, firstIndex, Fin.cast_cast, cast_ident, finite.first.slot_number]

theorem nextSlot_nextIndex (slot : Slot branch.next.val) :
    finite.nextSlot (finite.nextIndex slot) = slot := by
  simp only [nextSlot, nextIndex, Fin.cast_cast, cast_ident, finite.next.slot_number]

theorem firstIndex_firstSlot (position : Fin firstCount) :
    finite.firstIndex (finite.firstSlot position) = position := by
  simp only [firstSlot, firstIndex, Fin.cast_cast, cast_ident, finite.first.number_slot]

theorem nextIndex_nextSlot (position : Fin nextCount) :
    finite.nextIndex (finite.nextSlot position) = position := by
  simp only [nextSlot, nextIndex, Fin.cast_cast, cast_ident, finite.next.number_slot]

def forward (position : Fin firstCount) : Fin nextCount :=
  finite.nextIndex (branch.slot (finite.firstSlot position))

def backward (position : Fin nextCount) : Fin firstCount :=
  finite.firstIndex (branch.unSlot (finite.nextSlot position))

theorem backward_forward (position : Fin firstCount) : finite.backward (finite.forward position) = position := by
  simp only [backward, forward, nextSlot_nextIndex, BranchAlignment.unSlot_slot, firstIndex_firstSlot]

theorem forward_backward (position : Fin nextCount) : finite.forward (finite.backward position) = position := by
  simp only [backward, forward, firstSlot_firstIndex, BranchAlignment.slot_unSlot, nextIndex_nextSlot]

/-- Reorder the written finite argument table by the actual
address map. No argument is read twice or dropped. -/
def move {A : Type v} (arguments : Fin firstCount → A) : Fin nextCount → A :=
  fun i => arguments (finite.backward i)

theorem move_forward {A : Type v} (arguments : Fin firstCount → A) (position : Fin firstCount) :
    finite.move arguments (finite.forward position) = arguments position :=
  congrArg arguments (finite.backward_forward position)

theorem tables_move {A : Type v} (first : Fin firstCount → Option A) (next : Fin nextCount → Option A)
    (aligned : ∀ i, next (finite.forward i) = first i) :
    ConstructorOperands.Finite.tables nextCount next =
      (ConstructorOperands.Finite.tables firstCount first).map finite.move := by
  cases sourceRead : ConstructorOperands.Finite.tables firstCount first with
  | none =>
    cases targetRead : ConstructorOperands.Finite.tables nextCount next with
    | none => rfl
    | some results =>
      have read := (ConstructorOperands.Finite.tables_eq_some nextCount next results).mp targetRead
      have exact : ConstructorOperands.Finite.tables firstCount first =
          some (fun i => results (finite.forward i)) :=
        (ConstructorOperands.Finite.tables_eq_some firstCount first _).mpr fun i =>
          (aligned i).symm.trans (read (finite.forward i))
      rw [sourceRead] at exact
      cases exact
  | some results =>
    have read := (ConstructorOperands.Finite.tables_eq_some firstCount first results).mp sourceRead
    exact (ConstructorOperands.Finite.tables_eq_some nextCount next (finite.move results)).mpr fun j =>
      (congrArg next (finite.forward_backward j).symm).trans
        ((aligned (finite.backward j)).trans (read (finite.backward j)))

/-- A finite callback is opaque in the lexical interface. Equality of
its actual results is required only on the aligned concrete tables of
this selected branch. -/
def CallbackAlignment (first next : SignatureUnifiedSurface.LocalCompiler.{u}) : Prop :=
  ∀ (Γ : SignatureIdentityCompiler.Context.{u}) (args : Fin firstCount → SignatureSurface.Synthesized Γ),
    first.constructor Γ ⟨firstHead, firstLabels, firstCount, args⟩ =
      next.constructor Γ ⟨nextHead, nextLabels, nextCount, finite.move args⟩

end Finite

end BranchAlignment

/-- Method syntax is read in the actual two registries. An application
forwards each operand along its checked branch profile. -/
inductive Embeds : SignatureCompleteTerms.Raw registry → SignatureCompleteTerms.Raw targetRegistry → Prop where
  | global (token : Nat) : Embeds (.global token) (.global token)
  | call {firstHead firstLabels nextHead nextLabels}
      {firstOperands : ∀ resolved : Resolved registry firstHead firstLabels, Slot resolved.val → SignatureCompleteTerms.Raw registry}
      {nextOperands : ∀ resolved : Resolved targetRegistry nextHead nextLabels, Slot resolved.val → SignatureCompleteTerms.Raw targetRegistry}
      (branch : BranchAlignment registry targetRegistry firstHead firstLabels nextHead nextLabels)
      (children : ∀ slot, Embeds (firstOperands branch.first slot) (nextOperands branch.next (branch.slot slot))) :
      Embeds (.call firstHead firstLabels firstOperands) (.call nextHead nextLabels nextOperands)
  | finiteCall {firstHead firstLabels nextHead nextLabels firstCount nextCount}
      {firstOperands : Fin firstCount → SignatureCompleteTerms.Raw registry}
      {nextOperands : Fin nextCount → SignatureCompleteTerms.Raw targetRegistry}
      (branch : BranchAlignment registry targetRegistry firstHead firstLabels nextHead nextLabels)
      (positions : branch.Finite firstCount nextCount)
      (children : ∀ i, Embeds (firstOperands i) (nextOperands (positions.forward i))) :
      Embeds (.finiteCall firstHead firstLabels firstCount firstOperands) (.finiteCall nextHead nextLabels nextCount nextOperands)
  | variableAt (index : Nat) : Embeds (.localVar index) (.localVar index)
  | letE {value body newValue newBody} : Embeds value newValue → Embeds body newBody →
      Embeds (.letE value body) (.letE newValue newBody)
  | memberIdentity {first next newFirst newNext} : Embeds first newFirst → Embeds next newNext →
      Embeds (.memberIdentity first next) (.memberIdentity newFirst newNext)
  | refl {point newPoint} : Embeds point newPoint → Embeds (.refl point) (.refl newPoint)
  | positiveApply {function argument newFunction newArgument} :
      Embeds function newFunction → Embeds argument newArgument →
      Embeds (.positiveApply function argument) (.positiveApply newFunction newArgument)
  | externalApply {function newFunction} (token : Nat) : Embeds function newFunction →
      Embeds (.externalApply function token) (.externalApply newFunction token)
  | externalLargeApply {function newFunction} (token : Nat) : Embeds function newFunction →
      Embeds (.externalLargeApply function token) (.externalLargeApply newFunction token)
  | externalProduct {body newBody} (token : Nat) : Embeds body newBody →
      Embeds (.externalProduct token body) (.externalProduct token newBody)
  | j {point motive method endpoint proof newPoint newMotive newMethod newEndpoint newProof} :
      Embeds point newPoint → Embeds motive newMotive → Embeds method newMethod → Embeds endpoint newEndpoint →
      Embeds proof newProof → Embeds (.j point motive method endpoint proof) (.j newPoint newMotive newMethod newEndpoint newProof)
  | jBeta {point motive method newPoint newMotive newMethod} :
      Embeds point newPoint → Embeds motive newMotive → Embeds method newMethod →
      Embeds (.jBeta point motive method) (.jBeta newPoint newMotive newMethod)

namespace Embeds

theorem call_exact {firstHead firstLabels nextHead nextLabels}
    {firstOperands : ∀ resolved : Resolved registry firstHead firstLabels, Slot resolved.val → SignatureCompleteTerms.Raw registry}
    {nextOperands : ∀ resolved : Resolved targetRegistry nextHead nextLabels, Slot resolved.val → SignatureCompleteTerms.Raw targetRegistry} :
    Embeds (.call firstHead firstLabels firstOperands) (.call nextHead nextLabels nextOperands) ↔
      ∃ branch : BranchAlignment registry targetRegistry firstHead firstLabels nextHead nextLabels,
        ∀ slot, Embeds (firstOperands branch.first slot) (nextOperands branch.next (branch.slot slot)) := by
  constructor
  · intro found
    cases found with
    | call branch children => exact ⟨branch, children⟩
  · rintro ⟨branch, children⟩
    exact .call branch children

theorem finiteCall_exact {firstHead firstLabels nextHead nextLabels firstCount nextCount}
    {firstOperands : Fin firstCount → SignatureCompleteTerms.Raw registry}
    {nextOperands : Fin nextCount → SignatureCompleteTerms.Raw targetRegistry} :
    Embeds (.finiteCall firstHead firstLabels firstCount firstOperands)
      (.finiteCall nextHead nextLabels nextCount nextOperands) ↔
      ∃ (branch : BranchAlignment registry targetRegistry firstHead firstLabels nextHead nextLabels)
        (positions : branch.Finite firstCount nextCount),
        ∀ i, Embeds (firstOperands i) (nextOperands (positions.forward i)) := by
  constructor
  · intro found
    cases found with
    | finiteCall branch positions children => exact ⟨branch, positions, children⟩
  · rintro ⟨branch, positions, children⟩
    exact .finiteCall branch positions children

end Embeds

section FiniteReading

open SignatureIdentityCompiler (Context)
open SignatureSurface (Synthesized)
open SignatureUnifiedSurface (InfinitaryEnvironment)
open ConstructorOperands

variable {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J} {Y Z : Diagram.{m,m,m} J}
  {firstDomains : Signature.Domains signature.lower} {nextDomains : Signature.Domains other.lower}
  {firstRows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  {nextRows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (other.lower.profile C) Z}
  (firstEnv : InfinitaryEnvironment.{m,u} firstDomains firstRows)
  (nextEnv : InfinitaryEnvironment.{m,u} nextDomains nextRows)
  (firstExternal nextExternal : SignatureExternalProducts.Host.{u})
  (firstFull : LedgerIteration.FullTarget firstRows (firstDomains.templates C))
  (nextFull : LedgerIteration.FullTarget nextRows (nextDomains.templates C))
  {Value : Context.{u} → Type (u+2)}
  (firstSupply : SignatureCompleteTerms.Supplier registry firstEnv Value)
  (nextSupply : SignatureCompleteTerms.Supplier targetRegistry nextEnv Value)
  (adapter : SignatureCompleteTerms.Adapter Value)
  {Γ : Context.{u}} (firstLocals nextLocals : List (Value Γ))

set_option hygiene false in
local notation "FirstCheck" => SignatureCompleteTerms.elaborate registry firstEnv firstExternal firstFull firstSupply adapter Γ firstLocals

set_option hygiene false in
local notation "NextCheck" => SignatureCompleteTerms.elaborate targetRegistry nextEnv nextExternal nextFull nextSupply adapter Γ nextLocals

/-- If the actual callbacks agree for the selected branch and its
transported table, recursively aligned finite calls have the same
lexical check result, including failure. -/
theorem finiteCall_elaborates {firstHead firstLabels nextHead nextLabels firstCount nextCount}
    {branch : BranchAlignment registry targetRegistry firstHead firstLabels nextHead nextLabels}
    (positions : branch.Finite firstCount nextCount)
    (callback : positions.CallbackAlignment firstEnv.localCompiler nextEnv.localCompiler)
    (firstOperands : Fin firstCount → SignatureCompleteTerms.Raw registry)
    (nextOperands : Fin nextCount → SignatureCompleteTerms.Raw targetRegistry)
    (children : ∀ i,
      (NextCheck (nextOperands (positions.forward i))).bind adapter.eraseCore =
        (FirstCheck (firstOperands i)).bind adapter.eraseCore) :
    FirstCheck (.finiteCall firstHead firstLabels firstCount firstOperands) =
      NextCheck (.finiteCall nextHead nextLabels nextCount nextOperands) := by
  let first := fun i => (FirstCheck (firstOperands i)).bind adapter.eraseCore
  let next := fun i => (NextCheck (nextOperands i)).bind adapter.eraseCore
  have arranged := positions.tables_move first next children
  rw [SignatureCompleteTerms.elaborate_finiteCall, SignatureCompleteTerms.elaborate_finiteCall]
  change ((Finite.tables firstCount first).bind fun args =>
      (firstEnv.localCompiler.constructor Γ ⟨firstHead, firstLabels, firstCount, args⟩).map adapter.reflect) =
    ((Finite.tables nextCount next).bind fun args =>
      (nextEnv.localCompiler.constructor Γ ⟨nextHead, nextLabels, nextCount, args⟩).map adapter.reflect)
  rw [arranged]
  cases Finite.tables firstCount first with
  | none => rfl
  | some args =>
    exact congrArg (Option.map adapter.reflect) (callback Γ args)

end FiniteReading

section PointwiseReading

open SignatureIdentityCompiler (Context)
open SignatureSurface (Synthesized)
open SignatureUnifiedSurface (InfinitaryEnvironment)

variable {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J} {Y : Diagram.{m,m,m} J}
  {firstDomains : Signature.Domains signature.lower} {nextDomains : Signature.Domains other.lower}
  {firstRows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  {nextRows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (other.lower.profile C) Y}
  (firstEnv : InfinitaryEnvironment.{m,u} firstDomains firstRows)
  (nextEnv : InfinitaryEnvironment.{m,u} nextDomains nextRows)
  {firstHead firstLabels nextHead nextLabels}
  (branch : BranchAlignment registry targetRegistry firstHead firstLabels nextHead nextLabels)

namespace BranchAlignment

/-- Transport the complete dependent valuation across the same
checked input arity that transports addresses. -/
def moveInputs (inputs : ((signature.lower.head branch.first.val).inputs.scope.Env Y)) :
    (other.lower.head branch.next.val).inputs.scope.Env Y :=
  Eq.ndrec (motive := fun arity : Arity J => arity.scope.Env Y) inputs branch.inputs

/-- Lexical preservation requires the actual hosts to honor the
structural branch alignment. These conditions refer to retained
operands, ordinary domain tests, and reads of actual rows. -/
structure ReadingAlignment : Prop where
  operand : ∀ (Γ : Context.{u}) (entries : Slot branch.first.val → Synthesized Γ)
    (inputs : (signature.lower.head branch.first.val).inputs.scope.Env Y),
    (∀ slot, (firstEnv.host Γ).operand (entries slot) (inputs slot)) →
    ∀ slot, (nextEnv.host Γ).operand (entries (branch.unSlot slot)) (branch.moveInputs inputs slot)
  domain : ∀ inputs, (firstDomains.context branch.first.val).Valid firstRows inputs →
    (nextDomains.context branch.next.val).Valid nextRows (branch.moveInputs inputs)
  result : ∀ (Γ : Context.{u}) (inputs : (signature.lower.head branch.first.val).inputs.scope.Env Y)
    (first : firstRows.Row branch.first.val) (next : nextRows.Row branch.next.val),
    (∀ slot, firstRows.input first slot = inputs slot) →
    (∀ slot, nextRows.input next slot = branch.moveInputs inputs slot) →
    (firstEnv.result Γ branch.first.val).read (firstRows.output first) =
      (nextEnv.result Γ branch.next.val).read (nextRows.output next)

end BranchAlignment

variable (firstExternal nextExternal : SignatureExternalProducts.Host.{u})
  (firstFull : LedgerIteration.FullTarget firstRows (firstDomains.templates C))
  (nextFull : LedgerIteration.FullTarget nextRows (nextDomains.templates C))
  {Value : Context.{u} → Type (u+2)}
  (firstSupply : SignatureCompleteTerms.Supplier registry firstEnv Value)
  (nextSupply : SignatureCompleteTerms.Supplier targetRegistry nextEnv Value)
  (adapter : SignatureCompleteTerms.Adapter Value)
  {Γ : Context.{u}} (firstLocals nextLocals : List (Value Γ))

set_option hygiene false in
local notation "FirstCheck" => SignatureCompleteTerms.elaborate registry firstEnv firstExternal firstFull firstSupply adapter Γ firstLocals

set_option hygiene false in
local notation "NextCheck" => SignatureCompleteTerms.elaborate targetRegistry nextEnv nextExternal nextFull nextSupply adapter Γ nextLocals

/-- An original successful arbitrary-arity call is read in the target
when its actual branch, children, domains and row denotation correspond. -/
theorem call_elaborates_forward (aligned : branch.ReadingAlignment firstEnv nextEnv)
    (complete : nextSupply.Complete)
    (firstOperands : ∀ resolved : Resolved registry firstHead firstLabels,
      Slot resolved.val → SignatureCompleteTerms.Raw registry)
    (nextOperands : ∀ resolved : Resolved targetRegistry nextHead nextLabels,
      Slot resolved.val → SignatureCompleteTerms.Raw targetRegistry)
    (children : ∀ slot,
      (NextCheck (nextOperands branch.next (branch.slot slot))).bind adapter.eraseCore =
        (FirstCheck (firstOperands branch.first slot)).bind adapter.eraseCore)
    {result : Value Γ} (accepted : FirstCheck (.call firstHead firstLabels firstOperands) = some result) :
    NextCheck (.call nextHead nextLabels nextOperands) = some result := by
  rw [SignatureCompleteTerms.elaborate_call, branch.firstRead] at accepted
  obtain ⟨cert, _, resultAt⟩ := Option.map_eq_some_iff.mp accepted
  let inputs := branch.moveInputs cert.inputs
  have valid := aligned.domain cert.inputs (cert.domain firstFull)
  let actual := (nextEnv.host Γ).row branch.next.val inputs valid
  classical
  let entries : Slot branch.first.val → Synthesized Γ := fun slot => Classical.choose (cert.typed slot)
  have exactEntry (slot : Slot branch.first.val) :
      (FirstCheck (firstOperands branch.first slot)).bind adapter.eraseCore = some (entries slot) ∧
        (firstEnv.host Γ).operand (entries slot) (cert.inputs slot) :=
    Classical.choose_spec (cert.typed slot)
  have newEntries := aligned.operand Γ entries cert.inputs (fun slot => (exactEntry slot).2)
  refine (SignatureCompleteTerms.call_iff targetRegistry nextEnv nextExternal nextFull nextSupply adapter
    complete nextHead nextLabels nextOperands result).mpr ⟨branch.next, branch.nextRead, inputs, ?_, valid,
      actual.val, actual.property, ?_⟩
  · intro slot
    have checked := children (branch.unSlot slot)
    rw [branch.slot_unSlot] at checked
    obtain ⟨child, read, erased⟩ := Option.bind_eq_some_iff.mp
      (checked.trans (exactEntry (branch.unSlot slot)).1)
    exact ⟨child, entries (branch.unSlot slot), read, erased, newEntries slot⟩
  · exact resultAt.symm.trans (congrArg adapter.reflect
      (aligned.result Γ cert.inputs (cert.row firstFull).val actual.val
        (cert.row firstFull).property actual.property))

end PointwiseReading

/-- The upper face is read from the original method expression after
its checked embedding into the named scope of the beta constructor. -/
structure UpperMethod where
  registry : HeadResolution.Registry (Headers).interleaved
  heads : HeadNames (Headers) registry
  extra : Extension (Headers) (variables sites pair naming) registry
  locals : List (Option (Local (Headers) (variables sites pair naming)))
  binds : ScopeBindings (Headers) (variables sites pair naming) locals
  source : SignatureCompleteTerms.Raw registry
  original : Embeds pair.method source
  result : Checked (Headers) (variables sites pair naming) registry heads extra
    locals source pair.sort pair.degree

namespace UpperMethod

/-- Install a method in the generated upper face only after relating
its original lexical source and checking the translated term there. -/
def ofEmbedded (target : HeadResolution.Registry (Headers).interleaved) (heads : HeadNames (Headers) target)
    (extra : Extension (Headers) (variables sites pair naming) target)
    (locals : List (Option (Local (Headers) (variables sites pair naming))))
    (binds : ScopeBindings (Headers) (variables sites pair naming) locals)
    (source : SignatureCompleteTerms.Raw target) (embeds : Embeds pair.method source)
    (checked : Checked (Headers) (variables sites pair naming) target heads extra locals source pair.sort pair.degree) :
    UpperMethod sites pair naming :=
  ⟨target, heads, extra, locals, binds, source, embeds, checked⟩

/-- Insert an actual constructor application as the upper method.
The target term is built by the intrinsic call rule from the selected
registered head and the checked family of target arguments. -/
noncomputable def ofConstructorCall (target : HeadResolution.Registry (Headers).interleaved)
    (heads : HeadNames (Headers) target) (extra : Extension (Headers) (variables sites pair naming) target)
    (locals : List (Option (Local (Headers) (variables sites pair naming))))
    (binds : ScopeBindings (Headers) (variables sites pair naming) locals)
    {firstHead firstLabels nextHead nextLabels}
    (branch : BranchAlignment registry target firstHead firstLabels nextHead nextLabels)
    (firstOperands : ∀ resolved : Resolved registry firstHead firstLabels,
      Slot resolved.val → SignatureCompleteTerms.Raw registry)
    (nextOperands : ∀ resolved : Resolved target nextHead nextLabels,
      Slot resolved.val → SignatureCompleteTerms.Raw target)
    (written : pair.method = .call firstHead firstLabels firstOperands)
    (operandsEmbed : ∀ slot, Embeds (firstOperands branch.first slot) (nextOperands branch.next (branch.slot slot)))
    (terms : ∀ slot : Slot branch.next.val,
      Symbolic (Headers) (variables sites pair naming)
        (((Headers).signature.head branch.next.val).inputs.scope.sort slot)
        (((Headers).signature.head branch.next.val).inputs.scope.cube slot))
    (children : ∀ slot, Compiles (Headers) (variables sites pair naming) target heads extra locals
      (nextOperands branch.next slot) (terms slot))
    (sortAt : ((Headers).signature.head branch.next.val).sort = pair.sort)
    (cubeAt : ((Headers).signature.head branch.next.val).cube = pair.degree) :
    UpperMethod sites pair naming := by
  let translated := SignatureCompleteTerms.Raw.call nextHead nextLabels nextOperands
  have embeds : Embeds pair.method translated := written.symm ▸ Embeds.call branch operandsEmbed
  let selected : Checked (Headers) (variables sites pair naming) target heads extra locals translated
      ((Headers).signature.head branch.next.val).sort ((Headers).signature.head branch.next.val).cube :=
    ⟨Symbolic.call heads branch.next terms, .call branch.next branch.nextRead terms children⟩
  have profile : (((Headers).signature.head branch.next.val).sort,
      ((Headers).signature.head branch.next.val).cube) = (pair.sort, pair.degree) := Prod.ext sortAt cubeAt
  let result := cast (congrArg (fun indices : J.Obj × Nat =>
    Checked (Headers) (variables sites pair naming) target heads extra locals translated indices.1 indices.2)
    profile) selected
  exact ofEmbedded sites pair naming target heads extra locals binds translated embeds result

end UpperMethod

variable (method : UpperMethod sites pair naming)

/-- Emit the original checked method as the true face, with the same
signed observation and named scope as the false face. -/
noncomputable def upperEquation : Independent.Equation (TableOf) pair.sort pair.degree :=
  { lowerEquation sites pair naming with
    observe := ⟨pair.sort, (sites pair.beta).degree, J.id pair.sort,
      pair.beta_degree.symm ▸ (CubeSub.close true : CubeSub (pair.degree+1) pair.degree)⟩
    rhs := fun _ => method.result.body.term }

/-- The two generated clauses can also be retained as one raw signed
cell. Its two bodies come from the companion and method derivations. -/
noncomputable def signedCell : Independent.Cell (J := J) (TableOf) where
  subject := BetaName
  dimension := pair.degree
  names := namesFor sites pair naming
  endpoint _ side :=
    if side then method.result.body.term else lowerTerm sites pair naming

theorem signedCell_exact (side : Bool) : (signedCell sites pair naming method).endpoint
      (Allocated.rawReference sites pair.beta) side =
    if side then (upperEquation sites pair naming method).rhs (Allocated.rawReference sites pair.beta)
    else (lowerEquation sites pair naming).rhs (Allocated.rawReference sites pair.beta) := by
  cases side <;> rfl

/-- The existing named checker reads both actual generated bodies in the
beta operation's typed parameter context. -/
noncomputable def checkedCell : ((signedCell sites pair naming method).lower (Headers)).Checked := by
  let typedSort := congrArg Head.sort (Allocated.head_exact (Token := Token) sites pair.beta)
  refine ⟨Allocated.reference sites pair.beta, ?_⟩
  intro side
  cases side with
  | false =>
    exact (show DeclarativeRaw.Named.Checked (variables sites pair naming)
        ((lowerTerm sites pair naming).lower (Headers))
        ((Headers).signature.head (Lower)).sort ((Headers).signature.head (Lower)).cube
      from ⟨lowerCode sites pair, lowerTerm_reads sites pair naming⟩).cast
      ((pair.outputSort (Token := Token)).trans typedSort.symm) (pair.outputCube (Token := Token))
  | true =>
    exact (show DeclarativeRaw.Named.Checked (variables sites pair naming)
        (method.result.body.term.lower (Headers)) pair.sort pair.degree
      from ⟨method.result.body.code, method.result.body.read⟩).cast typedSort.symm rfl

end UpperFace

section Families

variable {Family : Type m} (pairs : Family → Pairing sites)
  (names : ∀ position, NamesAtBeta (Token := Token) sites (pairs position))

private def unused (A B : Type m) : Names A B :=
  ⟨fun _ _ => False, fun _ => none, fun _ _ => ⟨(fun eq => nomatch eq), False.elim⟩⟩

/-- Retain every written slot in a generated domain, with no additional
index demands introduced by copying the parameter telescope. -/
def plainDomains : ∀ layout : Layout.{m}, Independent.Domains (J := J) (TableOf) layout
  | .empty => .empty
  | .extend prior _ => .extend (plainDomains prior) (unused _ _) (fun _ => none)

private def plainContext : (arity : Arity J) → Signature.Context (Headers).signature arity
  | .empty => .empty
  | .extend prior _ _ _ => .extend (plainContext prior) (fun _ => none)

private def plainTelescope : ∀ {layout : Layout.{m}} {arity : Arity J},
    Layout.Fits J layout arity → DeclarativeRaw.Named.Telescope VarLabel (Headers).names arity
  | _, _, .empty => .empty
  | _, _, .extend before =>
    .extend (plainTelescope before) (before.bindings (unused _ _)) (fun _ => none)

private theorem plain_read (sortEq : DecidableEq J.Obj) {layout arity} (fit : Layout.Fits J layout arity) :
    (plainDomains (Token := Token) sites layout).lower (Headers) sortEq DeclarativeRaw.Assembly.classical fit =
      some (plainTelescope sites fit) := by
  induction fit with
  | empty => rfl
  | @extend layout arity I sort cube prior ih =>
    rw [plainDomains, Independent.Domains.lower, ih]
    simp only [Option.bind_eq_bind, Option.bind_some]
    change (DeclarativeRaw.Named.Assembly.collect DeclarativeRaw.Assembly.classical (fun slot : I =>
      some (none : Option (DeclarativeRaw.Named.IndexDecl VarLabel (Headers).names arity (sort slot) (cube slot))))).bind _ = _
    rw [DeclarativeRaw.Named.Assembly.collect_of_exact _ DeclarativeRaw.Assembly.classical_complete
      (fun _ => none) (fun _ => rfl)]
    rfl

private theorem plain_scoped {layout arity} (fit : Layout.Fits J layout arity) :
    DeclarativeRaw.Named.Telescope.Reads (plainTelescope (Token := Token) sites fit) (plainContext sites arity) := by
  induction fit with
  | empty => exact .empty
  | extend before ih => exact .extend ih (fun _ => .absent)

private theorem no_guards (arity : Arity J) : (plainContext (Token := Token) sites arity).Guard → False := by
  induction arity with
  | empty => exact PEmpty.elim
  | extend prior I sort cube ih =>
    intro guard
    change Sum (plainContext (Token := Token) sites prior).Guard
      {slot : I // (none : Option (Signature.IndexAt (Headers).signature prior.scope (sort slot) (cube slot))).isSome}
      at guard
    cases guard with
    | inl earlier => exact ih earlier
    | inr field => exact nomatch field.property

structure Address (i : J.Obj) (d : Nat) where
  position : Family
  sort : (pairs position).sort = i
  degree : (pairs position).degree = d

/-- Generate every lower clause from its paired source. The caller
supplies addresses and variable spellings, and supplies no raw bodies. -/
noncomputable def body : Independent.Body (J := J) (TableOf) where
  arguments op := plainDomains sites ((TableOf).rawLayout op)
  IndexLaw := Address sites pairs
  index := by
    intro i d law
    obtain ⟨position, sortAt, degreeAt⟩ := law
    subst i
    subst d
    exact lowerEquation sites (pairs position) (names position)
  Identity := PEmpty
  identity := PEmpty.elim

variable {S : DirectedStages.{m}} (C : DiagramChain.{m,m,m,m} S J) (sortEq : DecidableEq J.Obj)

/-- Check the generated body with the ordinary adaptive source compiler. -/
noncomputable def compile : Option (AdaptiveSequential.Compiled C sorts sortEq (body sites pairs names)) :=
  AdaptiveSequential.check (body sites pairs names) C sorts sortEq

private def bodyDomain : Signature.Domains (Headers).signature :=
  ⟨fun op => plainContext sites ((Headers).signature.head op).inputs⟩

private theorem bodyDomain_prefix {arity : Arity J} :
    AdaptiveGuards.PrefixReads (C := C) (bodyDomain (Token := Token) sites) (plainContext sites arity) := by
  induction arity with
  | empty => exact True.intro
  | extend prior fields sort cube ih => exact ⟨ih, fun slot => nomatch slot.property⟩

private theorem bodyDomain_licenses {scope : DemandScope.{m,m,m} J} {i d}
    (known : DemandTest ((Headers).signature.profile C) scope → Prop)
    (code : Signature.Code (Headers).signature scope i d) :
    code.Licensed (bodyDomain sites) C known := by
  induction code with
  | var name => exact .var name
  | restrict sub _ ih => exact .restrict sub ih
  | project arrow _ ih => exact .project arrow ih
  | apply op argument ih =>
    exact .apply op argument ih (fun guard => (no_guards sites _ guard).elim)

private noncomputable def namedFor {i d} (address : Address sites pairs i d) :
    DeclarativeRaw.Named.Equation VarLabel (Headers).names i d := by
  obtain ⟨position, sameSort, sameCube⟩ := address
  subst i
  subst d
  exact namedLower sites (pairs position) (names position)

private noncomputable def checkedFor {i d} (address : Address sites pairs i d) :
    (namedFor sites pairs names address).Checked := by
  obtain ⟨position, sameSort, sameCube⟩ := address
  subst i
  subst d
  exact checkedLower sites (pairs position) (names position)

private theorem addresses_read {i d} (address : Address sites pairs i d) :
    ((body sites pairs names).index address).lower (Headers) sortEq =
      some (namedFor sites pairs names address) := by
  obtain ⟨position, sameSort, sameCube⟩ := address
  subst i
  subst d
  exact lowerEquation_exact sites (pairs position) (names position) sortEq

/-- A family of generated lower boundaries admits an actual adaptive
certificate. There are no extra field guards in these copied domains. -/
theorem compile_success : (compile sites pairs names C sortEq).isSome := by
  let args := fun op : (Headers).signature.Operation => plainTelescope (Token := Token) sites ((Headers).inputFit op)
  let named : DeclarativeRaw.Named.Source VarLabel (Headers).names :=
    { arguments := args
      IndexLaw := Address sites pairs
      index := namedFor sites pairs names
      Identity := (body sites pairs names).Identity
      dimension := fun name => ((body sites pairs names).identity name).dimension
      identity := fun name => ((body sites pairs names).identity name).lower (Headers) }
  have read : (body sites pairs names).lower (Headers) sortEq DeclarativeRaw.Assembly.classical = some named := by
    exact Independent.Body.lower_replay (body sites pairs names) (Headers) sortEq DeclarativeRaw.Assembly.classical
      DeclarativeRaw.Assembly.classical_complete args (fun a => namedFor sites pairs names a.2.2)
      (fun op => plain_read sites sortEq ((Headers).inputFit op))
      (fun a => addresses_read sites pairs names sortEq a.2.2)
  let scopedRead : named.Scoped :=
    ⟨fun op => ⟨plainContext sites _, plain_scoped sites ((Headers).inputFit op)⟩,
      fun a => checkedFor sites pairs names a.2.2, fun name => nomatch name⟩
  have conditions : AdaptiveGuards.Scoped.Conditions scopedRead.directShape C := by
    refine ⟨fun _ => bodyDomain_prefix sites C, fun a => bodyDomain_licenses sites C _ (scopedRead.directShape.index a), ?_, ?_⟩
    · intro name
      exact PEmpty.elim name
    · intro tag
      exact PEmpty.elim tag.1
  let accepted : AdaptiveSequential.Compiled C sorts sortEq (body sites pairs names) :=
    ⟨Headers, named, read, scopedRead, conditions⟩
  exact Option.isSome_of_eq_some (AdaptiveSequential.check_replay (body sites pairs names) accepted)

theorem named_law_exact {named : DeclarativeRaw.Named.Source VarLabel (Headers).names}
    (read : (body sites pairs names).lower (Headers) sortEq DeclarativeRaw.Assembly.classical = some named)
    (position : Family) :
    ∃ law : named.IndexLaw (pairs position).sort (pairs position).degree,
      named.index law = namedLower sites (pairs position) (names position) := by
  obtain ⟨args, laws, _, found, rfl⟩ :=
    Independent.Body.lower_exact (body sites pairs names) (Headers) sortEq DeclarativeRaw.Assembly.classical read
  let law : Address sites pairs (pairs position).sort (pairs position).degree := ⟨position, rfl, rfl⟩
  refine ⟨law, ?_⟩
  exact Option.some.inj ((found ⟨_, _, law⟩).symm.trans (lowerEquation_exact sites _ _ sortEq))

include sortEq in
private theorem named_index_same {i d} {first next : DeclarativeRaw.Named.Equation VarLabel (Headers).names i d}
    (same : first = next) (firstRead : first.Checked) (nextRead : next.Checked) :
    Independent.HeaderInclusion.indexObservation firstRead =
      Independent.HeaderInclusion.indexObservation nextRead := by
  subst next
  have old := first.check_replay sortEq DeclarativeRaw.Assembly.classical
    DeclarativeRaw.Assembly.classical_complete firstRead
  have new := first.check_replay sortEq DeclarativeRaw.Assembly.classical
    DeclarativeRaw.Assembly.classical_complete nextRead
  exact congrArg Independent.HeaderInclusion.indexObservation (Option.some.inj (old.symm.trans new))

include sortEq in
private theorem scoped_index_exact {named : DeclarativeRaw.Named.Source VarLabel (Headers).names}
    (checked : named.Scoped) (position : Family)
    (law : named.IndexLaw (pairs position).sort (pairs position).degree)
    (same : named.index law = namedLower sites (pairs position) (names position)) :
    Independent.HeaderInclusion.indexObservation (checked.indices ⟨_, _, law⟩) =
      typedLower sites (pairs position) (names position) :=
  named_index_same sites sortEq same (checked.indices ⟨_, _, law⟩) (checkedLower sites (pairs position) (names position))

theorem compiled_law_exact (accepted : AdaptiveSequential.Compiled C sorts sortEq (body sites pairs names))
    (position : Family) :
    ∃ law : accepted.written.Law (pairs position).sort (pairs position).degree,
      HEq (accepted.written.equation law) (typedLower sites (pairs position) (names position)) := by
  have headerEq : accepted.headers = Headers := Option.some.inj
    ((Table.check_replay sorts _ DeclarativeRaw.Assembly.classical DeclarativeRaw.Assembly.classical_complete
      accepted.headers).symm.trans
      (Allocated.check_replay sites DeclarativeRaw.Assembly.classical DeclarativeRaw.Assembly.classical_complete))
  rcases accepted with ⟨header, named, read, readings, guards⟩
  change header = Headers at headerEq
  subst header
  obtain ⟨law, namedLaw⟩ := named_law_exact sites pairs names sortEq read position
  exact ⟨.index law, heq_of_eq (scoped_index_exact sites pairs names sortEq readings position law namedLaw)⟩

/-- The exact generated lower clause holds at every corresponding
row of the terminal canonical free model. -/
theorem canonical_law (accepted : AdaptiveSequential.Compiled C sorts sortEq (body sites pairs names))
    {X : Diagram.{m,m,m} J} (seed : accepted.Rows X) (position : Family) :
    ∃ law : accepted.written.Law (pairs position).sort (pairs position).degree,
      HEq (accepted.written.equation law) (typedLower sites (pairs position) (names position)) ∧
      ∀ row : (accepted.freeRows seed).Row (accepted.written.equation law).op,
        let equation := accepted.written.equation law
        DemandTerm.Eval (accepted.freeRows seed) (fun slot => (accepted.freeRows seed).input row slot)
          (equation.result.lower C) ((equation.lower C).observe ((accepted.freeRows seed).output row)) := by
  obtain ⟨law, exactLaw⟩ := compiled_law_exact sites pairs names C sortEq accepted position
  exact ⟨law, exactLaw, fun row => (accepted.free_original_law seed law row).2⟩

section SignedFamilies

variable (methods : ∀ position, UpperMethod sites (pairs position) (names position))

/-- Generate a family of actual signed cells when an intrinsic method
derivation is available at each beta site. -/
noncomputable def signedBody : Independent.Body (J := J) (TableOf) where
  arguments op := plainDomains sites ((TableOf).rawLayout op)
  IndexLaw _ _ := PEmpty
  index := fun name => nomatch name
  Identity := Family
  identity name := signedCell sites (pairs name) (names name) (methods name)

noncomputable def compileSigned : Option (AdaptiveSequential.Compiled C sorts sortEq (signedBody sites pairs names methods)) :=
  AdaptiveSequential.check (signedBody sites pairs names methods) C sorts sortEq

/-- Both generated faces pass the actual named and adaptive guards. -/
theorem compileSigned_success : (compileSigned sites pairs names C sortEq methods).isSome := by
  let args := fun op : (Headers).signature.Operation => plainTelescope (Token := Token) sites ((Headers).inputFit op)
  let laws : ∀ a : (i : J.Obj) × (d : Nat) × (signedBody sites pairs names methods).IndexLaw i d,
      DeclarativeRaw.Named.Equation VarLabel (Headers).names a.1 a.2.1 := fun a => nomatch a.2.2
  let named : DeclarativeRaw.Named.Source VarLabel (Headers).names :=
    { arguments := args
      IndexLaw := (signedBody sites pairs names methods).IndexLaw
      index := fun {i d} name => laws ⟨i, d, name⟩
      Identity := (signedBody sites pairs names methods).Identity
      dimension := fun name => ((signedBody sites pairs names methods).identity name).dimension
      identity := fun name => ((signedBody sites pairs names methods).identity name).lower (Headers) }
  have read : (signedBody sites pairs names methods).lower (Headers) sortEq DeclarativeRaw.Assembly.classical = some named := by
    exact Independent.Body.lower_replay (signedBody sites pairs names methods) (Headers) sortEq
      DeclarativeRaw.Assembly.classical DeclarativeRaw.Assembly.classical_complete args
      laws (fun op => plain_read sites sortEq ((Headers).inputFit op))
      (fun a => nomatch a.2.2)
  let scopedRead : named.Scoped :=
    ⟨fun op => ⟨plainContext sites _, plain_scoped sites ((Headers).inputFit op)⟩,
      (fun a => nomatch a.2.2), fun name => checkedCell sites (pairs name) (names name) (methods name)⟩
  have conditions : AdaptiveGuards.Scoped.Conditions scopedRead.directShape C := by
    refine ⟨fun _ => bodyDomain_prefix sites C, ?_, ?_, ?_⟩
    · intro a
      exact PEmpty.elim a.2.2
    · intro name
      change ((Headers).signature.head (Allocated.op sites (pairs name).beta)).cube = (pairs name).degree + 1
      exact (Allocated.rank (Token := Token) sites (pairs name).beta).symm.trans (pairs name).beta_degree
    · intro tag
      exact bodyDomain_licenses sites C _ (scopedRead.directShape.endpoint tag.1 tag.2)
  let accepted : AdaptiveSequential.Compiled C sorts sortEq (signedBody sites pairs names methods) :=
    ⟨Headers, named, read, scopedRead, conditions⟩
  exact Option.isSome_of_eq_some (AdaptiveSequential.check_replay (signedBody sites pairs names methods) accepted)

noncomputable def typedCell (position : Family) :
    Signature.IdentityConstructor (Headers).signature (Allocated.op sites (pairs position).beta) (pairs position).degree :=
  ⟨(Allocated.rank sites (pairs position).beta).symm.trans (pairs position).beta_degree,
    fun side => ((checkedCell sites (pairs position) (names position) (methods position)).ends side).code⟩

theorem compiled_signed_exact (accepted : AdaptiveSequential.Compiled C sorts sortEq (signedBody sites pairs names methods))
    (position : Family) :
    ∃ cell : accepted.scope.direct.Cell,
      HEq (accepted.written.identity cell) (typedCell sites pairs names methods position) := by
  have headerEq : accepted.headers = Headers := Option.some.inj
    ((Table.check_replay sorts _ DeclarativeRaw.Assembly.classical DeclarativeRaw.Assembly.classical_complete
      accepted.headers).symm.trans
      (Allocated.check_replay sites DeclarativeRaw.Assembly.classical DeclarativeRaw.Assembly.classical_complete))
  rcases accepted with ⟨header, named, read, readings, guards⟩
  change header = Headers at headerEq
  subst header
  obtain ⟨args, laws, _, _, rfl⟩ :=
    Independent.Body.lower_exact (signedBody sites pairs names methods) (Headers) sortEq
      DeclarativeRaw.Assembly.classical read
  let expected := checkedCell sites (pairs position) (names position) (methods position)
  have oldRead := ((signedCell sites (pairs position) (names position) (methods position)).lower (Headers)).check_replay
    sortEq DeclarativeRaw.Assembly.classical DeclarativeRaw.Assembly.classical_complete (readings.cells position)
  have newRead := ((signedCell sites (pairs position) (names position) (methods position)).lower (Headers)).check_replay
    sortEq DeclarativeRaw.Assembly.classical DeclarativeRaw.Assembly.classical_complete expected
  have exactCell := Option.some.inj (oldRead.symm.trans newRead)
  refine ⟨position, ?_⟩
  let raw := (signedCell sites (pairs position) (names position) (methods position)).lower (Headers)
  let readCell := readings.cells position
  change HEq (Signature.IdentityConstructor.mk (op := readCell.op.val) _ (fun side => (readCell.ends side).code))
    (typedCell sites pairs names methods position)
  change readCell = expected at exactCell
  have same : ∀ (first next : raw.Checked) (same : first = next)
      (dimension : ((Headers).signature.head first.op.val).cube = (pairs position).degree + 1)
      (otherDimension : ((Headers).signature.head next.op.val).cube = (pairs position).degree + 1),
    HEq (Signature.IdentityConstructor.mk dimension (fun side => (first.ends side).code))
      (Signature.IdentityConstructor.mk otherDimension (fun side => (next.ends side).code)) := by
    intro first next eq dim other
    subst next
    rfl
  exact same readCell expected exactCell _ _

/-- Both generated equations execute at the corresponding signed faces
of every beta row in the canonical free model. -/
theorem canonical_signed (accepted : AdaptiveSequential.Compiled C sorts sortEq (signedBody sites pairs names methods))
    {X : Diagram.{m,m,m} J} (seed : accepted.Rows X) (position : Family) :
    ∃ cell : accepted.scope.direct.Cell,
      HEq (accepted.written.identity cell) (typedCell sites pairs names methods position) ∧
      ∀ side (row : (accepted.freeRows seed).Row (accepted.written.cell cell)),
        let path := accepted.written.identity cell
        DemandTerm.Eval (accepted.freeRows seed) (fun slot => (accepted.freeRows seed).input row slot)
          ((path.endpoint side).lower C)
          (((accepted.Free seed).carrier (accepted.headers.signature.head (accepted.written.cell cell)).sort).restrict
            ((accepted.freeRows seed).output row) (path.face side)) := by
  obtain ⟨cell, found⟩ := compiled_signed_exact sites pairs names C sortEq methods accepted position
  exact ⟨cell, found, fun side row => (accepted.original_endpoint _ (accepted.free_is_source_model seed) cell side row).2⟩

end SignedFamilies

end Families

end NatCubical.Glue.Sections.SignatureGeneratedComputationGuards

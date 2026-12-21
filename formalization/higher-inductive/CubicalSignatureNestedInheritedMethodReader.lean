import CubicalSignatureStructuralInheritedMethod

namespace NatCubical.Glue.Sections.SignatureNestedInheritedMethodReader

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open SignatureGeneratedComputations
open SignatureInferredComputationAssembly (BetaSites generatedPair)
open SignatureGeneratedComputationGuards (NamesAtBeta)
open SignatureAppendedComputationGuards (variables)
open SignatureIntrinsicBoundaries (Symbolic CompatibleWithOutput Related)
open SignatureNestedInheritedOperands
open SignatureOutputInheritedMethodReader (Printing originalCall)
open SignatureOutputInferredSites (Request)
open SignatureLexicalTypeClosure (Value)
open SignatureComputationScopes (State)
open SignatureBasedJReplay (CheckedBetaWithOutput)
open SignatureNestedInfinitary (Resolved)
open SignatureCompleteTerms (Raw)
open InfinitaryOperands (Slot)
open DeclarativeRaw.Named (Names)
open LedgerIteration

universe m u

noncomputable section

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Index : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq}
  (printing : Printing earlier)

set_option hygiene false in
local notation "Before" => earlier.compiled.headers
set_option hygiene false in
local notation "Registry" => printing.registry earlier

variable {Y X : Diagram.{m,m,m} J}
  {domains : Signature.Domains (Before).signature}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} ((Before).signature.profile C) Y}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget rows (domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier Registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}
  {state : State.{u} Value}
  (sites : Index → Site.{m,u} (VarLabel := VarLabel) sorts Registry)
  (position : BetaSites sites)

set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter environment.localCompiler.identity external
set_option hygiene false in
local notation "Expanded" => withCompanions sites
set_option hygiene false in
local notation "Pair" => generatedPair sites position
set_option hygiene false in
local notation "Fresh" => Allocated.checked (Token := Token) Expanded
set_option hygiene false in
local notation "Joined" => Allocated.appendedHeader (Token := Token) Expanded (Before)

variable (spelling : NamesAtBeta (Token := Token) Expanded Pair)

set_option hygiene false in
local notation "Variables" => variables earlier Expanded Pair spelling

section InheritedCall

variable {point motive : Raw Registry} {head : Nat} {labels : List Nat}
  (operands : ∀ branch : Resolved Registry head labels, Slot branch.val → Raw Registry)
  {result : Value state.context}
  (beta : CheckedBetaWithOutput Registry environment external full supplier Adapter output
    state.locals point motive (.call head labels operands) result)
  {request : Request sorts X VarLabel state (.computation beta)}
  (checked : request.Checked) (atSite : sites position.val = checked.site)

set_option hygiene false in
local notation "Original" => originalCall printing operands beta
set_option hygiene false in
local notation "LocalTable" => localTable printing checked sites position atSite spelling

/-- The recursive operand compiler keeps the original certified
constructor and checks each child at that constructor's declared slot. -/
structure ReadCall where
  grade : (((Before).signature.head (Original).selected.val).sort,
      ((Before).signature.head (Original).selected.val).cube) = ((Pair).sort, (Pair).degree)
  children : CheckedOperands printing Variables operands (Original) (LocalTable)
  childrenRead : readOperands printing Variables operands (Original) (LocalTable) = some children

def readCall : Option (ReadCall printing sites position spelling operands beta checked atSite) :=
  letI := request.sortEq
  if grade : (((Before).signature.head (Original).selected.val).sort,
        ((Before).signature.head (Original).selected.val).cube) = ((Pair).sort, (Pair).degree) then
    (readOperands printing Variables operands (Original) (LocalTable)).attach.map fun children =>
      ⟨grade, children.val, children.property⟩
  else none

theorem readCall_replay
    (chosen : ReadCall printing sites position spelling operands beta checked atSite) :
    readCall printing sites position spelling operands beta checked atSite = some chosen := by
  rcases chosen with ⟨grade, children, found⟩
  unfold readCall
  rw [dite_eq_left grade, Option.attach_eq_some _ ⟨children, found⟩, Option.map_some]

theorem readCall_iff :
    (readCall printing sites position spelling operands beta checked atSite).isSome ↔
      (((Before).signature.head (Original).selected.val).sort,
        ((Before).signature.head (Original).selected.val).cube) = ((Pair).sort, (Pair).degree) ∧
      ∀ slot, Nonempty (CheckedOperand printing Variables operands (Original) (LocalTable) slot) := by
  unfold readCall
  split
  · rename_i fit
    rw [Option.isSome_map, Option.isSome_attach, readOperands_iff]
    exact ⟨And.intro fit, And.right⟩
  · rename_i wrong
    constructor
    · intro rejected
      cases rejected
    · intro wanted
      exact (wrong wanted.1).elim

namespace ReadCall

variable (chosen : ReadCall printing sites position spelling operands beta checked atSite)

def oldBody : Symbolic (Before) Variables ((Before).signature.head (Original).selected.val).sort
    ((Before).signature.head (Original).selected.val).cube :=
  wholeCall printing Variables operands (Original) (LocalTable) chosen.children

/-- Retag the whole argument tree in the actual pre-admission joined
table and use the checked equality with the upper endpoint's grade. -/
def symbolic : Symbolic (Joined) Variables (Pair).sort (Pair).degree :=
  cast (congrArg (fun grade : J.Obj × Nat => Symbolic (Joined) Variables grade.1 grade.2) chosen.grade)
    (widen Fresh (chosen.oldBody))

theorem oldBody_derives :
    SignatureIntrinsicBoundaries.Compiles (Before) Variables Registry
      (SignatureLexicalBoundaryLowering.HeadNames.numeric (Before) printing.oldRoot printing.token)
      (structural printing Variables) (LocalTable) (.call head labels operands) (chosen.oldBody) :=
  wholeCall_derives printing Variables operands (Original) (LocalTable) chosen.children

theorem oldBody_evaluates (provides : request.ProvidesInputs)
    (laws : CompatibleWithOutput (Γ := state.context) full output external supplier
      (lexicalTuple printing checked sites position atSite provides) (structural printing Variables)) :
    DemandTerm.Eval rows (lexicalTuple printing checked sites position atSite provides)
      (chosen.oldBody.code.lower C) (rows.output ((Original).certificate.row full).val) :=
  selected_call_evaluates printing Variables operands (Original) (LocalTable) chosen.children
    (lexicalTuple printing checked sites position atSite provides) laws
    (localTable_related printing checked sites position atSite spelling provides)

variable (added : Additions (J := J) earlier.table (Allocated.table (Token := Token) Expanded))
  (domainRead : NewRead (Before) Fresh added sortEq DeclarativeRaw.Assembly.classical)
  (caller : Signature.Context (Joined).signature
    ((Joined).signature.head (Allocated.appendedOp Expanded (Before) (Pair).beta)).inputs)

/-- The installed upper method carries the exact recursive guard
requirements of its certified old constructor tree. -/
theorem symbolic_licensed_iff :
    chosen.symbolic.code.Licensed (AdaptiveSequential.scopedAppend earlier Fresh added domainRead).scope.domains C
      (AdaptiveGuards.Writer caller) ↔
      SignatureNestedInheritedGuardLicensing.Requirements earlier Fresh caller chosen.oldBody.code :=
  SignatureNestedInheritedGuardLicensing.widenAt_licensed_iff earlier Fresh added domainRead caller
    chosen.grade chosen.oldBody

end ReadCall

end InheritedCall

section Selected

variable {source : Occurrence Registry}
  (reading : ReadingWithOutput environment external full supplier Adapter output state.locals source)
  {request : Request sorts X VarLabel state reading}
  (checked : request.Checked) (atSite : sites position.val = checked.site)

inductive Read :
    ∀ {source : Occurrence Registry}
      (reading : ReadingWithOutput environment external full supplier Adapter output state.locals source)
      {request : Request sorts X VarLabel state reading} (checked : request.Checked),
      sites position.val = checked.site → Type _ where
  | inherited {point motive : Raw Registry} {head : Nat} {labels : List Nat}
      {operands : ∀ branch : Resolved Registry head labels, Slot branch.val → Raw Registry}
      {result : Value state.context}
      {beta : CheckedBetaWithOutput Registry environment external full supplier Adapter output
        state.locals point motive (.call head labels operands) result}
      {request : Request sorts X VarLabel state (.computation beta)} {checked : request.Checked}
      {atSite : sites position.val = checked.site}
      (chosen : ReadCall printing sites position spelling operands beta checked atSite) :
      Read (.computation beta) checked atSite

  | structural {point motive method : Raw Registry} {result : Value state.context}
      {beta : CheckedBetaWithOutput Registry environment external full supplier Adapter output
        state.locals point motive method result}
      {request : Request sorts X VarLabel state (.computation beta)} {checked : request.Checked}
      {atSite : sites position.val = checked.site}
      (chosen : SignatureStructuralInheritedMethod.Read printing beta checked sites position atSite spelling) :
      Read (.computation beta) checked atSite

/-- A non-call structural root uses the same original lexical scope
and the beta site's checked result grade. -/
def readStructural {point motive method : Raw Registry} {result : Value state.context}
    (beta : CheckedBetaWithOutput Registry environment external full supplier Adapter output
      state.locals point motive method result)
    {sourceRequest : Request sorts X VarLabel state (.computation beta)}
    (inferred : sourceRequest.Checked) (site : sites position.val = inferred.site) :
    Option (Read printing sites position spelling (.computation beta) inferred site) :=
  (SignatureStructuralInheritedMethod.readWithEvidence printing beta inferred sites position site spelling).map Read.structural

def read : Option (Read printing sites position spelling reading checked atSite) := by
  cases reading with
  | elimination _ => exact none
  | @computation point motive method result beta =>
    cases method with
    | call head labels operands =>
      exact (readCall printing sites position spelling operands beta checked atSite).map Read.inherited
    | letE _ _ => exact readStructural printing sites position spelling beta checked atSite
    | refl _ => exact readStructural printing sites position spelling beta checked atSite
    | finiteCall _ _ _ _ => exact readStructural printing sites position spelling beta checked atSite
    | _ => exact none

def Read.symbolic (chosen : Read printing sites position spelling reading checked atSite) :
    Symbolic (Joined) Variables (Pair).sort (Pair).degree := by
  cases chosen with
  | @inherited point motive head labels operands result beta request checked atSite chosen =>
    exact chosen.symbolic printing sites position spelling operands beta checked atSite
  | @structural point motive method result beta request checked atSite chosen =>
    exact SignatureStructuralInheritedMethod.symbolic printing beta checked sites position atSite spelling chosen.certificate

section ExactCall

variable {point motive : Raw Registry} {head : Nat} {labels : List Nat}
  (operands : ∀ branch : Resolved Registry head labels, Slot branch.val → Raw Registry)
  {result : Value state.context}
  (beta : CheckedBetaWithOutput Registry environment external full supplier Adapter output
    state.locals point motive (.call head labels operands) result)
  {methodRequest : Request sorts X VarLabel state (.computation beta)}
  (inferred : methodRequest.Checked) (sameSite : sites position.val = inferred.site)

theorem read_inherited :
    read printing sites position spelling (.computation beta) inferred sameSite =
      (readCall printing sites position spelling operands beta inferred sameSite).map Read.inherited := rfl

end ExactCall

end Selected
end
end NatCubical.Glue.Sections.SignatureNestedInheritedMethodReader

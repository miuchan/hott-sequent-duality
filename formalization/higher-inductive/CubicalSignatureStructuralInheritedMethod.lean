import CubicalSignatureNestedInheritedLocals
import CubicalSignatureNestedInheritedGuardLicensing

namespace NatCubical.Glue.Sections.SignatureStructuralInheritedMethod

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent AppendConstruction
open LedgerIteration
open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open SignatureComputationScopes (State)
open SignatureLexicalTypeClosure (Value)
open SignatureGeneratedComputations
open SignatureOutputInheritedMethodReader (Printing)
open SignatureNestedInheritedOperands (localTable lexicalTuple localTable_related structural widen)
open SignatureIntrinsicBoundaries (Checked compile Symbolic Compiles Realizes CompatibleWithOutput)
open SignatureLexicalBoundaryLowering (HeadNames)
open SignatureOutputInferredSites (Request)
open SignatureInferredComputationAssembly (BetaSites generatedPair generated_beta)
open SignatureGeneratedComputationGuards (NamesAtBeta)
open SignatureAppendedComputationGuards (variables)
open SignatureBasedJReplay (CheckedBetaWithOutput)
open SignatureCompleteTerms (Raw)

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

variable (beta : CheckedBetaWithOutput Registry environment external full supplier Adapter output state.locals point motive method value)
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
local notation "Joined" => Allocated.appendedHeader (Token := Token) Expanded (Before)

variable (spelling : NamesAtBeta (Token := Token) Expanded Pair)

set_option hygiene false in
local notation "Variables" => variables earlier Expanded Pair spelling
set_option hygiene false in
local notation "Locals" => localTable printing checked sites position atSite spelling
set_option hygiene false in
local notation "Heads" => HeadNames.numeric (Before) printing.oldRoot printing.token
set_option hygiene false in
local notation "Rules" => structural printing Variables

include atSite in
theorem actual_source :
    (Pair).method = method := by
  have site : Expanded (Pair).beta = checked.site := by
    rw [generated_beta]
    exact atSite
  have source : (Expanded (Pair).beta).source = .jBeta point motive method :=
    congrArg Site.source site
  exact (Occurrence.jBeta.inj ((Pair).source.symm.trans source)).2.2

abbrev Supported := Checked (Before) Variables Registry Heads Rules Locals method (Pair).sort (Pair).degree

/-- Compile the whole method in its original registry. Its root may
    be a let, reflexivity, a finite call, or any structural tree
    admitted by the existing intrinsic checker. -/
def read : Option (Supported printing beta checked sites position atSite spelling) :=
  compile (Before) Variables Registry Heads Rules Locals method (Pair).sort (Pair).degree

theorem read_iff :
    (read printing beta checked sites position atSite spelling).isSome ↔
      Nonempty (Supported printing beta checked sites position atSite spelling) :=
  SignatureIntrinsicBoundaries.compile_iff (Before) Variables Registry Heads Rules Locals method (Pair).sort (Pair).degree


/-- Store the actual selected intrinsic result. Thus a later
    dispatcher can replay this very reading as a method packet. -/
structure Read where
  certificate : Supported printing beta checked sites position atSite spelling
  found : read printing beta checked sites position atSite spelling = some certificate

def readWithEvidence : Option (Read printing beta checked sites position atSite spelling) :=
  (read printing beta checked sites position atSite spelling).attach.map fun found =>
    ⟨found.val, found.property⟩

theorem readWithEvidence_exact :
    ((readWithEvidence printing beta checked sites position atSite spelling).map Read.certificate) =
      read printing beta checked sites position atSite spelling := by
  unfold readWithEvidence
  by_cases missing : read printing beta checked sites position atSite spelling = none
  · rw [Option.attach_eq_none_iff.mpr missing, Option.map_none, Option.map_none, missing]
  · obtain ⟨chosen, readAt⟩ := Option.ne_none_iff_exists.mp missing
    rw [Option.attach_eq_some _ ⟨chosen, readAt.symm⟩, Option.map_some, Option.map_some]
    exact readAt

theorem readWithEvidence_replay (selected : Read printing beta checked sites position atSite spelling) :
    readWithEvidence printing beta checked sites position atSite spelling = some selected := by
  rcases selected with ⟨accepted, readAt⟩
  unfold readWithEvidence
  rw [Option.attach_eq_some _ ⟨accepted, readAt⟩, Option.map_some]

variable (accepted : Supported printing beta checked sites position atSite spelling)

/-- The result already has the checked beta upper grade. Retag the
    whole old symbolic tree, including the nested call operands. -/
def symbolic : Symbolic (Joined) Variables (Pair).sort (Pair).degree :=
  widen Fresh accepted.body

section Native

set_option hygiene false in
local notation "NativeRead" => SignatureCompleteTerms.elaborateWithOutput Registry environment external full supplier Adapter output
  state.context state.locals

include beta in
private theorem native_available : (NativeRead method).isSome := by
  obtain ⟨term, exactTerm, _⟩ := Option.bind_eq_some_iff.mp beta.inputs.methodRead
  exact Option.isSome_of_eq_some exactTerm

/-- The lexical value of the actual already checked method. -/
def nativeValue : Value state.context :=
  (NativeRead method).get (native_available printing beta)

theorem native_reads : NativeRead method = some (nativeValue printing beta) :=
  (Option.some_get _).symm

theorem native_erases : (nativeValue printing beta).eraseCore = some beta.inputs.methodValue := by
  have found := beta.inputs.methodRead
  change (NativeRead method).bind Value.eraseCore = _ at found
  rw [native_reads printing beta, Option.bind_some] at found
  exact found

variable (provides : request.ProvidesInputs)

set_option hygiene false in
local notation "Valuation" => lexicalTuple printing checked sites position atSite provides

/-- The whole symbolic method interprets the same lexical value as
    the actual checked beta method, including non-call roots. -/
theorem native_realizes
    (laws : CompatibleWithOutput (Γ := state.context) full output external supplier Valuation Rules) :
    Realizes (Before) Variables environment state.context Valuation accepted.body (nativeValue printing beta) :=
  accepted.derives.interpretsWithOutput laws (localTable_related printing checked sites position atSite spelling provides)
    (native_reads printing beta)

/-- Symbolic evaluation is precisely observation of the checked
    native method at its actual inferred result sort and degree. -/
theorem evaluates_iff
    (laws : CompatibleWithOutput (Γ := state.context) full output external supplier Valuation Rules)
    (cube : (Y.carrier (Pair).sort).At (Pair).degree) :
    DemandTerm.Eval rows Valuation (accepted.body.code.lower C) cube ↔
      (environment.host state.context).operand beta.inputs.methodValue cube := by
  obtain ⟨computed, evaluates, core, erased, observed⟩ :=
    native_realizes printing beta checked sites position atSite spelling accepted provides laws
  have coreExact := Option.some.inj (erased.symm.trans (native_erases printing beta))
  subst core
  constructor
  · intro found
    exact (TargetEvaluation.unique _ _ full.functional _ evaluates found) ▸ observed
  · intro found
    have selected := ((environment.host state.context).read_exact _ _).mpr observed
    have requested := ((environment.host state.context).read_exact _ _).mpr found
    exact Option.some.inj (selected.symm.trans requested) ▸ evaluates

end Native

section Guards

variable (added : Additions (J := J) earlier.table (Allocated.table (Token := Token) Expanded))
  (domainRead : NewRead (Before) Fresh added sortEq Assembly.classical)
  (caller : Signature.Context (Joined).signature
    ((Joined).signature.head (Allocated.appendedOp Expanded (Before) (Pair).beta)).inputs)

/-- Method reading itself needs no supplied guard. The later native
    check has exactly the inherited requirements of its checked tree. -/
theorem symbolic_licensed_iff :
    (symbolic printing beta checked sites position atSite spelling accepted).code.Licensed
      (AdaptiveSequential.scopedAppend earlier Fresh added domainRead).scope.domains C (AdaptiveGuards.Writer caller) ↔
      SignatureNestedInheritedGuardLicensing.Requirements earlier Fresh caller accepted.body.code :=
  SignatureNestedInheritedGuardLicensing.widen_licensed_iff earlier Fresh added domainRead caller accepted.body

end Guards

end
end NatCubical.Glue.Sections.SignatureStructuralInheritedMethod

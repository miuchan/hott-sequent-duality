import CubicalSignatureKaposiKovacsDisplayedComputedDoubleProductMotiveCheck

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample

open SignatureIdentityCompiler (Context Binder Arguments)
open SignatureSurface (Term SectionAt MemberAt Synthesized)
open SignatureKaposiKovacsSyntax (Scope Host RawTerm ExternalTheory)
open SignatureLexicalTypeClosure (Value)
open SignatureExternalProducts (Argument Product)
open SignatureKaposiKovacsDisplayedExternal (sourceDomain smallProduct)
open SignatureKaposiKovacsDisplayedDecodedSpine (CoreRead Reading)
open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead JRead)
open SignatureKaposiKovacsNativeProductResidual
open SignatureBasedJReplay (KernelResult kernelCheck kernel_reflexivity)
open StrictSmallDisplayedPaths (classify_change)

noncomputable section

open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode CodeWitness ScopeWeakening Locals)
open SignatureKaposiKovacsDisplayedInfinitaryCodes (abstractWitness abstractWitness_apply compile)
open SignatureKaposiKovacsDisplayedGeneralCodeMotive (openedScope openedDisplay openedErase)
open SignatureKaposiKovacsDisplayedGeneralCodeMotive
  (PathInput Checked methodCode method_code_evaluates readJ read_j_replays)
open SignatureKaposiKovacsDisplayedVaryingJ
  (displayedPointed promoteWitness universalPredicates evaluateUniversal evaluateUniversal_promote evaluate_universal_agrees)
open SignatureKaposiKovacsDisplayedCodeMotiveScope (opening_square motiveParameter)
open SignatureKaposiKovacsDisplayedExternal (arguments retain liftMap)
open SignatureKaposiKovacsDisplayedRecursiveArgument (predicate_agreement)
open SignatureKaposiKovacsDisplayedOlderPositive (PredicateAt)
open SignatureKaposiKovacsDisplayedInfinitaryCodes (FunctionContext bodyPredicateCode bodyPredicate evaluation display displayedCode)
open SignatureKaposiKovacsDisplayedGeneralCodeMotive (transported_member_read member_universe_chart erase_reflexive)
open SignatureKaposiKovacsDisplayedInfinitaryCodes (functionParameter productCode)

open SignatureKaposiKovacsDisplayedScopedEvaluation
  (Reader readCode readMember readCode_variable readMember_variable readCode_infinitaryProduct_succ readMember_codeJ_succ)
open SignatureKaposiKovacsDisplayedCodeMotiveScope (read_reflexive_path_replays readReflexivePath)

def nativePath : PathInput startCode startCode (.codeRefl (.variable 1)) :=
  PathInput.reflexive startCode rfl

def call : Checked.JCall checked startCode nativePath := ⟨kernel.result, kernel.kernelAt⟩

theorem exact_call :
    checked.readJCall startCode nativePath = some call := by
  unfold Checked.readJCall
  erw [Option.attach_eq_some _ ⟨kernel.result, kernel.kernelAt⟩]
  rfl

/-- The native and displayed eliminators choose the very same result. -/
theorem exact_displayed_function :
    readJ startCode checkedMotive displayedMethod startCode nativePath = some call.reading := by
  rw [read_j_replays startCode checkedMotive displayedMethod startCode nativePath checked]
  unfold Checked.readJ
  rw [exact_call]
  rfl

def reader : Reader host (scope := scope) erase where
  environment := ⟨fun
    | 1 => some startCode
    | _ => none, fun _ => none⟩
  roots := fun _ => none
  members
    | .variable 0 => some displayedMethod
    | _ => none
  paths := fun _ => none

abbrev opened := reader.openCode startCode
abbrev pulled := opened.openExternal external

theorem opened_local : opened.environment.locals 3 = some inMotive := by
  have moved := reader.environment.locals.weaken_lookup (ScopeWeakening.motive scope bind)
    (motiveParameter startCode) (opening_square startCode) 1
  have found : reader.environment.locals 1 = some startCode := rfl
  -- The lexical query is the original index plus the two actual motive slots.
  exact (moved.trans (congrArg (fun read => read.map (fun code =>
    code.weaken (ScopeWeakening.motive scope bind) (motiveParameter startCode) (opening_square startCode))) found))

theorem pulled_local : pulled.environment.locals 3 = some firstLeaf := by
  have moved := opened.environment.locals.weaken_lookup (ScopeWeakening.external shownScope external)
    shownArguments.family.projection leaf_square 3
  rw [opened_local] at moved
  exact moved

abbrev twice := pulled.openExternal innerExternal

theorem terminal_source : twice.codes (.variable 3) = some checkedTerminal := by
  have moved := pulled.environment.locals.weaken_lookup (ScopeWeakening.external innerScope innerExternal)
    innerArguments.family.projection inner_square 3
  rw [pulled_local] at moved
  have selected : twice.environment.locals 3 = some checkedTerminal := moved
  simp only [Reader.codes, selected, Option.orElse_some]

theorem scoped_inner_motive_reads (depth : Nat) : readCode (depth+1) pulled innerSource = some checkedLeaf :=
  readCode_infinitaryProduct_succ pulled depth inner_domain_reads
    (readCode_variable twice depth 3 terminal_source)

theorem scoped_motive_reads (depth : Nat) : readCode (depth+1+1) opened motiveSource = some checkedMotive :=
  readCode_infinitaryProduct_succ opened (depth+1) product_domain_reads (scoped_inner_motive_reads depth)

/-- The actual recursive scope evaluator rechecks the small-product
motive and computes its J result. -/
theorem scoped_function_reads (depth : Nat) :
    readMember (depth + 1 + 1 + 1) reader functionSource = some call.reading := by
  have annotation := readCode_variable reader (depth+1+1+1) 1 (value := startCode) rfl
  have methodRead := readMember_variable reader (depth+1+1+1) 0 (value := displayedMethod) rfl rfl
  refine readMember_codeJ_succ reader (depth+1+1) annotation methodRead annotation (scoped_motive_reads depth) ?_
    exact_displayed_function
  have pathRead : readReflexivePath startCode startCode (.codeRefl (.variable 1)) = some nativePath :=
    read_reflexive_path_replays (domain := startCode) rfl
  rw [pathRead]
  rfl
end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample

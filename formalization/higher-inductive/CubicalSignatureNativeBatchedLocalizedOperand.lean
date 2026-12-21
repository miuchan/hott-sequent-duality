import CubicalSignatureNativeBatchedComputedIdentity
import CubicalSignatureNativeResolvedInstalledCode

namespace NatCubical.Glue.Sections.SignatureNativeBatchedLocalizedOperand

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCodeJSpineArguments (Spine readOriginal)
open SignatureNativeJointApplicationPlan (Plan)
open SignatureNativeBatchedCodeJApplication (Prepare shared payload plan)
open SignatureNativeBatchedCodeJResolution (Call)
open SignatureNativeCommonArgumentSpine (Cut specialize)
open SignatureNativeInstalledUniverseSpines (Functions Operands reachedRestriction)
open SignatureNativeInstalledUniverseSpineReplay (initialCursor)
open SignatureNativeRawLocalizedCodeJInstalledProducer (TerminalRead terminalRead)
open SignatureNativeLocalizedPointSelection (Selection readAtCode)
open SignatureNativeLocalizedDecodedPoint (Checked resolved)
open SignatureNativeResolvedInstalledCode (readWithCuts readTerminal)


universe u
noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {source : RawTerm}

private def asPoint (common : Selection site)
    (read : SignatureNativeResolvedInstalledCode.Read (host := host) common source) : Checked host site source :=
  SignatureNativeLocalizedPointSelection.checked common read.native.endpoint read.native.motion
    read.native.certificate read.checked read.observes

private theorem terminal_from (common : Selection site) (native : TerminalRead common.resolution.arity)
    (candidate : Option (SignatureSurface.Term scope.total russellUniverse.{u}))
    (readCode : RawTerm.code host scope source = candidate) :
    ((readTerminal common native source).map (asPoint common)).map resolved =
      (candidate.attach.bind fun code => readAtCode common native.endpoint native.motion native.certificate
        (readCode.trans code.property)) := by
  unfold readTerminal
  cases candidate with
  | none =>
    rw [Option.attach_eq_none_iff.mpr readCode]
    rfl
  | some code =>
    rw [Option.attach_eq_some _ ⟨code, readCode⟩, Option.bind_some,
      Option.attach_eq_some _ ⟨code, rfl⟩, Option.bind_some]
    unfold readAtCode
    split <;> rfl

private theorem terminal_replays (common : Selection site) (native : TerminalRead common.resolution.arity)
    (spine : Spine host scope source) :
    ((readTerminal common native source).map (asPoint common)).map resolved =
      ((spine.evaluate.bind Host.asCode).attach.bind fun code =>
        readAtCode common native.endpoint native.motion native.certificate
          ((show RawTerm.code host scope source = spine.evaluate.bind Host.asCode from
            congrArg (fun p => p.bind Host.asCode) spine.elaborates).trans code.property)) :=
  terminal_from common native _ (congrArg (fun p => p.bind Host.asCode) spine.elaborates)

variable (functions : Functions host site) (operands : Operands host site)
  (spine : Spine host scope source) (selected : Plan (Call.source (host := host) (site := site)) spine.operands)

/-- Keep the actual lexical selected section and the original
    resolution before installing the ordinary decoded endpoint. -/
def readSpine : Option (Checked host site source) :=
  if selected.components.isEmpty then none else
    let common := shared selected.components
    (readWithCuts common functions operands source (selected.cuts (payload selected.components))).map
      (asPoint common)

/-- Forgetting the retained selection data gives precisely the previous
    batched installed declaration reader, with the same branch priority. -/
theorem readSpine_resolved :
    (readSpine functions operands spine selected).map resolved =
      SignatureNativeBatchedCodeJApplication.readSpine functions operands spine selected := by
  unfold readSpine SignatureNativeBatchedCodeJApplication.readSpine
  cases active : selected.components.isEmpty with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false, readWithCuts, spine.parsed, Option.bind_some]
    have ordered : (selected.cuts (payload selected.components)).map
        (fun x => Cut.operand (shared selected.components).resolution.toArgument x) = spine.operands :=
      Plan.cuts_written _ _
    rw (config := {transparency := .default}) [dite_eq_left ordered]
    cases stored : functions.atAddress spine.address with
    | none => rfl
    | some entry =>
      simp only [Option.bind_some]
      cases entered : specialize (shared selected.components).resolution.toArgument
        (reachedRestriction entry.program entry.route) (entry.program.coordinates.thenDo entry.route.coordinates)
        operands entry.program.steps (initialCursor entry.program entry.route entry.base)
        (selected.cuts (payload selected.components)) with
      | none => rfl
      | some cursor =>
        simp only [Option.bind_some]
        exact terminal_replays (shared selected.components)
          (terminalRead entry.program entry.route cursor (shared selected.components).supported) spine

/-- Read the original written application using the actual code-J
    preparation and the installed program, keeping its localization. -/
def query (prepare : Prepare host site) (source : RawTerm) : Option (Checked host site source) :=
  (readOriginal host scope source).bind fun spine => readSpine functions operands spine (plan prepare spine.plan)

theorem query_resolved (prepare : Prepare host site) (source : RawTerm) :
    (query functions operands prepare source).map resolved =
      SignatureNativeBatchedCodeJApplication.query prepare functions operands source := by
  unfold query SignatureNativeBatchedCodeJApplication.query
  cases readOriginal host scope source with
  | none => rfl
  | some spine => exact readSpine_resolved functions operands spine (plan prepare spine.plan)

section Runtime

open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureNativeCodeSlotResolver (Choices)
open SignatureNativeRawMemberSlotIdentityCompiler (State readAtState readMemberAtState)

variable {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (choices : Choices B host) (converts : ConversionReplay host.identity host.identity)
  (external : Kernel host host Admits) (applications : ApplicationReads host host Admits)
  (identity : ∀ base : Context.{u}, Admits (Map.identityMap base)) (state : State host site)

/-- Extract the genuine localized operand of a reached installed batch.
    Neither its selected section nor its terminal arguments need descend. -/
def readLocalizedOperand (source : RawTerm) : Option (Checked host site source) :=
  query state.universeSpines (readMemberAtState choices converts external applications state)
    (SignatureNativeBatchedComputedIdentity.prepare choices converts external applications identity state) source

theorem readLocalizedOperand_resolved (source : RawTerm) :
    (readLocalizedOperand choices converts external applications identity state source).map resolved =
      SignatureNativeBatchedCodeJApplication.query
        (SignatureNativeBatchedComputedIdentity.prepare choices converts external applications identity state)
        state.universeSpines (readMemberAtState choices converts external applications state) source :=
  query_resolved state.universeSpines (readMemberAtState choices converts external applications state)
    (SignatureNativeBatchedComputedIdentity.prepare choices converts external applications identity state) source

/-- This is the published original reached-state batched query, with
    the same motive openings, retained programs and lexical checker. -/
theorem reached_query_resolved (source : RawTerm) :
    (readLocalizedOperand choices converts external applications identity state source).map resolved =
      let read := readMemberAtState choices converts external applications state
      SignatureNativeRawInstalledLocalizedCodeJ.queryBatched choices state.codes state.certificates
        state.codePathSpines read read
        (fun {_ _ _ _ _ _} found center openedCodes =>
          SignatureNativeCodeJIdentityMotive.readAtWithTables converts external applications found center openedCodes read
            (identity scope.base) (SignatureNativeMotiveUniverseSpines.openedFunctions center state.universeSpines)
            (SignatureNativeMotiveDecodedSpines.openedFunctions center state.decodedSpines))
        state.universeSpines (readAtState choices converts external applications state) source :=
  readLocalizedOperand_resolved choices converts external applications identity state source

end Runtime

end
end NatCubical.Glue.Sections.SignatureNativeBatchedLocalizedOperand

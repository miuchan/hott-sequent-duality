import CubicalSignatureNativeRawComputedJInstallation
import CubicalSignatureNativePrefixRawCodeElimination

namespace NatCubical.Glue.Sections.SignatureNativeRawComputedJRetained

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureLexicalTypeClosure (Value)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeJSource (Elimination readCodeJ codeJ_exact)
open SignatureNativePrefixComputedCodeIdentitySource (Action code_of_j_argument)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativeGuardFibreCertificates (FibreCertificate)
open SignatureNativeRawCodeFrontend (CodeSlots Read)
open SignatureNativeRawComputedJInstallation (Checked Reader compile_decode)
open SignatureNativeRawTapeCompiler (Resolver compile)

universe u

noncomputable section

private abbrev written (producer start motive method endpoint proof : RawTerm) :=
  RawTerm.positiveApply producer (.codeJ start motive method endpoint proof)

/-- Keep the selected proof, prepared method, whole J call and actual
    positive application used to obtain a universe result. -/
structure Cut (host : Host.{u}) (scope : Scope.{u}) (producer start motive method endpoint proof : RawTerm) where
  argument : Elimination host scope start motive method endpoint proof
  function : Value scope.total
  functionRead : RawTerm.elaborate host scope producer = some function
  result : Value scope.total
  applied : Value.positiveApply host.identity function argument.output = some result
  code : Term scope.total russellUniverse.{u}
  codeRead : Host.asCode result = some code

def readCut (host : Host.{u}) (scope : Scope.{u}) (producer start motive method endpoint proof : RawTerm) :
    Option (Cut host scope producer start motive method endpoint proof) := do
  let argument ← readCodeJ host scope start motive method endpoint proof
  let function ← (RawTerm.elaborate host scope producer).attach
  let result ← (Value.positiveApply host.identity function.val argument.output).attach
  let code ← (Host.asCode result.val).attach
  return ⟨argument, function.val, function.property, result.val, result.property, code.val, code.property⟩

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {producer start motive method endpoint proof : RawTerm}

namespace Cut

variable (cut : Cut host scope producer start motive method endpoint proof)

theorem checked :
    RawTerm.code host scope (written producer start motive method endpoint proof) = some cut.code :=
  code_of_j_argument cut.functionRead cut.argument.checks cut.applied cut.codeRead

theorem replays : readCut host scope producer start motive method endpoint proof = some cut := by
  unfold readCut
  simp only [Option.bind_eq_bind, cut.argument.replays, Option.bind_some,
    Option.attach_eq_some _ ⟨cut.function, cut.functionRead⟩,
    Option.attach_eq_some _ ⟨cut.result, cut.applied⟩,
    Option.attach_eq_some _ ⟨cut.code, cut.codeRead⟩]
  cases cut
  rfl

theorem complete {code : Term scope.total russellUniverse.{u}}
    (accepted : RawTerm.code host scope (written producer start motive method endpoint proof) = some code) :
    ∃ chosen : Cut host scope producer start motive method endpoint proof,
      readCut host scope producer start motive method endpoint proof = some chosen ∧ chosen.code = code := by
  change (RawTerm.elaborate host scope (.positiveApply producer (.codeJ start motive method endpoint proof))).bind Host.asCode =
    some code at accepted
  obtain ⟨result, resultAt, readAt⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨function, argument, functionAt, argumentAt, cutAt⟩ :=
    (RawTerm.positive_apply_iff host scope producer (.codeJ start motive method endpoint proof) result).mp resultAt
  obtain ⟨elimination, _, rfl⟩ := codeJ_exact.mp argumentAt
  let chosen : Cut host scope producer start motive method endpoint proof :=
    ⟨elimination, function, functionAt, result, cutAt, code, readAt⟩
  exact ⟨chosen, chosen.replays, rfl⟩

private theorem code_names {slot : Nat} (old : Read host site (.variable slot))
    (same : old.tree.evaluate.code.name = cut.code.name) (X : P.models.Obj) :
    (old.tree.evaluate.endpoint.family X).classify = (site.chart X).thenMap cut.code.name :=
  (Russell.classify_decodeFibrant _).trans (congrArg (site.chart X).thenMap same)

def meaning {slot : Nat} (old : Read host site (.variable slot))
    (same : old.tree.evaluate.code.name = cut.code.name) :
    Meaning host site (written producer start motive method endpoint proof) :=
  ⟨cut.code, cut.checked, Action.ofEndpoint site old.tree.evaluate.endpoint (cut.code_names old same)⟩

theorem endpoint_exact {slot : Nat} (old : Read host site (.variable slot))
    (same : old.tree.evaluate.code.name = cut.code.name) :
    (cut.meaning old same).endpoint = old.tree.evaluate.endpoint :=
  Action.ofEndpoint_exact site old.tree.evaluate.endpoint (cut.code_names old same)

/-- The original checked syntax keeps the exact geometry of a retained
    code only when their complete Russell names agree. -/
def retained {slot : Nat} (old : Read host site (.variable slot))
    (same : old.tree.evaluate.code.name = cut.code.name)
    (cert : FibreCertificate (P := P) old.tree.evaluate.endpoint (old.tree.motions old.leaves)) :
    Checked host site (written producer start motive method endpoint proof) := by
  let motion : Motions (cut.meaning old same).endpoint := (cut.endpoint_exact old same).symm ▸ old.tree.motions old.leaves
  refine ⟨Read.known (cut.meaning old same) motion, ?_⟩
  change FibreCertificate (P := P) (cut.meaning old same).endpoint motion
  exact cert.changeEndpoint (cut.endpoint_exact old same).symm

theorem retained_motion {slot : Nat} (old : Read host site (.variable slot))
    (same : old.tree.evaluate.code.name = cut.code.name)
    (cert : FibreCertificate (P := P) old.tree.evaluate.endpoint (old.tree.motions old.leaves)) :
    HEq ((cut.retained old same cert).1.tree.motions (cut.retained old same cert).1.leaves)
      (old.tree.motions old.leaves) :=
  eqRec_heq _ _

end Cut

abbrev Certificates (host : Host.{u}) (site : Site P.paths scope) :=
  ∀ {slot : Nat} (old : Read host site (.variable slot)),
    Option (FibreCertificate (P := P) old.tree.evaluate.endpoint (old.tree.motions old.leaves))

variable (slots : CodeSlots host site) (certificates : Certificates host site)

private def atSlot (cut : Cut host scope producer start motive method endpoint proof) (slot : Nat) :
    Option (Checked host site (written producer start motive method endpoint proof)) := by
  classical
  exact (slots.variableAt slot).bind fun previous =>
    if same : previous.tree.evaluate.code.name = cut.code.name then
      (certificates previous).map (cut.retained previous same)
    else none

def read (source : RawTerm) : Option (Checked host site source) :=
  match source with
  | .positiveApply producer (.codeJ start motive method endpoint proof) =>
    match readCut host scope producer start motive method endpoint proof with
    | none => none
    | some cut => (List.range scope.locals.length).findSome? (atSlot slots certificates cut)
  | _ => none

private theorem address_exists {slot : Nat} (previous : Read host site (.variable slot)) :
    slot < scope.locals.length := by
  apply Nat.lt_of_not_ge
  intro missing
  have checked := previous.tree.checked
  change (scope.locals[slot]?).bind Host.asCode = some _ at checked
  rw [List.getElem?_eq_none missing] at checked
  cases checked

/-- A retained code reached at any address is enough when its actual
    certificate is available and its exact name is the result of the cut. -/
theorem read_complete (cut : Cut host scope producer start motive method endpoint proof)
    {slot : Nat} {old : Read host site (.variable slot)} (found : slots.variableAt slot = some old)
    (same : old.tree.evaluate.code.name = cut.code.name)
    {cert : FibreCertificate (P := P) old.tree.evaluate.endpoint (old.tree.motions old.leaves)}
    (supported : certificates old = some cert) :
    (read slots certificates (written producer start motive method endpoint proof)).isSome := by
  have picked : atSlot slots certificates cut slot = some (cut.retained old same cert) := by
    simp only [atSlot, found, Option.bind_some, dite_eq_left same, supported, Option.map_some]
  simp only [written, read, cut.replays]
  exact List.findSome?_isSome_iff.mpr ⟨slot, List.mem_range.mpr (address_exists old), by simp [picked]⟩

section Resolver

variable (native : Resolver B host)
  (codeSlots : ∀ {Q : Prefix B} {current : Scope.{u}} {here : Site Q.paths current},
    native.State here → CodeSlots host here)
  (available : ∀ {Q : Prefix B} {current : Scope.{u}} {here : Site Q.paths current},
    native.State here → Certificates host here)

abbrev reader : Reader native :=
  fun state => read (codeSlots state) (available state)

/-- Install the automatically selected computed declaration through the
    real native compiler, at the current state and with its normal suffix. -/
abbrev resolver : Resolver B host :=
  SignatureNativeRawComputedJInstallation.withReader native (reader native codeSlots available)

theorem compile_present (state : native.State site) (cut : Cut host scope producer start motive method endpoint proof)
    {slot : Nat} {old : Read host site (.variable slot)} (found : (codeSlots state).variableAt slot = some old)
    (same : old.tree.evaluate.code.name = cut.code.name)
    {cert : FibreCertificate (P := P) old.tree.evaluate.endpoint (old.tree.motions old.leaves)}
    (supported : available state old = some cert) :
    (compile (resolver native codeSlots available) site state
      [.decode (written producer start motive method endpoint proof)]).isSome := by
  obtain ⟨checked, selected⟩ := Option.isSome_iff_exists.mp
    (read_complete (codeSlots state) (available state) cut found same supported)
  rw [compile_decode native (reader native codeSlots available) state selected []]
  rfl

end Resolver
end
end NatCubical.Glue.Sections.SignatureNativeRawComputedJRetained

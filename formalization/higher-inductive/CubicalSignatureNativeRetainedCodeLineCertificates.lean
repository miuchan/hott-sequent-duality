import CubicalSignatureNativeCodeSlotResolver

namespace NatCubical.Glue.Sections.SignatureNativeRetainedCodeLineCertificates

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixComputedCodeIdentitySource (Action oldSite)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeLineEndpointPaths (ExactPaths ready)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointPathNames (Naming Request)
open SignatureNativePrefixDecodedDeclarationCertificates (Certificate Requirements synthesize)
open SignatureNativePrefixCodeLineCertificates (PathRequirements synthesizePaths)
open SignatureNativeMixedCodeLineEvaluated (Endpoints)
open SignatureNativeCheckedMixedTelescope (lineEnds lineHeader lineNext lineBind)
open SignatureNativeRawCodeFrontend (CodeSlots Read elaborateWithMotions)
open SignatureNativeRawTapeCompiler (RepresentedLine Head)

universe u

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {K : Context.{u}} {P : Prefix K} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {first last : RawTerm} {low : Meaning host site first} {high : Meaning host site last}
  (installed : Endpoints P (lineEnds low high))

private abbrev earlierSite : Site (lineNext installed).paths scope :=
  oldSite site (lineHeader low high) low.action high.action (fun f => ready f installed.paths)

private def earlierEndpoint (entry : Endpoint site.input) : Endpoint (earlierSite installed).input where
  family X := entry.family X.old
  change f := entry.change f.native.old
  map_id X := entry.map_id X.old
  map_comp f g := entry.map_comp f.native.old g.native.old

/-- Restrict to the actual earlier arrow of the installed code-line
    prefix. All four fields read the chosen earlier path exactly. -/
theorem endpoint_paths {entry : Endpoint site.input} (paths : ExactPaths entry) :
    ExactPaths (earlierEndpoint installed entry) :=
  ⟨fun f => paths.family f.native.old, fun f => paths.lower f.native.old,
    fun f => paths.upper f.native.old, fun f => paths.graph f.native.old⟩

private def earlierMotions {entry : Endpoint site.input} (motion : Motions entry) : Motions (earlierEndpoint installed entry) where
  value f := motion.value f.native.old
  projects f := motion.projects f.native.old
  lower f := motion.lower f.native.old
  upper f := motion.upper f.native.old
  graph f := motion.graph f.native.old

private def oldRequest {entry : Endpoint site.input} {X Y : (lineNext installed).models.Obj}
    (f : (lineNext installed).models.Hom X Y) {A : Context.{u}}
    (request : Request (earlierEndpoint installed entry) f A) : Request entry f.native.old A :=
  ⟨request.base, request.cap, request.full, request.cap_over, request.full_over, request.starts⟩

private def earlierCertificate {entry : Endpoint site.input} {motion : Motions entry}
    (known : Certificate (P := P) entry motion) : Certificate (P := lineNext installed)
      (earlierEndpoint installed entry) (earlierMotions installed motion) where
  naming := {
    value {_ _} f {_} request := known.naming.value f.native.old (oldRequest installed f request)
    atBase {_ _} f {_} request := known.naming.atBase f.native.old (oldRequest installed f request)
    atCap {_ _} f {_} request := known.naming.atCap f.native.old (oldRequest installed f request)
    atFull {_ _} f {_} request := known.naming.atFull f.native.old (oldRequest installed f request)
    ext f := known.naming.ext f.native.old }
  support a b fib := known.support a.native.old b.native.old fib.1
  terminal := known.terminal

/-- The evidence needed by the ordinary untyped code-line head for one
    actual read. -/
structure SupportedRead {P : Prefix K} {scope : Scope.{u}} {site : Site P.paths scope} {written : RawTerm}
    (value : Read host site written) where
  inputs : Requirements value.tree value.leaves
  paths : PathRequirements value.tree

/-- A table witnessing one actual already checked lexical read. -/
def singleSlot (slot : Nat) (value : Read host site (.variable slot)) : CodeSlots host site where
  variableAt address := if same : slot = address then some (same ▸ value) else none

theorem singleton_lookup (slot : Nat) (value : Read host site (.variable slot)) :
    (singleSlot slot value).variableAt slot = some value := by
  simp [singleSlot]

private theorem appended_present (slot : Nat) (value : Read host site (.variable slot)) :
    ((CodeSlots.codeLineAppend (singleSlot slot value) installed).variableAt (slot+1)).isSome = true := by
  simp only [CodeSlots.codeLineAppend, singleton_lookup, Option.map_some, Option.isSome_some]

/-- Read the retained variable by the original successor table itself. -/
def appended (slot : Nat) (value : Read host site (.variable slot)) :
    Read (P := lineNext installed) host (lineBind installed) (.variable (slot+1)) :=
  ((CodeSlots.codeLineAppend (singleSlot slot value) installed).variableAt (slot+1)).get
    (appended_present installed slot value)

/-- The singleton probe returns precisely the value in any actual table
    with the same prior slot. The other slots play no part in this read. -/
theorem appended_reads (slots : CodeSlots host site) {slot : Nat} {value : Read host site (.variable slot)}
    (found : slots.variableAt slot = some value) :
    (CodeSlots.codeLineAppend slots installed).variableAt (slot+1) = some (appended installed slot value) := by
  simp only [appended, CodeSlots.codeLineAppend, found, singleton_lookup, Option.map_some, Option.get_some]

private def earlierMeaning {slot : Nat} (value : Read host site (.variable slot)) :
    Meaning host (earlierSite installed) (.variable slot) :=
  ⟨value.tree.evaluate.code, value.tree.checked,
    Action.ofEndpoint (earlierSite installed) (earlierEndpoint installed value.tree.evaluate.endpoint)
      (fun _ => Russell.classify_decodeFibrant _)⟩

private theorem earlierMeaning_endpoint {slot : Nat} (value : Read host site (.variable slot)) :
    (earlierMeaning installed value).endpoint = earlierEndpoint installed value.tree.evaluate.endpoint :=
  Action.ofEndpoint_exact (earlierSite installed) (earlierEndpoint installed value.tree.evaluate.endpoint)
    (fun _ => Russell.classify_decodeFibrant _)

private def earlierMeaningCertificate {slot : Nat} (value : Read host site (.variable slot))
    (known : SupportedRead value) :=
  (earlierCertificate installed (synthesize value.tree value.leaves known.inputs)).changeEndpoint
    (earlierMeaning_endpoint installed value).symm

/-- Retention after a code-line binder carries all four path equations,
    naming, chosen matching pullbacks and the actual terminal family. -/
def appended_support {slot : Nat} (value : Read host site (.variable slot)) (known : SupportedRead value) :
    SupportedRead (appended installed slot value) := by
  unfold appended
  simp only [CodeSlots.codeLineAppend, singleton_lookup, Option.map_some, Option.get_some]
  refine ⟨earlierMeaningCertificate installed value known, ?_⟩
  change ExactPaths (earlierMeaning installed value).endpoint
  exact (earlierMeaning_endpoint installed value).symm ▸
    endpoint_paths installed (synthesizePaths value.tree known.paths)


section Slots

variable (slots : CodeSlots host site)

/-- The old certificate belongs to the actual value returned at its
    lexical address. A missing entry imposes no obligation. -/
structure SupportedSlots where
  evidence : ∀ {slot : Nat} {value : Read host site (.variable slot)}, slots.variableAt slot = some value → SupportedRead value

/-- Propagate the certificates through the original successor slot table.
    The newly introduced path occupies slot zero and is not a code. -/
def supportedAppend (known : SupportedSlots slots) : SupportedSlots (CodeSlots.codeLineAppend slots installed) where
  evidence {slot} {value} found := by
    cases slot with
    | zero => cases found
    | succ slot =>
      cases old : slots.variableAt slot with
      | none => simp [CodeSlots.codeLineAppend, old] at found
      | some previous =>
        have same := Option.some.inj (found.symm.trans (appended_reads installed slots old))
        subst value
        exact appended_support installed previous (known.evidence old)

end Slots

section RawHead

variable {base : Context.{u}} {origin : Prefix base} {localScope : Scope.{u}}
  {atSite : Site origin.paths localScope} (slots : CodeSlots host atSite) (support : SupportedSlots slots)

/-- Install two already read codes with the synthesized signed Kan repair. -/
def checkedOperands {first last : RawTerm} (lower : Read host atSite first) (upper : Read host atSite last)
    (before : SupportedRead lower) (after : SupportedRead upper) : RepresentedLine host atSite first last :=
  ⟨lower.tree, upper.tree,
    SignatureNativePrefixCodeLineKanRealignment.checkedLine lower.tree upper.tree lower.leaves upper.leaves
      before.inputs after.inputs before.paths after.paths⟩

private def pairReads {A B C : Type _} (left : Option A) (right : Option B)
    (build : ∀ {a b}, left = some a → right = some b → C) : Option C :=
  match left, right with
  | some _, some _ => some (build rfl rfl)
  | _, _ => none

/-- Read both operands using the ordinary raw front end. Their stored
    certificates select the actual endpoint diagrams and allow the
    synthesized signed Kan repair on both native matching cones. -/
def variableLine (left right : Nat) : Option (RepresentedLine host atSite (.variable left) (.variable right)) :=
  pairReads (elaborateWithMotions slots (.variable left)) (elaborateWithMotions slots (.variable right))
    (fun {lower upper} first next => checkedOperands lower upper (support.evidence first) (support.evidence next))

/-- The resolved declaration is the ordinary raw tape's code-line head. -/
def variableHead (left right : Nat) :
    Option (Head host atSite (.codeIdentity (.variable left) (.variable right))) :=
  (variableLine slots support left right).map Head.codeLine

private theorem paired_isSome {A B C : Type _} (left : Option A) (right : Option B)
    (build : ∀ {a b}, left = some a → right = some b → C) :
    (pairReads left right build).isSome = (left.isSome && right.isSome) := by
  cases left <;> cases right <;> rfl

/-- There is no extra rejection at a certified variable pair after both
    actual raw lookups have found a code. -/
theorem variableHead_present (left right : Nat) :
    (variableHead slots support left right).isSome =
      ((slots.variableAt left).isSome && (slots.variableAt right).isSome) := by
  simp only [variableHead, Option.isSome_map, variableLine, elaborateWithMotions]
  exact paired_isSome (slots.variableAt left) (slots.variableAt right)
    (fun {lower upper} first next => checkedOperands lower upper (support.evidence first) (support.evidence next))

end RawHead

/-- An arbitrary following code identity of two retained variables is
    compiled at the actual new prefix and raw shifted addresses. -/
theorem retained_head {slots : CodeSlots host site} (known : SupportedSlots slots) {left right : Nat}
    {before : Read host site (.variable left)} {after : Read host site (.variable right)}
    (foundLeft : slots.variableAt left = some before) (foundRight : slots.variableAt right = some after) :
    (variableHead (CodeSlots.codeLineAppend slots installed) (supportedAppend installed slots known)
      (left+1) (right+1)).isSome := by
  rw [variableHead_present, appended_reads installed slots foundLeft, appended_reads installed slots foundRight]
  rfl

end
end NatCubical.Glue.Sections.SignatureNativeRetainedCodeLineCertificates

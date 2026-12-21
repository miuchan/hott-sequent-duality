import CubicalSignatureNativeRetainedCodeLineCertificates
import CubicalSignatureNativeNamedCodeSlotRetention
import CubicalSignatureNativeRetainedSlotCertificates
import CubicalSignatureNativeResolvedCodeSlotCertificates
import CubicalSignatureNativeLoweredCodeSlotCertificates

namespace NatCubical.Glue.Sections.SignatureNativeSupportedCodeLineResolver

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType RawSignature checkSignature)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixCodeLineEndpointPaths (ExactPaths)
open SignatureNativePrefixCodeLineEndpointSubstitution (exactPaths)
open SignatureNativePrefixCodeLineCertificates (synthesizePaths)
open SignatureNativePrefixDecodedDeclarationCertificates (synthesize)
open SignatureNativePrefixGuardedEndpointSource
  (Boundary Declaration next bind weakenMeaning weakenMeaning_endpoint retainVariable retainVariable_endpoint retainVariable_motions forgetSlot)
open SignatureNativePrefixGuardedEndpoints (weakenEndpoint)
open SignatureNativeRetainedCodeLineCertificates (SupportedRead SupportedSlots supportedAppend variableLine variableHead_present)
open SignatureNativeCodeSlotResolver (Choices underLowered underResolvedEndpoint underResolvedLine resolvedLineRetained
  underResolvedLine_retained)
open SignatureNativeRawCodeFrontend (CodeSlots Read)
open SignatureNativeRawTapeCompiler (Head RepresentedLine ResolvedEndpoint Resolver readHead)

universe u

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {K : Context.{u}} {P : Prefix K} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  (slots : CodeSlots host site)

/-- The new universe provides both kinds of evidence for its slot.
    Previously certified slots retain their earlier evidence. -/
def universeSupport (known : SupportedSlots slots) : SupportedSlots slots.underUniverse where
  evidence {slot} {value} found := by
    cases slot with
    | zero =>
      have same := Option.some.inj (found.symm.trans (slots.universe_fresh))
      subst value
      exact ⟨PUnit.unit, True.intro⟩
    | succ slot =>
      cases old : slots.variableAt slot with
      | none =>
        simp only [slots.universe_retained, old, Option.map_none] at found
        cases found
      | some previous =>
        have selected := (slots.universe_retained slot).trans (congrArg _ old)
        have same := Option.some.inj (found.symm.trans selected)
        subst value
        exact ⟨(known.evidence old).inputs, (known.evidence old).paths⟩

section Guarded

variable {written : RawTerm} {declared : Meaning host site written} {motion : Motions declared.endpoint}
  {boundary : Boundary declared motion} (head : Declaration declared motion boundary)

private theorem earlier_paths {written : RawTerm} (earlier : Meaning host site written)
    (known : ExactPaths earlier.endpoint) : ExactPaths (weakenMeaning head earlier).endpoint :=
  (weakenMeaning_endpoint head earlier).symm ▸
    ⟨fun f => known.family f.old, fun f => known.lower f.old, fun f => known.upper f.old, fun f => known.graph f.old⟩

private def retainedRead {slot : Nat} (before : Read host site (.variable slot)) :
    Read (P := next head) host (bind head) (.variable (slot+1)) :=
  Read.known (retainVariable head before.tree.evaluate)
    (retainVariable_motions head before.tree.evaluate (before.tree.motions before.leaves))

private theorem retained_read {slot : Nat} {before : Read host site (.variable slot)}
    (found : slots.variableAt slot = some before) :
    (slots.guardedAppend head).variableAt (slot+1) = some (retainedRead head before) := by
  simp only [CodeSlots.guardedAppend, found, Option.map_some]
  rfl

private def retainedSupport {slot : Nat} (before : Read host site (.variable slot)) (known : SupportedRead before) :
    SupportedRead (retainedRead head before) where
  inputs := SignatureNativeRetainedSlotCertificates.retained head before.tree.evaluate
    (synthesize before.tree before.leaves known.inputs)
  paths := by
    change ExactPaths (retainVariable head before.tree.evaluate).endpoint
    exact (retainVariable_endpoint head before.tree.evaluate).symm ▸
      exactPaths (weakenMeaning head before.tree.evaluate).endpoint (forgetSlot head).arity
        (earlier_paths head before.tree.evaluate (synthesizePaths before.tree known.paths))

/-- An actually installed guarded head retains both certificates for
    every older universe code in the original successor table. -/
def guardedSupport (known : SupportedSlots slots) : SupportedSlots (slots.guardedAppend head) where
  evidence {slot} {value} found := by
    cases slot with
    | zero => cases found
    | succ slot =>
      cases old : slots.variableAt slot with
      | none =>
        simp only [CodeSlots.guardedAppend, old, Option.map_none] at found
        cases found
      | some previous =>
        have same := Option.some.inj (found.symm.trans (retained_read slots head old))
        subst value
        exact retainedSupport head previous (known.evidence old)

end Guarded

section ResolvedLine

open SignatureNativeLocalizedDecodedPoint (Checked)
open SignatureNativeResolvedCodeIdentityInstallation (restriction coordinates)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointPathNames (Request Naming)
open SignatureNativePrefixEndpointTotals (total)
open SignatureNativePrefixRestrictions (identity_motion)
open SignatureNativeRetainedWrittenBoundaries (endpoint motions)
open SignatureNativePrefixDecodedDeclarationCertificates (Certificate)
open SignatureNativeRestrictedCodeSlots (inherited inherited_endpoint)

variable {first last : RawTerm} (lower : Checked host site first) (upper : Checked host site last)

private abbrev installed := SignatureNativeResolvedCodeIdentityInstallation.next lower upper

private def oldShape (S : Shape P.paths) : Shape (installed lower upper).paths where
  space X := S.space X.old
  change f := S.change f.native.old
  change_id X := S.change_id X.old
  change_comp f g := S.change_comp f.native.old g.native.old
  motion f := S.motion f.native.old
  motion_lower f := S.motion_lower f.native.old
  motion_upper f := S.motion_upper f.native.old
  motion_graph f := S.motion_graph f.native.old

private theorem shape_eq {Q : Prefix K} {S T : Shape Q.paths}
    (space : S.space = T.space) (change : HEq (@S.change) (@T.change))
    (motion : HEq (@S.motion) (@T.motion)) : S = T := by
  cases S
  cases T
  cases space
  cases change
  cases motion
  rfl

private theorem oldShape_exact (S : Shape P.paths) :
    (restriction lower upper).shape S = oldShape lower upper S := by
  refine shape_eq rfl HEq.rfl ?_
  apply heq_of_eq
  funext X Y f
  exact identity_motion (S := S) f.native.old

private def oldEndpoint {S : Shape P.paths} (entry : Endpoint S) : Endpoint (oldShape lower upper S) where
  family X := entry.family X.old
  change f := entry.change f.native.old
  map_id X := entry.map_id X.old
  map_comp f g := entry.map_comp f.native.old g.native.old

private theorem endpoint_eq {Q : Prefix K} {S T : Shape Q.paths} (same : S = T)
    {before : Endpoint S} {after : Endpoint T} (family : HEq before.family after.family)
    (change : HEq (@before.change) (@after.change)) : HEq before after := by
  cases same
  cases before
  cases after
  cases family
  cases change
  rfl

private theorem changePaths {Q : Prefix K} {S T : Shape Q.paths} (same : S = T)
    {before : Endpoint S} {after : Endpoint T} (equal : HEq before after) (paths : ExactPaths after) :
    ExactPaths before := by
  cases same
  cases equal
  exact paths

private theorem resolvedLine_paths {S : Shape P.paths} {entry : Endpoint S} (known : ExactPaths entry) :
    ExactPaths (endpoint (restriction lower upper) entry) :=
  let same := oldShape_exact lower upper S
  changePaths same (endpoint_eq same HEq.rfl HEq.rfl (before := endpoint (restriction lower upper) entry)
    (after := oldEndpoint lower upper entry))
    ⟨fun f => known.family f.native.old, fun f => known.lower f.native.old,
      fun f => known.upper f.native.old, fun f => known.graph f.native.old⟩

private theorem oldMotion {S : Shape P.paths} {entry : Endpoint S} (m : Motions entry)
    {X Y : (installed lower upper).models.Obj} (f : (installed lower upper).models.Hom X Y) :
    (motions (restriction lower upper) m).value f = m.value f.native.old :=
  identity_motion (S := total entry m) f.native.old

private def oldRequest {S : Shape P.paths} {entry : Endpoint S} {X Y : (installed lower upper).models.Obj}
    (f : (installed lower upper).models.Hom X Y) {A : Context.{u}}
    (request : Request (endpoint (restriction lower upper) entry) f A) :
    Request entry f.native.old A :=
  ⟨request.base, request.cap, request.full, request.cap_over,
    request.full_over.trans (congrArg request.base.thenMap (identity_motion (S := S) f.native.old)),
    request.starts⟩

private def resolvedLine_naming {S : Shape P.paths} {entry : Endpoint S} {m : Motions entry}
    (named : Naming entry m) :
    Naming (endpoint (restriction lower upper) entry) (motions (restriction lower upper) m) where
  value {_ _} f {_} request := named.value f.native.old (oldRequest lower upper f request)
  atBase {_ _} f {_} request := named.atBase f.native.old (oldRequest lower upper f request)
  atCap {_ _} f {_} request := named.atCap f.native.old (oldRequest lower upper f request)
  atFull {_ _} f {_} request :=
    (congrArg (named.value f.native.old (oldRequest lower upper f request)).thenMap
      (oldMotion lower upper m f)).trans (named.atFull f.native.old (oldRequest lower upper f request))
  ext {_ _} f {_ _ _} base cap full :=
    named.ext f.native.old base cap (by simpa only [oldMotion lower upper m f] using full)

private def resolvedLine_certificate {S : Shape P.paths} {entry : Endpoint S} {m : Motions entry}
    (known : Certificate (P := P) entry m) :
    Certificate (P := installed lower upper) (endpoint (restriction lower upper) entry)
      (motions (restriction lower upper) m) where
  naming := resolvedLine_naming lower upper known.naming
  support a b fib := known.support a.native.old b.native.old fib.1
  terminal := known.terminal

private def resolvedLine_retainedSupport {slot : Nat} (before : Read host site (.variable slot))
    (known : SupportedRead before) : SupportedRead (resolvedLineRetained lower upper before) where
  inputs := (resolvedLine_certificate lower upper (synthesize before.tree before.leaves known.inputs)).changeEndpoint
    (inherited_endpoint (restriction lower upper) (coordinates lower upper) before).symm
  paths := by
    change ExactPaths (inherited (restriction lower upper) (coordinates lower upper) before).endpoint
    exact (inherited_endpoint (restriction lower upper) (coordinates lower upper) before).symm ▸
      resolvedLine_paths lower upper (synthesizePaths before.tree known.paths)

/-- Preserve whole path names, exact path diagrams, and matching
    certificates when earlier codes shift past a resolved code line. -/
def resolvedLineSupport (known : SupportedSlots slots) : SupportedSlots (underResolvedLine lower upper slots) where
  evidence {slot} {value} found := by
    cases slot with
    | zero => cases found
    | succ slot =>
      cases old : slots.variableAt slot with
      | none =>
        simp only [underResolvedLine, SignatureNativeRestrictedCodeSlots.append, old, Option.map_none] at found
        cases found
      | some previous =>
        have same := Option.some.inj (found.symm.trans (underResolvedLine_retained lower upper slots old))
        subst value
        exact resolvedLine_retainedSupport lower upper previous (known.evidence old)

end ResolvedLine

/-- Semantic endpoint evidence accompanies the original slot table
    when it is available. The ordinary resolver remains the fallback. -/
structure State (host : Host.{u}) (site : Site P.paths scope) where
  slots : CodeSlots host site
  supported : Option (SupportedSlots slots)

private def emptySupport {A : Context.{u}} (site : Site P.paths (Scope.empty A)) : SupportedSlots (CodeSlots.empty (host := host) site) :=
  ⟨fun impossible => by cases impossible⟩

/-- An empty lexical table needs no operand evidence. -/
def initial {A : Context.{u}} (site : Site P.paths (Scope.empty A)) : State host site where
  slots := CodeSlots.empty site
  supported := some (emptySupport site)

private def localLine (state : State host site) :
    (first last : RawTerm) → Option (RepresentedLine host site first last)
  | .variable first, .variable last =>
    state.supported.bind fun known => variableLine state.slots known first last
  | _, _ => none

private def advance (state : State host site) {written : RawType} (head : Head host site written) : State host head.bound :=
  match head with
  | .universe => ⟨state.slots.underUniverse, state.supported.map (universeSupport state.slots)⟩
  | .represented field => ⟨state.slots.guardedAppend field.declaration,
    state.supported.map (guardedSupport state.slots field.declaration)⟩
  | .codeLine line => ⟨state.slots.codeLineAppend line.conditions,
    state.supported.map (supportedAppend line.conditions state.slots)⟩
  | .namedCodeLine installed => ⟨SignatureNativeNamedCodeSlotRetention.append installed state.slots,
    state.supported.map (SignatureNativeNamedCodeSlotRetention.supported installed state.slots)⟩
  | .resolvedCodeLine lower upper => ⟨underResolvedLine lower upper state.slots,
    state.supported.map (resolvedLineSupport state.slots lower upper)⟩
  | .lowered found => ⟨underLowered found.result state.slots,
    state.supported.map (SignatureNativeLoweredCodeSlotCertificates.loweredSupport found.result state.slots)⟩
  | .resolvedEndpoint found => ⟨underResolvedEndpoint found state.slots,
    state.supported.map (SignatureNativeResolvedCodeSlotCertificates.resolvedSupport found state.slots)⟩

/-- Use certified actual variable reads for a code-line head, retaining
    the original compiler's queries and fallback for all other shapes. -/
def resolver (choices : Choices K host) : Resolver K host where
  State := State host
  queries state := choices.binders state.slots
  represented state := SignatureNativeCodeSlotResolver.represented choices state.slots
  codeLine state first last := (localLine state first last).orElse
    (fun _ => SignatureNativeCodeSlotResolver.codeLine choices state.slots first last)
  advance := fun {_ _ _ _} state head => advance state head
  resolvedEndpoint state := choices.resolvedEndpoint state.slots

/-- The ordinary raw tape can read a retained code line from the actual
    automatic operand table without a new local endpoint or path query. -/
theorem head_present (choices : Choices K host) (known : SupportedSlots slots) {left right : Nat}
    (before : (slots.variableAt left).isSome) (after : (slots.variableAt right).isSome) :
    (readHead (resolver choices) (⟨slots, some known⟩ : State host site)
      (.codeIdentity (.variable left) (.variable right))).isSome := by
  have available : (variableLine slots known left right).isSome = true := by
    have found := variableHead_present slots known left right
    simp only [SignatureNativeRetainedCodeLineCertificates.variableHead, Option.isSome_map, before, after, Bool.and_self] at found
    exact found
  cases selected : variableLine slots known left right with
  | none => simp only [selected, Option.isSome_none, Bool.false_eq_true] at available
  | some field => simp only [readHead, resolver, localLine, Option.bind_some, selected, Option.orElse_some, Option.isSome_some]

/-- The same ordinary resolver accepts the following code identity after
    an actual resolved endpoint, using the original shifted lookup. -/
theorem afterResolved_present (choices : Choices K host) (known : SupportedSlots slots)
    {written : RawTerm} (head : ResolvedEndpoint host site written) {left right : Nat}
    {before : Read host site (.variable left)} {after : Read host site (.variable right)}
    (foundLeft : slots.variableAt left = some before) (foundRight : slots.variableAt right = some after) :
    (readHead (resolver choices) ((resolver choices).advance ⟨slots, some known⟩ (.resolvedEndpoint head))
      (.codeIdentity (.variable (left+1)) (.variable (right+1)))).isSome := by
  apply head_present (underResolvedEndpoint head slots) choices
    (SignatureNativeResolvedCodeSlotCertificates.resolvedSupport head slots known)
  · rw [SignatureNativeResolvedCodeSlotCertificates.appended_reads head slots foundLeft]
    rfl
  · rw [SignatureNativeResolvedCodeSlotCertificates.appended_reads head slots foundRight]
    rfl

/-- The ordinary head reader also accepts a further code identity after
    a code-line installation, retaining both old selected operands. -/
theorem afterCodeLine_present (choices : Choices K host) (known : SupportedSlots slots)
    {first last : RawTerm} (head : RepresentedLine host site first last) {left right : Nat}
    {before : Read host site (.variable left)} {after : Read host site (.variable right)}
    (foundLeft : slots.variableAt left = some before) (foundRight : slots.variableAt right = some after) :
    (readHead (resolver choices) ((resolver choices).advance ⟨slots, some known⟩ (.codeLine head))
      (.codeIdentity (.variable (left+1)) (.variable (right+1)))).isSome := by
  apply head_present (slots.codeLineAppend head.conditions) choices (supportedAppend head.conditions slots known)
  · rw [SignatureNativeRetainedCodeLineCertificates.appended_reads head.conditions slots foundLeft]
    rfl
  · rw [SignatureNativeRetainedCodeLineCertificates.appended_reads head.conditions slots foundRight]
    rfl


/-- The raw sublanguage whose code-line operands are lexical variables.
    The predicate records syntax only. -/
inductive VariableCodeSignature : RawSignature → Prop where
  | empty : VariableCodeSignature []
  | universeHead {rest : RawSignature} : VariableCodeSignature rest → VariableCodeSignature (.typeUniverse :: rest)
  | lineHead (left right : Nat) {rest : RawSignature} : VariableCodeSignature rest →
      VariableCodeSignature (.codeIdentity (.variable left) (.variable right) :: rest)

private theorem compile_cons (choices : Choices K host) (state : State host site)
    {written : RawType} {rest : RawSignature} (head : Head host site written)
    (found : readHead (resolver choices) state written = some head)
    {tail : SignatureNativeRawTapeCompiler.Result (resolver choices) head.bound rest}
    (later : SignatureNativeRawTapeCompiler.compile (resolver choices) head.bound
      ((resolver choices).advance state head) rest = some tail) :
    ∃ result, SignatureNativeRawTapeCompiler.compile (resolver choices) site state (written :: rest) = some result := by
  refine ⟨⟨tail.finalPrefix, tail.finalScope, tail.finalSite, .cons head tail.tape, tail.state⟩, ?_⟩
  rw [SignatureNativeRawTapeCompiler.compile, found, Option.bind_eq_bind, Option.bind_some, later]
  rfl

/-- On the raw variable-code sublanguage, ordinary checker success and
    a complete certified initial table imply success of the actual raw
    tape compiler. Every following head uses its original lexical site. -/
theorem compile_variable_codes (choices : Choices K host) {written : RawSignature}
    (grammar : VariableCodeSignature written) :
    ∀ {P : Prefix K} {scope finish : Scope.{u}} {site : Site P.paths scope}
      (slots : CodeSlots host site) (known : SupportedSlots slots),
      slots.Complete → checkSignature host scope written = some finish →
      ∃ result, SignatureNativeRawTapeCompiler.compile (resolver choices) site
        (⟨slots, some known⟩ : State host site) written = some result := by
  induction grammar with
  | empty =>
    intro P scope finish site slots known covers accepted
    exact ⟨⟨P, scope, site, .nil site, ⟨slots, some known⟩⟩, rfl⟩
  | @universeHead rest _ ih =>
    intro P scope finish site slots known covers accepted
    have tailAt : checkSignature host (scope.bind .universeType) rest = some finish := by
      simpa only [checkSignature, RawType.elaborate, Option.bind_eq_bind, Option.bind_some] using accepted
    obtain ⟨tail, later⟩ := ih slots.underUniverse (universeSupport slots known) covers.underUniverse tailAt
    exact compile_cons choices ⟨slots, some known⟩ Head.universe rfl later
  | @lineHead left right rest _ ih =>
    intro P scope finish site slots known covers accepted
    obtain ⟨formation, checked, tailAt⟩ := Option.bind_eq_some_iff.mp accepted
    cases (RawType.elaborate_iff host).mp checked with
    | codeIdentity first last =>
      obtain ⟨lower, foundLeft⟩ := covers first
      obtain ⟨upper, foundRight⟩ := covers last
      have available : (variableLine slots known left right).isSome = true := by
        have found := variableHead_present slots known left right
        simpa only [SignatureNativeRetainedCodeLineCertificates.variableHead, Option.isSome_map,
          foundLeft, foundRight, Option.isSome_some, Bool.and_self] using found
      cases selected : variableLine slots known left right with
      | none => simp only [selected, Option.isSome_none, Bool.false_eq_true] at available
      | some line =>
        let head := Head.codeLine line
        have found : readHead (resolver choices) (⟨slots, some known⟩ : State host site)
            (.codeIdentity (.variable left) (.variable right)) = some head := by
          simp only [readHead, resolver, localLine, Option.bind_some, selected, Option.orElse_some, head]
        have nativeFormation := (RawType.elaborate_iff host).mpr head.checks
        have same := Option.some.inj (nativeFormation.symm.trans checked)
        have acceptedTail : checkSignature host (scope.bind head.formation) rest = some finish := same.symm ▸ tailAt
        obtain ⟨tail, later⟩ := ih (slots.codeLineAppend line.conditions)
          (supportedAppend line.conditions slots known) (CodeSlots.Complete.codeLineAppend slots line.conditions covers) acceptedTail
        exact compile_cons choices ⟨slots, some known⟩ head found later

/-- In an empty scope the code-line fragment needs no initial semantic
    annotations beyond the ordinary raw type check. -/
theorem compile_variable_codes_empty (choices : Choices K host) {A : Context.{u}}
    (site : Site P.paths (Scope.empty A)) {written : RawSignature} {finish : Scope.{u}}
    (grammar : VariableCodeSignature written) (accepted : checkSignature host (Scope.empty A) written = some finish) :
    ∃ result, SignatureNativeRawTapeCompiler.compile (resolver choices) site (initial site) written = some result :=
  compile_variable_codes choices grammar (CodeSlots.empty site) (emptySupport site)
    (CodeSlots.empty_complete site) accepted

end
end NatCubical.Glue.Sections.SignatureNativeSupportedCodeLineResolver

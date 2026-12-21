import CubicalSignatureNativeCodeSlotResolver

namespace NatCubical.Glue.Sections.SignatureNativeRawCapturedApplications

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeRawCodeFrontend (CodeSlots Read elaborateWithMotions positiveApplication positiveApplication_replays)
open SignatureNativePrefixTermExpressions (Member)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixPositiveCodeProducers (Producer opened)
open SignatureNativeRawExternalCodeApplication (Selection readSelection readSelection_replays)
open SignatureNativeCodeSlotResolver (Choices)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}

/-- A code captured at its actual lexical address, with equality of the
    entire Russell name at the opened site. -/
structure Captured (slots : CodeSlots host site) (expected : Map scope.total russellUniverse.{u}) where
  address : Nat
  read : Read host site (.variable address)
  atAddress : slots.variableAt address = some read
  named : read.tree.evaluate.code.name = expected

private def atAddress (slots : CodeSlots host site) (expected : Map scope.total russellUniverse.{u})
    (address : Nat) : Option (Captured slots expected) := by
  classical
  exact (slots.variableAt address).attach.bind fun selected =>
    if named : selected.val.tree.evaluate.code.name = expected then
      some ⟨address, selected.val, selected.property, named⟩
    else none

/-- Search the original lexical slots for the generic code. Successful
    reads retain the earlier action and whole path data. -/
def capture (slots : CodeSlots host site) (expected : Map scope.total russellUniverse.{u}) :
    Option (Captured slots expected) :=
  (List.range scope.locals.length).findSome? (atAddress slots expected)

private theorem addressBound {address : Nat} (read : Read host site (.variable address)) :
    address < scope.locals.length := by
  have checked := read.tree.checked
  change scope.locals[address]?.bind Host.asCode = some _ at checked
  obtain ⟨lexical, chosen, _⟩ := Option.bind_eq_some_iff.mp checked
  cases Nat.lt_or_ge address scope.locals.length with
  | inl valid => exact valid
  | inr outside =>
    rw [List.getElem?_eq_none outside] at chosen
    cases chosen

private theorem atAddress_replays {slots : CodeSlots host site} {expected : Map scope.total russellUniverse.{u}}
    (given : Captured slots expected) : atAddress slots expected given.address = some given := by
  classical
  unfold atAddress
  rw [Option.attach_eq_some _ ⟨given.read, given.atAddress⟩]
  simp only [Option.bind_some, dite_eq_left given.named]

theorem capture_complete {slots : CodeSlots host site} {expected : Map scope.total russellUniverse.{u}}
    (given : Captured slots expected) : ∃ selected, capture slots expected = some selected := by
  have covered : (capture slots expected).isSome := List.findSome?_isSome_iff.mpr
    ⟨given.address, List.mem_range.mpr (addressBound given.read), by simp [atAddress_replays given]⟩
  exact Option.isSome_iff_exists.mp covered

private theorem retained_name {oldScope : Scope.{u}} {oldSite : Site P.paths oldScope} {address : Nat}
    (weakens : ScopeWeakening oldScope scope) (old : Read host oldSite (.variable address))
    (moved : Read host site (.variable (address + weakens.offset))) :
    moved.tree.evaluate.code.name = weakens.map.thenMap old.tree.evaluate.code.name := by
  obtain ⟨original, accepted, name⟩ := weakens.variable_code old.tree.checked
  exact (congrArg SignatureSurface.Term.name (Option.some.inj (moved.tree.checked.symm.trans accepted))).trans name

section External

variable (slots : CodeSlots host site) {function : RawTerm} {token : Nat}

/-- The generic body is recovered by the actual selected cut in its
    opened external scope. No body expression is provided at the call. -/
def external (function : RawTerm) (token : Nat) : Option (Read host site (.externalApply function token)) :=
  (readSelection host scope function token).bind fun selected =>
    (capture (slots.external selected.external) selected.genericCode.name).map fun body =>
      selected.interpret body.read body.named

theorem external_complete (selected : Selection host scope function token)
    (captured : Captured (slots.external selected.external) selected.genericCode.name) :
    ∃ output, external slots function token = some output ∧
      RawTerm.code host scope (.externalApply function token) = some output.tree.evaluate.code := by
  obtain ⟨found, reads⟩ := capture_complete captured
  unfold external
  simp only [readSelection_replays selected, Option.bind_some, reads, Option.map_some]
  exact ⟨_, rfl, (selected.interpret found.read found.named).tree.checked⟩

/-- An externally bound function that returns the classifier captured at
    an earlier lexical address needs only that original slot and its
    generic name equation. The compiler derives the opened capture. -/
theorem external_inherited (selected : Selection host scope function token) {address : Nat}
    {old : Read host site (.variable address)} (slot : slots.variableAt address = some old)
    (generic : ((selected.external.reindex scope.parameters).family.projection).thenMap old.tree.evaluate.code.name =
      selected.genericCode.name) :
    ∃ output, external slots function token = some output ∧
      RawTerm.code host scope (.externalApply function token) = some output.tree.evaluate.code := by
  obtain ⟨moved, reads⟩ : ∃ moved, (slots.external selected.external).variableAt address = some moved := by
    simp only [CodeSlots.external, slot]
    exact ⟨_, rfl⟩
  exact external_complete slots selected
    ⟨address, moved, reads, (retained_name (ScopeWeakening.external scope selected.external) old moved).trans generic⟩

end External

section Positive

variable {argument : RawTerm} (operand : Member host site argument) (slots : CodeSlots host site)

def operandDomain (source : Captured slots operand.code) :
    CodeRead host site (.variable source.address) where
  code := source.read.tree.evaluate.code
  checked := source.read.tree.checked
  index := operand.index
  agrees X := (congrArg (site.chart X).thenMap source.named).trans (operand.reads_code X)

private def positiveAt {function : RawTerm} (producer : Producer host scope function) (address : Nat) :
    Option (Read host site (.positiveApply function argument)) := by
  classical
  exact (atAddress slots operand.code address).bind fun source =>
    let domain := operandDomain operand slots source
    if aligns : producer.change.thenMap producer.domain.name = operand.code then
      let generic := producer.genericCode domain.code (aligns.trans source.named.symm)
      (capture (slots.positive domain.code domain.index domain.agrees) generic.name).bind fun body =>
        positiveApplication domain operand (fun _ => rfl) body.read function
    else none

/-- Search the actual operand code and the generic body of the positive
    product. The native argument already gives the domain index. -/
def positive (function : RawTerm) : Option (Read host site (.positiveApply function argument)) :=
  (SignatureNativeRawCodeFrontend.readProducer host scope function).bind fun producer =>
    (List.range scope.locals.length).findSome? (positiveAt operand slots producer)

/-- Any captured domain and generic body suffice, even when earlier
    addresses have the same classifier with different source syntax. -/
theorem positive_complete {function : RawTerm} (producer : Producer host scope function)
    (source : Captured slots operand.code)
    (aligns : producer.change.thenMap producer.domain.name = operand.code)
    {member : SignatureSurface.MemberAt (operandDomain operand slots source).code.name}
    (picked : host.atMember (operandDomain operand slots source).code operand.lexical = some member)
    (captured : Captured
      (slots.positive (operandDomain operand slots source).code (operandDomain operand slots source).index
        (operandDomain operand slots source).agrees)
      (producer.genericCode (operandDomain operand slots source).code (aligns.trans source.named.symm)).name) :
    ∃ output, positive operand slots function = some output ∧
      RawTerm.code host scope (.positiveApply function argument) = some output.tree.evaluate.code := by
  obtain ⟨found, reads⟩ := capture_complete captured
  have application := positiveApplication_replays (operandDomain operand slots source) operand (fun _ => rfl)
    found.read producer (aligns.trans source.named.symm) picked found.named
  obtain ⟨output, outputAt, _⟩ := application
  have candidate : positiveAt operand slots producer source.address = some output := by
    unfold positiveAt
    simpa only [atAddress_replays source, Option.bind_some, dite_eq_left aligns, reads] using outputAt
  have covered : ((List.range scope.locals.length).findSome? (positiveAt operand slots producer)).isSome :=
    List.findSome?_isSome_iff.mpr
      ⟨source.address, List.mem_range.mpr (addressBound source.read), by simp [candidate]⟩
  obtain ⟨selected, selectedAt⟩ := Option.isSome_iff_exists.mp covered
  unfold positive
  simp only [SignatureNativeRawCodeFrontend.readProducer_replays producer, Option.bind_some, selectedAt]
  exact ⟨selected, rfl, selected.tree.checked⟩

/-- Positive abstraction shifts the captured address by one. Its new
    slot is a member, so the compiler retains the earlier code slot. -/
theorem positive_inherited {function : RawTerm} (producer : Producer host scope function)
    (source : Captured slots operand.code)
    (aligns : producer.change.thenMap producer.domain.name = operand.code)
    {member : SignatureSurface.MemberAt (operandDomain operand slots source).code.name}
    (picked : host.atMember (operandDomain operand slots source).code operand.lexical = some member)
    {address : Nat} {old : Read host site (.variable address)} (slot : slots.variableAt address = some old)
    (generic :
      (Russell.decodeFibrant (operandDomain operand slots source).code.name).family.projection.thenMap
        old.tree.evaluate.code.name =
      (producer.genericCode (operandDomain operand slots source).code (aligns.trans source.named.symm)).name) :
    ∃ output, positive operand slots function = some output ∧
      RawTerm.code host scope (.positiveApply function argument) = some output.tree.evaluate.code := by
  let domain := operandDomain operand slots source
  let under := slots.positive domain.code domain.index domain.agrees
  obtain ⟨moved, reads⟩ : ∃ moved, under.variableAt (address + 1) = some moved := by
    simp only [under, CodeSlots.positive, CodeSlots.positiveAlong, slot]
    exact ⟨_, rfl⟩
  exact positive_complete operand slots producer source aligns picked
    ⟨address + 1, moved, reads, (retained_name (ScopeWeakening.decoded scope domain.code) old moved).trans generic⟩

end Positive

/-- The positive operand is read at the actual site. Its domain and both
    kinds of generic body are recovered by the compiler from code slots. -/
abbrev Operands (B : Context.{u}) (host : Host.{u}) :=
  ∀ {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope},
    CodeSlots host site → (argument : RawTerm) → Option (Member host site argument)

section Reader

variable (choices : Choices B host) (operands : Operands B host)

/-- Add the captured application fragment to the existing reader. Written
    products recurse through their actual binders. The earlier reader
    remains available at every site for other successful interpretations. -/
def readCode : ∀ {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope},
    CodeSlots host site → (source : RawTerm) → Option (Read host site source)
  | _, scope, _, slots, .infinitaryProduct token body =>
    ((host.external.type scope.base token).attach.bind fun selected =>
      (readCode (slots.external selected.val) body).map (Read.product selected.property)).orElse
        (fun _ => choices.read slots (.infinitaryProduct token body))
  | _, _, _, slots, .externalApply function token =>
    (external slots function token).orElse (fun _ => choices.read slots (.externalApply function token))
  | _, _, _, slots, .positiveApply function argument =>
    ((operands slots argument).bind fun operand => positive operand slots function).orElse
      (fun _ => choices.read slots (.positiveApply function argument))
  | _, _, _, slots, source => choices.read slots source
termination_by structural _ _ _ _ source => source

theorem readCode_external {slots : CodeSlots host site} {function : RawTerm} {token : Nat}
    {output : Read host site (.externalApply function token)}
    (found : external slots function token = some output) :
    readCode choices operands slots (.externalApply function token) = some output := by
  rw [readCode, found]
  rfl

theorem readCode_positive {slots : CodeSlots host site} {function argument : RawTerm}
    {operand : Member host site argument} {output : Read host site (.positiveApply function argument)}
    (represented : operands slots argument = some operand) (found : positive operand slots function = some output) :
    readCode choices operands slots (.positiveApply function argument) = some output := by
  rw [readCode, represented, Option.bind_some, found]
  rfl

theorem readCode_product {slots : CodeSlots host site} {body : RawTerm} {token : Nat}
    {domain : Fibrant.{u+1,u} scope.base} (hostRead : host.external.type scope.base token = some domain)
    {output : Read host (site.externalBinder domain) body}
    (found : readCode choices operands (slots.external domain) body = some output) :
    readCode choices operands slots (.infinitaryProduct token body) = some (Read.product hostRead output) := by
  rw [readCode, Option.attach_eq_some _ ⟨domain, hostRead⟩, Option.bind_some, found]
  rfl

end Reader

end
end NatCubical.Glue.Sections.SignatureNativeRawCapturedApplications

namespace NatCubical.Glue.Sections.SignatureNativeCodeSlotResolver

open SignatureNativeRawCapturedApplications (Operands readCode)

universe u

variable {B : SignatureIdentityCompiler.Context.{u}} {host : SignatureKaposiKovacsSyntax.Host.{u}}

/-- Install captured applications without a body-selection callback. -/
noncomputable def Choices.withCapturedApplications (choices : Choices B host) (operands : Operands B host) :
    Choices B host :=
  { choices with read := readCode choices operands }

end NatCubical.Glue.Sections.SignatureNativeCodeSlotResolver

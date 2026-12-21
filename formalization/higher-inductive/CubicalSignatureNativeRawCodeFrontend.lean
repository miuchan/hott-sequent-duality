import CubicalSignatureNativePrefixCodeDerivationMotions
import CubicalSignatureKaposiKovacsExternalParameterReplay
import CubicalSignatureNativePrefixGuardedEndpointSource
import CubicalSignatureNativeCheckedMixedTelescope

namespace NatCubical.Glue.Sections.SignatureNativeRawCodeFrontend

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureKaposiKovacsExternalParameterReplay (ExternalCode)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeDerivation (CodeDerivation PositiveStep)
open SignatureNativePrefixCodeDerivation.CodeDerivation (LeafMotions)
open SignatureNativePrefixCodeMeaningSubstitution (freshSite)
open SignatureNativePrefixTermExpressions (Substitution Member)
open SignatureNativePrefixExternalBindings (oldInput)
open SignatureNativePrefixPositiveCodeProducers (Producer opened)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativeMixedRecipeCompiler (Positive)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}

/-- A represented code read carries just the leaves needed to construct
    its action on whole model paths. -/
structure Read (host : Host.{u}) (site : Site P.paths scope) (written : RawTerm) where
  tree : CodeDerivation host site written
  leaves : LeafMotions tree

namespace Read

def known {written : RawTerm} (meaning : SignatureNativePrefixInfinitaryCodeSemantics.Meaning host site written)
    (motion : SignatureNativePrefixEndpointTotals.Motions meaning.endpoint) : Read host site written :=
  ⟨.known meaning, motion⟩

def retain (slot : Nat) {prior : Scope.{u}} {earlier : Site P.paths prior}
    (sub : Substitution site earlier) (weakens : ScopeWeakening prior scope) (same : weakens.map = sub.lexical)
    (code : Read host earlier (.variable slot)) : Read host site (.variable (slot + weakens.offset)) :=
  ⟨.shift sub weakens same code.tree, code.leaves⟩

def product {body : RawTerm} {token : Nat} {domain : Fibrant.{u+1,u} scope.base}
    (selected : host.external.type scope.base token = some domain)
    (code : Read host (site.externalBinder domain) body) : Read host site (.infinitaryProduct token body) :=
  ⟨.externalProduct selected code.tree, code.leaves⟩

end Read

/-- The only input for an arbitrary seeded site is a checked
    representation at its original lexical address. -/
structure CodeSlots (host : Host.{u}) (site : Site P.paths scope) where
  variableAt : (slot : Nat) → Option (Read host site (.variable slot))

namespace CodeSlots

variable (slots : CodeSlots host site)

def empty {K : Context.{u}} (site : Site P.paths (Scope.empty K)) : CodeSlots host site :=
  ⟨fun _ => none⟩

/-- The new universe owns slot zero and all original represented
    code slots are retained at their actual successor addresses. -/
def underUniverse : CodeSlots (P := P.adjoinUniverse site.input) host (freshSite site) where
  variableAt
    | 0 => some ⟨.fresh site, PUnit.unit⟩
    | slot + 1 => (slots.variableAt slot).map (fun read => ⟨.retainUniverse read.tree, read.leaves⟩)

theorem universe_fresh : slots.underUniverse.variableAt 0 = some ⟨.fresh site, PUnit.unit⟩ := rfl
theorem universe_retained (slot : Nat) :
    slots.underUniverse.variableAt (slot + 1) =
      (slots.variableAt slot).map (fun read => ⟨.retainUniverse read.tree, read.leaves⟩) := rfl

private def externalSubstitution (domain : Fibrant.{u+1,u} scope.base) : Substitution (site.externalBinder domain) site :=
  ⟨oldInput site.parameter domain, (domain.reindex scope.parameters).family.projection,
    site.external_chart_old domain⟩

/-- The actual external binder retains every code slot at its original
    index and opens the same selected external value in its site. -/
def external (domain : Fibrant.{u+1,u} scope.base) : CodeSlots host (site.externalBinder domain) :=
  ⟨fun slot => (slots.variableAt slot).map (Read.retain slot (externalSubstitution domain) (ScopeWeakening.external scope domain) rfl)⟩

section PositiveAlong

variable {code : Term scope.total russellUniverse.{u}} {reached : Site P.paths (scope.decoded code)}
  (prior : SignatureNativePrefixExpressions.Morphism reached.input site.input)
  (chart : ∀ X, (reached.chart X).thenMap (Russell.decodeFibrant code.name).family.projection =
    (prior.map X).thenMap (site.chart X))

/-- Retain an old code along the actual opened arity and lexical projection. -/
def positiveRetain (slot : Nat) (read : Read host site (.variable slot)) :
    Read host reached (.variable (slot + 1)) :=
  Read.retain slot ⟨prior, (Russell.decodeFibrant code.name).family.projection, chart⟩
    (ScopeWeakening.decoded scope code) rfl read

/-- The positive binder adds a member and shifts each existing code by one slot. -/
def positiveAlong : CodeSlots host reached where
  variableAt
    | 0 => none
    | slot + 1 => (slots.variableAt slot).map (positiveRetain prior chart slot)

end PositiveAlong

/-- Use the compiler's chosen positive opening, including a whole member-path domain. -/
def openPositive {written : RawTerm} {code : Term scope.total russellUniverse.{u}}
    (chosen : Positive host site written code) : CodeSlots host chosen.opened :=
  slots.positiveAlong chosen.prior chosen.chart_prior

theorem openPositive_fresh {written : RawTerm} {code : Term scope.total russellUniverse.{u}}
    (chosen : Positive host site written code) : (slots.openPositive chosen).variableAt 0 = none := rfl

theorem openPositive_retained {written : RawTerm} {code : Term scope.total russellUniverse.{u}}
    (chosen : Positive host site written code) (slot : Nat) :
    (slots.openPositive chosen).variableAt (slot + 1) =
      (slots.variableAt slot).map (positiveRetain chosen.prior chosen.chart_prior slot) := rfl

section Positive

variable (code : Term scope.total russellUniverse.{u})
  (index : SignatureNativePrefixExpressions.Morphism site.input (SignatureNativePrefixExpressions.indices P.paths))
  (named : ∀ X, (site.chart X).thenMap code.name =
    (index.map X).thenMap (SignatureNativeDependentSortDisplays.classify (P.carrier.obj X)))

/-- The fresh positive slot is a member. Older code slots retain their
    actual interpreted actions while moving one position. -/
def positive : CodeSlots host (site.positiveBinder code index named) :=
  slots.positiveAlong (site.selectedOld index) (site.positive_chart_old code index named)

theorem openPositive_fibre {written : RawTerm} (read : CodeRead host site written) :
    slots.openPositive (.fibre read) = slots.positive read.code read.index read.agrees := rfl

end Positive

abbrev Complete : Prop :=
  ∀ {slot : Nat} {code : Term scope.total russellUniverse.{u}}, RawTerm.code host scope (.variable slot) = some code →
    ∃ read, slots.variableAt slot = some read

private theorem code_of_weaken {X Y : Context.{u}} (map : Map Y X) (value : Value X)
    {code : Term Y russellUniverse.{u}} (accepted : Host.asCode (value.weaken map) = some code) :
    ∃ before, Host.asCode value = some before := by
  cases value with
  | core entry =>
    cases entry with
    | code _ => exact ⟨_, rfl⟩
    | member | codePath => cases accepted
  | bound type term inside =>
    rcases type with ⟨base, formed, inputs⟩
    cases formed with
    | universeType => exact ⟨_, rfl⟩
    | decoded | codeIdentity | inductiveProduct | externalProduct => cases accepted

theorem code_before {next : Scope.{u}} (weakens : ScopeWeakening scope next) {slot : Nat}
    {code : Term next.total russellUniverse.{u}}
    (accepted : RawTerm.code host next (.variable (slot + weakens.offset)) = some code) :
    ∃ before, RawTerm.code host scope (.variable slot) = some before := by
  change next.locals[slot + weakens.offset]?.bind Host.asCode = some code at accepted
  rw [weakens.locals] at accepted
  obtain ⟨later, chosen, reads⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨previous, original, rfl⟩ := Option.map_eq_some_iff.mp chosen
  obtain ⟨before, previousAt⟩ := code_of_weaken weakens.map previous reads
  exact ⟨before, Option.bind_eq_some_iff.mpr ⟨previous, original, previousAt⟩⟩

theorem empty_complete {K : Context.{u}} (site : Site P.paths (Scope.empty K)) :
    Complete (empty (host := host) site) := by
  intro slot code accepted
  change ([] : List (Value (Scope.empty K).total))[slot]?.bind Host.asCode = some code at accepted
  cases accepted

theorem Complete.underUniverse (covers : slots.Complete) : slots.underUniverse.Complete := by
  intro slot code accepted
  cases slot with
  | zero => exact ⟨_, slots.universe_fresh⟩
  | succ slot =>
    obtain ⟨before, beforeAt⟩ := code_before (ScopeWeakening.bind scope .universeType) accepted
    obtain ⟨read, found⟩ := covers beforeAt
    exact ⟨_, by rw [universe_retained, found]; rfl⟩

theorem Complete.external (covers : slots.Complete) (domain : Fibrant.{u+1,u} scope.base) :
    (slots.external domain).Complete := by
  intro slot code accepted
  obtain ⟨before, beforeAt⟩ := code_before (ScopeWeakening.external scope domain) accepted
  obtain ⟨read, found⟩ := covers beforeAt
  exact ⟨_, congrArg (Option.map (Read.retain slot (externalSubstitution domain) (ScopeWeakening.external scope domain) rfl)) found⟩

theorem Complete.positiveAlong (covers : slots.Complete) {code : Term scope.total russellUniverse.{u}}
    {reached : Site P.paths (scope.decoded code)} (prior : SignatureNativePrefixExpressions.Morphism reached.input site.input)
    (chart : ∀ X, (reached.chart X).thenMap (Russell.decodeFibrant code.name).family.projection =
      (prior.map X).thenMap (site.chart X)) : (slots.positiveAlong prior chart).Complete := by
  intro slot actual accepted
  cases slot with
  | zero => cases accepted
  | succ slot =>
    obtain ⟨before, beforeAt⟩ := code_before (ScopeWeakening.decoded scope code) accepted
    obtain ⟨read, found⟩ := covers beforeAt
    exact ⟨_, congrArg (Option.map (positiveRetain prior chart slot)) found⟩

theorem Complete.openPositive (covers : slots.Complete) {written : RawTerm} {code : Term scope.total russellUniverse.{u}}
    (chosen : Positive host site written code) : (slots.openPositive chosen).Complete :=
  Complete.positiveAlong slots covers chosen.prior chosen.chart_prior

theorem Complete.positive (covers : slots.Complete) (code : Term scope.total russellUniverse.{u})
    (index : SignatureNativePrefixExpressions.Morphism site.input (SignatureNativePrefixExpressions.indices P.paths))
    (named : ∀ X, (site.chart X).thenMap code.name =
      (index.map X).thenMap (SignatureNativeDependentSortDisplays.classify (P.carrier.obj X))) :
    (slots.positive code index named).Complete :=
  Complete.positiveAlong slots covers (code := code) (reached := site.positiveBinder code index named)
    (site.selectedOld index) (site.positive_chart_old code index named)

section GuardedAppend

open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixGuardedEndpointSource
  (Boundary Declaration next bind formed retainVariable retainVariable_motions)

variable {raw : RawTerm} {meaning : Meaning host site raw} {motion : Motions meaning.endpoint}
    {boundary : Boundary meaning motion} (declaration : Declaration meaning motion boundary)

set_option maxHeartbeats 1000000 in
private def guardedRead {slot : Nat} (read : Read host site (.variable slot)) :
    Read (P := next declaration) host (bind declaration) (.variable (slot + 1)) :=
  Read.known (site := bind declaration) (retainVariable declaration read.tree.evaluate)
    (retainVariable_motions declaration read.tree.evaluate (read.tree.motions read.leaves))

/-- The newly represented decoded field supplies a member. Older
    code reads keep their full action along the actual forgetful path. -/
def guardedAppend : CodeSlots (P := next declaration) host (bind declaration) where
  variableAt
    | 0 => none
    | slot + 1 => (slots.variableAt slot).map (guardedRead declaration)

theorem Complete.guardedAppend (covers : slots.Complete) : (slots.guardedAppend declaration).Complete := by
  intro slot code accepted
  cases slot with
  | zero => cases accepted
  | succ slot =>
    obtain ⟨before, beforeAt⟩ := code_before (ScopeWeakening.bind scope (formed meaning)) accepted
    obtain ⟨older, found⟩ := covers beforeAt
    exact ⟨_, congrArg (Option.map (guardedRead declaration)) found⟩

end GuardedAppend

section CodeLineAppend

open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixComputedCodeIdentitySource (Action oldSite bind_old)
open SignatureNativePrefixCodeLineEndpointPaths (ready)
open SignatureNativeMixedCodeLineEvaluated (Endpoints)
open SignatureNativeCheckedMixedTelescope (lineHeader lineEnds lineNext lineBind)
open SignatureKaposiKovacsDisplayedTelescope (baseProjection)
open SignatureNativePrefixExpressions (Morphism)

variable {first last : RawTerm} {lower : Meaning host site first} {upper : Meaning host site last}
  (conditions : Endpoints P (lineEnds lower upper))

private abbrev lineSite : Site (lineNext conditions).paths scope :=
  oldSite site (lineHeader lower upper) lower.action upper.action (fun f => ready f conditions.paths)

private def inheritedLineEndpoint {slot : Nat} (read : Read host site (.variable slot)) :
    Endpoint (lineSite conditions).input where
  family X := read.tree.evaluate.endpoint.family X.old
  change f := read.tree.evaluate.endpoint.change f.native.old
  map_id X := read.tree.evaluate.endpoint.map_id X.old
  map_comp f g := read.tree.evaluate.endpoint.map_comp f.native.old g.native.old

private def inheritedLineMeaning {slot : Nat} (read : Read host site (.variable slot)) :
    Meaning host (lineSite conditions) (.variable slot) :=
  ⟨read.tree.evaluate.code, read.tree.checked, Action.ofEndpoint (lineSite conditions) (inheritedLineEndpoint conditions read)
    (fun _ => Russell.classify_decodeFibrant _)⟩

private def inheritedLineMotions {slot : Nat} (read : Read host site (.variable slot)) :
    Motions (inheritedLineMeaning conditions read).endpoint := by
  let oldMotion := read.tree.motions read.leaves
  have endpoint : (inheritedLineMeaning conditions read).endpoint = inheritedLineEndpoint conditions read :=
    Action.ofEndpoint_exact (lineSite conditions) (inheritedLineEndpoint conditions read) (fun _ => Russell.classify_decodeFibrant _)
  exact endpoint.symm ▸ {
    value f := oldMotion.value f.native.old
    projects f := oldMotion.projects f.native.old
    lower f := oldMotion.lower f.native.old
    upper f := oldMotion.upper f.native.old
    graph f := oldMotion.graph f.native.old }

private def lineSubstitution : Substitution (lineBind conditions) (lineSite conditions) :=
  ⟨Morphism.id (lineBind conditions).input, baseProjection (lineHeader lower upper).type,
    bind_old site (lineHeader lower upper) lower.action upper.action (fun f => ready f conditions.paths)⟩

private def lineRead {slot : Nat} (read : Read host site (.variable slot)) :
    Read (P := lineNext conditions) host (lineBind conditions) (.variable (slot + 1)) :=
  Read.retain slot (lineSubstitution conditions) (ScopeWeakening.bind scope (lineHeader lower upper).type) rfl
    (Read.known (inheritedLineMeaning conditions read) (inheritedLineMotions conditions read))

/-- A code-line declaration installs a whole path. Its retained code
    slots are read on the actual old model path and shifted once. -/
def codeLineAppend : CodeSlots (P := lineNext conditions) host (lineBind conditions) where
  variableAt
    | 0 => none
    | slot + 1 => (slots.variableAt slot).map (lineRead conditions)

theorem Complete.codeLineAppend (covers : slots.Complete) : (slots.codeLineAppend conditions).Complete := by
  intro slot code accepted
  cases slot with
  | zero => cases accepted
  | succ slot =>
    obtain ⟨before, beforeAt⟩ := code_before (ScopeWeakening.bind scope (lineHeader lower upper).type) accepted
    obtain ⟨older, found⟩ := covers beforeAt
    exact ⟨_, congrArg (Option.map (lineRead conditions)) found⟩

end CodeLineAppend

end CodeSlots

/-- Run the raw syntax front end on external product codes. Each
    product checks the original external token and reads its written
    proper child at the actual opened site. -/
def elaborateWithMotions : {scope : Scope.{u}} → {site : Site P.paths scope} →
    (slots : CodeSlots host site) → (written : RawTerm) → Option (Read host site written)
  | _, _, slots, .variable slot => slots.variableAt slot
  | scope, _, slots, .infinitaryProduct token body =>
    (host.external.type scope.base token).attach.bind fun selected =>
      (elaborateWithMotions (slots.external selected.val) body).map (Read.product selected.property)
  | _, _, _, _ => none
termination_by structural _ _ _ written => written

def elaborate (slots : CodeSlots host site) (written : RawTerm) : Option (CodeDerivation host site written) :=
  (elaborateWithMotions slots written).map Read.tree

theorem sound {slots : CodeSlots host site} {written : RawTerm} {tree : CodeDerivation host site written}
    (_accepted : elaborate slots written = some tree) : RawTerm.code host scope written = some tree.evaluate.code :=
  tree.checked

theorem complete {written : RawTerm} (shape : ExternalCode written) :
    ∀ {scope : Scope.{u}} {site : Site P.paths scope} (slots : CodeSlots host site), slots.Complete →
      ∀ {code}, RawTerm.code host scope written = some code →
        ∃ found, elaborateWithMotions slots written = some found ∧ found.tree.evaluate.code = code := by
  induction shape with
  | var slot =>
    intro scope site slots covers code accepted
    obtain ⟨read, found⟩ := covers accepted
    exact ⟨read, found, Option.some.inj (read.tree.checked.symm.trans accepted)⟩
  | @product body token tail original =>
    intro scope site slots covers code accepted
    obtain ⟨value, read, _⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨domain, selected, bodyCode, bodyAt, rfl⟩ :=
      (RawTerm.infinitary_product_iff host scope token body value).mp read
    obtain ⟨found, foundAt, _⟩ := original (slots.external domain) (CodeSlots.Complete.external slots covers domain) bodyAt
    let lifted := Read.product selected found
    refine ⟨lifted, ?_, Option.some.inj (lifted.tree.checked.symm.trans accepted)⟩
    rw [elaborateWithMotions, Option.attach_eq_some _ ⟨domain, selected⟩]
    change ((elaborateWithMotions (slots.external domain) body).map (Read.product selected)) = _
    rw [foundAt]
    rfl

section Positive

/-- Read the actual native function at the written function position.
    This retains the historical dependent product rather than inferring
    a universe-valued producer from the erased result. -/
def readProducer (host : Host.{u}) (scope : Scope.{u}) (function : RawTerm) : Option (Producer host scope function) :=
  (RawTerm.elaborate host scope function).attach.bind fun found =>
    match found with
    | ⟨.bound ⟨origin, .inductiveProduct domain .universeType, change⟩ value over, checked⟩ =>
      some ⟨origin, change, domain, value, over, checked⟩
    | _ => none

theorem readProducer_replays {function : RawTerm} (producer : Producer host scope function) :
    readProducer host scope function = some producer := by
  rcases producer with ⟨origin, change, domain, value, over, checked⟩
  rw [readProducer, Option.attach_eq_some _ ⟨_, checked⟩]
  rfl

variable {domainSource argument bodySource : RawTerm}
  (domain : CodeRead host site domainSource) (operand : Member host site argument)
  (index : ∀ X, operand.index.map X = domain.index.map X)
  (body : Read host (opened domain) bodySource)

/-- Given the represented domain and operand, build the compound
    positive derivation by the actual native function read, member
    conversion and ordinary opened-body code comparison. -/
def positiveApplication (function : RawTerm) : Option (Read host site (.positiveApply function argument)) := by
  classical
  exact (readProducer host scope function).bind fun producer =>
    if aligns : producer.change.thenMap producer.domain.name = domain.code.name then
      (host.atMember domain.code operand.lexical).attach.bind fun chosen =>
        if same : body.tree.evaluate.code.name = (producer.genericCode domain.code aligns).name then
          let step : PositiveStep host site function argument bodySource :=
            ⟨domainSource, domain, producer, aligns, fun code checked =>
              (congrArg (fun actual : Term (scope.decoded domain.code).total russellUniverse.{u} => actual.name)
                (Option.some.inj (checked.symm.trans body.tree.checked))).trans same,
              operand, chosen.val, chosen.property, index⟩
          some ⟨.positive step body.tree, body.leaves⟩
        else none
    else none

/-- Successful native head, operand and generic-body selections feed
    the positive cut with the recursively read body, including motions. -/
theorem positiveApplication_replays {function : RawTerm} (producer : Producer host scope function)
    (aligns : producer.change.thenMap producer.domain.name = domain.code.name) {member : MemberAt domain.code.name}
    (picked : host.atMember domain.code operand.lexical = some member)
    (same : body.tree.evaluate.code.name = (producer.genericCode domain.code aligns).name) :
    ∃ read, positiveApplication domain operand index body function = some read ∧
      RawTerm.code host scope (.positiveApply function argument) = some read.tree.evaluate.code := by
  unfold positiveApplication
  simp only [readProducer_replays producer, Option.bind_some, dite_eq_left aligns]
  rw [Option.attach_eq_some _ ⟨member, picked⟩]
  simp only [Option.bind_some, dite_eq_left same]
  exact ⟨_, rfl, CodeDerivation.checked _⟩

end Positive

end
end NatCubical.Glue.Sections.SignatureNativeRawCodeFrontend

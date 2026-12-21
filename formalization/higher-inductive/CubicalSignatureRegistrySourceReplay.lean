import CubicalSignatureSequentialMethodAlignment

namespace NatCubical.Glue.Sections.SignatureRegistrySourceReplay

open PrincipalMatching PrincipalMatching.DecodedConstructors
open PrincipalMatching.DecodedConstructors.ProfileCompiler (Table)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction
open SignatureCompleteTerms (Raw Adapter Supplier)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Synthesized)
open SignatureUnifiedSurface (InfinitaryEnvironment)
open SignatureNestedInfinitary (Resolved Attempts)
open InfinitaryOperands (Slot)
open SignatureGeneratedComputationGuards (BranchAlignment)
open DeclarativeRaw.Named (Names)

universe m u

variable {J : SortCategory.{m,m}} {first next : InterleavedSignature J}
  {early : HeadResolution.Registry first} {later : HeadResolution.Registry next}

/-- A numeric retagging of a checked registry retains exact profiles.
The same external tape resolves to the inherited operation, including
when one of the head or external argument reads fails. -/
structure RegistryEmbedding (early : HeadResolution.Registry first) (later : HeadResolution.Registry next) where
  rename : Nat → Nat
  operation : first.lower.Operation → next.lower.Operation
  profile : ∀ op, first.lower.head op = next.lower.head (operation op)
  check : ∀ head labels, (later.check (rename head) labels).map Subtype.val =
    (early.check head labels).map (fun selected => operation selected.val)

private theorem checked_resolved {signature : InterleavedSignature J} (registry : HeadResolution.Registry signature)
    {head : Nat} {labels : List Nat} (resolved : Resolved registry head labels) :
    registry.check head labels = some resolved := by
  unfold HeadResolution.Registry.check
  refine Option.map_eq_some_iff.mpr ⟨⟨signature.decode resolved.val, resolved.property⟩, ?_, ?_⟩
  · exact (Option.attachWith_eq_some_iff _).mpr ((registry.lookup_iff head labels _).mpr resolved.property)
  · exact Subtype.ext (signature.encode_decode resolved.val)

namespace RegistryEmbedding

variable (embed : RegistryEmbedding early later)

theorem check_rejects (head : Nat) (labels : List Nat) :
    later.check (embed.rename head) labels = none ↔ early.check head labels = none := by
  rw [← Option.map_eq_none_iff (f := Subtype.val), embed.check, Option.map_eq_none_iff]

variable {head : Nat} {labels : List Nat}

private theorem target_exists (selected : Resolved early head labels) :
    ∃ widened : Resolved later (embed.rename head) labels,
      later.check (embed.rename head) labels = some widened ∧ widened.val = embed.operation selected.val := by
  apply Option.map_eq_some_iff.mp
  rw [embed.check, checked_resolved early selected]
  rfl

private theorem source_exists (widened : Resolved later (embed.rename head) labels) :
    ∃ selected : Resolved early head labels,
      early.check head labels = some selected ∧ embed.operation selected.val = widened.val := by
  apply Option.map_eq_some_iff.mp
  rw [← embed.check, checked_resolved later widened]
  rfl

private theorem target_available (selected : Resolved early head labels) :
    (later.check (embed.rename head) labels).isSome := by
  obtain ⟨widened, found, _⟩ := embed.target_exists selected
  exact Option.isSome_of_eq_some found

private theorem source_available (widened : Resolved later (embed.rename head) labels) :
    (early.check head labels).isSome := by
  obtain ⟨selected, found, _⟩ := embed.source_exists widened
  exact Option.isSome_of_eq_some found

def targetResolution (selected : Resolved early head labels) : Resolved later (embed.rename head) labels :=
  (later.check (embed.rename head) labels).get (embed.target_available selected)

def sourceResolution (widened : Resolved later (embed.rename head) labels) : Resolved early head labels :=
  (early.check head labels).get (embed.source_available widened)

theorem target_resolution_reads (selected : Resolved early head labels) :
    later.check (embed.rename head) labels = some (embed.targetResolution selected) :=
  (Option.some_get (embed.target_available selected)).symm

theorem target_operation (selected : Resolved early head labels) :
    (embed.targetResolution selected).val = embed.operation selected.val := by
  have aligned := embed.check head labels
  rw [embed.target_resolution_reads selected, checked_resolved early selected] at aligned
  exact Option.some.inj aligned

theorem source_resolution_reads (widened : Resolved later (embed.rename head) labels) :
    early.check head labels = some (embed.sourceResolution widened) :=
  (Option.some_get (embed.source_available widened)).symm

theorem source_operation (widened : Resolved later (embed.rename head) labels) :
    embed.operation (embed.sourceResolution widened).val = widened.val := by
  have aligned := embed.check head labels
  rw [checked_resolved later widened, embed.source_resolution_reads widened] at aligned
  exact (Option.some.inj aligned).symm

theorem source_target (selected : Resolved early head labels) :
    embed.sourceResolution (embed.targetResolution selected) = selected :=
  Option.some.inj ((embed.source_resolution_reads _).symm.trans (checked_resolved early selected))

theorem target_source (widened : Resolved later (embed.rename head) labels) :
    embed.targetResolution (embed.sourceResolution widened) = widened :=
  Option.some.inj ((embed.target_resolution_reads _).symm.trans (checked_resolved later widened))

def branch (selected : Resolved early head labels) :
    BranchAlignment early later head labels (embed.rename head) labels where
  first := selected
  firstRead := checked_resolved early selected
  next := embed.targetResolution selected
  nextRead := embed.target_resolution_reads selected
  profile := (embed.profile selected.val).trans (congrArg next.lower.head (embed.target_operation selected).symm)

def branchAtTarget (widened : Resolved later (embed.rename head) labels) :
    BranchAlignment early later head labels (embed.rename head) labels where
  first := embed.sourceResolution widened
  firstRead := embed.source_resolution_reads widened
  next := widened
  nextRead := checked_resolved later widened
  profile := (embed.profile (embed.sourceResolution widened).val).trans
    (congrArg next.lower.head (embed.source_operation widened))

private theorem branch_equal {left right : BranchAlignment early later head labels (embed.rename head) labels}
    (first : left.first = right.first) (next : left.next = right.next) : left = right := by
  cases left
  cases right
  cases first
  cases next
  rfl

theorem branchAtTarget_exact (selected : Resolved early head labels) :
    embed.branchAtTarget (embed.targetResolution selected) = embed.branch selected :=
  embed.branch_equal (embed.source_target selected) rfl

end RegistryEmbedding

open RegistryEmbedding

/-- Preserve the complete raw tree, including the actual old child at
each arbitrarily indexed slot of an inherited checked branch. -/
def translate (embed : RegistryEmbedding early later) : Raw early → Raw later
  | .global name => .global name
  | .localVar index => .localVar index
  | .finiteCall head labels count args =>
    .finiteCall (embed.rename head) labels count (fun slot => translate embed (args slot))
  | .letE value body => .letE (translate embed value) (translate embed body)
  | .call head labels args =>
    .call (embed.rename head) labels (fun widened slot =>
      let branch := embed.branchAtTarget (head := head) widened
      translate embed (args branch.first (branch.unSlot slot)))
  | .memberIdentity first next => .memberIdentity (translate embed first) (translate embed next)
  | .refl point => .refl (translate embed point)
  | .j point motive method endpoint proof =>
    .j (translate embed point) (translate embed motive) (translate embed method) (translate embed endpoint) (translate embed proof)
  | .jBeta point motive method => .jBeta (translate embed point) (translate embed motive) (translate embed method)
  | .externalProduct domain body => .externalProduct domain (translate embed body)
  | .externalApply function argument => .externalApply (translate embed function) argument
  | .positiveApply function argument => .positiveApply (translate embed function) (translate embed argument)
  | .externalLargeApply function argument => .externalLargeApply (translate embed function) argument
termination_by structural source => source

variable (embed : RegistryEmbedding early later)

abbrev translatedOperands {head : Nat} {labels : List Nat}
    (source : ∀ selected : Resolved early head labels, Slot selected.val → Raw early)
    (selected : Resolved later (embed.rename head) labels) (slot : Slot selected.val) : Raw later :=
  let branch := embed.branchAtTarget (head := head) selected
  translate embed (source branch.first (branch.unSlot slot))

theorem translate_call {head : Nat} {labels : List Nat}
    (source : ∀ selected : Resolved early head labels, Slot selected.val → Raw early) :
    translate embed (.call head labels source) = .call (embed.rename head) labels (translatedOperands embed source) :=
  rfl

private theorem child_congr {head : Nat} {labels : List Nat}
    (source : ∀ selected : Resolved early head labels, Slot selected.val → Raw early)
    {before after : BranchAlignment early later head labels (embed.rename head) labels}
    (same : before = after) {someSlot : Slot before.next.val} {otherSlot : Slot after.next.val}
    (positions : HEq someSlot otherSlot) :
    source before.first (before.unSlot someSlot) = source after.first (after.unSlot otherSlot) := by
  subst after
  cases positions
  rfl

theorem translate_call_operand {head : Nat} {labels : List Nat}
    (source : ∀ selected : Resolved early head labels, Slot selected.val → Raw early)
    (selected : Resolved early head labels) (slot : Slot selected.val) :
    translatedOperands embed source (embed.targetResolution selected) ((embed.branch selected).slot slot) =
      translate embed (source selected slot) := by
  have exactChild := child_congr embed source (embed.branchAtTarget_exact selected)
    (someSlot := (embed.branch selected).slot slot) (otherSlot := (embed.branch selected).slot slot) HEq.rfl
  exact (congrArg (translate embed) exactChild).trans
    (congrArg (fun place => translate embed (source selected place)) ((embed.branch selected).unSlot_slot slot))

/-- Translate the embedded complete source terms in a declaration type.
All external tokens and the scopes of the lexical binders are retained. -/
def translateType : SignatureLargeFormations.Raw (Raw early) → SignatureLargeFormations.Raw (Raw later)
  | .typeUniverse => .typeUniverse
  | .decode code => .decode (translate embed code)
  | .codeIdentity first next => .codeIdentity (translate embed first) (translate embed next)
  | .inductiveProduct domain body => .inductiveProduct (translate embed domain) (translateType body)
  | .externalProduct token body => .externalProduct token (translateType body)

section Adaptive

open PrincipalMatching.DecodedConstructors.ProfileCompiler

variable {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {original terminal : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq}
  (chain : AdaptiveSequential.Chain original terminal)
  (printOriginal : Nat → original.Label) (printFinal : Nat → terminal.Label) (printToken : Nat → Token)
  (rename : Nat → Nat)
  (tag : ∀ head, printFinal (rename head) =
    SignatureSequentialMethodAlignment.widenLabel chain (printOriginal head))

/-- Instantiate the entire source translation along the accepted adaptive
chain, including operations allocated at any earlier checked stage. -/
noncomputable def adaptiveEmbedding :
    RegistryEmbedding (original.compiled.headers.numericRegistry printOriginal printToken)
      (terminal.compiled.headers.numericRegistry printFinal printToken) where
  rename := rename
  operation := chain.embedOperation
  profile := chain.head_embed
  check head labels := SignatureSequentialMethodAlignment.check_names chain printOriginal printFinal printToken
    (tag head) (labels := labels)

theorem adaptive_target_origin
    {head : Nat} {labels : List Nat}
    (selected : Resolved (original.compiled.headers.numericRegistry printOriginal printToken) head labels) :
    chain.origin ((adaptiveEmbedding chain printOriginal printFinal printToken rename tag).targetResolution selected).val =
      some selected.val := by
  rw [(adaptiveEmbedding chain printOriginal printFinal printToken rename tag).target_operation selected]
  exact chain.origin_embed selected.val

end Adaptive

section Evaluation

variable {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {oldDomains : Signature.Domains first.lower} {newDomains : Signature.Domains next.lower}
  {Y : Diagram.{m,m,m} J}
  {oldRows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (first.lower.profile C) Y}
  {newRows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (next.lower.profile C) Y}
  (oldEnv : InfinitaryEnvironment.{m,u} oldDomains oldRows)
  (newEnv : InfinitaryEnvironment.{m,u} newDomains newRows)
  (external : SignatureExternalProducts.Host.{u})
  (oldFull : LedgerIteration.FullTarget oldRows (oldDomains.templates C))
  (newFull : LedgerIteration.FullTarget newRows (newDomains.templates C))
  {Value : Context.{u} → Type (u+2)}
  (oldSupply : Supplier early oldEnv Value) (newSupply : Supplier later newEnv Value)
  (adapter : Adapter Value)

/-- Only native name resolution and the two kinds of actual constructor
callbacks may change under retagging. Pointwise callback replay compares
the exact written branch and the recursive readings at each retained slot. -/
structure HostReplay : Prop where
  identity : oldEnv.localCompiler.identity = newEnv.localCompiler.identity
  finite : ∀ (Γ : Context.{u}) (head : Nat) (labels : List Nat) (count : Nat) (inputs : Fin count → Synthesized Γ),
    oldEnv.localCompiler.constructor Γ ⟨head, labels, count, inputs⟩ =
      newEnv.localCompiler.constructor Γ ⟨embed.rename head, labels, count, inputs⟩
  pointwise : ∀ (Γ : Context.{u}) (locals : List (Value Γ)) {head : Nat} {labels : List Nat}
    (source : ∀ selected : Resolved early head labels, Slot selected.val → Raw early)
    (selected : Resolved early head labels)
    (before : Attempts Γ selected.val) (after : Attempts Γ (embed.targetResolution selected).val),
    (∀ slot : Slot selected.val, after ((embed.branch selected).slot slot) = before slot) →
    (oldSupply.node Γ locals head labels selected (source selected) before).map (fun cert => cert.result oldFull) =
      (newSupply.node Γ locals (embed.rename head) labels (embed.targetResolution selected)
        (translatedOperands embed source (embed.targetResolution selected)) after).map (fun cert => cert.result newFull)

section Pointwise

open SignatureNestedInfinitary (NodeCertificate checkedInput certificate_iff)

variable {firstHead nextHead : Nat} {firstLabels nextLabels : List Nat}
  (branch : BranchAlignment early later firstHead firstLabels nextHead nextLabels)

/-- Exchange the two checked views of the same dependent branch. -/
def reverseBranch : BranchAlignment later early nextHead nextLabels firstHead firstLabels :=
  ⟨branch.next, branch.nextRead, branch.first, branch.firstRead, branch.profile.symm⟩

private theorem node_replays_forward
    (aligned : branch.ReadingAlignment oldEnv newEnv) (complete : newSupply.Complete)
    {Γ : Context.{u}} (locals : List (Value Γ))
    (beforeSource : Slot branch.first.val → Raw early) (afterSource : Slot branch.next.val → Raw later)
    (before : Attempts Γ branch.first.val) (after : Attempts Γ branch.next.val)
    (slots : ∀ slot, after (branch.slot slot) = before slot)
    {result : Synthesized Γ}
    (accepted : (oldSupply.node Γ locals firstHead firstLabels branch.first beforeSource before).map
      (fun cert => cert.result oldFull) = some result) :
    (newSupply.node Γ locals nextHead nextLabels branch.next afterSource after).map
      (fun cert => cert.result newFull) = some result := by
  obtain ⟨cert, _, read⟩ := Option.map_eq_some_iff.mp accepted
  classical
  let entries : Slot branch.first.val → Synthesized Γ := fun slot => Classical.choose (cert.typed slot)
  have readEach (slot : Slot branch.first.val) :
      before slot = some (entries slot) ∧ (oldEnv.host Γ).operand (entries slot) (cert.inputs slot) :=
    Classical.choose_spec (cert.typed slot)
  let inputs := branch.moveInputs cert.inputs
  have transported := aligned.operand Γ entries cert.inputs (fun slot => (readEach slot).2)
  have typed (slot : Slot branch.next.val) :
      ∃ core, after slot = some core ∧ (newEnv.host Γ).operand core (inputs slot) := by
    have read := slots (branch.unSlot slot)
    rw [branch.slot_unSlot] at read
    exact ⟨entries (branch.unSlot slot), read.trans (readEach (branch.unSlot slot)).1, transported slot⟩
  have valid := aligned.domain cert.inputs (cert.domain oldFull)
  have available : Nonempty (NodeCertificate newEnv after) :=
    (certificate_iff newEnv newFull after).mpr ⟨inputs, typed, valid⟩
  let offered := newSupply.node Γ locals nextHead nextLabels branch.next afterSource after
  have present : offered.isSome := complete Γ locals nextHead nextLabels branch.next afterSource after available
  let matched := offered.get present
  have exactTuple : matched.inputs = inputs :=
    (InfinitaryOperands.Pointwise.collect_iff _ matched.each inputs).mpr (fun slot => by
      obtain ⟨core, read, shows⟩ := typed slot
      exact Option.bind_eq_some_iff.mpr ⟨core, read, ((newEnv.host Γ).read_exact _ _).mpr shows⟩)
  have same := aligned.result Γ cert.inputs (cert.row oldFull).val (matched.row newFull).val
    (cert.row oldFull).property (fun slot => ((matched.row newFull).property slot).trans (congrFun exactTuple slot))
  exact Option.map_eq_some_iff.mpr ⟨matched, (Option.some_get present).symm, same.symm.trans read⟩

/-- Sound and complete certificates in both compatible row models
satisfy the actual pointwise supplier replay law. -/
theorem complete_node_replays
    (forward : branch.ReadingAlignment oldEnv newEnv)
    (backward : (reverseBranch branch).ReadingAlignment newEnv oldEnv)
    (oldComplete : oldSupply.Complete) (newComplete : newSupply.Complete)
    {Γ : Context.{u}} (locals : List (Value Γ))
    (beforeSource : Slot branch.first.val → Raw early) (afterSource : Slot branch.next.val → Raw later)
    (before : Attempts Γ branch.first.val) (after : Attempts Γ branch.next.val)
    (slots : ∀ slot, after (branch.slot slot) = before slot) :
    (oldSupply.node Γ locals firstHead firstLabels branch.first beforeSource before).map (fun cert => cert.result oldFull) =
      (newSupply.node Γ locals nextHead nextLabels branch.next afterSource after).map (fun cert => cert.result newFull) := by
  have reversed (slot : Slot branch.next.val) : before ((reverseBranch branch).slot slot) = after slot := by
    change before (branch.unSlot slot) = after slot
    have read := slots (branch.unSlot slot)
    rw [branch.slot_unSlot] at read
    exact read.symm
  cases old : (oldSupply.node Γ locals firstHead firstLabels branch.first beforeSource before).map
      (fun cert => cert.result oldFull) with
  | some value =>
    exact (node_replays_forward oldEnv newEnv oldFull newFull oldSupply newSupply branch forward newComplete
      locals beforeSource afterSource before after slots old).symm
  | none =>
    cases new : (newSupply.node Γ locals nextHead nextLabels branch.next afterSource after).map
        (fun cert => cert.result newFull) with
    | none => rfl
    | some value =>
      have contradicted := node_replays_forward newEnv oldEnv newFull oldFull newSupply oldSupply (reverseBranch branch)
        backward oldComplete locals afterSource beforeSource after before reversed new
      cases old.symm.trans contradicted

end Pointwise

/-- The whole lexical replay follows from actual branch interpretations
and complete certificate suppliers, rather than agreement of opaque
callbacks posed separately at every raw term. -/
theorem HostReplay.ofComplete
    (identity : oldEnv.localCompiler.identity = newEnv.localCompiler.identity)
    (finite : ∀ (Γ : Context.{u}) (head : Nat) (labels : List Nat) (count : Nat) (inputs : Fin count → Synthesized Γ),
      oldEnv.localCompiler.constructor Γ ⟨head, labels, count, inputs⟩ =
        newEnv.localCompiler.constructor Γ ⟨embed.rename head, labels, count, inputs⟩)
    (oldComplete : oldSupply.Complete) (newComplete : newSupply.Complete)
    (forward : ∀ {head labels} (selected : Resolved early head labels),
      (embed.branch selected).ReadingAlignment oldEnv newEnv)
    (backward : ∀ {head labels} (selected : Resolved early head labels),
      (reverseBranch (embed.branch selected)).ReadingAlignment newEnv oldEnv) :
    HostReplay embed oldEnv newEnv oldFull newFull oldSupply newSupply where
  identity := identity
  finite := finite
  pointwise := by
    intro Γ locals head labels source selected before after slots
    exact complete_node_replays oldEnv newEnv oldFull newFull oldSupply newSupply (embed.branch selected)
      (forward selected) (backward selected) oldComplete newComplete locals (source selected)
      (translatedOperands embed source (embed.targetResolution selected)) before after slots

set_option hygiene false in
local notation "OldRead" => SignatureCompleteTerms.elaborate early oldEnv external oldFull oldSupply adapter

set_option hygiene false in
local notation "NewRead" => SignatureCompleteTerms.elaborate later newEnv external newFull newSupply adapter

/-- The retagged checker can choose another result policy. Agreement is
asked after both suppliers have used the actual aligned operand reads. -/
structure OutputReplay (before : SignatureCompleteTerms.OutputReader oldEnv Value)
    (after : SignatureCompleteTerms.OutputReader newEnv Value) : Prop where
  identity : oldEnv.localCompiler.identity = newEnv.localCompiler.identity
  finite : ∀ (Γ : Context.{u}) (head : Nat) (labels : List Nat) (count : Nat) (inputs : Fin count → Synthesized Γ),
    oldEnv.localCompiler.constructor Γ ⟨head, labels, count, inputs⟩ =
      newEnv.localCompiler.constructor Γ ⟨embed.rename head, labels, count, inputs⟩
  pointwise : ∀ (Γ : Context.{u}) (locals : List (Value Γ)) {head : Nat} {labels : List Nat}
    (source : ∀ selected : Resolved early head labels, Slot selected.val → Raw early)
    (selected : Resolved early head labels)
    (oldChildren : Attempts Γ selected.val) (newChildren : Attempts Γ (embed.targetResolution selected).val),
    (∀ slot : Slot selected.val, newChildren ((embed.branch selected).slot slot) = oldChildren slot) →
    (oldSupply.node Γ locals head labels selected (source selected) oldChildren).bind before =
      (newSupply.node Γ locals (embed.rename head) labels (embed.targetResolution selected)
        (translatedOperands embed source (embed.targetResolution selected)) newChildren).bind after

theorem HostReplay.ordinary_outputs
    (laws : HostReplay embed oldEnv newEnv oldFull newFull oldSupply newSupply) :
    OutputReplay embed oldEnv newEnv oldSupply newSupply
      (SignatureCompleteTerms.ordinaryOutput oldEnv oldFull adapter)
      (SignatureCompleteTerms.ordinaryOutput newEnv newFull adapter) := by
  refine ⟨laws.identity, laws.finite, ?_⟩
  intro Γ locals head labels source selected before after slots
  let old := oldSupply.node Γ locals head labels selected (source selected) before
  let next := newSupply.node Γ locals (embed.rename head) labels (embed.targetResolution selected)
    (translatedOperands embed source (embed.targetResolution selected)) after
  have first : old.bind (SignatureCompleteTerms.ordinaryOutput oldEnv oldFull adapter) =
      (old.map (fun cert => cert.result oldFull)).map adapter.reflect := by
    cases old <;> rfl
  have last : next.bind (SignatureCompleteTerms.ordinaryOutput newEnv newFull adapter) =
      (next.map (fun cert => cert.result newFull)).map adapter.reflect := by
    cases next <;> rfl
  exact first.trans ((congrArg (Option.map adapter.reflect)
    (laws.pointwise Γ locals source selected before after slots)).trans last.symm)

section OutputReaders

variable {before : SignatureCompleteTerms.OutputReader oldEnv Value}
  {after : SignatureCompleteTerms.OutputReader newEnv Value}
  (laws : OutputReplay embed oldEnv newEnv oldSupply newSupply before after)

set_option hygiene false in
local notation "ReadBefore" =>
  SignatureCompleteTerms.elaborateWithOutput early oldEnv external oldFull oldSupply adapter before

set_option hygiene false in
local notation "ReadAfter" =>
  SignatureCompleteTerms.elaborateWithOutput later newEnv external newFull newSupply adapter after

include laws in
/-- Replay the whole translated term at its actual scopes, including
    output selection below later arguments and motive binders. -/
theorem elaborateWithOutput_replays (source : Raw early) :
    ∀ (Γ : Context.{u}) (locals : List (Value Γ)),
      ReadBefore Γ locals source = ReadAfter Γ locals (translate embed source) := by
  induction source with
  | global name =>
    intro Γ locals
    simp only [translate, SignatureCompleteTerms.elaborateWithOutput, laws.identity]
  | localVar index =>
    intro Γ locals
    rfl
  | finiteCall head labels count args ih =>
    intro Γ locals
    simp only [translate, SignatureCompleteTerms.elaborateWithOutput, Option.bind_eq_bind]
    have readings : (fun slot => (ReadBefore Γ locals (args slot)).bind adapter.eraseCore) =
      (fun slot => (ReadAfter Γ locals (translate embed (args slot))).bind adapter.eraseCore) :=
      funext fun slot => congrArg (fun read => read.bind adapter.eraseCore) (ih slot Γ locals)
    rw [readings]
    apply Option.bind_congr
    intro inputs _
    rw [laws.finite]
  | letE value body first next =>
    intro Γ locals
    simp only [translate, SignatureCompleteTerms.elaborateWithOutput, Option.bind_eq_bind, first]
    exact Option.bind_congr fun _ _ => next _ _
  | call head labels source ih =>
    intro Γ locals
    rw [translate_call, SignatureCompleteTerms.elaborateWithOutput, SignatureCompleteTerms.elaborateWithOutput]
    cases found : early.check head labels with
    | none =>
      rw [(embed.check_rejects head labels).mpr found]
      rfl
    | some selected =>
      rw [embed.target_resolution_reads selected]
      simp only [Option.bind_some]
      let before slot := (ReadBefore Γ locals (source selected slot)).bind adapter.eraseCore
      let after slot := (ReadAfter Γ locals (translatedOperands embed source (embed.targetResolution selected) slot)).bind adapter.eraseCore
      have retained (slot : Slot selected.val) : after ((embed.branch selected).slot slot) = before slot := by
        unfold before after
        rw [translate_call_operand embed source selected slot]
        exact congrArg (fun read => read.bind adapter.eraseCore) (ih selected slot Γ locals).symm
      exact laws.pointwise Γ locals source selected before after retained
  | memberIdentity first next firstIH nextIH =>
    intro Γ locals
    simp only [translate, SignatureCompleteTerms.elaborateWithOutput, laws.identity, firstIH, nextIH]
  | refl point ih =>
    intro Γ locals
    simp only [translate, SignatureCompleteTerms.elaborateWithOutput, ih]
  | j point motive method endpoint proof pointIH motiveIH methodIH endpointIH proofIH =>
    intro Γ locals
    simp only [translate, SignatureCompleteTerms.elaborateWithOutput, pointIH, motiveIH, methodIH, endpointIH, proofIH,
      SignatureNestedInfinitary.checkJ, laws.identity]
  | jBeta point motive method pointIH motiveIH methodIH =>
    intro Γ locals
    simp only [translate, SignatureCompleteTerms.elaborateWithOutput, pointIH, motiveIH, methodIH,
      SignatureNestedInfinitary.checkJBeta, laws.identity]
  | externalProduct domain body ih =>
    intro Γ locals
    cases found : external.domain Γ domain <;> simp only [translate, SignatureCompleteTerms.elaborateWithOutput, found, ih]
  | externalApply function token ih =>
    intro Γ locals
    simp only [translate, SignatureCompleteTerms.elaborateWithOutput, ih]
  | positiveApply function argument fnIH argIH =>
    intro Γ locals
    simp only [translate, SignatureCompleteTerms.elaborateWithOutput, fnIH, argIH]
  | externalLargeApply function token ih =>
    intro Γ locals
    simp only [translate, SignatureCompleteTerms.elaborateWithOutput, ih]


end OutputReaders

variable (laws : HostReplay embed oldEnv newEnv oldFull newFull oldSupply newSupply)

include laws in
/-- The actual original lexical checker and the actual widened checker
agree on the entire translated raw source. Subterms under motive and
external binders replay in their actual enlarged lexical contexts. -/
theorem elaborate_replays (source : Raw early) :
    ∀ (Γ : Context.{u}) (locals : List (Value Γ)),
      OldRead Γ locals source = NewRead Γ locals (translate embed source) :=
  elaborateWithOutput_replays embed oldEnv newEnv external oldFull newFull oldSupply newSupply adapter
    (HostReplay.ordinary_outputs embed oldEnv newEnv oldFull newFull oldSupply newSupply adapter laws) source

section Declarations

open SignatureLexicalTypeClosure (TypeForm)
open SignatureCompleteSignature (Locals TypeHost termAdapter fullHost declarationHost)

variable (oldDeclarations : Supplier early oldEnv SignatureLexicalTypeClosure.Value)
  (newDeclarations : Supplier later newEnv SignatureLexicalTypeClosure.Value)
  (actual : HostReplay embed oldEnv newEnv oldFull newFull oldDeclarations newDeclarations)

set_option hygiene false in
local notation "OldHost" => fullHost early oldEnv external oldFull oldDeclarations

set_option hygiene false in
local notation "NewHost" => fullHost later newEnv external newFull newDeclarations

include actual in
theorem term_replays_in_declarations {Γ : Context.{u}} (locals : Locals Γ) (source : Raw early) :
    (OldHost).term Γ locals source = (NewHost).term Γ locals (translate embed source) := by
  have sameAdapter : termAdapter oldEnv.localCompiler.identity external = termAdapter newEnv.localCompiler.identity external :=
    congrArg (fun identity => termAdapter identity external) actual.identity
  unfold fullHost
  dsimp only
  rw [← sameAdapter]
  exact elaborate_replays embed oldEnv newEnv external oldFull newFull oldDeclarations newDeclarations
    (termAdapter oldEnv.localCompiler.identity external) actual source Γ locals

include actual in
private theorem declaration_code_replays {Γ : Context.{u}} (locals : Locals Γ) (source : Raw early) :
    (OldHost).code Γ locals source = (NewHost).code Γ locals (translate embed source) := by
  unfold TypeHost.code
  rw [term_replays_in_declarations embed oldEnv newEnv external oldFull newFull oldDeclarations newDeclarations actual locals source]

include actual in
/-- The native source forms the same exact type after translating its
embedded constructor expressions, including under its actual family binders. -/
theorem type_elaborates_replays (written : SignatureLargeFormations.Raw (Raw early)) :
    ∀ (Γ : Context.{u}) (locals : Locals Γ),
      SignatureCompleteSignature.Types.elaborate (OldHost) Γ locals written = SignatureCompleteSignature.Types.elaborate (NewHost) Γ locals (translateType embed written) := by
  have replay (Γ : Context.{u}) (locals : Locals Γ) (source : Raw early) :=
    declaration_code_replays embed oldEnv newEnv external oldFull newFull oldDeclarations newDeclarations actual locals source
  induction written with
  | typeUniverse => intro Γ locals; rfl
  | decode code => intro Γ locals; simp only [translateType, SignatureCompleteSignature.Types.elaborate, replay]
  | codeIdentity first next => intro Γ locals; simp only [translateType, SignatureCompleteSignature.Types.elaborate, replay]
  | inductiveProduct domain body ih => intro Γ locals; simp only [translateType, SignatureCompleteSignature.Types.elaborate, replay, ih]
  | externalProduct token body ih =>
    intro Γ locals
    cases found : external.domain Γ token with
    | none => simp only [SignatureCompleteSignature.Types.elaborate, translateType, fullHost, found]
    | some domain =>
      simp only [SignatureCompleteSignature.Types.elaborate, translateType, fullHost, found]
      exact congrArg (Option.map (TypeForm.externalProduct domain)) (ih domain.family.total _)

include actual in
/-- Entire checked declaration telescopes replay under the finite
registry widening, with the same native extensions and local values. -/
theorem declarations_elaborate_replays (written : List (SignatureLargeFormations.Raw (Raw early))) :
    ∀ (Γ : Context.{u}) (locals : Locals Γ),
      SignatureCompleteSignature.elaborate (OldHost) Γ locals written =
        SignatureCompleteSignature.elaborate (NewHost) Γ locals (written.map (translateType embed)) := by
  have replay := type_elaborates_replays embed oldEnv newEnv external oldFull newFull oldDeclarations newDeclarations actual
  unfold SignatureCompleteSignature.elaborate
  induction written with
  | nil => intro Γ locals; rfl
  | cons current rest ih =>
    intro Γ locals
    have field : (declarationHost (OldHost)).read Γ locals current =
        (declarationHost (NewHost)).read Γ locals (translateType embed current) :=
      congrArg (Option.map (SignatureCompleteSignature.bind locals)) (replay current Γ locals)
    change ((declarationHost (OldHost)).read Γ locals current).bind
        (fun step => (SignatureDeclarationTelescope.elaborate (declarationHost (OldHost)) step.formation.total step.locals rest).bind
          (fun tail => some (SignatureDeclarationTelescope.Telescope.extend step tail))) =
      ((declarationHost (NewHost)).read Γ locals (translateType embed current)).bind
        (fun step => (SignatureDeclarationTelescope.elaborate (declarationHost (NewHost)) step.formation.total step.locals
          (rest.map (translateType embed))).bind (fun tail => some (SignatureDeclarationTelescope.Telescope.extend step tail)))
    rw [field]
    apply Option.bind_congr
    intro step _
    exact congrArg (fun tail => tail.bind (fun checked => some (SignatureDeclarationTelescope.Telescope.extend step checked)))
      (ih step.formation.total step.locals)

end Declarations

end Evaluation

section AppendedModel

open PrincipalMatching.DecodedConstructors.ProfileCompiler
open SignatureAppendedMethodAlignment (oldRegistry joinedRegistry inherited reductEnvironment retagCompiler reductReading)
open SignatureGeneratedComputationGuards (BranchAlignment)

variable {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {earlier : AdaptiveSequential.Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq}
  (step : AdaptiveSequential.Step earlier)
  (printOld : Nat → earlier.Label) (printJoined : Nat → step.next.Label) (printToken : Nat → Token)
  (rename : Nat → Nat) (tag : ∀ head, printJoined (rename head) = Sum.inl (printOld head))

/-- The numeric embedding obtained from one actual checked tagged append. -/
def appendEmbedding :
    RegistryEmbedding (oldRegistry step printOld printToken) (joinedRegistry step printJoined printToken) where
  rename := rename
  operation := inherited step
  profile op := (SignatureAppendedMethodAlignment.inherited_head step op).symm
  check head labels := SignatureAppendedMethodAlignment.check_tagged step printOld printJoined printToken
    (tag head) (labels := labels)

set_option hygiene false in
local notation "Embedding" => appendEmbedding step printOld printJoined printToken rename tag

private theorem append_branch {head : Nat} {labels : List Nat}
    (selected : Resolved (oldRegistry step printOld printToken) head labels) :
    (Embedding).branch selected = SignatureAppendedMethodAlignment.branch step printOld printJoined printToken (tag head)
      selected (checked_resolved _ selected) := by
  have target := (Embedding).target_resolution_reads selected
  have original := (SignatureAppendedMethodAlignment.branch step printOld printJoined printToken (tag head)
    selected (checked_resolved _ selected)).nextRead
  exact (Embedding).branch_equal rfl (Option.some.inj (target.symm.trans original))

variable {Y : Diagram.{m,m,m} J} (rows : step.next.Rows Y)
  (joined : InfinitaryEnvironment.{m,u} step.next.written.domains rows)
  (full : LedgerIteration.FullTarget rows (step.next.written.domains.templates C))

/-- The old checker uses the actual reduct and the retagged finite callback. -/
def appendReductEnvironment :
    InfinitaryEnvironment.{m,u} earlier.written.domains (step.reduct rows) :=
  reductEnvironment step rows joined (retagCompiler rename joined.localCompiler).constructor

set_option hygiene false in
local notation "OldEnvironment" => appendReductEnvironment step rename rows joined

include full in
private theorem reverse_reading {head : Nat} {labels : List Nat}
    (selected : Resolved (oldRegistry step printOld printToken) head labels) :
    (reverseBranch ((Embedding).branch selected)).ReadingAlignment joined (OldEnvironment) := by
  rw [append_branch step printOld printJoined printToken rename tag selected]
  constructor
  · intro Γ entries inputs source slot
    exact source slot
  · intro inputs valid
    exact (step.original_valid rows selected.val inputs).mpr valid
  · intro Γ inputs first last fromFirst fromLast
    have same := full.functional first last (fun slot => (fromFirst slot).trans (fromLast slot).symm)
    exact congrArg (fun value => (joined.result Γ (inherited step selected.val)).read value) same

variable {Value : Context.{u} → Type (u+2)}
  (oldSupply : Supplier (oldRegistry step printOld printToken) (OldEnvironment) Value)
  (joinedSupply : Supplier (joinedRegistry step printJoined printToken) joined Value)

/-- The actual tagged append provides whole-checker replay when both
certificate suppliers are complete. The pointwise law follows from
the inherited guarded domain and the same terminal row semantics. -/
theorem append_host_replays (oldComplete : oldSupply.Complete) (newComplete : joinedSupply.Complete) :
    HostReplay (Embedding) (OldEnvironment) joined (step.reduct_full_target rows full) full oldSupply joinedSupply := by
  refine HostReplay.ofComplete (Embedding) (OldEnvironment) joined (step.reduct_full_target rows full) full
    oldSupply joinedSupply rfl (fun _ _ _ _ _ => rfl) oldComplete newComplete ?_ ?_
  · intro head labels selected
    rw [append_branch step printOld printJoined printToken rename tag selected]
    exact reductReading step rows joined printOld printJoined printToken (tag head)
      selected (checked_resolved _ selected) (retagCompiler rename joined.localCompiler).constructor full
  · intro head labels selected
    exact reverse_reading step printOld printJoined printToken rename tag rows joined full selected

section AppendedDeclarations

open SignatureCompleteSignature (Locals fullHost)

variable (external : SignatureExternalProducts.Host.{u})
  (oldDeclarations : Supplier (oldRegistry step printOld printToken) (OldEnvironment) SignatureLexicalTypeClosure.Value)
  (newDeclarations : Supplier (joinedRegistry step printJoined printToken) joined SignatureLexicalTypeClosure.Value)

/-- The old declarations replay exactly in the actual appended model.
    Completeness of the local certificate suppliers suffices for both
    constructor branches on the inherited part of the terminal model. -/
theorem append_declarations_replay (oldComplete : oldDeclarations.Complete) (newComplete : newDeclarations.Complete)
    (Γ : Context.{u}) (locals : Locals Γ)
    (written : List (SignatureLargeFormations.Raw (Raw (oldRegistry step printOld printToken)))) :
    SignatureCompleteSignature.elaborate
      (fullHost (oldRegistry step printOld printToken) (OldEnvironment) external
        (step.reduct_full_target rows full) oldDeclarations) Γ locals written =
    SignatureCompleteSignature.elaborate
      (fullHost (joinedRegistry step printJoined printToken) joined external full newDeclarations)
      Γ locals (written.map (translateType (Embedding))) :=
  declarations_elaborate_replays (Embedding) (OldEnvironment) joined external
    (step.reduct_full_target rows full) full oldDeclarations newDeclarations
    (append_host_replays step printOld printJoined printToken rename tag rows joined full
      oldDeclarations newDeclarations oldComplete newComplete) written Γ locals

end AppendedDeclarations

end AppendedModel

end NatCubical.Glue.Sections.SignatureRegistrySourceReplay

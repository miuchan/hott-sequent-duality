import CubicalNativeSourceRegisteredExecution
import CubicalNativeConversionStackNormalization

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.SourceConversionStack

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open GeneratedFormation (Names Resolver Payload Located Certificate)
open GeneratedFormation.SourceRegistration (Compare Table Registered buildProof proofFields siteFields headFields)
open NativeCutProof (IdentityErasure)
open NativeCutProof.NatNormalization
open NativeCutProof.NatNormalization.Integrated (Exact Full)
open NativeCutProof.NatNormalization.Integrated.ConversionDecision (ProbeLookup identity inversePair)
open NativeJudgement.StepSearch (Inspection)
open ResidualReceiptCatalogue (ScopedProof)
open PathGlueRetag (CancelRoundtrip roundtripProof)
open WrittenNat (Recognizer)
open NativeTerms (GuardBases)

open NativeCutProof.ConversionStackNormalization (constructorHead only_conversion_roots)

set_option maxHeartbeats 1000000

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n}
  {A B C : Small c} {a : Section A}

private def noProbes : ProbeLookup := fun _ _ => none

private theorem convert_fields (form : Derivation c B) (iso : FibrantIso A B) (body : NativeJudgement true scope a) :
    proofFields (pack (.convert form iso body)) =
      (GeneratedFormation.Inventory.fields form ++
        [.pull iso.forward.value, .pull iso.backward.value, .pull (Map.identityMap A.family.total)]) ++
      proofFields (pack body) := by
  unfold proofFields
  rw [AdaptiveResidualDecisions.premises.eq_def]
  rfl

private theorem child_fields (form : Derivation c B) (iso : FibrantIso A B) (body : NativeJudgement true scope a) :
    proofFields (pack body) ⊆ proofFields (pack (.convert form iso body)) := by
  rw [convert_fields]
  exact List.subset_append_right _ _

private theorem replace_child_fields (form : Derivation c B) (iso : FibrantIso A B)
    {first next : NativeJudgement true scope a} (included : proofFields (pack next) ⊆ proofFields (pack first)) :
    proofFields (pack (.convert form iso next)) ⊆ proofFields (pack (.convert form iso first)) := by
  rw [convert_fields, convert_fields]
  intro item listed
  exact List.mem_append.mpr ((List.mem_append.mp listed).imp id (fun known => included known))

private theorem own_fields (proof : NativeJudgement true scope a) {field : Payload}
    (seen : field ∈ GeneratedFormation.Inventory.fields proof.formation) : field ∈ proofFields (pack proof) := by
  apply GeneratedFormation.SourceRegistration.siteFields_listed (pack proof) (site := ScopedProof.ofProof (pack proof))
  · rw [AdaptiveResidualDecisions.premises.eq_def]
    exact List.mem_cons_self
  · exact List.mem_append_left _ seen

private theorem conversion_maps (form : Derivation c B) (iso : FibrantIso A B)
    (body : NativeJudgement true scope a) {field : Payload}
    (seen : field ∈ [.pull iso.forward.value, .pull iso.backward.value, .pull (Map.identityMap A.family.total)]) :
    field ∈ proofFields (pack (.convert form iso body)) := by
  rw [convert_fields]
  exact List.mem_append_left _ (List.mem_append_right _ seen)

private theorem identity_fields {first next : NativeCutProof scope} (move : IdentityErasure first next) :
    proofFields next ⊆ proofFields first := by
  cases move with | erase body => exact child_fields _ _ body

private theorem inverse_fields {first next : NativeCutProof scope} (move : CancelRoundtrip first next) :
    proofFields next ⊆ proofFields first := by
  cases move with
  | cancel iso middle outer body restores =>
    exact (child_fields middle iso body).trans
      (child_fields outer (PathGlueRetag.inverse iso) (.convert middle iso body))

private theorem inspected_fields (form : Derivation c B) (iso : FibrantIso A B) (body : NativeJudgement true scope a)
    (unpulled : form.rootIsPull = false) (quiet : constructorHead body.tree = true)
    {next : NativeJudgement true scope (DependentPiSigma.convert iso a)}
    (move : Integrated.searchRoots.moves (.convert form iso body) next) :
    proofFields (pack next) ⊆ proofFields (pack (.convert form iso body)) :=
  (only_conversion_roots form iso body unpulled quiet move).elim identity_fields inverse_fields

section Inventory

variable {probe : Compare} {initial : Table} {input : List Payload} (registered : Registered probe initial input)

private theorem certificate (proof : NativeJudgement true scope a)
    (covered : proofFields (pack proof) ⊆ input) :
    Nonempty (Certificate registered.registry.table.names proof.formation) :=
  registered.certificate _ (fun _ member => covered (own_fields proof member))

private theorem named (field : Payload) (present : field ∈ input) :
    Nonempty (Located registered.registry.table.names field) := by
  obtain ⟨name, _⟩ := Option.isSome_iff_exists.mp (registered.registry.resolves (registered.includes field present))
  exact ⟨name⟩

theorem identity_from_inventory (form : Derivation c B) (iso : FibrantIso A B) (body : NativeJudgement true scope a)
    (covered : proofFields (pack (.convert form iso body)) ⊆ input) :
    (identity registered.registry.resolve noProbes (.convert form iso body)).isSome = true := by
  obtain ⟨source⟩ := certificate registered body ((child_fields form iso body).trans covered)
  obtain ⟨target⟩ := certificate registered (.convert form iso body) covered
  apply Integrated.ConversionDecision.identity_available registered.registry.resolve registered.registry.complete _ form iso body source target
  intro _
  exact .inl ⟨named registered _ (covered (conversion_maps form iso body (by simp))),
    named registered _ (covered (conversion_maps form iso body (by simp)))⟩

theorem inverse_from_inventory (outer : Derivation c C) (back : FibrantIso B C)
    (middle : Derivation c B) (go : FibrantIso A B) (body : NativeJudgement true scope a)
    (covered : proofFields (pack (.convert outer back (.convert middle go body))) ⊆ input) :
    (inversePair registered.registry.resolve noProbes (.convert outer back (.convert middle go body))).isSome = true := by
  let current := NativeJudgement.convert middle go body
  have inner : proofFields (pack current) ⊆ input := (child_fields outer back current).trans covered
  obtain ⟨source⟩ := certificate registered body ((child_fields middle go body).trans inner)
  obtain ⟨target⟩ := certificate registered (.convert outer back current) covered
  apply Integrated.ConversionDecision.inversePair_available registered.registry.resolve registered.registry.complete _
    outer back middle go body source target
  intro _
  exact .inl ⟨named registered _ (covered (conversion_maps outer back current (by simp))),
    named registered _ (inner (conversion_maps middle go body (by simp)))⟩

private theorem two_conversions_available (form : Derivation c B) (iso : FibrantIso A B)
    (body : NativeJudgement true scope a) (covered : proofFields (pack (.convert form iso body)) ⊆ input)
    (eligible : Integrated.inversePairHead (.convert form iso body) = true) :
    (inversePair registered.registry.resolve noProbes (.convert form iso body)).isSome = true := by
  cases body <;> try contradiction
  case convert => exact inverse_from_inventory registered form iso _ _ _ covered

end Inventory
section Normalize

open NativeCutProof.ConversionStackNormalization (Result execute finish finish_available)

/-- This is a syntactic class of actual proof stacks. Formation and
isomorphism decisions are absent from the class definition. -/
inductive Stack :
    {A : Small c} → {a : Section A} → NativeJudgement true scope a → Prop where
  | base {A : Small c} {a : Section A} (proof : NativeJudgement true scope a)
      (terminal : NativeCutProof.ConstructorTerminals.accepted proof = true) : Stack proof
  | wrap {A B : Small c} {a : Section A} (form : Derivation c B) (iso : FibrantIso A B)
      (body : NativeJudgement true scope a) (inner : Stack body)
      (unpulled : form.rootIsPull = false) : Stack (.convert form iso body)

private theorem accepted_constructor (proof : NativeJudgement true scope a)
    (terminal : NativeCutProof.ConstructorTerminals.accepted proof = true) :
    constructorHead proof.tree = true := by
  cases proof <;> first | cases terminal | rfl

theorem Stack.quiet {proof : NativeJudgement true scope a} (stack : Stack proof) :
    constructorHead proof.tree = true := by
  induction stack with
  | base proof terminal => exact accepted_constructor proof terminal
  | wrap form iso body inside _ ih => exact ih

private theorem finish_fields {names : Names} (forms : Resolver names)
    (form : Derivation c B) (iso : FibrantIso A B) (body : NativeJudgement true scope a)
    (terminal : ∀ next, ¬ Full (pack body) next)
    {result : Result (.convert form iso body)}
    (read : finish forms noProbes form iso body terminal = some result) :
    proofFields (pack result.execution.reduct) ⊆ proofFields (pack (.convert form iso body)) := by
  unfold finish at read
  split at read
  · rename_i eligible
    obtain ⟨inspection, found, outcome⟩ := Option.map_eq_some_iff.mp read
    cases inspection with
    | found move =>
      cases outcome
      exact inspected_fields form iso body eligible.1 eligible.2 move.property
    | absent missing =>
      cases outcome
      exact fun _ listed => listed
  · contradiction

private theorem execute_base {names : Names} (forms : Resolver names)
    (proof : NativeJudgement true scope a)
    (terminal : NativeCutProof.ConstructorTerminals.accepted proof = true) :
    ∃ result, execute forms noProbes proof = some result ∧ result.execution.reduct = proof := by
  have accepted : NativeCutProof.ConstructorTerminals.accepted (pack proof).proof = true := terminal
  have ready : NativeCutProof.ConstructorTerminals.read (pack proof) =
      some ⟨NativeCutProof.ConstructorTerminals.terminal accepted⟩ := by
    unfold NativeCutProof.ConstructorTerminals.read
    rw [dite_eq_left accepted]
  cases proof <;> first
    | cases terminal
    | (rw [execute.eq_def]; dsimp only; rw [ready]; exact ⟨_, rfl, rfl⟩)

variable {probe : Compare} {initial : Table} {input : List Payload} (registered : Registered probe initial input)

/-- A single exact name table over the original proof suffices. At every
rebuilt child, conversion erasure keeps all needed formation and map
payloads inside that original finite inventory. -/
theorem execute_named {proof : NativeJudgement true scope a} (stack : Stack proof)
    (covered : proofFields (pack proof) ⊆ input) :
    ∃ result, execute registered.registry.resolve noProbes proof = some result ∧
      proofFields (pack result.execution.reduct) ⊆ proofFields (pack proof) := by
  induction stack with
  | base proof terminal =>
    obtain ⟨result, ran, unchanged⟩ := execute_base registered.registry.resolve proof terminal
    refine ⟨result, ran, ?_⟩
    rw [unchanged]
    exact fun _ listed => listed
  | wrap form iso body inner unpulled recurse =>
    obtain ⟨under, prior, childFields⟩ := recurse ((child_fields form iso body).trans covered)
    have rebuildFields := replace_child_fields form iso childFields
    have names : proofFields (pack (.convert form iso under.execution.reduct)) ⊆ input :=
      rebuildFields.trans covered
    have quiet : constructorHead under.execution.reduct.tree = true := under.tree ▸ inner.quiet
    obtain ⟨last, found⟩ := Option.isSome_iff_exists.mp (finish_available registered.registry.resolve noProbes
      form iso under.execution.reduct under.terminal unpulled quiet
      (identity_from_inventory registered form iso under.execution.reduct names)
      (two_conversions_available registered form iso under.execution.reduct names))
    let prepared := under.execution.under (.convert form iso) (NativeJudgement.CompatibleStep.convert form iso)
    let result : Result (.convert form iso body) :=
      ⟨prepared.thenDo last.execution, last.terminal, under.tree.trans last.tree⟩
    refine ⟨result, ?_, ?_⟩
    · simp only [execute, prior, Option.bind_eq_bind, Option.bind_some, found, Option.pure_def, result, prepared]
    · exact (finish_fields registered.registry.resolve form iso under.execution.reduct under.terminal found).trans rebuildFields

end Normalize


section Written

variable {decls : VariableDeclarations scope} {mode : Judgement} {goal : Goal c mode}
  {host : Host} {recognizer : Recognizer} {written : Written scope decls goal}

/-- Reflect one finite inventory of the actual input native proof. -/
def run (probe : Compare) (initial : Table) (source : NativeCutProof scope) : Option (Integrated.Result source) :=
  (buildProof probe initial source).bind fun registered =>
    NativeCutProof.ConversionStackNormalization.run registered.registry.resolve noProbes source

theorem run_available (probe : Compare) (initial : Table) (source : NativeCutProof scope)
    (eligible : Stack source.proof) (inventory : (buildProof probe initial source).isSome = true) :
    (run probe initial source).isSome = true := by
  obtain ⟨registered, found⟩ := Option.isSome_iff_exists.mp inventory
  obtain ⟨result, computed, _⟩ := execute_named registered eligible (fun _ listed => listed)
  rw [run, found]
  change (NativeCutProof.ConversionStackNormalization.run registered.registry.resolve noProbes source).isSome = true
  cases source with
  | mk type member proof =>
    unfold NativeCutProof.ConversionStackNormalization.run
    dsimp only
    have ran : NativeCutProof.ConversionStackNormalization.execute registered.registry.resolve noProbes proof = some result := computed
    rw [ran]
    rfl

structure WrittenResult (written : Written scope decls goal) where
  prepared : CheckedWrittenExecution.Prepared host recognizer written
  execution : Integrated.Result prepared.ready

def fromPrepared (probe : Compare) (initial : Table)
    (prepared : CheckedWrittenExecution.Prepared host recognizer written) :
    Option (WrittenResult (host := host) (recognizer := recognizer) written) :=
  (run probe initial prepared.ready).map fun normalized => ⟨prepared, normalized⟩

/-- Start from the unified written preparation and certify its actual
residual when it is a covered constructor conversion stack. -/
noncomputable def runWritten {names : Names} (baseline : Resolver names)
    (probe : Compare) (initial : Table) (host : Host) (recognizer : Recognizer)
    (guards : GuardBases) (coverBases : CoveringKan.Bases) (generators : ContextualNatReplay.Generators)
    (written : Written scope decls goal) :
    Option (WrittenResult (host := host) (recognizer := recognizer) written) :=
  (CheckedWrittenExecution.readPrepared host recognizer baseline guards coverBases generators written).bind
    (fromPrepared probe initial)

theorem runWritten_available {names : Names} (baseline : Resolver names)
    (probe : Compare) (initial : Table) (guards : GuardBases) (coverBases : CoveringKan.Bases)
    (generators : ContextualNatReplay.Generators) {prepared : CheckedWrittenExecution.Prepared host recognizer written}
    (read : CheckedWrittenExecution.readPrepared host recognizer baseline guards coverBases generators written = some prepared)
    (eligible : Stack prepared.ready.proof) (inventory : (buildProof probe initial prepared.ready).isSome = true) :
    (runWritten baseline probe initial host recognizer guards coverBases generators written).isSome = true := by
  rw [runWritten, read, Option.bind_some, fromPrepared, Option.isSome_map]
  exact run_available probe initial prepared.ready eligible inventory

theorem WrittenResult.compiles (result : WrittenResult (host := host) (recognizer := recognizer) written) :
    NativeTerms.compile host recognizer written = some result.prepared.source :=
  result.prepared.compiles

theorem WrittenResult.reads (result : WrittenResult (host := host) (recognizer := recognizer) written) :
    result.execution.last.inferredMember = result.prepared.source.inferredMember :=
  result.execution.reads.trans result.prepared.reads

theorem WrittenResult.terminal (result : WrittenResult (host := host) (recognizer := recognizer) written) :
    ∀ next, ¬ Full result.execution.last next :=
  result.execution.terminal

theorem WrittenResult.originalConversion (result : WrittenResult (host := host) (recognizer := recognizer) written) :
    NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization
      result.prepared.source result.execution.last :=
  result.prepared.conversion.trans (NativeCutProof.symmetricCutSpecialization_iff_unital.mpr
    (congrArg InferredMember.unital result.execution.reads.symm))

end Written


end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.SourceConversionStack

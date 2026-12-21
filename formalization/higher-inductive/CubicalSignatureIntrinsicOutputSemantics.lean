import CubicalSignatureRecursiveIndexedResults
import CubicalSignatureFiniteCallPositions

namespace NatCubical.Glue.Sections.SignatureIntrinsicBoundaries

open PrincipalMatching PrincipalMatching.DecodedConstructors
open PrincipalMatching.DecodedConstructors.ProfileCompiler
open LedgerIteration
open DeclarativeRaw.Named (Names)
open InfinitaryOperands (Slot)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Synthesized)
open SignatureLexicalTypeClosure (Value)
open SignatureCompleteSignature (Locals termAdapter)
open SignatureCompleteTerms (Raw Supplier OutputReader)
open SignatureUnifiedSurface (InfinitaryEnvironment)
open SignatureNestedInfinitary (Resolved Attempts NodeCertificate)
open SignatureGeneratedComputations (Child NoFiniteCall)
open SignatureLexicalBoundaryLowering (HeadNames Denotes)
open BoundSides (CubeSub)

universe m u

noncomputable section

section Abstract

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} (header : Table.Checked sorts table)
  {domains : Signature.Domains header.signature} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (header.signature.profile C) Y}
  (environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows)
  (full : FullTarget rows (domains.templates C)) (Γ : Context.{u})
  (output : OutputReader environment Value)

/-- Only successful output readings of the actual certificate are
    required to denote its selected row output. -/
def OutputCoherence : Prop :=
  ∀ {operation : header.signature.Operation} {children : Attempts Γ operation}
    (certificate : NodeCertificate environment children) {value : Value Γ},
    output certificate = some value →
      Denotes header environment value (rows.output (certificate.row full).val)

variable {header environment Γ}

private theorem observes_unique {value : Value Γ} {i : J.Obj} {d : Nat} {a b : (Y.carrier i).At d}
    (first : Denotes header environment value a) (next : Denotes header environment value b) : a = b := by
  obtain ⟨core, firstErase, firstAt⟩ := first
  obtain ⟨other, nextErase, nextAt⟩ := next
  cases Option.some.inj (firstErase.symm.trans nextErase)
  exact Option.some.inj ((((environment.host Γ).read_exact _ _).mpr firstAt).symm.trans
    (((environment.host Γ).read_exact _ _).mpr nextAt))

variable {scope : DemandScope.{m,m,m} J} {names : Names VarLabel scope.Variable}
  {registry : HeadResolution.Registry header.interleaved} {heads : HeadNames header registry}
  (external : SignatureExternalProducts.Host.{u}) (supplier : Supplier registry environment Value)
  (valuation : scope.Env Y)

set_option hygiene false in
local notation "Check" =>
  SignatureCompleteTerms.elaborateWithOutput registry environment external full supplier
    (termAdapter environment.localCompiler.identity external) output Γ

/-- Restrict coherence to certificates the supplier selected after
    resolving the original head and reading its recursive operands. -/
def SelectedOutputCoherence : Prop :=
  ∀ {head labels} (selected : Resolved registry head labels),
    registry.check head labels = some selected →
    ∀ (locals : Locals Γ) (operands : Slot selected.val → Raw registry),
      let children := fun slot => (Check locals (operands slot)).bind Value.eraseCore
      ∀ (certificate : NodeCertificate environment children) {value : Value Γ},
        supplier.node Γ locals head labels selected operands children = some certificate →
        output certificate = some value →
          Denotes header environment value (rows.output (certificate.row full).val)

theorem OutputCoherence.forSelected (coherent : OutputCoherence header environment full Γ output) :
    SelectedOutputCoherence (Γ := Γ) full output external supplier := by
  intro head labels selected found locals operands children certificate result supplied reads
  exact coherent certificate reads

private def FiniteObservation {head labels count} (selected : Resolved registry head labels)
    (numbering : Numbering header selected.val count) (locals : Locals Γ)
    (operands : Fin count → Raw registry) (result : Value Γ) : Prop :=
    ∃ row : rows.Row selected.val,
      (∀ slot, ∃ value, Check locals (operands (numbering.2 ▸ numbering.1.number slot)) = some value ∧
        Denotes header environment value (rows.input row slot)) ∧
      Denotes header environment result (rows.output row)

/-- The finite callback preserves the slot numbering and observes the
output at its own native name. -/
def FiniteOutputCoherence : Prop :=
  ∀ {head labels count} (selected : Resolved registry head labels)
    (_found : registry.check head labels = some selected)
    (numbering : Numbering header selected.val count)
    (locals : Locals Γ) (operands : Fin count → Raw registry) (result : Value Γ),
    Check locals (.finiteCall head labels count operands) = some result →
    FiniteObservation full output external supplier selected numbering locals operands result

/-- Only allowed finite source nodes need the finite callback law. -/
def FiniteOutputCoherenceWhen (allows : Raw registry → Prop) : Prop :=
  ∀ {head labels count} (selected : Resolved registry head labels)
    (_found : registry.check head labels = some selected)
    (numbering : Numbering header selected.val count)
    (locals : Locals Γ) (operands : Fin count → Raw registry) (result : Value Γ),
    allows (.finiteCall head labels count operands) →
    Check locals (.finiteCall head labels count operands) = some result →
    FiniteObservation full output external supplier selected numbering locals operands result

theorem FiniteOutputCoherence.when {allows : Raw registry → Prop}
    (laws : FiniteOutputCoherence (Γ := Γ) full output external supplier) :
    FiniteOutputCoherenceWhen (Γ := Γ) full output external supplier allows :=
  fun selected found numbering locals operands result _ checked =>
    laws selected found numbering locals operands result checked

theorem finiteOutputCoherenceWhen_noFinite :
    FiniteOutputCoherenceWhen (Γ := Γ) full output external supplier NoFiniteCall :=
  fun _ _ _ _ _ _ allowed _ => allowed.finiteCall.elim

variable (extra : Extension header names registry)

/-- The laws shared by finite-free and unrestricted symbolic replay. -/
structure CoreOutputCoherence : Prop where
  constructorResult : SelectedOutputCoherence (Γ := Γ) full output external supplier
  reflexivity : ∀ {i : J.Obj} {d : Nat} (core proof : Synthesized Γ) (value : (Y.carrier i).At d),
    (environment.host Γ).operand core value → SignatureSurface.Binding.reflectReflexivity core = some proof →
      (environment.host Γ).operand proof ((Y.carrier i).restrict value CubeSub.weaken)
  extension : ∀ {symbolic lexical source i d} {term : Symbolic header names i d} {result},
    extra symbolic source term →
    Related header names environment Γ valuation symbolic lexical →
    Check lexical source = some result →
    Realizes header names environment Γ valuation term result

structure CompatibleWithOutput : Prop where
  constructorResult : SelectedOutputCoherence (Γ := Γ) full output external supplier
  reflexivity : ∀ {i : J.Obj} {d : Nat} (core proof : Synthesized Γ) (value : (Y.carrier i).At d),
    (environment.host Γ).operand core value → SignatureSurface.Binding.reflectReflexivity core = some proof →
      (environment.host Γ).operand proof ((Y.carrier i).restrict value CubeSub.weaken)
  finite : FiniteOutputCoherence (Γ := Γ) full output external supplier
  extension : ∀ {symbolic lexical source i d} {term : Symbolic header names i d} {result},
    extra symbolic source term →
    Related header names environment Γ valuation symbolic lexical →
    Check lexical source = some result →
    Realizes header names environment Γ valuation term result

variable {full output external supplier valuation extra}

theorem CompatibleWithOutput.core
    (laws : CompatibleWithOutput (Γ := Γ) full output external supplier valuation extra) :
    CoreOutputCoherence (Γ := Γ) full output external supplier valuation extra :=
  ⟨laws.constructorResult, laws.reflexivity, laws.extension⟩

private theorem realize_call {head labels} (selected : Resolved registry head labels)
    (terms : ∀ slot : Slot selected.val,
      Symbolic header names ((header.signature.head selected.val).inputs.scope.sort slot)
        ((header.signature.head selected.val).inputs.scope.cube slot))
    (row : rows.Row selected.val)
    (operands : ∀ slot, DemandTerm.Eval rows valuation ((terms slot).code.lower C) (rows.input row slot))
    {value : Value Γ} (denoted : Denotes header environment value (rows.output row)) :
    Realizes header names environment Γ valuation (Symbolic.call heads selected terms) value :=
  ⟨_, DemandTerm.Eval.call (records := rows) (env := valuation)
    (fun slot => (terms slot).code.lower C) row operands, denoted⟩

/-- Replay the boundary derivation under an allowed source grammar,
following that hypothesis to each actual child of the lexical checker. -/
theorem Compiles.interpretsWithOutputOn
    (laws : CoreOutputCoherence (Γ := Γ) full output external supplier valuation extra)
    {allows : Raw registry → Prop}
    (descendant : ∀ {parent child}, Child parent child → allows parent → allows child)
    (finite : FiniteOutputCoherenceWhen (Γ := Γ) full output external supplier allows)
    {symbolic : List (Option (Local header names))} {source : Raw registry} {i d}
    {term : Symbolic header names i d}
    (translated : Compiles header names registry heads extra symbolic source term)
    (allowed : allows source)
    {lexical : Locals Γ} {value : Value Γ}
    (related : Related header names environment Γ valuation symbolic lexical)
    (checked : Check lexical source = some value) :
    Realizes header names environment Γ valuation term value := by
  induction translated generalizing lexical value with
  | localVar found =>
    obtain ⟨actual, named, realized⟩ := related _ _ found
    exact Option.some.inj (named.symm.trans checked) ▸ realized
  | letE _ _ boundIH bodyIH =>
    simp only [SignatureCompleteTerms.elaborateWithOutput, Option.bind_eq_bind, Option.bind_eq_some_iff] at checked
    obtain ⟨bound, boundAt, bodyAt⟩ := checked
    exact bodyIH (descendant .letBody allowed) (related.push (boundIH (descendant .letValue allowed) related boundAt)) bodyAt
  | letUnrepresented _ bodyIH =>
    simp only [SignatureCompleteTerms.elaborateWithOutput, Option.bind_eq_bind, Option.bind_eq_some_iff] at checked
    obtain ⟨bound, _, bodyAt⟩ := checked
    exact bodyIH (descendant .letBody allowed) (related.pushUnrepresented bound) bodyAt
  | finiteCall selected found numbering terms _ childrenIH =>
    obtain ⟨row, arguments, atResult⟩ := finite selected found numbering _ _ _ allowed checked
    refine realize_call selected terms row ?_ atResult
    intro slot
    obtain ⟨entry, named, atInput⟩ := arguments slot
    obtain ⟨cube, evaluated, denoted⟩ := childrenIH slot
      (descendant (.finiteArgument (numbering.2 ▸ numbering.1.number slot)) allowed) related named
    exact observes_unique denoted atInput ▸ evaluated
  | call selected found terms _ childrenIH =>
    rw [SignatureCompleteTerms.elaborateWithOutput, found, Option.bind_some] at checked
    obtain ⟨cert, supplied, resultAt⟩ := Option.bind_eq_some_iff.mp checked
    refine realize_call selected terms (cert.row full).val ?_
      (laws.constructorResult selected found lexical _ cert supplied resultAt)
    intro slot
    obtain ⟨core, erasedChild, atInput⟩ := cert.typed slot
    obtain ⟨entry, named, erased⟩ := Option.bind_eq_some_iff.mp erasedChild
    obtain ⟨cube, evaluated, denoted⟩ := childrenIH slot (descendant (.callArgument selected found slot) allowed) related named
    change entry.eraseCore = some core at erased
    have same := observes_unique denoted ⟨core, erased, atInput⟩
    exact (same.trans ((cert.row full).property slot).symm) ▸ evaluated
  | refl _ childIH =>
    rw [SignatureCompleteTerms.elaborateWithOutput] at checked
    obtain ⟨core, child, reflected⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨entry, named, erased⟩ := Option.bind_eq_some_iff.mp child
    obtain ⟨proof, exactProof, resultAt⟩ := Option.map_eq_some_iff.mp reflected
    obtain ⟨cube, evaluated, actual, actualErase, atPoint⟩ := childIH (descendant .reflPoint allowed) related named
    change entry.eraseCore = some core at erased
    cases Option.some.inj (actualErase.symm.trans erased)
    subst value
    exact ⟨_, .restrict CubeSub.weaken evaluated, proof, rfl, laws.reflexivity core proof _ atPoint exactProof⟩
  | extension _ encoded => exact laws.extension encoded related checked

/-- Replay the boundary derivation with an unrestricted output policy. -/
theorem Compiles.interpretsWithOutput
    (laws : CompatibleWithOutput (Γ := Γ) full output external supplier valuation extra)
    {symbolic : List (Option (Local header names))} {source : Raw registry} {i d}
    {term : Symbolic header names i d}
    (translated : Compiles header names registry heads extra symbolic source term)
    {lexical : Locals Γ} {value : Value Γ}
    (related : Related header names environment Γ valuation symbolic lexical)
    (checked : Check lexical source = some value) :
    Realizes header names environment Γ valuation term value :=
  translated.interpretsWithOutputOn laws.core (allows := fun _ => True) (fun _ _ => True.intro)
    (FiniteOutputCoherence.when full output external supplier (allows := fun _ => True) laws.finite)
    True.intro related checked

/-- A finite-free source needs no finite callback coherence. -/
theorem Compiles.interpretsWithOutputNoFinite
    (laws : CoreOutputCoherence (Γ := Γ) full output external supplier valuation extra)
    {symbolic : List (Option (Local header names))} {source : Raw registry} {i d}
    {term : Symbolic header names i d}
    (translated : Compiles header names registry heads extra symbolic source term)
    (allowed : NoFiniteCall source)
    {lexical : Locals Γ} {value : Value Γ}
    (related : Related header names environment Γ valuation symbolic lexical)
    (checked : Check lexical source = some value) :
    Realizes header names environment Γ valuation term value :=
  translated.interpretsWithOutputOn laws NoFiniteCall.atChild
    (finiteOutputCoherenceWhen_noFinite full output external supplier) allowed related checked


/-- At the exact certificate returned by the supplier, the symbolic
    call and all its restrictions compute the original row output. -/
theorem Compiles.callRestrictsWithOutput
    (laws : CompatibleWithOutput (Γ := Γ) full output external supplier valuation extra)
    {head : Nat} {labels : List Nat}
    {operands : ∀ selected : Resolved registry head labels, Slot selected.val → Raw registry}
    (selected : Resolved registry head labels) (found : registry.check head labels = some selected)
    {symbolic : List (Option (Local header names))} {lexical : Locals Γ}
    (terms : ∀ slot : Slot selected.val, Symbolic header names ((header.signature.head selected.val).inputs.scope.sort slot)
      ((header.signature.head selected.val).inputs.scope.cube slot))
    (children : ∀ slot, Compiles header names registry heads extra symbolic (operands selected slot) (terms slot))
    (related : Related header names environment Γ valuation symbolic lexical)
    (certificate : NodeCertificate environment (fun slot => (Check lexical (operands selected slot)).bind Value.eraseCore))
    (supplied : supplier.node Γ lexical head labels selected (operands selected)
      (fun slot => (Check lexical (operands selected slot)).bind Value.eraseCore) = some certificate)
    {value : Value Γ} (accepted : output certificate = some value)
    (substitution : CubeSub (header.signature.head selected.val).cube d) :
    DemandTerm.Eval rows valuation (((Symbolic.call heads selected terms).restrict substitution).code.lower C)
      ((Y.carrier (header.signature.head selected.val).sort).restrict
        (rows.output (certificate.row full).val) substitution) := by
  have checked : Check lexical (.call head labels operands) = some value := by
    rw [SignatureCompleteTerms.elaborateWithOutput, found, Option.bind_some]
    change (supplier.node Γ lexical head labels selected (operands selected)
      (fun slot => (Check lexical (operands selected slot)).bind Value.eraseCore)).bind output = _
    rw [supplied, Option.bind_some]
    exact accepted
  obtain ⟨cube, evaluated, denoted⟩ :=
    (Compiles.call selected found terms children).interpretsWithOutput laws related checked
  have resultAt := laws.constructorResult selected found lexical (operands selected) certificate supplied accepted
  exact .restrict substitution (observes_unique denoted resultAt ▸ evaluated)

/-- The ordinary interpretation is a special case of the new result
    coherence, with all the original lexical checks and laws. -/
theorem Compatible.forOrdinaryOutput
    (laws : Compatible header names registry extra environment external full supplier Γ valuation) :
    CompatibleWithOutput (Γ := Γ) full
      (SignatureCompleteTerms.ordinaryOutput environment full (termAdapter environment.localCompiler.identity external))
      external supplier valuation extra where
  constructorResult := by
    intro head labels selected found locals operands children certificate value supplied observed
    have term : value = .core (certificate.result full) := (Option.some.inj observed).symm
    subst value
    exact ⟨_, rfl, laws.constructorResult selected.val (certificate.row full).val⟩
  reflexivity := laws.reflexivity
  finite := by
    intro head labels count selected found numbering locals operands result checked
    obtain ⟨row, each, rfl⟩ := laws.finite selected found numbering locals operands result checked
    exact ⟨row, each, _, rfl, laws.constructorResult selected.val row⟩
  extension := laws.extension

end Abstract

section IndexedSemantics

open SignatureFiniteIndexedResults (ResultArrow)
open SignatureInfinitaryIndexedResults (selectedChart indexedName)
open SignatureRecursiveIndexedResults (indexedOrOrdinary output_indexed output_ordinary)
open SignatureConstructorObservation (IndexedChart withIndexedOperands read_indexed_result)
open SignatureDependentResultRealization (code)

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} (header : Table.Checked sorts table)
  {domains : Signature.Domains header.signature} {X : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (header.signature.profile C) X}
  (environment : InfinitaryEnvironment.{m,m} domains rows) (full : FullTarget rows (domains.templates C))
  (Γ : Context.{m}) (indices : ∀ op : header.signature.Operation, Option (ResultArrow X (header.signature.head op).sort))

set_option hygiene false in
local notation "NativeAdapter" => SignatureCompleteSignature.termAdapter environment.localCompiler.identity external

variable (external : SignatureExternalProducts.Host.{m})

/-- It is enough to observe each selected row at its actual result
    name. Neither unobserved rows nor additional output equations
    enter the indexed-or-ordinary compatibility premise. -/
theorem indexedOrOrdinary_coherent
    (ordinary : ∀ {op : header.signature.Operation} {children : Attempts Γ op}
      (certificate : NodeCertificate environment children), indices op = none →
      (environment.host Γ).operand (certificate.result full) (rows.output (certificate.row full).val))
    (indexed : ∀ {op : header.signature.Operation} {children : Attempts Γ op}
      (certificate : NodeCertificate environment children)
      (selection : ResultArrow X (header.signature.head op).sort), indices op = some selection →
        (environment.host Γ).operand (indexedName environment Γ op (certificate.row full).val selection)
          (rows.output (certificate.row full).val)) :
    OutputCoherence header environment full Γ (indexedOrOrdinary environment indices full NativeAdapter) := by
  intro op children cert result found
  cases chosen : indices op with
  | none =>
    have expected := output_ordinary environment indices full NativeAdapter cert chosen
    have same : result = .core (cert.result full) := Option.some.inj (found.symm.trans expected)
    cases same
    exact ⟨_, rfl, ordinary cert chosen⟩
  | some selection =>
    have expected := output_indexed environment indices full NativeAdapter cert chosen
    have same : result = .core (indexedName environment Γ op (cert.row full).val selection) :=
      Option.some.inj (found.symm.trans expected)
    cases same
    exact ⟨_, rfl, indexed cert selection chosen⟩

section ActualIndexed

variable (points : ∀ Γ : Context.{m}, J.Obj → (d : Nat) → Option (Γ.At d))
  (charts : ∀ (Γ : Context.{m}) (sort : J.Obj), Option (IndexedChart X Γ sort))
  {operation : header.signature.Operation} {children : Attempts Γ operation}

set_option hygiene false in
local notation "Prepared" => withIndexedOperands environment points charts

variable (certificate : NodeCertificate (Prepared) children)
  (selection : ResultArrow X (header.signature.head operation).sort)

set_option hygiene false in
local notation "Row" => (certificate.row full).val
set_option hygiene false in
local notation "Sort" => (header.signature.head operation).sort
set_option hygiene false in
local notation "Rank" => (header.signature.head operation).cube
set_option hygiene false in
local notation "ActualChart" => selectedChart (Prepared) Γ operation Row selection
set_option hygiene false in
local notation "IndexedName" => indexedName (Prepared) Γ operation Row selection

/-- The indexed clause of the coherence theorem is discharged by the
    actual indexed operand host when its selected chart and generic
    point match the emitted result. -/
theorem selected_indexed_operand (point : Γ.At Rank)
    (generic : (((Prepared).result Γ operation).parameterMap).apply point = genericCube Rank)
    (chosen : charts Γ Sort = some ActualChart)
    (atPoint : points Γ Sort Rank = some point)
    (reflects : environment.localCompiler.identity.converts
      (code selection.kan (ActualChart).index) (code selection.kan (ActualChart).index))
    (miss : (environment.host Γ).read (i := Sort) (d := Rank) IndexedName = none) :
    ((Prepared).host Γ).operand IndexedName (rows.output Row) :=
  (((Prepared).host Γ).read_exact _ _).mp
    (read_indexed_result environment points charts ((Prepared).result Γ operation).parameterMap (rows.output Row)
      selection.arrow selection.kan point generic chosen atPoint reflects miss)

end ActualIndexed
end IndexedSemantics

end
end NatCubical.Glue.Sections.SignatureIntrinsicBoundaries

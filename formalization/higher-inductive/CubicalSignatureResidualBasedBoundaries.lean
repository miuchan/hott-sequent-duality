import CubicalSignatureGeneratedComputationSemantics

namespace NatCubical.Glue.Sections.SignatureResidualBasedBoundaries

open PrincipalMatching PrincipalMatching.DecodedConstructors
open PrincipalMatching.DecodedConstructors.ProfileCompiler
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction
open LedgerIteration ConstructorCharts ScheduledTarget
open DeclarativeRaw.Named (Names)
open SignatureIdentityCompiler (Context Arguments)
open SignatureLexicalTypeClosure (Value)
open SignatureGeneratedComputations (Site Placement Occurrence Runtime Reading declaredHead)
open SignatureIntrinsicBoundaries (Symbolic Realizes)
open SignatureComputedBatches (Batch)
open BoundSides (CubeSub)
open SignatureSurface (Synthesized)
open SignatureCompleteSignature (termAdapter)

universe m u

noncomputable section

section ComputationFaces

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  {registry : HeadResolution.Registry signature} {S : DirectedStages.{m}}
  {C : DiagramChain.{m,m,m,m} S J} {domains : Signature.Domains signature.lower}
  {Y : Diagram.{m,m,m} J}
  {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains records}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget records (domains.templates C)}
  {V : Context.{u} → Type (u+2)} {supplier : SignatureCompleteTerms.Supplier registry environment V}
  {adapter : SignatureCompleteTerms.Adapter V}
  {Γ : Context.{u}} {locals : List (V Γ)} {occurrence : Occurrence registry}

theorem beta_degree (beta : occurrence.IsBeta) (d : Nat) : occurrence.degree d = d+1 := by
  cases occurrence with
  | j _ _ _ _ _ => cases beta
  | jBeta _ _ _ => rfl

def betaFace (beta : occurrence.IsBeta) (d : Nat) (side : Bool) : CubeSub (occurrence.degree d) d :=
  (beta_degree beta d).symm ▸ CubeSub.close side

def betaLift (beta : occurrence.IsBeta) (sub : CubeSub d e) :
    CubeSub (occurrence.degree d) (occurrence.degree e) := by
  rw [beta_degree beta d, beta_degree beta e]
  exact sub.lift

variable (reading : Reading environment external full supplier adapter locals occurrence)
  (beta : occurrence.IsBeta) {A : Presheaf.{m}} (interpretation : Map reading.target A)

def betaEndpoint (point : Γ.At d) (side : Bool) : A.At d :=
  match reading with
  | .elimination _ => False.elim beta
  | .computation checked =>
    if side then interpretation.apply (checked.inputs.motiveJudgement.method.apply point)
    else interpretation.apply ((checked.inputs.motiveJudgement.elimination
      (Arguments.reflexivity checked.inputs.binder)).apply point)

theorem beta_value_restrict (point : Γ.At d) (side : Bool) :
    A.restrict (reading.evaluate interpretation point) (betaFace beta d side) =
      betaEndpoint reading beta interpretation point side := by
  cases reading with
  | elimination _ => cases beta
  | computation checked =>
    exact SignatureComputedBasedRows.computation_endpoint checked.inputs.motiveJudgement interpretation
      (.computation checked.inputs.motiveJudgement checked.inputs.bodyExpr checked.inputs.methodExpr) point side

theorem beta_value_restrict_mixed (point : Γ.At d) (sub : CubeSub d e) :
    A.restrict (reading.evaluate interpretation point) (betaLift beta sub) =
      reading.evaluate interpretation (Γ.restrict point sub) := by
  cases reading with
  | elimination _ => cases beta
  | computation checked =>
    exact SignatureComputedBasedRows.computation_restrict checked.inputs.motiveJudgement interpretation
      (.computation checked.inputs.motiveJudgement checked.inputs.bodyExpr checked.inputs.methodExpr) point sub

end ComputationFaces

section KernelOutput

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  {registry : HeadResolution.Registry signature} {S : DirectedStages.{m}}
  {C : DiagramChain.{m,m,m,m} S J} {domains : Signature.Domains signature.lower}
  {Y : Diagram.{m,m,m} J}
  {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains records}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget records (domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {Γ : Context.{u}} {locals : List (Value Γ)} {occurrence : Occurrence registry}
  (reading : Reading environment external full supplier
    (termAdapter environment.localCompiler.identity external) locals occurrence)

/-- The same recorded kernel program determines the actual original
    lexical result and the row cube, for member and universe elimination. -/
def nativeResult : Synthesized Γ :=
  match reading with
  | .elimination checked => checked.kernel.output
  | .computation checked =>
    SignatureSurface.Binding.beta checked.inputs.motiveJudgement checked.inputs.bodyExpr checked.inputs.methodExpr

theorem native_result_erases : reading.lexicalValue.eraseCore = some (nativeResult reading) := by
  cases reading with
  | elimination checked => exact congrArg Value.eraseCore checked.exactOutput.symm
  | computation checked => exact congrArg Value.eraseCore checked.exactOutput.symm

end KernelOutput

section TypedCall

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {body : Independent.Body (J := J) table}
  (accepted : AdaptiveSequential.Compiled C sorts sortEq body)
  {signature : InterleavedSignature J} {registry : HeadResolution.Registry signature}
  {Index : Type m} {sites : Index → Site.{m,u} (VarLabel := VarLabel) sorts registry}
  (placement : Placement sites accepted.headers) (position : Index)
  {scope : DemandScope.{m,m,m} J} {names : Names VarLabel scope.Variable}

abbrev operation := (placement.reference position).val

/-- The operands use the generated operation's exact typed slots. -/
abbrev Operands :=
  ∀ slot : (accepted.headers.signature.head (operation accepted placement position)).inputs.scope.Variable,
    Symbolic accepted.headers names ((accepted.headers.signature.head (operation accepted placement position)).inputs.scope.sort slot)
      ((accepted.headers.signature.head (operation accepted placement position)).inputs.scope.cube slot)

variable (operands : Operands (names := names) accepted placement position)

/-- Lower a residual occurrence to the actual allocated name and the
    symbolic operands of its context. No model or row is consulted. -/
def resolved : Symbolic accepted.headers names (accepted.headers.signature.head (operation accepted placement position)).sort
    (accepted.headers.signature.head (operation accepted placement position)).cube :=
  Batch.symbolicCall (placement.reference position) operands

/-- Its nominal output degree is the one inferred from the original
    occurrence, including the extra dimension of a beta proof. -/
def term : Symbolic accepted.headers names (sites position).resultSort (sites position).degree :=
  cast (congrArg (fun head : Head J => Symbolic accepted.headers names head.sort head.cube) (placement.profile position))
    (resolved accepted placement position operands)

section Semantics

variable {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains records}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget records (domains.templates C)}
  {V : Context.{u} → Type (u+2)} {supplier : SignatureCompleteTerms.Supplier registry environment V}
  {adapter : SignatureCompleteTerms.Adapter V}
  {X : Diagram.{m,m,m} J}
  (runtime : Runtime sites environment external full supplier adapter X)
  (selected : runtime.Readings) (seed : accepted.Rows X)

private abbrev batch := runtime.toBatch accepted placement selected
private abbrev added := (batch accepted placement runtime selected).adjoin seed
private abbrev free := accepted.freeRows (added accepted placement runtime selected seed)
private abbrev unit := accepted.unit (added accepted placement runtime selected seed)

variable (parameter : runtime.Parameter position)
  (valuation : scope.Env (accepted.Free (added accepted placement runtime selected seed)))

/-- Each symbolic operand evaluates to the corresponding actually
    retained native input, mapped to the canonical carrier. -/
def OperandsRead : Prop :=
  ∀ slot, DemandTerm.Eval (free accepted placement runtime selected seed) valuation ((operands slot).code.lower C)
    (((unit accepted placement runtime selected seed).component _).apply
      ((batch accepted placement runtime selected).inputs position parameter slot))

/-- Lift both the result type and the denotation along the same exact
    head equation, so the kernel reading uses the original sort and grade. -/
private theorem transport_eval {old new : Head J}
    (same : old = new) {terms : Symbolic accepted.headers names old.sort old.cube}
    {expected : (X.carrier new.sort).At new.cube}
    (found : DemandTerm.Eval (free accepted placement runtime selected seed) valuation (terms.code.lower C)
      (((unit accepted placement runtime selected seed).component old.sort).apply (same.symm ▸ expected))) :
    DemandTerm.Eval (free accepted placement runtime selected seed) valuation
      ((cast (congrArg (fun head : Head J => Symbolic accepted.headers names head.sort head.cube) same) terms).code.lower C)
      (((unit accepted placement runtime selected seed).component new.sort).apply expected) := by
  cases same
  exact found

/-- A generated call evaluates to the image of the original checked
    J or entire beta cube in the actual relative free model. The
    operand readings are required at the exact retained tuple. -/
theorem computes (reads : OperandsRead accepted placement position operands runtime selected seed parameter valuation) :
    DemandTerm.Eval (free accepted placement runtime selected seed) valuation
      ((term accepted placement position operands).code.lower C)
      (((unit accepted placement runtime selected seed).component (sites position).resultSort).apply
        ((selected position).evaluate (runtime.interpretation position (selected position)) (runtime.point position parameter))) := by
  have actual := (batch accepted placement runtime selected).generated_call seed (placement.reference position) operands
    position rfl parameter valuation reads
  exact transport_eval accepted placement runtime selected seed valuation (placement.profile position) actual

/-- There is exactly one computed result of the translated term in the
    actual separated free model. -/
theorem computes_iff
    (reads : OperandsRead accepted placement position operands runtime selected seed parameter valuation)
    (value : ((accepted.Free (added accepted placement runtime selected seed)).carrier (sites position).resultSort).At
      (sites position).degree) :
    DemandTerm.Eval (free accepted placement runtime selected seed) valuation
      ((term accepted placement position operands).code.lower C) value ↔
    value = ((unit accepted placement runtime selected seed).component (sites position).resultSort).apply
      ((selected position).evaluate (runtime.interpretation position (selected position)) (runtime.point position parameter)) := by
  have expected := computes accepted placement position operands runtime selected seed parameter valuation reads
  constructor
  · intro found
    exact TargetEvaluation.unique _ _ (accepted.free_full _).functional _ found expected
  · intro equal
    exact equal.symm ▸ expected

/-- Both signed faces of the reified beta call evaluate to the
    restrictions of the same whole interpreted native computation. -/
theorem computes_beta_face
    (reads : OperandsRead accepted placement position operands runtime selected seed parameter valuation)
    (beta : (sites position).source.IsBeta) (side : Bool) :
    DemandTerm.Eval (free accepted placement runtime selected seed) valuation
      (((term accepted placement position operands).restrict
        (betaFace beta (sites position).parameter.1 side)).code.lower C)
      (((unit accepted placement runtime selected seed).component (sites position).resultSort).apply
        (betaEndpoint (selected position) beta (runtime.interpretation position (selected position))
          (runtime.point position parameter) side)) := by
  let model := unit accepted placement runtime selected seed
  let carried := model.component (sites position).resultSort
  let value := (selected position).evaluate (runtime.interpretation position (selected position))
    (runtime.point position parameter)
  let face := betaFace beta (sites position).parameter.1 side
  have found := DemandTerm.Eval.restrict face (computes accepted placement position operands runtime selected seed
    parameter valuation reads)
  have boundary := (carried.natural value face).trans
    (congrArg carried.apply (beta_value_restrict (selected position) beta
      (runtime.interpretation position (selected position)) (runtime.point position parameter) side))
  exact boundary ▸ found

/-- Mixed restrictions of a row's beta proof act on the whole
    original computed line and on the original contextual parameter. -/
theorem computes_beta_mixed
    (reads : OperandsRead accepted placement position operands runtime selected seed parameter valuation)
    (beta : (sites position).source.IsBeta) (sub : CubeSub (sites position).parameter.1 e) :
    DemandTerm.Eval (free accepted placement runtime selected seed) valuation
      (((term accepted placement position operands).restrict (betaLift beta sub)).code.lower C)
      (((unit accepted placement runtime selected seed).component (sites position).resultSort).apply
        ((selected position).evaluate (runtime.interpretation position (selected position))
          ((sites position).context.restrict (runtime.point position parameter) sub))) := by
  let model := unit accepted placement runtime selected seed
  let carried := model.component (sites position).resultSort
  let value := (selected position).evaluate (runtime.interpretation position (selected position))
    (runtime.point position parameter)
  let lifted := betaLift beta sub
  have found := DemandTerm.Eval.restrict lifted (computes accepted placement position operands runtime selected seed
    parameter valuation reads)
  have natural := (carried.natural value lifted).trans
    (congrArg carried.apply (beta_value_restrict_mixed (selected position) beta
      (runtime.interpretation position (selected position)) (runtime.point position parameter) sub))
  exact natural ▸ found

/-- The very computation expressed by the named call was selected by
    the ordinary source checker, before its embedding in the free model. -/
theorem source_read :
    SignatureCompleteTerms.elaborate registry environment external full supplier adapter
      (sites position).context (runtime.locals position) (sites position).source.raw =
        some (selected position).lexicalValue :=
  (selected position).lexical_exact

end Semantics

section Realization

variable {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains records}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget records (domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry environment Value} {X : Diagram.{m,m,m} J}
  (runtime : Runtime sites environment external full supplier
    (termAdapter environment.localCompiler.identity external) X)
  (selected : runtime.Readings) (seed : accepted.Rows X) (parameter : runtime.Parameter position)
  (valuation : scope.Env (accepted.Free (added accepted placement runtime selected seed)))
  (observe : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} accepted.written.domains
    (free accepted placement runtime selected seed))

/-- In the canonical carrier, the remaining compatibility condition
    is the host observation of the exact kernel-produced core at the
    computed cube. Its constructor row and output equation are derived. -/
theorem realizes_iff
    (reads : OperandsRead accepted placement position operands runtime selected seed parameter valuation) :
    Realizes accepted.headers names observe (sites position).context valuation
      (term accepted placement position operands) (selected position).lexicalValue ↔
      (observe.host (sites position).context).operand (nativeResult (selected position))
        (((unit accepted placement runtime selected seed).component (sites position).resultSort).apply
          ((selected position).evaluate (runtime.interpretation position (selected position))
            (runtime.point position parameter))) := by
  constructor
  · rintro ⟨value, evaluated, core, erased, reading⟩
    obtain rfl := (computes_iff accepted placement position operands runtime selected seed parameter valuation reads value).mp evaluated
    obtain rfl := Option.some.inj (erased.symm.trans (native_result_erases (selected position)))
    exact reading
  · intro read
    exact ⟨_, computes accepted placement position operands runtime selected seed parameter valuation reads,
      nativeResult (selected position), native_result_erases (selected position), read⟩

end Realization

end TypedCall


section Intrinsic

open SignatureIntrinsicBoundaries (Local Compiles IsExtension)
open SignatureLexicalBoundaryLowering (HeadNames)

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {body : Independent.Body (J := J) table}
  (accepted : AdaptiveSequential.Compiled C sorts sortEq body)
  {registry : HeadResolution.Registry accepted.headers.interleaved}
  {Index : Type m} {sites : Index → Site.{m,u} (VarLabel := VarLabel) sorts registry}
  (placement : Placement sites accepted.headers)
  {scope : DemandScope.{m,m,m} J} {names : Names VarLabel scope.Variable}

/-- The model-free intrinsic extension accepts the actual identified
    J or beta source with symbolic operands witnessed in the active scope. -/
inductive Generated : List (Option (Local accepted.headers names)) →
    SignatureCompleteTerms.Raw registry → {i : J.Obj} → {d : Nat} → Symbolic accepted.headers names i d → Prop where
  | call {locals : List (Option (Local accepted.headers names))} (position : Index) (operands : Operands (names := names) accepted placement position)
      (retained : ∀ slot, ∃ index : Nat, locals[index]? = some (some ⟨_, _, operands slot⟩)) :
      Generated locals (sites position).source.raw (term accepted placement position operands)

variable (heads : HeadNames accepted.headers registry)
  {locals : List (Option (Local accepted.headers names))}

/-- The same model-free boundary judgement used by the raw append
    accepts either kind of allocated computation. -/
theorem Generated.compiles {source : SignatureCompleteTerms.Raw registry} {i d}
    {written : Symbolic accepted.headers names i d}
    (step : Generated accepted placement locals source written) :
    Compiles accepted.headers names registry heads (Generated accepted placement) locals source written := by
  cases step with
  | call position operands retained =>
    apply Compiles.extension _ (Generated.call position operands retained)
    cases (sites position).source <;> trivial

end Intrinsic

end
end NatCubical.Glue.Sections.SignatureResidualBasedBoundaries

import CubicalSignatureInferredDomainGuards
import CubicalSignatureInferredParametersReindex
import CubicalSignatureOutputRequestReindex
import CubicalSignatureOutputSiteAllocationReindex

namespace NatCubical.Glue.Sections.SignatureInferredDomainPlanReindex

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler
open DeclarativeRaw.Named (Names)
open SignatureIdentityCompiler (Context)
open SignatureSurface (Synthesized)
open SignatureLexicalTypeClosure (Value)
open SignatureInferredParameters (Labels PrefixState Trace Classifies)
open SignatureInferredDomainGuards (Field Reifies Selection Plan)
open ConstructorOperands (Layout)

universe m u v

noncomputable section

variable {J : SortCategory.{m,m}} {SortLabel VarLabel Token Root Label : Type m}
  {table : Table SortLabel VarLabel Token Root Label} {sorts : Names SortLabel J.Obj}
  {Γ : Context.{u}} {Δ : Context.{v}}
  {oldReifies : Reifies (J := J) table Γ} {newReifies : Reifies (J := J) table Δ}

section FieldReplay

variable {scope : PrefixState J VarLabel} {index : Nat} {grade : J.Obj × Nat}
  {oldValue : Value Γ} {oldCore : Synthesized Γ}
  (original : Selection oldReifies scope index oldValue oldCore grade)
  (newValue : Value Δ) (newCore : Synthesized Δ)

/-- Only the reached retained field is transported. The target admits
it, and any competing target field would also compete in the source. -/
structure FieldReplay (newReifies : Reifies (J := J) table Δ) : Prop where
  accepts : newReifies scope index newValue newCore grade original.val
  reflects : ∀ other, newReifies scope index newValue newCore grade other →
    oldReifies scope index oldValue oldCore grade other

namespace FieldReplay

variable {original newValue newCore}

def selection (compared : FieldReplay original newValue newCore newReifies) :
    Selection newReifies scope index newValue newCore grade :=
  ⟨original.val, compared.accepts, fun field found => original.property.2 field (compared.reflects field found)⟩

theorem selected (compared : FieldReplay original newValue newCore newReifies) :
    SignatureInferredDomainGuards.select newReifies scope index newValue newCore grade = some compared.selection :=
  SignatureInferredDomainGuards.select_replay newReifies compared.selection

theorem ofIff (agrees : ∀ field, oldReifies scope index oldValue oldCore grade field ↔
    newReifies scope index newValue newCore grade field) :
    FieldReplay original newValue newCore newReifies :=
  ⟨(agrees _).mp original.property.1, fun candidate read => (agrees candidate).mpr read⟩

end FieldReplay

end FieldReplay

section TraceReplay

variable {labels : Labels VarLabel}
  {first : Classifies (J := J) (SortLabel := SortLabel) (VarLabel := VarLabel) Γ}
  {next : Classifies (J := J) (SortLabel := SortLabel) (VarLabel := VarLabel) Δ}
  {oldKeep : Nat → Synthesized Γ → Bool} {newKeep : Nat → Synthesized Δ → Bool}
  {oldLocals : List (Value Γ)} {newLocals : List (Value Δ)}

set_option hygiene false in
local notation "Original" => Trace labels sorts first oldKeep oldLocals
set_option hygiene false in
local notation "ParametersReplay" => SignatureInferredParameters.Reindex.Replay next newKeep newLocals

/-- Compare precisely the retained fields reached by the actual
parameter replay. Erased or omitted entries impose no domain law. -/
def Fields : ∀ {scope : PrefixState J VarLabel} {indices : List Nat} {source : Original scope indices},
    ParametersReplay source → Plan oldReifies source → Prop
  | _, _, _, .done, .done => True
  | _, _, _, .erased _ _ _ replay, .erased plan => Fields replay plan
  | _, _, _, .omitted _ _ _ _ _ replay, .omitted plan => Fields replay plan
  | _, _, _, .retained value _ core _ _ _ replay, .retained selected plan =>
    FieldReplay selected value core newReifies ∧ Fields replay plan

variable {scope : PrefixState J VarLabel} {indices : List Nat} {source : Original scope indices}
  (replayed : ParametersReplay source) (original : Plan oldReifies source)

/-- A reifier law on matching retained lexical reads supplies all
field comparisons along the chosen trace. -/
theorem fields_of_iff
    (agrees : ∀ (reached : PrefixState J VarLabel) (index : Nat) (oldValue : Value Γ)
      (newValue : Value Δ) (oldCore : Synthesized Γ) (newCore : Synthesized Δ),
      oldLocals[index]? = some oldValue → newLocals[index]? = some newValue →
      oldValue.eraseCore = some oldCore → newValue.eraseCore = some newCore →
      oldKeep index oldCore = true → newKeep index newCore = true →
      ∀ grade field, oldReifies reached index oldValue oldCore grade field ↔
        newReifies reached index newValue newCore grade field) :
    Fields (newReifies := newReifies) replayed original := by
  induction replayed with
  | done =>
    cases original
    exact True.intro
  | erased _ _ _ _ tail =>
    cases original with
    | erased plan => exact tail plan
  | omitted _ _ _ _ _ _ tail =>
    cases original with
    | omitted plan => exact tail plan
  | @retained reached index _ oldValue oldCore oldFound oldRead oldKept _ _ newValue newFound newCore newRead
      newKept _ _ tail =>
    cases original with
    | retained selected plan =>
      exact ⟨FieldReplay.ofIff (agrees reached index oldValue newValue oldCore newCore oldFound newFound
        oldRead newRead oldKept newKept _), tail plan⟩

variable (newReifies : Reifies (J := J) table Δ) in
/-- The actual target plan and invariance of both raw and named
telescope emission, including already generated prefixes. -/
structure Result where
  plan : Plan newReifies replayed.run.trace
  emit_exact : ∀ (label : SortLabel) (degree : Nat)
    {layout : Layout.{m}} (fit : Layout.Fits J layout scope.prior.arity)
    (before : Independent.Domains (J := J) table layout),
    HEq (plan.emit label degree fit before) (original.emit label degree fit before)
  named_exact : ∀ (header : Table.Checked sorts table)
    (before : DeclarativeRaw.Named.Telescope VarLabel header.names scope.prior.arity),
    HEq (plan.named header before) (original.named header before)

/-- Replay the plan in lockstep with the native parameter trace.
At a retained slot both emitters extend with the same raw field. -/
def run : ∀ {scope : PrefixState J VarLabel} {indices : List Nat} {source : Original scope indices}
    (replayed : ParametersReplay source) (original : Plan oldReifies source),
    Fields (newReifies := newReifies) replayed original → Result replayed original newReifies
  | _, _, _, .done, .done, _ => ⟨.done, fun _ _ {_} _ _ => HEq.rfl, fun _ _ => HEq.rfl⟩
  | _, _, _, .erased _ _ _ replay, .erased plan, fields =>
    let tail := run replay plan fields
    ⟨.erased tail.plan, tail.emit_exact, tail.named_exact⟩
  | _, _, _, .omitted _ _ _ _ _ replay, .omitted plan, fields =>
    let tail := run replay plan fields
    ⟨.omitted tail.plan, tail.emit_exact, tail.named_exact⟩
  | _, _, _, .retained _ _ _ _ _ _ replay, .retained selected plan, fields =>
    let tail := run replay plan fields.2
    ⟨.retained fields.1.selection tail.plan,
      fun label degree {_} fit before => tail.emit_exact label degree (.extend fit)
        (.extend before (SignatureInferredDomainGuards.rawNames _ fit) (fun _ => selected.val.emit)),
      fun header before => tail.named_exact header
        (.extend before (SignatureInferredDomainGuards.prefixNames _) (fun _ => selected.val.named header _))⟩

theorem infer_exact (fields : Fields (newReifies := newReifies) replayed original) :
    SignatureInferredDomainGuards.infer newReifies replayed.run.trace =
      some (run replayed original fields).plan :=
  SignatureInferredDomainGuards.infer_replay newReifies _

end TraceReplay

section TableReplay

open SignatureOutputSiteAllocationReindex (RawTable)

/-- Written fields live in a table whose root and label types may
contain the dependent address type of the generated companion family. -/
abbrev NamedTable (SortLabel VarLabel Token : Type m) :=
  (Root : Type m) × (Label : Type m) × Table SortLabel VarLabel Token Root Label

def joinedTable (allocated : RawTable SortLabel VarLabel Token) : NamedTable SortLabel VarLabel Token :=
  ⟨Root ⊕ allocated.1, Label ⊕ allocated.1, Table.append table allocated.2⟩

variable {originalTable targetTable : NamedTable SortLabel VarLabel Token}
  (same : originalTable = targetTable)

def carryReifies (reifier : Reifies (J := J) originalTable.2.2 Γ) : Reifies (J := J) targetTable.2.2 Γ :=
  same ▸ reifier

def carryField {grade : J.Obj × Nat} (field : Field originalTable.2.2 grade) :
    Field targetTable.2.2 grade :=
  same ▸ field

theorem carryReifies_exact (reifier : Reifies (J := J) originalTable.2.2 Γ)
    (scope : PrefixState J VarLabel) (index : Nat) (value : Value Γ) (core : Synthesized Γ)
    (grade : J.Obj × Nat) (field : Field originalTable.2.2 grade) :
    carryReifies same reifier scope index value core grade (carryField same field) ↔
      reifier scope index value core grade field := by
  cases same
  rfl

variable {reifier : Reifies (J := J) originalTable.2.2 Γ}
  {labels : Labels VarLabel}
  {classifies : Classifies (J := J) (SortLabel := SortLabel) (VarLabel := VarLabel) Γ}
  {keep : Nat → Synthesized Γ → Bool} {locals : List (Value Γ)}
  {scope : PrefixState J VarLabel} {indices : List Nat}
  {trace : Trace labels sorts classifies keep locals scope indices}
  (plan : Plan reifier trace)

/-- Transport only the written table of the original domain plan.
The actual lexical trace is still the original trace. -/
def carryPlan : Plan (carryReifies same reifier) trace := by
  cases same
  exact plan

theorem carryPlan_emit {layout : Layout.{m}} (fit : Layout.Fits J layout scope.prior.arity)
    (raw : Independent.Domains (J := J) originalTable.2.2 layout) (label : SortLabel) (degree : Nat) :
    HEq ((carryPlan same plan).emit label degree fit (same ▸ raw)) (plan.emit label degree fit raw) := by
  cases same
  rfl

theorem carryPlan_emit_empty
    {trace : Trace labels sorts classifies keep locals PrefixState.empty indices}
    (plan : Plan reifier trace) (label : SortLabel) (degree : Nat) :
    HEq ((carryPlan same plan).emit label degree .empty .empty) (plan.emit label degree .empty .empty) := by
  cases same
  rfl

def carryHeader (header : Table.Checked sorts originalTable.2.2) : Table.Checked sorts targetTable.2.2 :=
  same ▸ header

theorem carryPlan_named_empty
    {trace : Trace labels sorts classifies keep locals PrefixState.empty indices}
    (plan : Plan reifier trace) (header : Table.Checked sorts originalTable.2.2) :
    HEq ((carryPlan same plan).named (carryHeader same header) .empty) (plan.named header .empty) := by
  cases same
  rfl

end TableReplay

section RequestReplay

open LedgerIteration
open SignatureComputationScopes (State)
open SignatureGeneratedComputations (Occurrence ReadingWithOutput)
open SignatureOutputInferredSites (Request)

variable {signature : InterleavedSignature J} {registry : HeadResolution.Registry signature}
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y X : Diagram.{m,m,m} J}
  {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains records}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget records (domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}

set_option hygiene false in
local notation "ReadingAt" => ReadingWithOutput environment external full supplier
  (SignatureCompleteSignature.termAdapter environment.localCompiler.identity external) output

variable {before after : State.{u} Value} {occurrence : Occurrence registry}
  {oldReading : ReadingAt before.locals occurrence} {targetReading : ReadingAt after.locals occurrence}
  {source : Request sorts X VarLabel before oldReading} {target : Request sorts X VarLabel after targetReading}
  {old : source.Checked} {contextChange : Map after.context before.context}
  {binderChange : Map targetReading.binder.scope oldReading.binder.scope}
  (data : Request.Pullback source target old contextChange binderChange)
  {oldReifies : Reifies (J := J) table before.context} {newReifies : Reifies (J := J) table after.context}
  (original : Plan oldReifies old.trace)
  (fields : Fields (newReifies := newReifies) data.trace original)

private def labeledTrace {firstLabels nextLabels : Labels VarLabel} {firstOrder nextOrder : List Nat}
    (sameLabels : firstLabels = nextLabels) (sameOrder : firstOrder = nextOrder)
    (trace : Trace firstLabels sorts target.classes target.retain after.locals PrefixState.empty firstOrder) :
    Trace nextLabels sorts target.classes target.retain after.locals PrefixState.empty nextOrder :=
  sameLabels ▸ sameOrder ▸ trace

private def labeledPlan {firstLabels nextLabels : Labels VarLabel} {firstOrder nextOrder : List Nat}
    (sameLabels : firstLabels = nextLabels) (sameOrder : firstOrder = nextOrder)
    {trace : Trace firstLabels sorts target.classes target.retain after.locals PrefixState.empty firstOrder}
    (plan : Plan newReifies trace) : Plan newReifies (labeledTrace (target := target) sameLabels sameOrder trace) := by
  cases sameLabels
  cases sameOrder
  exact plan

private theorem labeled_emit {firstLabels nextLabels : Labels VarLabel} {firstOrder nextOrder : List Nat}
    (sameLabels : firstLabels = nextLabels) (sameOrder : firstOrder = nextOrder)
    {trace : Trace firstLabels sorts target.classes target.retain after.locals PrefixState.empty firstOrder}
    (plan : Plan newReifies trace) (label : SortLabel) (degree : Nat) :
    HEq ((labeledPlan (target := target) sameLabels sameOrder plan).emit label degree .empty .empty)
      (plan.emit label degree .empty .empty) := by
  cases sameLabels
  cases sameOrder
  rfl

private theorem labeled_named {firstLabels nextLabels : Labels VarLabel} {firstOrder nextOrder : List Nat}
    (sameLabels : firstLabels = nextLabels) (sameOrder : firstOrder = nextOrder)
    {trace : Trace firstLabels sorts target.classes target.retain after.locals PrefixState.empty firstOrder}
    (plan : Plan newReifies trace) (header : Table.Checked sorts table) :
    HEq ((labeledPlan (target := target) sameLabels sameOrder plan).named header .empty)
      (plan.named header .empty) := by
  cases sameLabels
  cases sameOrder
  rfl

set_option hygiene false in
local notation "OrderEq" => congrArg (fun size => (List.range size).reverse) data.length

private theorem reordered_trace {firstOrder nextOrder : List Nat}
    (replayed : SignatureInferredParameters.Reindex.Replayed old.trace target.classes target.retain after.locals firstOrder)
    (sameOrder : firstOrder = nextOrder) :
    (replayed.reorder sameOrder).trace = sameOrder ▸ replayed.trace := by
  cases sameOrder
  rfl

private theorem request_trace :
    labeledTrace (target := target) data.labels (OrderEq) data.trace.run.trace = data.checked.trace := by
  exact congrArg (labeledTrace (target := target) data.labels
    (rfl : SignatureInferredParameters.order after = SignatureInferredParameters.order after))
    (reordered_trace (target := target) data.trace.run (OrderEq)).symm

private def castPlan {first next : target.Trace} (same : first = next) (plan : Plan newReifies first) :
    Plan newReifies next := same ▸ plan

private theorem castPlan_emit {first next : target.Trace} (same : first = next) (plan : Plan newReifies first)
    (label : SortLabel) (degree : Nat) :
    HEq ((castPlan same plan).emit label degree .empty .empty) (plan.emit label degree .empty .empty) := by
  cases same
  rfl

private theorem castPlan_named {first next : target.Trace} (same : first = next) (plan : Plan newReifies first)
    (header : Table.Checked sorts table) :
    HEq ((castPlan same plan).named header .empty) (plan.named header .empty) := by
  cases same
  rfl

/-- The domain plan is indexed by the checked trace that the actual
target request selects, including its own label and visit order. -/
def requestPlan : Plan newReifies data.checked.trace :=
  castPlan (request_trace data)
    (labeledPlan (target := target) data.labels (OrderEq) (run data.trace original fields).plan)

theorem requestPlan_infer :
    SignatureInferredDomainGuards.infer newReifies data.checked.trace =
      some (requestPlan data original fields) :=
  SignatureInferredDomainGuards.infer_replay newReifies _

theorem requestPlan_emit (label : SortLabel) (degree : Nat) :
    HEq ((requestPlan data original fields).emit label degree .empty .empty)
      (original.emit label degree .empty .empty) :=
  (castPlan_emit (request_trace data) _ label degree).trans
    ((labeled_emit (target := target) data.labels (OrderEq) (run data.trace original fields).plan label degree).trans
      ((run data.trace original fields).emit_exact label degree .empty .empty))

theorem requestPlan_emit_at_site :
    HEq ((requestPlan data original fields).emit data.checked.site.resultToken data.checked.site.degree .empty .empty)
      (original.emit old.site.resultToken old.site.degree .empty .empty) := by
  rw [data.token_exact, data.degree_exact]
  exact requestPlan_emit data original fields _ _

theorem requestPlan_named (header : Table.Checked sorts table) :
    HEq ((requestPlan data original fields).named header .empty) (original.named header .empty) :=
  (castPlan_named (request_trace data) _ header).trans
    ((labeled_named (target := target) data.labels (OrderEq) (run data.trace original fields).plan header).trans
      ((run data.trace original fields).named_exact header .empty))

section AcrossTable

variable {oldTable : NamedTable SortLabel VarLabel Token}
  (tableSame : oldTable = ⟨Root, Label, table⟩)
  {oldReifier : Reifies (J := J) oldTable.2.2 before.context}
  (originalPlan : Plan oldReifier old.trace)
  (compared : Fields (newReifies := newReifies) data.trace (carryPlan tableSame originalPlan))

/-- Replay against the exact reindexed joined table of the target
request, after moving the old written plan into that table. -/
def requestPlanAcross : Plan newReifies data.checked.trace :=
  requestPlan data (carryPlan tableSame originalPlan) compared

theorem requestPlanAcross_infer :
    SignatureInferredDomainGuards.infer newReifies data.checked.trace =
      some (requestPlanAcross data tableSame originalPlan compared) :=
  SignatureInferredDomainGuards.infer_replay newReifies _

theorem requestPlanAcross_emit (label : SortLabel) (degree : Nat) :
    HEq ((requestPlanAcross data tableSame originalPlan compared).emit label degree .empty .empty)
      (originalPlan.emit label degree .empty .empty) :=
  (requestPlan_emit data (carryPlan tableSame originalPlan) compared label degree).trans
    (carryPlan_emit_empty tableSame originalPlan label degree)

theorem requestPlanAcross_emit_at_site :
    HEq ((requestPlanAcross data tableSame originalPlan compared).emit data.checked.site.resultToken
      data.checked.site.degree .empty .empty) (originalPlan.emit old.site.resultToken old.site.degree .empty .empty) :=
  by
    rw [data.token_exact, data.degree_exact]
    exact requestPlanAcross_emit data tableSame originalPlan compared _ _

theorem requestPlanAcross_named (header : Table.Checked sorts oldTable.2.2) :
    HEq ((requestPlanAcross data tableSame originalPlan compared).named (carryHeader tableSame header) .empty)
      (originalPlan.named header .empty) :=
  (requestPlan_named data (carryPlan tableSame originalPlan) compared (carryHeader tableSame header)).trans
    (carryPlan_named_empty tableSame originalPlan header)

end AcrossTable

end RequestReplay

end
end NatCubical.Glue.Sections.SignatureInferredDomainPlanReindex

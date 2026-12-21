import CubicalSignatureGeneratedComputations
import CubicalSignatureRecursiveOutputSupport

namespace NatCubical.Glue.Sections.SignatureComputationScopes

open SignatureIdentityCompiler SignatureSurface
open SignatureGeneratedComputations (Child Position)
open PrincipalMatching PrincipalMatching.DecodedConstructors
open PrincipalMatching.DecodedConstructors.ConstructorOperands

universe m u

structure State (Value : Context.{u} → Type (u+2)) where
  context : Context.{u}
  locals : List (Value context)

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J}
  (registry : HeadResolution.Registry signature)
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {records : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  (environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains records)
  (external : SignatureExternalProducts.Host.{u}) (full : LedgerIteration.FullTarget records (domains.templates C))
  {Value : Context.{u} → Type (u+2)} (supplier : SignatureCompleteTerms.Supplier registry environment Value)
  (adapter : SignatureCompleteTerms.Adapter Value)

set_option hygiene false in
local notation "Raw" => SignatureCompleteTerms.Raw registry

set_option hygiene false in
local notation "Check" => SignatureCompleteTerms.elaborate registry environment external full supplier adapter

namespace State

variable (current : State Value)

def bind (value : Value current.context) : State Value :=
  ⟨current.context, value :: current.locals⟩

def based (adapter : SignatureCompleteTerms.Adapter Value) (binder : Binder current.context) : State Value :=
  ⟨binder.scope, adapter.extendBinder binder current.locals⟩

def product (adapter : SignatureCompleteTerms.Adapter Value) (domain : Fibrant.{u+1,u} current.context) : State Value :=
  ⟨domain.family.total, current.locals.map (adapter.weaken domain.family.projection)⟩

end State

variable (output : SignatureCompleteTerms.OutputReader environment Value)

set_option hygiene false in
local notation "CheckWith" =>
  SignatureCompleteTerms.elaborateWithOutput registry environment external full supplier adapter output

set_option hygiene false in
local notation "Ordinary" => SignatureCompleteTerms.ordinaryOutput environment full adapter

private def coreWithOutput (current : State Value) (term : Raw) : Option (Synthesized current.context) :=
  (CheckWith current.context current.locals term).bind adapter.eraseCore

private def motiveStateWithOutput (current : State Value) (point : Raw) : Option (State Value) := do
  let start ← coreWithOutput registry environment external full supplier adapter output current point
  let binder ← Binding.fromPoint start
  return current.based adapter binder

/-- The scope at an edge uses the original binding rule with the
    same output-aware recursive checker that reads its parent. -/
def stepWithOutput (current : State Value) {parent node : Raw} : Child parent node → Option (State Value)
  | .letBody (value := value) => (CheckWith current.context current.locals value).map current.bind
  | .jMotive (point := point) => motiveStateWithOutput registry environment external full supplier adapter output current point
  | .betaMotive (point := point) => motiveStateWithOutput registry environment external full supplier adapter output current point
  | .externalBody (domain := token) => (external.domain current.context token).map (current.product adapter)
  | _ => some current

def followWithOutput (initial : State Value) {root : Raw} : ∀ {node : Raw}, Position root node → Option (State Value)
  | _, .here => some initial
  | _, .descend previous edge =>
    (followWithOutput initial previous).bind (fun current =>
      stepWithOutput registry environment external full supplier adapter output current edge)

def ReadsWithOutput (current : State Value) (node : Raw) : Prop :=
  ∃ value, CheckWith current.context current.locals node = some value

def step (current : State Value) {parent node : Raw} (edge : Child parent node) : Option (State Value) :=
  stepWithOutput registry environment external full supplier adapter Ordinary current edge

def follow (initial : State Value) {root : Raw} : ∀ {node : Raw}, Position root node → Option (State Value)
  | _, .here => some initial
  | _, .descend previous edge => (follow initial previous).bind
      (fun current => step registry environment external full supplier adapter current edge)

def Reads (current : State Value) (node : Raw) : Prop :=
  ReadsWithOutput registry environment external full supplier adapter Ordinary current node

/-- Each successive edge stores its own exact lexical scope reading. -/
inductive Follows (initial : State Value) {root : Raw} : ∀ {node : Raw}, Position root node → State Value → Prop where
  | here : Follows initial .here initial
  | descend {parent node : Raw} {previous : Position root parent} {edge : Child parent node} {current next : State Value} :
      Follows initial previous current → step registry environment external full supplier adapter current edge = some next →
        Follows initial (.descend previous edge) next

theorem follow_exact (initial : State Value) {root node : Raw} (position : Position root node) (actual : State Value) :
    follow registry environment external full supplier adapter initial position = some actual ↔
      Follows registry environment external full supplier adapter initial position actual := by
  induction position generalizing actual with
  | here =>
    constructor
    · rintro found
      have same := Option.some.inj found
      subst actual
      exact .here
    · rintro ⟨⟩
      rfl
  | descend previous edge ih =>
    rw [follow, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨previous, seen, entered⟩
      exact .descend ((ih _).mp seen) entered
    · intro trace
      cases trace with
      | descend earlier entered => exact ⟨_, (ih _).mpr earlier, entered⟩


theorem followWithOutput_ordinary (initial : State Value) {root node : Raw} (position : Position root node) :
    followWithOutput registry environment external full supplier adapter Ordinary initial position =
      follow registry environment external full supplier adapter initial position := by
  induction position with
  | here => rfl
  | descend previous edge ih => rw [followWithOutput, follow, ih]; rfl

theorem readsWithOutput_ordinary (current : State Value) (node : Raw) :
    ReadsWithOutput registry environment external full supplier adapter Ordinary current node ↔
      Reads registry environment external full supplier adapter current node := Iff.rfl

private theorem reads_core {current : State Value} {node : Raw} {value : Synthesized current.context}
    (found : coreWithOutput registry environment external full supplier adapter output current node = some value) :
    ReadsWithOutput registry environment external full supplier adapter output current node := by
  obtain ⟨result, accepted, _⟩ := Option.bind_eq_some_iff.mp found
  exact ⟨result, accepted⟩

private theorem motive_state_exact (current : State Value) {point : Raw} {start : Synthesized current.context}
    {binder : Binder current.context}
    (pointRead : coreWithOutput registry environment external full supplier adapter output current point = some start)
    (binderRead : Binding.fromPoint start = some binder) :
    motiveStateWithOutput registry environment external full supplier adapter output current point =
      some (current.based adapter binder) := by
  simp only [motiveStateWithOutput, pointRead, binderRead, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

/-- Expose only the scope and child readings needed for traversing
    the successful identity term. Its kernel result is untouched. -/
private structure BasedChildren (current : State Value) (point motive method : Raw) where
  start : Synthesized current.context
  pointRead : coreWithOutput registry environment external full supplier adapter output current point = some start
  binder : Binder current.context
  binderRead : Binding.fromPoint start = some binder
  body : Term binder.scope russellUniverse.{u}
  bodyRead : coreWithOutput registry environment external full supplier adapter output
    (current.based adapter binder) motive = some (.code body)
  methodCore : Synthesized current.context
  methodRead : coreWithOutput registry environment external full supplier adapter output current method = some methodCore

private theorem j_children (current : State Value)
    {point motive method endpoint proof : Raw} {value : Value current.context}
    (accepted : CheckWith current.context current.locals (.j point motive method endpoint proof) = some value) :
    Nonempty (BasedChildren registry environment external full supplier adapter output current point motive method) ∧
      ReadsWithOutput registry environment external full supplier adapter output current endpoint ∧
      ReadsWithOutput registry environment external full supplier adapter output current proof := by
  rw [SignatureCompleteTerms.elaborateWithOutput] at accepted
  obtain ⟨start, pointAt, rest⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨_, result, _⟩ := Option.map_eq_some_iff.mp rest
  unfold SignatureNestedInfinitary.checkJ at result
  obtain ⟨⟨binder, binderAt⟩, _, rest⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨motiveCore, motiveAt, rest⟩ := Option.bind_eq_some_iff.mp rest
  cases motiveCore with
  | member _ _ => cases rest
  | codePath _ _ => cases rest
  | code body =>
    obtain ⟨methodCore, methodAt, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_, endAt, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_, proofAt, _⟩ := Option.bind_eq_some_iff.mp rest
    exact ⟨⟨⟨start, pointAt, binder, binderAt, body, motiveAt, methodCore, methodAt⟩⟩,
      reads_core registry environment external full supplier adapter output endAt,
      reads_core registry environment external full supplier adapter output proofAt⟩

private theorem beta_children (current : State Value)
    {point motive method : Raw} {value : Value current.context}
    (accepted : CheckWith current.context current.locals (.jBeta point motive method) = some value) :
    Nonempty (BasedChildren registry environment external full supplier adapter output current point motive method) := by
  rw [SignatureCompleteTerms.elaborateWithOutput] at accepted
  obtain ⟨start, pointAt, rest⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨_, result, _⟩ := Option.map_eq_some_iff.mp rest
  unfold SignatureNestedInfinitary.checkJBeta at result
  obtain ⟨binder, binderAt, rest⟩ := Option.bind_eq_some_iff.mp result
  obtain ⟨motiveCore, motiveAt, rest⟩ := Option.bind_eq_some_iff.mp rest
  cases motiveCore with
  | member _ _ => cases rest
  | codePath _ _ => cases rest
  | code body =>
    obtain ⟨methodCore, methodAt, _⟩ := Option.bind_eq_some_iff.mp rest
    exact ⟨⟨start, pointAt, binder, binderAt, body, motiveAt, methodCore, methodAt⟩⟩

/-- A successful parent supplies the child reading in the scope
    obtained by the same configured evaluator at the actual edge. -/
theorem step_checkedWithOutput (current : State Value) {parent node : Raw} (edge : Child parent node)
    {value : Value current.context} (accepted : CheckWith current.context current.locals parent = some value) :
    ∃ entered, stepWithOutput registry environment external full supplier adapter output current edge = some entered ∧
      ReadsWithOutput registry environment external full supplier adapter output entered node := by
  cases edge with
  | finiteArgument position =>
    simp only [SignatureCompleteTerms.elaborateWithOutput, Option.bind_eq_bind] at accepted
    obtain ⟨arguments, gathered, _⟩ := Option.bind_eq_some_iff.mp accepted
    have found := (Finite.tables_eq_some _ _ arguments).mp gathered position
    exact ⟨current, rfl, reads_core registry environment external full supplier adapter output found⟩
  | callArgument operation resolved slot =>
    rw [SignatureCompleteTerms.elaborateWithOutput, resolved, Option.bind_some] at accepted
    obtain ⟨certificate, _, _⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨_, found, _⟩ := certificate.typed slot
    exact ⟨current, rfl, reads_core registry environment external full supplier adapter output found⟩
  | letValue =>
    simp only [SignatureCompleteTerms.elaborateWithOutput, Option.bind_eq_bind] at accepted
    obtain ⟨bound, found, _⟩ := Option.bind_eq_some_iff.mp accepted
    exact ⟨current, rfl, bound, found⟩
  | letBody =>
    simp only [SignatureCompleteTerms.elaborateWithOutput, Option.bind_eq_bind] at accepted
    obtain ⟨bound, found, inside⟩ := Option.bind_eq_some_iff.mp accepted
    exact ⟨current.bind bound, by simp only [stepWithOutput, found, Option.map_some], value, inside⟩
  | identityFirst =>
    simp only [SignatureCompleteTerms.elaborateWithOutput, Option.bind_eq_bind] at accepted
    obtain ⟨_, found, _⟩ := Option.bind_eq_some_iff.mp accepted
    exact ⟨current, rfl, reads_core registry environment external full supplier adapter output found⟩
  | identityNext =>
    simp only [SignatureCompleteTerms.elaborateWithOutput, Option.bind_eq_bind] at accepted
    obtain ⟨_, _, remaining⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨_, found, _⟩ := Option.bind_eq_some_iff.mp remaining
    exact ⟨current, rfl, reads_core registry environment external full supplier adapter output found⟩
  | reflPoint =>
    simp only [SignatureCompleteTerms.elaborateWithOutput, Option.bind_eq_bind] at accepted
    obtain ⟨_, found, _⟩ := Option.bind_eq_some_iff.mp accepted
    exact ⟨current, rfl, reads_core registry environment external full supplier adapter output found⟩
  | jPoint =>
    obtain ⟨⟨read⟩, _, _⟩ := j_children registry environment external full supplier adapter output current accepted
    exact ⟨current, rfl, reads_core registry environment external full supplier adapter output read.pointRead⟩
  | jMotive =>
    obtain ⟨⟨read⟩, _, _⟩ := j_children registry environment external full supplier adapter output current accepted
    exact ⟨current.based adapter read.binder,
      motive_state_exact registry environment external full supplier adapter output current read.pointRead read.binderRead,
      reads_core registry environment external full supplier adapter output read.bodyRead⟩
  | jMethod =>
    obtain ⟨⟨read⟩, _, _⟩ := j_children registry environment external full supplier adapter output current accepted
    exact ⟨current, rfl, reads_core registry environment external full supplier adapter output read.methodRead⟩
  | jEndpoint =>
    exact ⟨current, rfl, (j_children registry environment external full supplier adapter output current accepted).2.1⟩
  | jProof =>
    exact ⟨current, rfl, (j_children registry environment external full supplier adapter output current accepted).2.2⟩
  | betaPoint =>
    obtain ⟨read⟩ := beta_children registry environment external full supplier adapter output current accepted
    exact ⟨current, rfl, reads_core registry environment external full supplier adapter output read.pointRead⟩
  | betaMotive =>
    obtain ⟨read⟩ := beta_children registry environment external full supplier adapter output current accepted
    exact ⟨current.based adapter read.binder,
      motive_state_exact registry environment external full supplier adapter output current read.pointRead read.binderRead,
      reads_core registry environment external full supplier adapter output read.bodyRead⟩
  | betaMethod =>
    obtain ⟨read⟩ := beta_children registry environment external full supplier adapter output current accepted
    exact ⟨current, rfl, reads_core registry environment external full supplier adapter output read.methodRead⟩
  | externalBody =>
    rw [SignatureCompleteTerms.elaborateWithOutput] at accepted
    split at accepted
    · cases accepted
    · rename_i domain readDomain
      obtain ⟨_, inside, _⟩ := Option.bind_eq_some_iff.mp accepted
      exact ⟨current.product adapter domain, by simp only [stepWithOutput, readDomain, Option.map_some],
        reads_core registry environment external full supplier adapter output inside⟩
  | externalFunction =>
    simp only [SignatureCompleteTerms.elaborateWithOutput, Option.bind_eq_bind] at accepted
    obtain ⟨_, found, _⟩ := Option.bind_eq_some_iff.mp accepted
    exact ⟨current, rfl, reads_core registry environment external full supplier adapter output found⟩
  | positiveFunction =>
    simp only [SignatureCompleteTerms.elaborateWithOutput, Option.bind_eq_bind] at accepted
    obtain ⟨value, found, _⟩ := Option.bind_eq_some_iff.mp accepted
    exact ⟨current, rfl, value, found⟩
  | positiveArgument =>
    simp only [SignatureCompleteTerms.elaborateWithOutput, Option.bind_eq_bind] at accepted
    obtain ⟨_, _, remaining⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨value, found, _⟩ := Option.bind_eq_some_iff.mp remaining
    exact ⟨current, rfl, value, found⟩
  | externalLargeFunction =>
    simp only [SignatureCompleteTerms.elaborateWithOutput, Option.bind_eq_bind] at accepted
    obtain ⟨value, found, _⟩ := Option.bind_eq_some_iff.mp accepted
    exact ⟨current, rfl, value, found⟩

theorem follow_checkedWithOutput (initial : State Value) {root node : Raw} (position : Position root node)
    (accepted : ReadsWithOutput registry environment external full supplier adapter output initial root) :
    ∃ entered, followWithOutput registry environment external full supplier adapter output initial position = some entered ∧
      ReadsWithOutput registry environment external full supplier adapter output entered node := by
  induction position with
  | here => exact ⟨initial, rfl, accepted⟩
  | descend previous edge ih =>
    obtain ⟨current, followed, read⟩ := ih
    obtain ⟨_, parentAt⟩ := read
    obtain ⟨entered, stepped, childRead⟩ := step_checkedWithOutput registry environment external full supplier adapter
      output current edge parentAt
    exact ⟨entered, Option.bind_eq_some_iff.mpr ⟨current, followed, stepped⟩, childRead⟩

theorem step_checked (current : State Value) {parent node : Raw} (edge : Child parent node)
    {value : Value current.context} (accepted : Check current.context current.locals parent = some value) :
    ∃ entered, step registry environment external full supplier adapter current edge = some entered ∧
      Reads registry environment external full supplier adapter entered node :=
  step_checkedWithOutput registry environment external full supplier adapter Ordinary current edge accepted

theorem follow_checked (initial : State Value) {root node : Raw} (position : Position root node)
    (accepted : Reads registry environment external full supplier adapter initial root) :
    ∃ entered, follow registry environment external full supplier adapter initial position = some entered ∧
      Reads registry environment external full supplier adapter entered node := by
  obtain ⟨entered, follows, reads⟩ :=
    follow_checkedWithOutput registry environment external full supplier adapter Ordinary initial position accepted
  exact ⟨entered, (followWithOutput_ordinary registry environment external full supplier adapter initial position).symm.trans
    follows, reads⟩


section Support

variable {allowed : signature.lower.Operation → Prop}

theorem child_uses {parent node : Raw} (edge : Child parent node)
    (used : parent.UsesOutputOperations allowed) :
    node.UsesOutputOperations allowed := by
  cases edge with
  | finiteArgument index => exact used index
  | callArgument operation resolved slot => exact (used operation resolved).2 slot
  | letValue => exact used.1
  | letBody => exact used.2
  | identityFirst => exact used.1
  | identityNext => exact used.2
  | reflPoint => exact used
  | jPoint => exact used.1
  | jMotive => exact used.2.1
  | jMethod => exact used.2.2.1
  | jEndpoint => exact used.2.2.2.1
  | jProof => exact used.2.2.2.2
  | betaPoint => exact used.1
  | betaMotive => exact used.2.1
  | betaMethod => exact used.2.2
  | externalBody => exact used
  | externalFunction => exact used
  | positiveFunction => exact used.1
  | positiveArgument => exact used.2
  | externalLargeFunction => exact used

theorem position_uses {root node : Raw} (position : Position root node)
    (used : root.UsesOutputOperations allowed) :
    node.UsesOutputOperations allowed := by
  induction position with
  | here => exact used
  | descend _ edge ih => exact child_uses registry edge ih

open SignatureNestedInfinitary (Attempts NodeCertificate)

variable {left right : SignatureCompleteTerms.OutputReader environment Value}
  (agree : ∀ {Γ : Context.{u}} {op : signature.lower.Operation} {children : Attempts Γ op}
    (cert : NodeCertificate environment children), allowed op → left cert = right cert)

include agree in
theorem stepWithOutput_agreement (current : State Value) {parent node : Raw} (edge : Child parent node)
    (used : parent.UsesOutputOperations allowed) :
    stepWithOutput registry environment external full supplier adapter left current edge =
      stepWithOutput registry environment external full supplier adapter right current edge := by
  have lexical (term : Raw) (atTerm : term.UsesOutputOperations allowed) :=
    SignatureCompleteTerms.elaborateWithOutput_agreement environment external full supplier adapter
      agree term atTerm current.context current.locals
  cases edge with
  | letBody =>
    exact congrArg (Option.map current.bind) (lexical _ used.1)
  | jMotive =>
    simp only [stepWithOutput, motiveStateWithOutput, coreWithOutput, lexical _ used.1]
  | betaMotive =>
    simp only [stepWithOutput, motiveStateWithOutput, coreWithOutput, lexical _ used.1]
  | _ => rfl

include agree in
/-- Changing the policy outside the operations used by the original
    program preserves every actual intermediate scope on its path. -/
theorem followWithOutput_agreement (initial : State Value) {root node : Raw} (position : Position root node)
    (used : root.UsesOutputOperations allowed) :
    followWithOutput registry environment external full supplier adapter left initial position =
      followWithOutput registry environment external full supplier adapter right initial position := by
  induction position with
  | here => rfl
  | descend previous edge ih =>
    simp only [followWithOutput, ih]
    exact congrArg (Option.bind (followWithOutput registry environment external full supplier adapter right initial previous))
      (funext fun state => stepWithOutput_agreement registry environment external full supplier adapter agree state edge
        (position_uses registry previous used))

theorem followWithOutput_ordinary_on_support
    (sameAsOrdinary : ∀ {Γ : Context.{u}} {op : signature.lower.Operation} {children : Attempts Γ op}
      (cert : NodeCertificate environment children), allowed op → output cert = (Ordinary) cert)
    (initial : State Value) {root node : Raw} (position : Position root node)
    (used : root.UsesOutputOperations allowed) :
    followWithOutput registry environment external full supplier adapter output initial position =
      follow registry environment external full supplier adapter initial position :=
  (followWithOutput_agreement registry environment external full supplier adapter sameAsOrdinary initial position used).trans
    (followWithOutput_ordinary registry environment external full supplier adapter initial position)

end Support

end NatCubical.Glue.Sections.SignatureComputationScopes

import CubicalSignatureKaposiKovacsDisplayedRulesJ
import CubicalSignatureKaposiKovacsDisplayedEndpointAdjustment
import CubicalSignatureBasedJReplay

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedTermIdentity

open SignatureKaposiKovacsSyntax
open SignatureIdentityCompiler SignatureSurface SignatureLexicalTypeClosure
open SignatureBasedJReplay (KernelResult kernelCheck kernel_check_exact)
open SignatureKaposiKovacsDisplayedRulesJ (liftedPointed pointedProjection JointMotive jointMethod MotiveDisplay)
open BasedIdentity
open SignatureKaposiKovacsDisplayedRules (Endpoints displayedIdentity overLine)
open BoundSides (CubeSub)

universe u

section MotiveScope

variable {Ξ : Context.{u}} (binder : Binder Ξ)

/-- The displayed reading of the start term fixes an actual lifted
point of the binder's displayed family. -/
structure Start where
  family : Fibrant.{u+1,u+1} binder.pointed.total
  point : Map Ξ family.family.total
  projects : ∀ {d : Nat} (entry : Ξ.At d),
    family.family.projection.apply (point.apply entry) = binder.pointed.point.apply entry

namespace Start

variable {binder} (start : Start binder)

abbrev lifted := liftedPointed binder.pointed start.family start.point start.projects

abbrev projection := pointedProjection binder.pointed start.family start.point start.projects

abbrev frame : Context.{u} := start.lifted.based

abbrev erase : Map start.frame binder.scope := start.projection.basedMap

def earlier : Map start.frame Ξ := ⟨fun input => input.parameter, fun _ _ => rfl⟩

theorem weaken_through_binder : start.erase.thenMap binder.forget = start.earlier := rfl

/-- The endpoint at lexical position one is the actual endpoint of
the lifted path, including its display. -/
def boundEndpoint : Map start.frame start.family.family.total :=
  start.lifted.endpointMap

theorem boundEndpoint_projects :
    start.boundEndpoint.thenMap start.family.family.projection = start.erase.thenMap binder.endpoint := by
  apply Map.equal_of_apply_eq
  intro d input
  exact (start.family.family.projection.natural input.path (CubeSub.close true)).symm

/-- The proof at lexical position zero is the complete generic path
of the lifted based context, with its actual two ends. -/
def proofLine : PathLine start.frame start.lifted.over where
  line input := Ξ.restrict input.parameter CubeSub.weaken
  natural input sub := restrict_weaken_lift Ξ input.parameter sub
  endpoint
    | false => start.earlier.thenMap start.point
    | true => start.boundEndpoint
  endpoint_at side input := by
    cases side
    · exact (start.lifted.atPoint input.parameter).trans (restrict_weaken_close Ξ input.parameter false).symm
    · exact (input.endpoint_at).trans (restrict_weaken_close Ξ input.parameter true).symm

def boundProof : Map start.frame start.proofLine.displayed.total where
  apply input := ⟨input, ⟨input.path, input.along, fun side => by
    cases side
    · exact input.starts
    · rfl⟩⟩
  natural input sub := Sigma.ext rfl (PathLine.Member.heq_value rfl rfl)

theorem boundProof_projects {d : Nat} (input : start.frame.At d) :
    start.family.family.projection.apply ((start.boundProof.apply input).2.value) =
      (start.erase.apply input).path := rfl

end Start

end MotiveScope

section SourceReadings

variable (host : SignatureKaposiKovacsSyntax.Host.{u}) (scope : Scope.{u}) (binder : Binder scope.total) (rawMotive rawMethod : RawTerm)

/-- The independent native premises of a based elimination. In
particular, the motive is actually read with both lexical binders. -/
structure BasedRead where
  code : Term binder.scope russellUniverse.{u}
  codeAt : RawTerm.code host (scope.underMotive binder) rawMotive = some code
  method : Synthesized scope.total
  methodAt : (RawTerm.elaborate host scope rawMethod).bind Value.eraseCore = some method
  data : MotiveJudgement binder
  body : Expr data.code
  converted : Expr data.method
  prepared : Binding.motive host.identity binder code method = some ⟨data, body, converted⟩

/-- Check the actual proper subterms and the conversion of the original
method. This reader never tests acceptance of a parent J or β. -/
noncomputable def readBased : Option (BasedRead host scope binder rawMotive rawMethod) := do
  let code ← (RawTerm.code host (scope.underMotive binder) rawMotive).attach
  let method ← ((RawTerm.elaborate host scope rawMethod).bind Value.eraseCore).attach
  let prepared ← (Binding.motive host.identity binder code.val method.val).attach
  return ⟨code.val, code.property, method.val, method.property, prepared.val.1,
    prepared.val.2.1, prepared.val.2.2, prepared.property⟩

namespace BasedRead

variable {host scope binder rawMotive rawMethod} (reading : BasedRead host scope binder rawMotive rawMethod)

set_option backward.isDefEq.respectTransparency false in
theorem replay : readBased host scope binder rawMotive rawMethod = some reading := by
  unfold readBased
  rw [Option.attach_eq_some _ ⟨reading.code, reading.codeAt⟩]
  change (Option.attach _).bind _ = _
  rw [Option.attach_eq_some _ ⟨reading.method, reading.methodAt⟩]
  change (Option.attach _).bind _ = _
  rw [Option.attach_eq_some _ ⟨⟨reading.data, reading.body, reading.converted⟩, reading.prepared⟩]
  exact congrArg some (by cases reading; rfl)

theorem code_exact : reading.data.code = reading.code.name := by
  obtain ⟨source, sourceAt, method, methodAt, data, code, checked, prepares⟩ := reading
  cases method with
  | code _ => cases prepares
  | codePath _ _ => cases prepares
  | member ty sectionTerm =>
    obtain ⟨member, _, selected⟩ := Option.bind_eq_some_iff.mp prepares
    exact congrArg (fun found : (chosen : MotiveJudgement binder) × (Expr chosen.code × Expr chosen.method) =>
      found.1.code) (Option.some.inj selected).symm

theorem checkedBeta_replay {start : Synthesized scope.total} (inferred : Binding.fromPoint start = some binder) :
    host.checkedBeta start
      (fun chosen => RawTerm.code host (scope.underMotive chosen) rawMotive)
      ((RawTerm.elaborate host scope rawMethod).bind Value.eraseCore) =
      some (Binding.beta reading.data reading.body reading.converted) :=
  (host.checkedBeta_iff _ _ _ _).mpr ⟨binder, inferred, reading.code, reading.codeAt,
    reading.method, reading.methodAt, ⟨reading.data, reading.body, reading.converted⟩, reading.prepared, rfl⟩

theorem checkedJ_replay {start reached proof : Synthesized scope.total} {result : KernelResult reading.data}
    (inferred : Binding.fromPoint start = some binder)
    (kernel : kernelCheck host.identity start inferred reading.data reading.body reading.converted reached proof = some result) :
    host.checkedJ start
      (fun chosen => RawTerm.code host (scope.underMotive chosen) rawMotive)
      ((RawTerm.elaborate host scope rawMethod).bind Value.eraseCore) (some reached) (some proof) =
      some result.output := by
  unfold SignatureKaposiKovacsSyntax.Host.checkedJ
  rw [Binding.binderView_found _ _ inferred]
  change (RawTerm.code host (scope.underMotive binder) rawMotive).bind _ = _
  rw [reading.codeAt]
  change ((RawTerm.elaborate host scope rawMethod).bind Value.eraseCore).bind _ = _
  rw [reading.methodAt]
  change (Binding.motive host.identity binder reading.code reading.method).bind _ = _
  rw [reading.prepared]
  change Binding.eliminate host.identity start binder inferred reading.data reading.body reading.converted reached proof = _
  exact (kernel_check_exact host.identity start inferred reading.data reading.body reading.converted reached proof).symm.trans
    (congrArg (Option.map KernelResult.output) kernel)

end BasedRead

end SourceReadings

section NativeSource

variable (host : SignatureKaposiKovacsSyntax.Host.{u}) (scope : Scope.{u})
  (start : Synthesized scope.total) (rawMotive rawMethod rawEndpoint rawProof : RawTerm)

/-- A local kernel reading of native J. The independent source code,
method, endpoint and proof readings determine the kernel call. -/
structure JRead where
  binder : Binder scope.total
  inferred : Binding.fromPoint start = some binder
  premises : BasedRead host scope binder rawMotive rawMethod
  endpoint : Synthesized scope.total
  endpointAt : (RawTerm.elaborate host scope rawEndpoint).bind Value.eraseCore = some endpoint
  proof : Synthesized scope.total
  proofAt : (RawTerm.elaborate host scope rawProof).bind Value.eraseCore = some proof
  result : KernelResult premises.data
  kernelAt : kernelCheck host.identity start inferred premises.data premises.body premises.converted endpoint proof = some result

/-- Use only the independent proper-subterm readings and their actual
kernel, before any successful reading of the outer syntax is available. -/
noncomputable def readJ : Option (JRead host scope start rawMotive rawMethod rawEndpoint rawProof) := do
  let selected ← Binding.binderView start
  let premises ← readBased host scope selected.val rawMotive rawMethod
  let endpoint ← ((RawTerm.elaborate host scope rawEndpoint).bind Value.eraseCore).attach
  let proof ← ((RawTerm.elaborate host scope rawProof).bind Value.eraseCore).attach
  let chosen ← (kernelCheck host.identity start selected.property premises.data premises.body premises.converted
    endpoint.val proof.val).attach
  return ⟨selected.val, selected.property, premises, endpoint.val, endpoint.property, proof.val,
    proof.property, chosen.val, chosen.property⟩

namespace JRead

variable {host scope start rawMotive rawMethod rawEndpoint rawProof}
  (reading : JRead host scope start rawMotive rawMethod rawEndpoint rawProof)

set_option backward.isDefEq.respectTransparency false in
theorem replay : readJ host scope start rawMotive rawMethod rawEndpoint rawProof = some reading := by
  unfold readJ
  rw [Binding.binderView_found _ _ reading.inferred]
  change (readBased host scope reading.binder rawMotive rawMethod).bind _ = _
  rw [reading.premises.replay]
  change (Option.attach _).bind _ = _
  rw [Option.attach_eq_some _ ⟨reading.endpoint, reading.endpointAt⟩]
  change (Option.attach _).bind _ = _
  rw [Option.attach_eq_some _ ⟨reading.proof, reading.proofAt⟩]
  change (Option.attach _).bind _ = _
  rw [Option.attach_eq_some _ ⟨reading.result, reading.kernelAt⟩]
  exact congrArg some (by cases reading; rfl)

theorem actual :
    host.checkedJ start (fun binder => RawTerm.code host (scope.underMotive binder) rawMotive)
      ((RawTerm.elaborate host scope rawMethod).bind Value.eraseCore)
      ((RawTerm.elaborate host scope rawEndpoint).bind Value.eraseCore)
      ((RawTerm.elaborate host scope rawProof).bind Value.eraseCore) = some reading.result.output := by
  rw [reading.endpointAt, reading.proofAt]
  exact reading.premises.checkedJ_replay reading.inferred reading.kernelAt

end JRead

variable {host scope rawMotive rawMethod rawEndpoint rawProof}

theorem memberJ_replay {rawCode rawPoint : RawTerm}
    {code : Term scope.total russellUniverse.{u}} {point : MemberAt code.name}
    (codeAt : RawTerm.code host scope rawCode = some code)
    (pointAt : (RawTerm.elaborate host scope rawPoint).bind (host.atMember code) = some point)
    (reading : JRead host scope (.member code.name point) rawMotive rawMethod rawEndpoint rawProof) :
    RawTerm.elaborate host scope (.memberJ rawCode rawPoint rawMotive rawMethod rawEndpoint rawProof) =
      some (.core reading.result.output) :=
  (RawTerm.member_j_iff host scope _ _ _ _ _ _ _).mpr
    ⟨code, point, codeAt, pointAt, reading.result.output, reading.actual, rfl⟩

theorem codeJ_replay {rawPoint : RawTerm} {point : Term scope.total russellUniverse.{u}}
    (pointAt : RawTerm.code host scope rawPoint = some point)
    (reading : JRead host scope (.code point) rawMotive rawMethod rawEndpoint rawProof) :
    RawTerm.elaborate host scope (.codeJ rawPoint rawMotive rawMethod rawEndpoint rawProof) =
      some (.core reading.result.output) := by
  rw [RawTerm.elaborate]
  exact Option.bind_eq_some_iff.mpr ⟨point, pointAt, Option.map_eq_some_iff.mpr ⟨_, reading.actual, rfl⟩⟩

theorem memberBeta_replay {rawCode rawPoint : RawTerm}
    {code : Term scope.total russellUniverse.{u}} {point : MemberAt code.name}
    (codeAt : RawTerm.code host scope rawCode = some code)
    (pointAt : (RawTerm.elaborate host scope rawPoint).bind (host.atMember code) = some point)
    (reading : BasedRead host scope (.members code.name point.term.name point.atParameter) rawMotive rawMethod) :
    RawTerm.elaborate host scope (.memberBeta rawCode rawPoint rawMotive rawMethod) =
      some (.core (Binding.beta reading.data reading.body reading.converted)) := by
  rw [RawTerm.elaborate]
  exact Option.bind_eq_some_iff.mpr ⟨code, codeAt, Option.bind_eq_some_iff.mpr
    ⟨point, pointAt, Option.map_eq_some_iff.mpr ⟨_, reading.checkedBeta_replay (start := .member code.name point) rfl, rfl⟩⟩⟩

theorem codeBeta_replay {rawPoint : RawTerm} {point : Term scope.total russellUniverse.{u}}
    (pointAt : RawTerm.code host scope rawPoint = some point)
    (reading : BasedRead host scope (.codes point.name) rawMotive rawMethod) :
    RawTerm.elaborate host scope (.codeBeta rawPoint rawMotive rawMethod) =
      some (.core (Binding.beta reading.data reading.body reading.converted)) := by
  rw [RawTerm.elaborate]
  exact Option.bind_eq_some_iff.mpr ⟨point, pointAt, Option.map_eq_some_iff.mpr
    ⟨_, reading.checkedBeta_replay (start := .code point) rfl, rfl⟩⟩

end NativeSource

section RecursiveMotive

variable {host : SignatureKaposiKovacsSyntax.Host.{u}} {scope : Scope.{u}}
  {binder : Binder scope.total} (start : Start binder) (rawMotive : RawTerm)

/-- A displayed code of the raw motive, read in the model after
opening the actual generic endpoint and path. The family is over the
decoded code in precisely this enlarged model, not over a proposed J
result. -/
structure MotiveSubterm where
  code : Term binder.scope russellUniverse.{u}
  reads : RawTerm.code host (scope.underMotive binder) rawMotive = some code
  predicate : Fibrant.{u+1,u+1} ((Russell.decodeFibrant code.name).family.projection.pullback start.erase)

variable (host scope)

/-- The recursive reader is given the real displayed motive context
and its projection. Both signature binders and the weakened old
values are retained. -/
noncomputable def underMotiveReader
    (read : ∀ (current : Scope.{u}) (Δ : Context.{u}) (over : Map Δ current.total) (written : RawTerm),
      Option ((code : Term current.total russellUniverse.{u}) ×
        (RawTerm.code host current written = some code) ×'
          Fibrant.{u+1,u+1} ((Russell.decodeFibrant code.name).family.projection.pullback over))) :
    Option (MotiveSubterm (host := host) (scope := scope) start rawMotive) :=
  (read (scope.underMotive binder) start.frame start.erase rawMotive).map
    (fun found => ⟨found.1, found.2.1, found.2.2⟩)

theorem underMotive_old_values (index : Nat) :
    (scope.underMotive binder).locals[index+2]? =
      scope.locals[index]?.map (Value.weaken binder.forget) :=
  scope.underMotive_local binder index

variable {host scope rawMotive} {rawMethod : RawTerm}
  (reading : BasedRead host scope binder rawMotive rawMethod)
  (subterm : MotiveSubterm (host := host) (scope := scope) start rawMotive)

theorem motive_codes_agree : reading.data.code = subterm.code.name :=
  reading.code_exact.trans (congrArg Term.name (Option.some.inj (reading.codeAt.symm.trans subterm.reads)))

/-- Transport along the actual common lexical code reading identifies
the recursively obtained predicate with the joint motive. -/
def checkedPredicate :
    Fibrant.{u+1,u+1} (JointMotive binder.pointed start.family start.point start.projects reading.data.decoded.motive) :=
  cast (congrArg (fun code => Fibrant.{u+1,u+1} ((Russell.decodeFibrant code).family.projection.pullback start.erase))
    (motive_codes_agree start reading subterm).symm) subterm.predicate

/-- The second displayed proper subterm is the original reflexivity
method, checked over the pulled actual method of the same motive. -/
structure MethodSubterm where
  witness : Map scope.total (checkedPredicate start reading subterm).family.total
  atReflexivity : witness.thenMap (checkedPredicate start reading subterm).family.projection =
    jointMethod binder.pointed start.family start.point start.projects reading.data.decoded.motive

variable (method : MethodSubterm start reading subterm)

/-- Assemble the two independently read displayed subterms and
compute the actual displayed based rule. -/
def displayedMotive : MotiveDisplay binder.pointed start.family start.point start.projects reading.data.decoded.motive :=
  ⟨checkedPredicate start reading subterm, method.witness,
    fun entry => congrArg (fun name => name.apply entry) method.atReflexivity⟩

end RecursiveMotive

section DisplayedOutputs

variable {host : SignatureKaposiKovacsSyntax.Host.{u}} {scope : Scope.{u}} {rawMotive rawMethod : RawTerm}
  {binder : Binder scope.total} (start : Start binder)
  (reading : BasedRead host scope binder rawMotive rawMethod)
  (motive : MotiveSubterm (host := host) (scope := scope) start rawMotive)
  (method : MethodSubterm start reading motive)

set_option hygiene false in
local notation "Underlying" => reading.data.decoded.motive

set_option hygiene false in
local notation "LiftedMotive" => MotiveDisplay.totalMotive binder.pointed start.family start.point start.projects
  (Underlying) (displayedMotive start reading motive method)

set_option hygiene false in
local notation "MotiveMap" => MotiveDisplay.motiveProjection binder.pointed start.family start.point start.projects
  (Underlying) (displayedMotive start reading motive method)

/-- Open the displayed proof subterm as an actual pair of generic
J binders. The path coordinate is its whole supplied lifted cube. -/
def openProof (path : PathLine scope.total binder.pointed.over)
    (homogeneous : ∀ {d} (entry : scope.total.At d), path.line entry = scope.total.restrict entry CubeSub.weaken)
    (ends : Endpoints path start.family) (lower : ends.lift false = start.point) :
    Map (displayedIdentity path start.family ends).family.total start.frame where
  apply input := {
    parameter := input.1.1
    path := input.2.value
    along := (congrArg binder.pointed.over.apply input.2.atLine).trans
      (input.1.2.atLine.trans (homogeneous input.1.1))
    starts := (input.2.endpoint false).trans (congrArg (fun name => name.apply input.1.1) lower) }
  natural _ _ := PointedFamily.Based.equal rfl rfl

theorem openProof_path (path : PathLine scope.total binder.pointed.over)
    (homogeneous : ∀ {d} (entry : scope.total.At d), path.line entry = scope.total.restrict entry CubeSub.weaken)
    (ends : Endpoints path start.family) (lower : ends.lift false = start.point)
    {d : Nat} (proof : (displayedIdentity path start.family ends).family.total.At d) :
    (start.erase.apply ((openProof start path homogeneous ends lower).apply proof)).path = proof.1.2.value :=
  proof.2.atLine

/-- The whole displayed proof opens to the same simultaneous native
substitution as the checked identity proof used by the original J. -/
theorem openProof_native (finish : Map scope.total binder.pointed.total)
    (finishAt : ∀ {d : Nat} (entry : scope.total.At d),
      binder.pointed.over.apply (finish.apply entry) = entry)
    (ends : Endpoints (binder.identityLine finish finishAt) start.family) (lower : ends.lift false = start.point) :
    (openProof start (binder.identityLine finish finishAt) (fun _ => rfl) ends lower).thenMap start.erase =
      (displayedIdentity (binder.identityLine finish finishAt) start.family ends).family.projection.thenMap
        (binder.identityArgument finish finishAt) := by
  apply Map.equal_of_apply_eq
  intro d input
  exact PointedFamily.Based.equal rfl input.2.atLine

/-- The actual displayed J acts on the chosen displayed endpoint and
proof argument. The source kernel result can be reconstructed before
that displayed argument is read. -/
def displayedJ (argument : Map scope.total start.frame) :
    Map scope.total (LiftedMotive).total :=
  argument.thenMap (LiftedMotive).eliminateMap

theorem displayedJ_projects (argument : Map scope.total start.frame)
    {startValue endpoint proof : Synthesized scope.total} {result : KernelResult reading.data}
    (inferred : Binding.fromPoint startValue = some binder)
    (_kernel : kernelCheck host.identity startValue inferred reading.data reading.body reading.converted endpoint proof = some result)
    (argumentAt : argument.thenMap start.erase = result.arguments.identity) :
    (displayedJ start reading motive method argument).thenMap (MotiveMap).values.value =
      result.expression.compile.code.execute := by
  apply Map.equal_of_apply_eq
  intro d entry
  have baseArgument := congrArg (fun map => map.apply entry) argumentAt
  exact ((MotiveMap).eliminate (argument.apply entry)).trans
    ((congrArg (Underlying).eliminate baseArgument).trans
      (congrArg (fun expression => expression.apply entry) result.expression.compile.exactName.symm))

/-- Apply displayed J to an actual lifted proper proof subterm.
Its native argument is formed by the very same proof and endpoint. -/
theorem displayedJ_ofProof (finish : Map scope.total binder.pointed.total)
    (finishAt : ∀ {d : Nat} (entry : scope.total.At d),
      binder.pointed.over.apply (finish.apply entry) = entry)
    (ends : Endpoints (binder.identityLine finish finishAt) start.family) (lower : ends.lift false = start.point)
    (proofD : Map scope.total (displayedIdentity (binder.identityLine finish finishAt) start.family ends).family.total)
    {startValue endpoint proof : Synthesized scope.total} {result : KernelResult reading.data}
    (inferred : Binding.fromPoint startValue = some binder)
    (kernel : kernelCheck host.identity startValue inferred reading.data reading.body reading.converted endpoint proof = some result)
    (proofAt : (proofD.thenMap (displayedIdentity (binder.identityLine finish finishAt) start.family ends).family.projection).thenMap
        (binder.identityArgument finish finishAt) = result.arguments.identity) :
    (displayedJ start reading motive method
      (proofD.thenMap (openProof start (binder.identityLine finish finishAt) (fun _ => rfl) ends lower))).thenMap
        (MotiveMap).values.value =
      result.expression.compile.code.execute :=
  displayedJ_projects start reading motive method
    (proofD.thenMap (openProof start (binder.identityLine finish finishAt) (fun _ => rfl) ends lower))
    inferred kernel ((congrArg (fun name => proofD.thenMap name) (openProof_native start finish finishAt ends lower)).trans proofAt)

/-- The displayed β term is an actual natural section of the complete
calculated path family, not an equality by conversion. -/
def displayedBeta : Map scope.total (LiftedMotive).betaLine.displayed.total :=
  ⟨fun entry => ⟨entry, (LiftedMotive).betaMember entry⟩,
    fun entry sub => Sigma.ext rfl (PathLine.Member.heq_value rfl ((LiftedMotive).beta_natural entry sub))⟩

theorem displayedBeta_projects {d : Nat} (entry : scope.total.At d) :
    (MotiveMap).values.value.apply (((displayedBeta start reading motive method).apply entry).2.value) =
      reading.data.betaLineValue (reading.data.computation.apply entry) :=
  ((MotiveMap).beta entry).trans (reading.data.computation_line entry).symm

theorem displayedBeta_endpoints {d : Nat} (entry : scope.total.At d) :
    (LiftedMotive).total.restrict (((displayedBeta start reading motive method).apply entry).2.value) (CubeSub.close false) =
      (LiftedMotive).eliminate (start.lifted.reflValue entry) ∧
    (LiftedMotive).total.restrict (((displayedBeta start reading motive method).apply entry).2.value) (CubeSub.close true) =
      method.witness.apply entry :=
  ⟨(LiftedMotive).beta_lower entry, (LiftedMotive).beta_upper entry⟩

theorem displayedBeta_after_substitution {Δ : Context.{u}} (change : Map Δ scope.total)
    {d : Nat} (entry : Δ.At d) :
    (MotiveMap).values.value.apply
      (((LiftedMotive).reindexMap change).values.value.apply (((LiftedMotive).reindex change).beta entry)) =
      reading.data.betaLineValue (reading.data.computation.apply (change.apply entry)) :=
  (MotiveDisplay.beta_substitution binder.pointed start.family start.point start.projects
    (Underlying) (displayedMotive start reading motive method) change entry).trans
    (reading.data.computation_line (change.apply entry)).symm

/-- Replaying the original J and projecting its independently
constructed displayed witness are compatible with the actual
simultaneous parameter substitution. -/
theorem displayedJ_after_substitution (argument : Map scope.total start.frame)
    {startValue endpoint proof : Synthesized scope.total} {result : KernelResult reading.data}
    (inferred : Binding.fromPoint startValue = some binder)
    (kernel : kernelCheck host.identity startValue inferred reading.data reading.body reading.converted endpoint proof = some result)
    (argumentAt : argument.thenMap start.erase = result.arguments.identity)
    {Δ : Context.{u}} (change : Map Δ scope.total) :
    (change.thenMap (displayedJ start reading motive method argument)).thenMap (MotiveMap).values.value =
      change.thenMap result.expression.compile.code.execute :=
  congrArg (fun name => change.thenMap name)
    (displayedJ_projects start reading motive method argument inferred kernel argumentAt)

end DisplayedOutputs

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedTermIdentity

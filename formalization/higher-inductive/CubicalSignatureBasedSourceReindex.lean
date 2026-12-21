import CubicalSignatureBasedJReplay
import CubicalSignatureComputationScopes
import CubicalSignatureOutputRetainedMethodSemantics

namespace NatCubical.Glue.Sections.SignatureBasedSourceReindex

open SignatureIdentityCompiler SignatureSurface SignatureBasedJReplay
open SignatureLexicalTypeClosure (Value)
open SignatureComputationScopes (State)
open PrincipalMatching PrincipalMatching.DecodedConstructors
open LedgerIteration
open BasedIdentity (PointedFamily PointedMap MotiveMap)
open ConstructorIdentityIntegration (betaBoundary)
open BoundSides (CubeSub)

universe m u

noncomputable section

section Binder

variable {Γ Δ : Context.{u}} (change : Map Δ Γ)

/-- Substitution through the original binder is computed with the
native decoded member transport or the native universe code. -/
def binderOf : Binder Γ → Binder Δ
  | .codes start => .codes (change.thenMap start)
  | .members code start over =>
    let next := SignatureLexical.member change code (change.thenMap start)
      (fun point => over (change.apply point))
    .members (change.thenMap code) next.term.name next.atParameter

/-- Re-run the actual source binder selector after weakening the
point. A non-point still declines. -/
theorem fromPoint_weaken (point : Synthesized Γ) :
    Binding.fromPoint (SignatureLexical.weaken change point) =
      (Binding.fromPoint point).map (binderOf change) := by
  cases point <;> rfl

/-- The native opened context carries the same whole path cube.
For member binders the map is the actual decoded-family map used by
the lexical weakening operation. -/
def pointed (old : Binder Γ) :
    PointedMap (binderOf change old).pointed old.pointed change := by
  cases old with
  | codes start =>
    exact ⟨⟨⟨fun value => ⟨change.apply value.1, value.2⟩,
      fun value sub => Sigma.ext (change.natural value.1 sub) HEq.rfl⟩,
      fun _ => rfl⟩, fun _ => rfl⟩
  | members code start over =>
    exact ⟨SignatureLexical.decodedMap change code,
      fun point => SignatureLexical.member_reads change code (change.thenMap start)
        (fun parameter => over (change.apply parameter)) point⟩

theorem forget_square (old : Binder Γ) :
    (pointed change old).basedMap.thenMap old.forget =
      (binderOf change old).forget.thenMap change :=
  Map.equal_of_apply_eq fun _ => rfl

theorem refl_square (old : Binder Γ) :
    (binderOf change old).refl.thenMap (pointed change old).basedMap =
      change.thenMap old.refl :=
  Map.equal_of_apply_eq (pointed change old).refl

end Binder

section CartesianBinder

variable {Γ Δ : Context.{u}} {change : Map Δ Γ} {old : Binder Γ} {next : Binder Δ}
  (base : PointedMap next.pointed old.pointed change)

/-- The comparison square on actual opened binders. -/
def forgetMapOf : FamilyMap next.forget old.forget change :=
  ⟨base.basedMap, fun _ => rfl⟩

variable (coordinates : base.values.Lift)

private theorem path_over {degree : Nat} (parameter : Δ.At degree) (original : old.scope.At degree)
    (over : old.forget.apply original = change.apply parameter) :
    old.pointed.over.apply original.path = change.apply (Δ.restrict parameter CubeSub.weaken) :=
  original.along.trans
    ((congrArg (fun value => Γ.restrict value CubeSub.weaken) over).trans (change.natural parameter CubeSub.weaken))

private def liftBased {degree : Nat} (parameter : Δ.At degree) (original : old.scope.At degree)
    (over : old.forget.apply original = change.apply parameter) : next.scope.At degree := by
  let extended := Δ.restrict parameter CubeSub.weaken
  let path := coordinates.lift extended original.path (path_over parameter original over)
  have along := coordinates.lift_parameter extended original.path (path_over parameter original over)
  refine ⟨parameter, path, along, ?_⟩
  apply coordinates.ext
  · exact (next.pointed.over.natural path (CubeSub.close false)).symm.trans
      ((congrArg (fun value => Δ.restrict value (CubeSub.close false)) along).trans
        ((restrict_weaken_close Δ parameter false).trans (next.pointed.atPoint parameter).symm))
  · exact (base.values.value.natural path (CubeSub.close false)).symm.trans
      ((congrArg (fun value => old.pointed.total.restrict value (CubeSub.close false))
        (coordinates.lift_value extended original.path (path_over parameter original over))).trans
        (original.starts.trans ((congrArg old.pointed.point.apply over).trans (base.point parameter).symm)))

/-- Cartesian lift of the whole based path, including its fixed zero
face. Uniqueness uses the original two coordinates of the path. -/
def forgetLiftOf : (forgetMapOf base).Lift where
  lift parameter original over := liftBased base coordinates parameter original over
  lift_parameter _ _ _ := rfl
  lift_value parameter original over :=
    PointedFamily.Based.equal over.symm
      (coordinates.lift_value (Δ.restrict parameter CubeSub.weaken) original.path (path_over parameter original over))
  ext := by
    intro degree left right parameters paths
    apply PointedFamily.Based.equal parameters
    apply coordinates.ext
    · exact left.along.trans
        ((congrArg (fun value => Δ.restrict value CubeSub.weaken) parameters).trans right.along.symm)
    · exact congrArg PointedFamily.Based.path paths

variable (change : Map Δ Γ) (original : Binder Γ)

/-- The weakening chart on native carrier values is cartesian in
both the code and decoded member cases. -/
def pointedLift : (pointed change original).values.Lift := by
  cases original with
  | members code start over => exact SignatureLexical.decodedLift change code
  | codes start =>
    refine ⟨fun parameter value _ => ⟨parameter, value.2⟩, fun _ _ _ => rfl, ?_, ?_⟩
    · intro degree parameter value over
      exact Sigma.ext over.symm HEq.rfl
    · intro degree left right parameters values
      exact Sigma.ext parameters (Sigma.ext_iff.mp values).2

abbrev forgetMap : FamilyMap (binderOf change original).forget original.forget change :=
  forgetMapOf (pointed change original)

def forgetLift : (forgetMap change original).Lift :=
  forgetLiftOf (pointed change original) (pointedLift change original)

end CartesianBinder




section MotiveComparison

abbrev universeRead {A : Context.{u}} (name : Map A russellUniverse.{u}) :=
  (Russell.decoded.reindexFamilyMap name).value

variable {Γ Δ : Context.{u}} {change : Map Δ Γ} {first : Binder Γ} {second : Binder Δ}
  (base : PointedMap second.pointed first.pointed change)
  (old : MotiveJudgement first) (next : MotiveJudgement second)
  (codes : base.basedMap.thenMap old.code = next.code)

include codes in
private theorem motive_reindexes :
    old.family.reindex base.basedMap = next.family :=
  (old.decoded.decode_substitute _).trans (congrArg Russell.decodeFibrant codes)

private theorem preserves_reindex {A B : Context.{u}} (change : Map B A)
    (old : Fibrant.{u+1,u} A) (next : Fibrant.{u+1,u} B) (same : old.reindex change = next) :
    (old.family.realizedMap change (congrArg Fibrant.family same)).Preserves next.kan old.kan := by
  cases same
  exact (old.family.reindexLift change).liftKan_preserves old.kan

/-- The target motive has the original selected Kan operation pulled
back along the actual opened-context map. -/
def values :=
  old.family.family.realizedMap base.basedMap
    (congrArg Fibrant.family (motive_reindexes base old next codes))

theorem values_read :
    (values base old next codes).value.thenMap (universeRead old.code) = universeRead next.code := by
  apply Map.equal_of_apply_eq
  intro d entry
  let projected := values base old next codes
  have name := congrArg (fun code => code.apply entry.1) codes
  exact Sigma.ext ((congrArg old.code.apply (projected.over entry)).trans name)
    (old.family.family.realizedMap_value base.basedMap
      (congrArg Fibrant.family (motive_reindexes base old next codes)) entry)

variable (methods : next.method.thenMap (universeRead next.code) =
  (change.thenMap old.method).thenMap (universeRead old.code))

/-- Compare the actual methods in the common Russell chart. Their
reflexivity parameters agree by the based-map square. -/
def motiveMap : MotiveMap base next.decoded.motive old.decoded.motive where
  values := values base old next codes
  preserves := preserves_reindex _ old.family next.family (motive_reindexes base old next codes)
  method entry := by
    let projected := values base old next codes
    apply (Russell.decoded.reindexLift old.code).ext
    · exact (projected.over (next.method.apply entry)).trans
        ((congrArg base.basedMap.apply (next.method_at entry)).trans
          ((base.refl entry).trans (old.method_at (change.apply entry)).symm))
    · exact (congrArg (fun name => name.apply (next.method.apply entry)) (values_read base old next codes)).trans
        (congrArg (fun name => name.apply entry) methods)

variable (oldResult : KernelResult old) (nextResult : KernelResult next)
  (arguments : nextResult.arguments.identity.thenMap base.basedMap = change.thenMap oldResult.arguments.identity)

include codes arguments in
theorem kernel_code_along :
    next.atArguments nextResult.arguments.identity = change.thenMap (old.atArguments oldResult.arguments.identity) := by
  apply Map.equal_of_apply_eq
  intro d input
  have names := congrArg (fun map => map.apply (nextResult.arguments.identity.apply input)) codes
  have apart := congrArg (fun map => map.apply input) arguments
  exact names.symm.trans (congrArg old.code.apply apart)

include codes methods arguments in
/-- The expressions emitted by two actual J kernels agree in the
old motive after point, code, method, and whole argument comparison. -/
theorem kernel_expression_along :
    nextResult.expression.compile.code.execute.thenMap (values base old next codes).value =
      change.thenMap oldResult.expression.compile.code.execute := by
  apply Map.equal_of_apply_eq
  intro d input
  let comparison := motiveMap base old next codes methods
  have left := congrArg (fun map => comparison.values.value.apply (map.apply input)) nextResult.expression.compile.exactName
  have right := congrArg (fun map => map.apply (change.apply input)) oldResult.expression.compile.exactName
  have same := congrArg (fun map => map.apply input) arguments
  exact left.trans ((comparison.eliminate (nextResult.arguments.identity.apply input)).trans
    ((congrArg old.decoded.motive.eliminate same).trans right.symm))

include codes methods arguments in
theorem kernel_coordinates_along :
    nextResult.expression.compile.code.execute.thenMap (universeRead next.code) =
      change.thenMap (oldResult.expression.compile.code.execute.thenMap (universeRead old.code)) := by
  apply Map.equal_of_apply_eq
  intro d input
  have read := congrArg (fun map => map.apply (nextResult.expression.compile.code.execute.apply input))
    (values_read base old next codes)
  have exactExpression := congrArg (fun map => map.apply input)
    (kernel_expression_along base old next codes methods oldResult nextResult arguments)
  exact read.symm.trans (congrArg (universeRead old.code).apply exactExpression)

end MotiveComparison

section BetaComparison

variable {Γ Δ : Context.{u}} {change : Map Δ Γ} {first : Binder Γ} {second : Binder Δ}
  (base : PointedMap second.pointed first.pointed change)
  {old : MotiveJudgement first} {next : MotiveJudgement second}
  (codes : base.basedMap.thenMap old.code = next.code)
  (methods : next.method.thenMap (universeRead next.code) =
    (change.thenMap old.method).thenMap (universeRead old.code))
  (oldBody : Expr old.code) (oldMethod : Expr old.method)
  (newBody : Expr next.code) (newMethod : Expr next.method)

theorem betaBoundary_value {A : Context.{u}} {binder : Binder A} (motive : MotiveJudgement binder)
    (body : Expr motive.code) (method : Expr motive.method) {degree : Nat} (parameter : A.At degree) :
    (betaBoundary motive body method).value parameter = motive.decoded.motive.beta parameter := by
  change motive.betaLineValue ((Expr.computation motive body method).compile.code.execute.apply parameter) = _
  rw [(Expr.computation motive body method).compile.exactName]
  exact motive.computation_line parameter

include methods in
/-- Compare the whole cube emitted by the actual beta expressions in
the original motive chart at every contextual parameter. -/
theorem beta_value_along {degree : Nat} (parameter : Δ.At degree) :
    (values base old next codes).value.apply ((betaBoundary next newBody newMethod).value parameter) =
      (betaBoundary old oldBody oldMethod).value (change.apply parameter) := by
  rw [betaBoundary_value, betaBoundary_value]
  exact (motiveMap base old next codes methods).beta parameter

include methods in
theorem beta_mixed_along {degree target : Nat} (parameter : Δ.At degree) (sub : CubeSub (degree + 1) target) :
    (values base old next codes).value.apply
      (next.family.family.total.restrict ((betaBoundary next newBody newMethod).value parameter) sub) =
      old.family.family.total.restrict ((betaBoundary old oldBody oldMethod).value (change.apply parameter)) sub :=
  ((values base old next codes).value.natural _ sub).symm.trans
    (congrArg (fun line => old.family.family.total.restrict line sub)
      (beta_value_along base codes methods oldBody oldMethod newBody newMethod parameter))

include methods in
theorem beta_face_along {degree : Nat} (parameter : Δ.At degree) (side : Bool) :
    (values base old next codes).value.apply (((betaBoundary next newBody newMethod).endpoint side).apply parameter) =
      ((betaBoundary old oldBody oldMethod).endpoint side).apply (change.apply parameter) := by
  rw [← (betaBoundary next newBody newMethod).end_at parameter side,
    ← (betaBoundary old oldBody oldMethod).end_at (change.apply parameter) side]
  exact beta_mixed_along base codes methods oldBody oldMethod newBody newMethod parameter (CubeSub.close side)

end BetaComparison

section OutputCharts

variable {Γ Δ : Context.{u}} (change : Map Δ Γ) (code : Map Γ russellUniverse.{u})

theorem decoded_map_read :
    (SignatureLexical.decodedMap change code).value.thenMap (universeRead code) =
      universeRead (change.thenMap code) := by
  apply Map.equal_of_apply_eq
  intro d entry
  let chart := SignatureLexical.decodedMap change code
  have fibre : HEq (chart.value.apply entry).2 entry.2 := by
    unfold chart SignatureLexical.decodedMap
    exact Displayed.realizedMap_value _ _ _ entry
  exact Sigma.ext (congrArg code.apply (chart.over entry)) fibre

private theorem section_chart_transport
    {old : Fibrant.{u+1,u} Γ} {next : Fibrant.{u+1,u} Δ} (same : old.reindex change = next)
    (sectionValue : SectionAt (old.reindex change)) :
    (cast (congrArg SectionAt same) sectionValue).term.name.thenMap
      (old.family.realizedMap change (congrArg Fibrant.family same)).value =
      sectionValue.term.name.thenMap (old.family.reindexFamilyMap change).value := by
  cases same
  rfl

variable {binder : Binder Γ} {motive : MotiveJudgement binder} (kernel : KernelResult motive)

/-- Identify the actual synthesized member emitted by the kernel. -/
def kernelMember : MemberAt (motive.atArguments kernel.arguments.identity) :=
  cast (congrArg SectionAt (Expr.result_type motive kernel.arguments)) kernel.sectionAt

theorem kernel_output :
    kernel.output = .member (motive.atArguments kernel.arguments.identity) (kernelMember kernel) :=
  rfl

/-- Replaying the actual emitted J section in the common chart gives
the same map as interpreting its kernel expression in the motive. -/
theorem kernel_member_chart :
    (kernelMember kernel).term.name.thenMap (universeRead (motive.atArguments kernel.arguments.identity)) =
      kernel.expression.compile.code.execute.thenMap (universeRead motive.code) := by
  have name := section_chart_transport kernel.arguments.identity
    (Expr.result_type motive kernel.arguments) kernel.sectionAt
  have projection : (kernelMember kernel).term.name.thenMap
      (SignatureLexical.decodedMap kernel.arguments.identity motive.code).value =
      kernel.expression.compile.code.execute :=
    name.trans (Map.equal_of_apply_eq kernel.section_projects)
  have chart := congrArg (kernelMember kernel).term.name.thenMap
    (decoded_map_read kernel.arguments.identity motive.code)
  exact chart.symm.trans (congrArg (fun maps => maps.thenMap (universeRead motive.code)) projection)

end OutputCharts

section MethodCharts

variable {Γ Δ : Context.{u}}

def memberCoordinates : Synthesized Γ → Option (Map Γ Russell.decoded.{u}.total)
  | .member code member => some (member.term.name.thenMap (universeRead code))
  | _ => none

private theorem member_conversion_read {old next : Map Γ russellUniverse.{u}}
    (same : old = next) (member : MemberAt old) :
    (show MemberAt next from same ▸ member).term.name.thenMap (universeRead next) =
      member.term.name.thenMap (universeRead old) := by
  cases same
  rfl

theorem coordinates_weaken (change : Map Δ Γ) (value : Synthesized Γ) :
    memberCoordinates (SignatureLexical.weaken change value) =
      (memberCoordinates value).map change.thenMap := by
  cases value with
  | code _ => rfl
  | codePath _ _ => rfl
  | member code member =>
    let sectionValue := SignatureLexical.member change code (change.thenMap member.term.name)
      (fun point => member.atParameter (change.apply point))
    have chart := congrArg sectionValue.term.name.thenMap (decoded_map_read change code)
    have name : sectionValue.term.name.thenMap (SignatureLexical.decodedMap change code).value =
        change.thenMap member.term.name :=
      Map.equal_of_apply_eq (SignatureLexical.member_reads change code (change.thenMap member.term.name)
        (fun point => member.atParameter (change.apply point)))
    exact congrArg some (chart.symm.trans (congrArg (fun map => map.thenMap (universeRead code)) name))

/-- Invert actual motive preparation at the common Russell chart,
including the converted method and the reflexivity substitution. -/
theorem prepared_method_chart {binder : Binder Γ} (host : Host.{u}) (type : Term binder.scope russellUniverse.{u})
    {value : Synthesized Γ} {data : MotiveJudgement binder} {body : Expr data.code} {method : Expr data.method}
    (checked : Binding.motive host binder type value = some ⟨data, body, method⟩) :
    memberCoordinates value = some (data.method.thenMap (universeRead data.code)) := by
  obtain ⟨name, original, converted, source, reads, projected⟩ :=
    SignatureOutputRetainedMethod.prepared_method_reads host type value checked
  obtain ⟨conversion, same⟩ := (host.member_eq_some original converted).mp reads
  subst converted
  rw [source]
  let fiber := (show MemberAt (binder.refl.thenMap data.code) from host.sound conversion ▸ original)
  have chart := congrArg fiber.term.name.thenMap (decoded_map_read binder.refl data.code)
  have named := congrArg (fun map => map.thenMap (universeRead data.code)) projected
  exact congrArg some ((member_conversion_read (host.sound conversion) original).symm.trans
    (chart.symm.trans named))

theorem prepared_methods_weaken
    (change : Map Δ Γ) {binder : Binder Γ} {nextBinder : Binder Δ}
    (host : Host.{u}) {oldType : Term binder.scope russellUniverse.{u}}
    {nextType : Term nextBinder.scope russellUniverse.{u}}
    {supplied : Synthesized Γ} {nextSupplied : Synthesized Δ}
    {old : MotiveJudgement binder} {oldBody : Expr old.code} {oldMethod : Expr old.method}
    {next : MotiveJudgement nextBinder} {nextBody : Expr next.code} {nextMethod : Expr next.method}
    (oldRead : Binding.motive host binder oldType supplied = some ⟨old, oldBody, oldMethod⟩)
    (nextRead : Binding.motive host nextBinder nextType nextSupplied = some ⟨next, nextBody, nextMethod⟩)
    (names : nextSupplied = SignatureLexical.weaken change supplied) :
    next.method.thenMap (universeRead next.code) = (change.thenMap old.method).thenMap (universeRead old.code) := by
  have before := prepared_method_chart host oldType oldRead
  have after := prepared_method_chart host nextType nextRead
  exact Option.some.inj (after.symm.trans ((congrArg memberCoordinates names).trans
    ((coordinates_weaken change supplied).trans (congrArg (Option.map change.thenMap) before))))

end MethodCharts

section Source

variable {J : SortCategory.{m,m}} {signature : InterleavedSignature J} {registry : HeadResolution.Registry signature}
  {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {domains : Signature.Domains signature.lower} {Y : Diagram.{m,m,m} J}
  {rows : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (signature.lower.profile C) Y}
  {environment : SignatureUnifiedSurface.InfinitaryEnvironment.{m,u} domains rows}
  {external : SignatureExternalProducts.Host.{u}} {full : FullTarget rows (domains.templates C)}
  {supplier : SignatureCompleteTerms.Supplier registry environment Value}
  {output : SignatureCompleteTerms.OutputReader environment Value}

set_option hygiene false in
local notation "Adapter" => SignatureCompleteSignature.termAdapter environment.localCompiler.identity external

set_option hygiene false in
local notation "ReadCore" => coreReadWithOutput registry environment external full supplier Adapter output

set_option hygiene false in
local notation "Inputs" => InputsWithOutput registry environment external full supplier Adapter output

set_option hygiene false in
local notation "Step" => SignatureComputationScopes.stepWithOutput registry environment external full supplier Adapter output

variable {Γ Δ : Context.{u}} {locals : List (Value Γ)} {nextLocals : List (Value Δ)}
  {point motive method : SignatureCompleteTerms.Raw registry}

private theorem opened_edges {start : Synthesized Γ} {chosen : Binder Γ}
    (read : ReadCore Γ locals point = some start)
    (formed : Binding.fromPoint start = some chosen) :
    (∀ endpoint proof : SignatureCompleteTerms.Raw registry,
      Step (⟨Γ, locals⟩ : State Value) (.jMotive (point := point) (motive := motive)
        (method := method) (endpoint := endpoint) (proof := proof)) = some ((⟨Γ, locals⟩ : State Value).based Adapter chosen)) ∧
    Step (⟨Γ, locals⟩ : State Value) (.betaMotive (point := point) (motive := motive) (method := method)) =
      some ((⟨Γ, locals⟩ : State Value).based Adapter chosen) := by
  have openBinder :
      (ReadCore Γ locals point).bind (fun actual =>
        (Binding.fromPoint actual).bind (fun formed => some ((⟨Γ, locals⟩ : State Value).based Adapter formed))) =
          some ((⟨Γ, locals⟩ : State Value).based Adapter chosen) := by
    rw [read, Option.bind_some, formed]
    rfl
  exact ⟨fun _ _ => openBinder, openBinder⟩

/-- The actual motive edge of a checked source opens its selected native
binder and does so with the same output policy as the parent read. -/
theorem checked_motive_edges (checked : Inputs Γ locals point motive method) :
    (∀ endpoint proof : SignatureCompleteTerms.Raw registry,
      Step (⟨Γ, locals⟩ : State Value) (.jMotive (point := point) (motive := motive)
        (method := method) (endpoint := endpoint) (proof := proof)) =
          some ((⟨Γ, locals⟩ : State Value).based Adapter checked.binder)) ∧
    Step (⟨Γ, locals⟩ : State Value) (.betaMotive (point := point) (motive := motive) (method := method)) =
      some ((⟨Γ, locals⟩ : State Value).based Adapter checked.binder) :=
  opened_edges checked.pointRead checked.binderRead

variable (change : Map Δ Γ) (first : Inputs Γ locals point motive method)

include first in
/-- Given the actual target reading of the weakened point, following
either motive edge opens the transported binder in the actual weakened
lexical state. This uses both newly introduced native slots. -/
theorem weakened_motive_edges
    (pointRead : ReadCore Δ (locals.map (Value.weaken change)) point =
      some (SignatureLexical.weaken change first.start)) :
    let lifted : State Value := ⟨Δ, locals.map (Value.weaken change)⟩
    (∀ endpoint proof : SignatureCompleteTerms.Raw registry,
      Step lifted (.jMotive (point := point) (motive := motive) (method := method)
        (endpoint := endpoint) (proof := proof)) = some (lifted.based Adapter (binderOf change first.binder))) ∧
    Step lifted (.betaMotive (point := point) (motive := motive) (method := method)) =
      some (lifted.based Adapter (binderOf change first.binder)) := by
  apply opened_edges pointRead
  rw [fromPoint_weaken, first.binderRead]
  rfl

variable (second : Inputs Δ nextLocals point motive method)

theorem selected_binder (point : second.start = SignatureLexical.weaken change first.start) :
    second.binder = binderOf change first.binder := by
  have selected := second.binderRead
  rw [point, fromPoint_weaken, first.binderRead] at selected
  exact (Option.some.inj selected).symm

/-- A comparison of actual starting-point readings supplies the map
between their two selected open binders. -/
def checkedPointed (point : second.start = SignatureLexical.weaken change first.start) :
    PointedMap second.binder.pointed first.binder.pointed change :=
  (selected_binder change first second point).symm ▸ pointed change first.binder

def checkedForgetMap (point : second.start = SignatureLexical.weaken change first.start) :
    FamilyMap second.binder.forget first.binder.forget change :=
  forgetMapOf (checkedPointed change first second point)

/-- In the actual re-read binders the projection square is cartesian.
Only equality of the native starting-point readings is needed here. -/
def checkedForgetLift (point : second.start = SignatureLexical.weaken change first.start) :
    (checkedForgetMap change first second point).Lift := by
  have transfer (next : Binder Δ) (equal : next = binderOf change first.binder) :
      ((equal.symm ▸ pointed change first.binder) :
        PointedMap next.pointed first.binder.pointed change).values.Lift := by
    subst next
    exact pointedLift change first.binder
  exact forgetLiftOf (checkedPointed change first second point)
    (transfer second.binder (selected_binder change first second point))

private theorem prepared_code {A : Context.{u}} {binder : Binder A} (host : Host.{u})
    (type : Term binder.scope russellUniverse.{u}) {supplied : Synthesized A}
    {data : MotiveJudgement binder} {body : Expr data.code} {method : Expr data.method}
    (found : Binding.motive host binder type supplied = some ⟨data, body, method⟩) :
    data.code = type.name := by
  cases supplied with
  | code _ => cases found
  | codePath _ _ => cases found
  | member _ supplied =>
    unfold Binding.motive at found
    obtain ⟨converted, _, selected⟩ := Option.bind_eq_some_iff.mp found
    exact (congrArg (fun prepared => prepared.1.code) (Option.some.inj selected)).symm

/-- Compare successful readings of the same original subterms.
The motive is compared in its actual opened endpoint-and-proof scope. -/
structure InputReindex where
  pointMatches : second.start = SignatureLexical.weaken change first.start
  bodyMatches : (checkedPointed change first second pointMatches).basedMap.thenMap first.type.name = second.type.name
  methodMatches : second.methodValue = SignatureLexical.weaken change first.methodValue

namespace InputReindex

variable {change first second} (reading : InputReindex change first second)

abbrev base := checkedPointed change first second reading.pointMatches

theorem motive_codes :
    reading.base.basedMap.thenMap first.motiveJudgement.code = second.motiveJudgement.code := by
  rw [prepared_code _ _ first.preparedRead, prepared_code _ _ second.preparedRead]
  exact reading.bodyMatches

include reading in
theorem motive_methods :
    second.motiveJudgement.method.thenMap (universeRead second.motiveJudgement.code) =
      (change.thenMap first.motiveJudgement.method).thenMap (universeRead first.motiveJudgement.code) :=
  prepared_methods_weaken change _ first.preparedRead second.preparedRead reading.methodMatches

end InputReindex

section CheckedOutputs

variable {endpoint proof : SignatureCompleteTerms.Raw registry}
  {oldValue : Value Γ} {nextValue : Value Δ}

set_option hygiene false in
local notation "JRead" => CheckedJWithOutput registry environment external full supplier Adapter output

set_option hygiene false in
local notation "BetaRead" => CheckedBetaWithOutput registry environment external full supplier Adapter output

/-- The actual output of the source J read has the kernel's common
Russell chart, including the converted result member. -/
theorem j_native_output (checked : JRead locals point motive method endpoint proof oldValue) :
    oldValue.eraseCore.bind memberCoordinates =
      some (checked.kernel.expression.compile.code.execute.thenMap
        (universeRead checked.inputs.motiveJudgement.code)) := by
  have emits := congrArg Value.eraseCore checked.exactOutput.symm
  change oldValue.eraseCore = some checked.kernel.output at emits
  rw [emits, kernel_output checked.kernel]
  exact congrArg some (kernel_member_chart checked.kernel)

variable (oldJ : JRead locals point motive method endpoint proof oldValue)
  (nextJ : JRead nextLocals point motive method endpoint proof nextValue)
  (related : InputReindex change oldJ.inputs nextJ.inputs)

/-- Compare the code and common member chart read by two actual
elaborations of the same J source. The argument square retains the
whole endpoint-and-proof substitution. -/
theorem j_value_along
    (arguments : nextJ.kernel.arguments.identity.thenMap related.base.basedMap =
      change.thenMap oldJ.kernel.arguments.identity) :
    nextJ.inputs.motiveJudgement.atArguments nextJ.kernel.arguments.identity =
        change.thenMap (oldJ.inputs.motiveJudgement.atArguments oldJ.kernel.arguments.identity) ∧
      nextValue.eraseCore.bind memberCoordinates =
        (oldValue.eraseCore.bind memberCoordinates).map change.thenMap := by
  refine ⟨kernel_code_along related.base _ _ related.motive_codes oldJ.kernel nextJ.kernel arguments, ?_⟩
  rw [j_native_output nextJ, j_native_output oldJ]
  exact congrArg some (kernel_coordinates_along related.base _ _ related.motive_codes
    related.motive_methods oldJ.kernel nextJ.kernel arguments)

/-- The original reflexive source form supplies the argument square
itself. No further comparison of endpoint or proof readings is needed. -/
theorem j_reflexive_value_along
    (oldJ : JRead locals point motive method point (.refl point) oldValue)
    (nextJ : JRead nextLocals point motive method point (.refl point) nextValue)
    (related : InputReindex change oldJ.inputs nextJ.inputs) :
    nextJ.inputs.motiveJudgement.atArguments nextJ.kernel.arguments.identity =
        change.thenMap (oldJ.inputs.motiveJudgement.atArguments oldJ.kernel.arguments.identity) ∧
      nextValue.eraseCore.bind memberCoordinates =
        (oldValue.eraseCore.bind memberCoordinates).map change.thenMap := by
  apply j_value_along change oldJ nextJ related
  rw [oldJ.reflexive_arguments (fun _ => rfl), nextJ.reflexive_arguments (fun _ => rfl)]
  exact Map.equal_of_apply_eq related.base.refl

/-- The lexical beta value contains the actual checked line. Decoding
the emitted small member exposes its whole selected cubical proof. -/
theorem beta_native_output (checked : BetaRead locals point motive method oldValue) :
    let motive := checked.inputs.motiveJudgement
    ∃ member : MemberAt motive.betaCode,
      oldValue.eraseCore = some (.member motive.betaCode member) ∧
      ∀ {degree : Nat} (parameter : Γ.At degree),
        motive.betaLineValue
          ((cast (congrArg SectionAt motive.betaCode_decodes) member).term.name.apply parameter) =
        checked.line.value parameter := by
  dsimp only
  let motive := checked.inputs.motiveJudgement
  let compiled : SectionAt motive.betaFamily :=
    ⟨⟨motive.computation, Expr.computation motive checked.inputs.bodyExpr checked.inputs.methodExpr⟩, motive.computation_at⟩
  let member : MemberAt motive.betaCode :=
    cast (congrArg SectionAt motive.betaCode_decodes.symm) compiled
  have emits := congrArg Value.eraseCore checked.exactOutput.symm
  refine ⟨member, emits, ?_⟩
  intro degree parameter
  have transport : cast (congrArg SectionAt motive.betaCode_decodes) member = compiled := by
    dsimp only [member]
    rw [cast_cast]
    rfl
  rw [transport]
  exact (motive.computation_line parameter).trans
    (betaBoundary_value motive checked.inputs.bodyExpr checked.inputs.methodExpr parameter).symm

variable (oldBeta : BetaRead locals point motive method oldValue)
  (nextBeta : BetaRead nextLocals point motive method nextValue)
  (betaRelated : InputReindex change oldBeta.inputs nextBeta.inputs)

/-- The actual lexical beta proofs compare as entire cubes, including
all mixed restrictions, in the original selected motive chart. -/
theorem beta_line_along {degree target : Nat} (parameter : Δ.At degree) (sub : CubeSub (degree + 1) target) :
    (values betaRelated.base _ _ betaRelated.motive_codes).value.apply
      (nextBeta.inputs.motiveJudgement.family.family.total.restrict (nextBeta.line.value parameter) sub) =
      oldBeta.inputs.motiveJudgement.family.family.total.restrict (oldBeta.line.value (change.apply parameter)) sub :=
  beta_mixed_along betaRelated.base betaRelated.motive_codes betaRelated.motive_methods
    oldBeta.inputs.bodyExpr oldBeta.inputs.methodExpr nextBeta.inputs.bodyExpr nextBeta.inputs.methodExpr parameter sub

theorem beta_signed_along {degree : Nat} (parameter : Δ.At degree) (side : Bool) :
    (values betaRelated.base _ _ betaRelated.motive_codes).value.apply ((nextBeta.line.endpoint side).apply parameter) =
      (oldBeta.line.endpoint side).apply (change.apply parameter) :=
  beta_face_along betaRelated.base betaRelated.motive_codes betaRelated.motive_methods
    oldBeta.inputs.bodyExpr oldBeta.inputs.methodExpr nextBeta.inputs.bodyExpr nextBeta.inputs.methodExpr parameter side

end CheckedOutputs

end Source

end
end NatCubical.Glue.Sections.SignatureBasedSourceReindex

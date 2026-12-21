import CubicalSignatureFormedValueReplay

namespace NatCubical.Glue.Sections.SignatureFormedCodeArgumentsReplay

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Arguments Binder CodeIdentity Context Expr MotiveJudgement)
open SignatureSurface (Host LargePathAt Term)
open SignatureBasedJReplay (KernelResult kernelCheck)
open ConstructorIdentityIntegration (NamedLine)
open BasedIdentity (PointedFamily PointedMap)

universe u

noncomputable section

variable {Γ Δ : Context.{u}}

section Kernel

variable (host : Host.{u}) (point endpoint : Term Γ russellUniverse.{u})
  (motive : MotiveJudgement (.codes point.name))
  (body : Expr motive.code) (method : Expr motive.method)
  {written : CodeIdentity Γ} (proof : LargePathAt written)

set_option hygiene false in
local notation "Expected" => (⟨point.name, endpoint.name⟩ : CodeIdentity Γ)

private theorem identity_eq {first next : CodeIdentity Γ}
    (lower : first.first = next.first) (upper : first.next = next.next) : first = next := by
  cases first
  cases next
  cases lower
  cases upper
  rfl

private def codeResult (lower : Host.RealizedConversion written.first point.name)
    (upper : Host.RealizedConversion written.next endpoint.name) : KernelResult motive :=
  let selected : LargePathAt (Expected) :=
    identity_eq (first := written) (next := (Expected)) lower.equal upper.equal ▸ proof
  ⟨(Expected).arguments selected.term.name selected.atParameter,
    Expr.codeJ (Expected) motive selected.atParameter body method (.named (Expected).endpoint) selected.term.expr⟩

private theorem kernel_code_exact {result : KernelResult motive} :
    kernelCheck host (.code point) rfl motive body method (.code endpoint) (.codePath written proof) = some result ↔
      ∃ (lower : Host.RealizedConversion written.first point.name)
        (upper : Host.RealizedConversion written.next endpoint.name),
        host.conversion written.first point.name = some lower ∧
        host.conversion written.next endpoint.name = some upper ∧
        codeResult point endpoint motive body method proof lower upper = result := by
  change ((host.conversion written.first point.name).bind (fun lower =>
    (host.conversion written.next endpoint.name).bind
      (fun upper => some (codeResult point endpoint motive body method proof lower upper)))) = some result ↔ _
  constructor
  · intro accepted
    obtain ⟨lower, atLower, rest⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨upper, atUpper, selected⟩ := Option.bind_eq_some_iff.mp rest
    exact ⟨lower, upper, atLower, atUpper, Option.some.inj selected⟩
  · rintro ⟨lower, upper, atLower, atUpper, rfl⟩
    exact Option.bind_eq_some_iff.mpr ⟨lower, atLower, Option.bind_eq_some_iff.mpr ⟨upper, atUpper, rfl⟩⟩

private theorem retagged_cube {first next : CodeIdentity Γ} (same : first = next)
    (proof : LargePathAt first) {degree : Nat} (sample : Γ.At degree) :
    (((next.arguments (show LargePathAt next from same ▸ proof).term.name
        (show LargePathAt next from same ▸ proof).atParameter).identity.apply sample).path).2 =
      (SignatureLexical.largeLine first proof).value sample := by
  cases same
  rfl

/-- An accepted code kernel retains both exact endpoint conversions,
    the selected endpoint, and the complete code cube of its argument. -/
theorem kernel_code_reads {result : KernelResult motive}
    (checked : kernelCheck host (.code point) rfl motive body method (.code endpoint) (.codePath written proof) =
      some result) :
    ∃ (lower : Host.RealizedConversion written.first point.name)
      (upper : Host.RealizedConversion written.next endpoint.name),
      host.conversion written.first point.name = some lower ∧
      host.conversion written.next endpoint.name = some upper ∧
      result.arguments.endpoint = (Expected).endpoint ∧
      ∀ {degree : Nat} (sample : Γ.At degree),
        (result.arguments.identity.apply sample).path.2 = (SignatureLexical.largeLine written proof).value sample := by
  obtain ⟨lower, upper, atLower, atUpper, rfl⟩ :=
    (kernel_code_exact host point endpoint motive body method proof).mp checked
  exact ⟨lower, upper, atLower, atUpper, rfl,
    retagged_cube (identity_eq (first := written) (next := (Expected)) lower.equal upper.equal) proof⟩

/-- The two local conversions suffice for the real kernel check,
    with its original point, motive, method, endpoint and proof. -/
theorem kernel_code_success
    (lower : host.converts written.first point.name) (upper : host.converts written.next endpoint.name) :
    ∃ result, kernelCheck host (.code point) rfl motive body method (.code endpoint) (.codePath written proof) =
      some result := by
  obtain ⟨atLower, lowers⟩ := (host.conversion_exists _ _).mpr lower
  obtain ⟨atUpper, uppers⟩ := (host.conversion_exists _ _).mpr upper
  exact ⟨codeResult point endpoint motive body method proof atLower atUpper,
    (kernel_code_exact host point endpoint motive body method proof).mpr ⟨atLower, atUpper, lowers, uppers, rfl⟩⟩

end Kernel

section Point

variable (change : Map Δ Γ)
  {first : Map Γ russellUniverse.{u}} {shifted : Map Δ russellUniverse.{u}}
  (named : shifted = change.thenMap first)

/-- Compare the literal selected code binders by moving the ordinary
    parameter and preserving the entire cube of universe codes. -/
def codePointed : PointedMap (Binder.codes shifted).pointed (Binder.codes first).pointed change where
  values := ⟨⟨fun value => ⟨change.apply value.1, value.2⟩,
    fun value sub => Sigma.ext (change.natural value.1 sub) HEq.rfl⟩, fun _ => rfl⟩
  point sample := Sigma.ext rfl (heq_of_eq (congrArg (fun map => map.apply sample) named))

theorem codePointed_cube {degree : Nat} (sample : (Binder.codes shifted).pointed.total.At degree) :
    (((codePointed change named).values.value.apply sample).2) = sample.2 := rfl

/-- The code chart uses the same based map as the native binder
    reindexing, with only the actual target code name transported. -/
theorem codePointed_native :
    codePointed change named =
      (congrArg Binder.codes named.symm ▸ SignatureBasedSourceReindex.pointed change (Binder.codes first)) := by
  subst shifted
  rfl

end Point

section Comparison

variable (change : Map Δ Γ)
  (host targetHost : Host.{u})
  (point endpoint : Term Γ russellUniverse.{u}) (nextPoint nextEndpoint : Term Δ russellUniverse.{u})
  (motive : MotiveJudgement (.codes point.name)) (body : Expr motive.code) (method : Expr motive.method)
  (nextMotive : MotiveJudgement (.codes nextPoint.name))
  (nextBody : Expr nextMotive.code) (nextMethod : Expr nextMotive.method)
  {written : CodeIdentity Γ} {shifted : CodeIdentity Δ}
  (proof : LargePathAt written) (nextProof : LargePathAt shifted)
  {result : KernelResult motive} {nextResult : KernelResult nextMotive}
  (checked : kernelCheck host (.code point) rfl motive body method (.code endpoint) (.codePath written proof) = some result)
  (nextChecked : kernelCheck targetHost (.code nextPoint) rfl nextMotive nextBody nextMethod
    (.code nextEndpoint) (.codePath shifted nextProof) = some nextResult)
  (lines : SignatureLexical.largeLine shifted nextProof = (SignatureLexical.largeLine written proof).substitute change)

include checked nextChecked lines in
/-- The simultaneous arguments of two actual code eliminations
    commute with a pointed comparison that preserves universe cubes. -/
theorem kernel_code_arguments_along
    (pointMap : PointedMap (Binder.codes nextPoint.name).pointed (Binder.codes point.name).pointed change)
    (cubes : ∀ {degree : Nat} (sample : (Binder.codes nextPoint.name).pointed.total.At degree),
      (pointMap.values.value.apply sample).2 = sample.2) :
    nextResult.arguments.identity.thenMap pointMap.basedMap = change.thenMap result.arguments.identity := by
  obtain ⟨_, _, _, _, _, before⟩ := kernel_code_reads host point endpoint motive body method proof checked
  obtain ⟨_, _, _, _, _, after⟩ :=
    kernel_code_reads targetHost nextPoint nextEndpoint nextMotive nextBody nextMethod nextProof nextChecked
  apply Map.equal_of_apply_eq
  intro degree sample
  let localPath := nextResult.arguments.identity.apply sample
  let moved := pointMap.basedMap.apply localPath
  let prior := result.arguments.identity.apply (change.apply sample)
  have parameter : moved.parameter = prior.parameter :=
    (congrArg change.apply (nextResult.arguments.parameter_at sample)).trans
      (result.arguments.parameter_at (change.apply sample)).symm
  apply PointedFamily.Based.equal parameter
  apply Sigma.ext
  · exact moved.along.trans ((congrArg (fun p => Γ.restrict p CubeSub.weaken) parameter).trans prior.along.symm)
  · apply heq_of_eq
    exact (cubes localPath.path).trans ((after sample).trans
      ((congrArg (fun line : NamedLine Δ russellUniverse.{u} => line.value sample) lines).trans
        (before (change.apply sample)).symm))

include checked nextChecked in
/-- The upper endpoint selected by the native conversion is exactly
    the separately checked target endpoint at the changed parameters. -/
theorem kernel_code_endpoint_along
    (pointMap : PointedMap (Binder.codes nextPoint.name).pointed (Binder.codes point.name).pointed change)
    (cubes : ∀ {degree : Nat} (sample : (Binder.codes nextPoint.name).pointed.total.At degree),
      (pointMap.values.value.apply sample).2 = sample.2)
    (endName : nextEndpoint.name = change.thenMap endpoint.name) :
    nextResult.arguments.endpoint.thenMap pointMap.values.value = change.thenMap result.arguments.endpoint := by
  obtain ⟨_, _, _, _, oldEnd, _⟩ := kernel_code_reads host point endpoint motive body method proof checked
  obtain ⟨_, _, _, _, newEnd, _⟩ :=
    kernel_code_reads targetHost nextPoint nextEndpoint nextMotive nextBody nextMethod nextProof nextChecked
  rw [oldEnd, newEnd]
  apply Map.equal_of_apply_eq
  intro degree sample
  let input := (⟨nextPoint.name, nextEndpoint.name⟩ : CodeIdentity Δ).endpoint.apply sample
  apply Sigma.ext (pointMap.values.over input)
  exact heq_of_eq ((cubes input).trans (congrArg (fun map => map.apply sample) endName))

include checked lines in
/-- The existing successful endpoint conversions give literal
    equalities at the checked target points. A target host accepting
    reflexive conversions therefore runs the actual target kernel. -/
theorem kernel_code_recheck
    (startName : nextPoint.name = change.thenMap point.name)
    (endName : nextEndpoint.name = change.thenMap endpoint.name)
    (reflexiveStart : targetHost.converts nextPoint.name nextPoint.name)
    (reflexiveEnd : targetHost.converts nextEndpoint.name nextEndpoint.name) :
    ∃ kernel : KernelResult nextMotive,
      kernelCheck targetHost (.code nextPoint) rfl nextMotive nextBody nextMethod (.code nextEndpoint) (.codePath shifted nextProof) =
        some kernel ∧
      kernel.arguments.identity.thenMap (codePointed change startName).basedMap = change.thenMap result.arguments.identity := by
  obtain ⟨low, high, _, _, _, _⟩ := kernel_code_reads host point endpoint motive body method proof checked
  have newLower : shifted.first = change.thenMap written.first :=
    congrArg (fun line : NamedLine Δ russellUniverse.{u} => line.endpoint false) lines
  have newUpper : shifted.next = change.thenMap written.next :=
    congrArg (fun line : NamedLine Δ russellUniverse.{u} => line.endpoint true) lines
  have lower : shifted.first = nextPoint.name :=
    newLower.trans ((congrArg change.thenMap low.equal).trans startName.symm)
  have upper : shifted.next = nextEndpoint.name :=
    newUpper.trans ((congrArg change.thenMap high.equal).trans endName.symm)
  obtain ⟨kernel, found⟩ := kernel_code_success targetHost nextPoint nextEndpoint nextMotive nextBody nextMethod nextProof
    (lower.symm ▸ reflexiveStart) (upper.symm ▸ reflexiveEnd)
  exact ⟨kernel, found, kernel_code_arguments_along change host targetHost point endpoint nextPoint nextEndpoint
    motive body method nextMotive nextBody nextMethod proof nextProof checked found lines
    (codePointed change startName) (codePointed_cube change startName)⟩

end Comparison

end

end NatCubical.Glue.Sections.SignatureFormedCodeArgumentsReplay

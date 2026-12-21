import CubicalSignatureFormedIdentityReplay
import CubicalSignatureMemberIdentityProofSubstitution
import CubicalSignatureNativeOccurrenceChecks

namespace NatCubical.Glue.Sections.SignatureFormedMemberArgumentsReplay

open BasedIdentity (PointedMap PointedFamily)
open SignatureIdentityCompiler (Context Binder MemberIdentity Arguments Expr MotiveJudgement)
open SignatureSurface
open SignatureLexicalChartReindex (MemberChart)
open SignatureBasedSourceReindex (binderOf pointed universeRead kernel_output kernelMember kernel_member_chart kernel_code_along
  kernel_coordinates_along)
open SignatureBasedJReplay (KernelResult kernelCheck kernel_member_arguments)
open SignatureNativeOccurrenceChecks (kernel_accepts_iff member_conversions)
open SignatureFormedValueReplay (CoreChart)
open SignatureFormedIdentityReplay (memberMeaning_along memberMeaning_code_along)
open SignatureLexicalRecheckAssembly (PointChart)
open SignatureMemberConversionReplay (ConversionReplay member_replays)

universe u

noncomputable section

variable {Γ Δ : Context.{u}} (change : Map Δ Γ)

/-- The based context induced by the old lower endpoint is exactly
the one carried by the substituted two-ended identity. -/
def based (old : MemberIdentity Γ) (next : MemberIdentity Δ) (same : old.substitute change = next) :
    PointedMap next.binder.pointed old.binder.pointed change :=
  same ▸ pointed change old.binder

theorem ambient_projection (old : MemberIdentity Γ) (next : MemberIdentity Δ) (same : old.substitute change = next) :
    (based change old next same).values = old.namedAmbientProjection change next same := by
  cases same
  rfl

/-- This is the simultaneous substitution populated by the selected
small proof. Its proof coordinate is the actual decoded full cube. -/
def arguments {X : Context.{u}} (identity : MemberIdentity X) (proof : MemberAt identity.code) : Arguments identity.binder :=
  let decoded := cast (congrArg SectionAt identity.code_decodes) proof
  identity.arguments decoded.term.name decoded.atParameter

theorem proof_projects (old : MemberIdentity Γ) (next : MemberIdentity Δ) (same : old.substitute change = next)
    (first : MemberAt old.code) (shifted : MemberAt next.code) (chart : MemberChart change first shifted) :
    shifted.term.name.thenMap (old.namedProofProjection change next same).value = change.thenMap first.term.name := by
  apply Map.equal_of_apply_eq
  intro degree entry
  let projection := old.namedProofProjection change next same
  let selected := shifted.term.name.apply entry
  apply (Russell.decoded.reindexLift old.code).ext
  · exact (projection.over selected).trans
      ((congrArg change.apply (shifted.atParameter entry)).trans (first.atParameter (change.apply entry)).symm)
  · exact (congrArg (fun name => name.apply selected) (old.named_proof_projection_read change next same)).trans
      (congrArg (fun name => name.apply entry) chart.observed)

/-- The converted target proof determines the exact pullback of the
old simultaneous argument, including its whole native path. -/
theorem arguments_along (old : MemberIdentity Γ) (next : MemberIdentity Δ) (same : old.substitute change = next)
    (first : MemberAt old.code) (shifted : MemberAt next.code) (chart : MemberChart change first shifted) :
    (arguments next shifted).identity.thenMap (based change old next same).basedMap =
      change.thenMap (arguments old first).identity := by
  apply Map.equal_of_apply_eq
  intro degree entry
  apply PointedFamily.Based.equal ((congrArg change.apply ((arguments next shifted).parameter_at entry)).trans
    ((arguments old first).parameter_at (change.apply entry)).symm)
  change (based change old next same).values.value.apply
      (((cast (congrArg SectionAt next.code_decodes) shifted).term.name.thenMap
        (SmallDisplayedPaths.encodeMap next.ambient next.line)).apply entry).2.value =
    (((cast (congrArg SectionAt old.code_decodes) first).term.name.thenMap
      (SmallDisplayedPaths.encodeMap old.ambient old.line)).apply (change.apply entry)).2.value
  rw [← next.proof_decode_eq_member shifted, ← old.proof_decode_eq_member first, ambient_projection]
  have cubes := old.named_proof_projection_cube change next same (shifted.term.name.apply entry)
  have named := congrArg (fun name => name.apply entry) (proof_projects change old next same first shifted chart)
  exact cubes.symm.trans (congrArg (fun value => (old.proofDecode.apply value).2.value) named)

theorem member_binder {type : Map Γ russellUniverse.{u}} {nextType : Map Δ russellUniverse.{u}}
    {first : MemberAt type} {shifted : MemberAt nextType} (chart : MemberChart change first shifted) :
    binderOf change (Binder.members type first.term.name first.atParameter) =
      Binder.members nextType shifted.term.name shifted.atParameter :=
  (Option.some.inj ((show PointChart change (.member type first) (.member nextType shifted) from .member chart).binder_exact rfl)).symm

/-- The canonical pointed comparison depends on the checked lower endpoint alone. -/
def pointMap {type : Map Γ russellUniverse.{u}} {nextType : Map Δ russellUniverse.{u}}
    {first : MemberAt type} {shifted : MemberAt nextType} (chart : MemberChart change first shifted) :
    PointedMap (Binder.members nextType shifted.term.name shifted.atParameter).pointed
      (Binder.members type first.term.name first.atParameter).pointed change :=
  member_binder change chart ▸ pointed change (Binder.members type first.term.name first.atParameter)

theorem based_eq_pointMap {type : Map Γ russellUniverse.{u}} {nextType : Map Δ russellUniverse.{u}}
    {first endpoint : MemberAt type} {shifted accepted : MemberAt nextType}
    (starts : MemberChart change first shifted) (ends : MemberChart change endpoint accepted) :
    based change (Binding.memberMeaning first endpoint) (Binding.memberMeaning shifted accepted) (memberMeaning_along starts ends) =
      pointMap change starts := by
  unfold based pointMap
  have cast_map (old : MemberIdentity Γ) (next : MemberIdentity Δ) (same : old.substitute change = next) :
      (same ▸ pointed change old.binder : PointedMap next.binder.pointed old.binder.pointed change) =
        ((congrArg MemberIdentity.binder same) ▸ pointed change old.binder : PointedMap next.binder.pointed old.binder.pointed change) := by
    cases same
    rfl
  rw [cast_map]
  rfl

/-- A checked small J kernel gives the two actual target conversions
and the entire argument substitution selected by the new native reader. -/
theorem kernel_member_recheck (source target : Host.{u}) (converts : ConversionReplay source target)
    {type : Map Γ russellUniverse.{u}} {nextType : Map Δ russellUniverse.{u}}
    {first : MemberAt type} {shifted : MemberAt nextType} (starts : MemberChart change first shifted)
    {endCode proofCode : Map Γ russellUniverse.{u}} {newEndCode newProofCode : Map Δ russellUniverse.{u}}
    {endpoint : MemberAt endCode} {newEndpoint : MemberAt newEndCode}
    {proof : MemberAt proofCode} {newProof : MemberAt newProofCode}
    (ends : MemberChart change endpoint newEndpoint) (proofs : MemberChart change proof newProof)
    {old : MotiveJudgement (Binder.members type first.term.name first.atParameter)}
    {next : MotiveJudgement (Binder.members nextType shifted.term.name shifted.atParameter)}
    (body : Expr old.code) (method : Expr old.method) (newBody : Expr next.code) (newMethod : Expr next.method)
    {kernel : KernelResult old}
    (found : kernelCheck source (.member type first) rfl old body method (.member endCode endpoint) (.member proofCode proof) = some kernel) :
    ∃ checked : KernelResult next,
      kernelCheck target (.member nextType shifted) rfl next newBody newMethod (.member newEndCode newEndpoint)
        (.member newProofCode newProof) = some checked ∧
      checked.arguments.identity.thenMap (pointMap change starts).basedMap = change.thenMap kernel.arguments.identity := by
  have accepted := (kernel_accepts_iff source (.member type first) rfl old body method (.member endCode endpoint)
    (.member proofCode proof)).mp (by rw [found]; rfl)
  obtain ⟨admitted, proofAdmitted⟩ := accepted
  let selected : MemberAt type := source.sound admitted ▸ endpoint
  have selectedRead : source.member endpoint = some selected := (source.member_eq_some _ _).mpr ⟨admitted, rfl⟩
  obtain ⟨selectedProof, selectedProofRead⟩ := (source.member_exists (expected := (Binding.memberMeaning first selected).code) proof).mpr proofAdmitted
  obtain ⟨nextEndpoint, nextEndpointRead, endpointChart⟩ := member_replays source target converts change ends starts.code_exact selectedRead
  obtain ⟨nextProof, nextProofRead, proofChart⟩ := member_replays source target converts change proofs
    (memberMeaning_code_along starts endpointChart) selectedProofRead
  have permitted := member_conversions nextEndpoint nextProof target newEndpoint newProof nextEndpointRead nextProofRead
  obtain ⟨checked, checkedRead⟩ := Option.isSome_iff_exists.mp
    ((kernel_accepts_iff target (.member nextType shifted) rfl next newBody newMethod (.member newEndCode newEndpoint)
      (.member newProofCode newProof)).mpr permitted)
  refine ⟨checked, checkedRead, ?_⟩
  rw [kernel_member_arguments source first old body method endpoint proof selected selectedRead selectedProof selectedProofRead found,
    kernel_member_arguments target shifted next newBody newMethod newEndpoint newProof nextEndpoint nextEndpointRead nextProof nextProofRead checkedRead]
  rw [← based_eq_pointMap change starts endpointChart]
  exact arguments_along change _ _ (memberMeaning_along starts endpointChart) selectedProof nextProof proofChart

omit change in
/-- A commuting argument square compares the actual native outputs
of the two checked J kernels, independently of their derivation syntax. -/
theorem output_chart {change : Map Δ Γ} {oldBinder : Binder Γ}
    {newBinder : Binder Δ} (base : PointedMap newBinder.pointed oldBinder.pointed change)
    {old : MotiveJudgement oldBinder} {next : MotiveJudgement newBinder}
    (codes : base.basedMap.thenMap old.code = next.code)
    (methods : next.method.thenMap (universeRead next.code) = (change.thenMap old.method).thenMap (universeRead old.code))
    (first : KernelResult old) (shifted : KernelResult next)
    (args : shifted.arguments.identity.thenMap base.basedMap = change.thenMap first.arguments.identity) :
    CoreChart change first.output shifted.output := by
  rw [kernel_output first, kernel_output shifted]
  apply CoreChart.member
  refine ⟨kernel_code_along base old next codes first shifted args, ?_⟩
  change (kernelMember shifted).term.name.thenMap (universeRead _) = change.thenMap ((kernelMember first).term.name.thenMap (universeRead _))
  rw [kernel_member_chart first, kernel_member_chart shifted]
  exact kernel_coordinates_along base old next codes methods first shifted args

end

end NatCubical.Glue.Sections.SignatureFormedMemberArgumentsReplay

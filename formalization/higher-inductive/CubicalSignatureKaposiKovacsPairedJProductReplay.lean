import CubicalSignatureKaposiKovacsPairedProductFormation

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsPairedJProductReplay

open SignatureIdentityCompiler (Context Binder)
open SignatureSurface (Synthesized)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsExternalParameterReplay (ScopeChange)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsComputedProductReplay (ProductAlong)
open SignatureKaposiKovacsPairedProductFormation (FormationReplay OperandReads formation_rechecks)
open SignatureKaposiKovacsPairedProductTails (TailChart Related Replays applyTokens spine_rechecks)
open SignatureKaposiKovacsRecursiveTermReplay (ApplicationReads code_rechecks rechecks)
open SignatureKaposiKovacsRecursiveBasedReplay (ValueReplay)
open SignatureKaposiKovacsMemberIdentityReplay (checkedMember_rechecks)
open SignatureKaposiKovacsRawRenaming (term)
open SignatureKaposiKovacsScopedVariableReplay (Renaming)
open SignatureBasedSourceReindex (binderOf pointed)
open SignatureFormedValueReplay (CoreChart)
open SignatureFormedMotiveReplay (motive_replays)
open SignatureFormedJKernelReplay (kernel_recheck)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureLexicalRecheckAssembly (ReadAgrees)

universe u

noncomputable section

variable {old next : Scope.{u}}

section Based

variable {source target : Host.{u}} (change : ScopeChange old next)

/-- Replay the selected native motive and method, carrying the actual
    product tail returned by the original reader. The kernel's exact
    argument square is the new historical substitution comparison. -/
theorem basedProvenance_rechecks (converts : ConversionReplay source.identity target.identity)
    {start : Synthesized old.total} {movedStart : Synthesized next.total}
    (starts : CoreChart change.rename.change start movedStart)
    (products : (binder : Binder old.total) → Option (Host.ProductReading binder.scope))
    (movedProducts : (binder : Binder next.total) → Option (Host.ProductReading binder.scope))
    (formed : ∀ binder : Binder old.total,
      ReadAgrees (fun first shifted =>
        ∃ chart : ProductAlong (pointed change.rename.change binder).basedMap first.product shifted.product,
          TailChart chart first.tail shifted.tail)
        (products binder) (movedProducts (binderOf change.rename.change binder)))
    {method endpoint proof : Option (Synthesized old.total)} {movedMethod movedEnd movedProof : Option (Synthesized next.total)}
    (methods : ReadAgrees (CoreChart change.rename.change) method movedMethod)
    (ends : ReadAgrees (CoreChart change.rename.change) endpoint movedEnd)
    (proofs : ReadAgrees (CoreChart change.rename.change) proof movedProof) :
    ReadAgrees (Related change.rename.change)
      (source.readJProductWith old start products method endpoint proof)
      (target.readJProductWith next movedStart movedProducts movedMethod movedEnd movedProof) := by
  intro result recovered
  unfold Host.readJProductWith at recovered
  obtain ⟨bound, _, recovered⟩ := Option.bind_eq_some_iff.mp recovered
  obtain ⟨prior, priorAt, recovered⟩ := Option.bind_eq_some_iff.mp recovered
  obtain ⟨branch, branchAt, recovered⟩ := Option.bind_eq_some_iff.mp recovered
  obtain ⟨⟨data, body, checkedMethod⟩, prepared, recovered⟩ := Option.bind_eq_some_iff.mp recovered
  obtain ⟨finish, finishAt, recovered⟩ := Option.bind_eq_some_iff.mp recovered
  obtain ⟨path, pathAt, recovered⟩ := Option.bind_eq_some_iff.mp recovered
  obtain ⟨selected, selectedAt, accepted⟩ := Option.bind_eq_some_iff.mp recovered
  cases Option.some.inj accepted
  let base := pointed change.rename.change bound.val
  have binds := (starts.point_chart bound.property).binder_exact bound.property
  obtain ⟨later, laterAt, charts, tails⟩ := formed bound.val prior priorAt
  obtain ⟨_, newBranch, branchChart⟩ := methods branch branchAt
  obtain ⟨_, newFinish, finishChart⟩ := ends finish finishAt
  obtain ⟨_, newPath, pathChart⟩ := proofs path pathAt
  have motive : CoreChart base.basedMap (.code prior.product.form) (.code later.product.form) := .code charts.code
  obtain ⟨⟨data', body', method'⟩, prepared', _, _⟩ :=
    motive_replays source.identity target.identity converts base motive branchChart prepared
  obtain ⟨selected', selectedAt', arguments⟩ := kernel_recheck source.identity target.identity converts
    change.rename.change starts finishChart pathChart bound.property binds data body checkedMethod data' body' method' selectedAt
  exact ⟨_, Host.readJProductWith_replays target next binds movedProducts later laterAt
    _ _ _ newBranch newFinish newPath prepared' selectedAt', ⟨⟨base.basedMap, charts, arguments⟩, tails⟩⟩

end Based

section Written

variable (source target : Host.{u}) (change : ScopeChange old next)

/-- Check the product motive in the scope opened at the actual
    endpoint and proof binders. -/
abbrev MotiveFormationReplay (written moved : RawTerm) : Prop :=
  ∀ binder : Binder old.total, FormationReplay source target (change.underMotive binder) written moved

/-- Replay the full product provenance of the actual code eliminator. -/
theorem codeJ_rechecks (converts : ConversionReplay source.identity target.identity)
    {start motive method endpoint proof movedStart movedMotive movedMethod movedEnd movedProof : RawTerm}
    (starts : ValueReplay source target change start movedStart)
    (products : MotiveFormationReplay source target change motive movedMotive)
    (methods : ValueReplay source target change method movedMethod)
    (ends : ValueReplay source target change endpoint movedEnd)
    (proofs : ValueReplay source target change proof movedProof) :
    Replays source target change (.codeJ start motive method endpoint proof)
      (.codeJ movedStart movedMotive movedMethod movedEnd movedProof) := by
  intro result accepted
  rw [RawTerm.readComputedProductProvenance] at accepted ⊢
  obtain ⟨starting, startingAt, rest⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨_, startAt, name⟩ := starts.code starting startingAt
  obtain ⟨selected, read, chart⟩ := basedProvenance_rechecks change converts (.code name)
    (fun binder => RawTerm.readProductFormation source (old.underMotive binder) motive)
    (fun binder => RawTerm.readProductFormation target (next.underMotive binder) movedMotive)
    products methods.core ends.core proofs.core result rest
  exact ⟨selected, Option.bind_eq_some_iff.mpr ⟨_, startAt, read⟩, chart⟩

/-- Replay the full product provenance of member elimination from the
    actual converted starting member. -/
theorem memberJ_rechecks (converts : ConversionReplay source.identity target.identity)
    {code point motive method endpoint proof movedCode movedPoint movedMotive movedMethod movedEnd movedProof : RawTerm}
    (types : ValueReplay source target change code movedCode)
    (starts : ValueReplay source target change point movedPoint)
    (products : MotiveFormationReplay source target change motive movedMotive)
    (methods : ValueReplay source target change method movedMethod)
    (ends : ValueReplay source target change endpoint movedEnd)
    (proofs : ValueReplay source target change proof movedProof) :
    Replays source target change (.memberJ code point motive method endpoint proof)
      (.memberJ movedCode movedPoint movedMotive movedMethod movedEnd movedProof) := by
  intro result accepted
  rw [RawTerm.readComputedProductProvenance] at accepted ⊢
  obtain ⟨starting, startingAt, rest⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨center, centerAt, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, startAt, name⟩ := types.code starting startingAt
  obtain ⟨_, memberAt, members⟩ := checkedMember_rechecks source target change.rename.change converts starts.core name centerAt
  obtain ⟨selected, read, chart⟩ := basedProvenance_rechecks change converts (.member members)
    (fun binder => RawTerm.readProductFormation source (old.underMotive binder) motive)
    (fun binder => RawTerm.readProductFormation target (next.underMotive binder) movedMotive)
    products methods.core ends.core proofs.core result rest
  exact ⟨selected, Option.bind_eq_some_iff.mpr ⟨_, startAt, Option.bind_eq_some_iff.mpr ⟨_, memberAt, read⟩⟩, chart⟩

end Written

section Structural

variable {source target : Host.{u}} {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
  (kernel : Kernel source target Admits) (converts : ConversionReplay source.identity target.identity)
  (applications : ApplicationReads source target Admits) (operands : OperandReads source target Admits)
  (change : ScopeChange old next) (admitted : Admits change.base)

include kernel converts applications operands admitted

/-- The structural formation theorem applies below the exact endpoint
    and proof binders chosen by native elimination. -/
theorem motive_formation (written : RawTerm) :
    MotiveFormationReplay source target change written (term (Renaming.underIndex change.rename.index) written) :=
  fun binder =>
    formation_rechecks kernel (code_rechecks converts kernel applications) operands written
      (change.underMotive binder) admitted

theorem renamed_codeJ (start motive method endpoint proof : RawTerm) :
    Replays source target change (.codeJ start motive method endpoint proof)
      (term change.rename.index (.codeJ start motive method endpoint proof)) :=
  codeJ_rechecks source target change converts
    (rechecks converts kernel applications start change admitted)
    (motive_formation kernel converts applications operands change admitted motive)
    (rechecks converts kernel applications method change admitted)
    (rechecks converts kernel applications endpoint change admitted)
    (rechecks converts kernel applications proof change admitted)

theorem renamed_memberJ (code point motive method endpoint proof : RawTerm) :
    Replays source target change (.memberJ code point motive method endpoint proof)
      (term change.rename.index (.memberJ code point motive method endpoint proof)) :=
  memberJ_rechecks source target change converts
    (rechecks converts kernel applications code change admitted)
    (rechecks converts kernel applications point change admitted)
    (motive_formation kernel converts applications operands change admitted motive)
    (rechecks converts kernel applications method change admitted)
    (rechecks converts kernel applications endpoint change admitted)
    (rechecks converts kernel applications proof change admitted)

/-- Compose the checked code-J motive with any finite sequence of
    actual successful external small applications. -/
theorem codeJ_spine (tokens : List Nat) (start motive method endpoint proof : RawTerm) :
    Replays source target change (applyTokens (.codeJ start motive method endpoint proof) tokens)
      (term change.rename.index (applyTokens (.codeJ start motive method endpoint proof) tokens)) :=
  spine_rechecks kernel change admitted converts applications tokens _
    (renamed_codeJ kernel converts applications operands change admitted start motive method endpoint proof)

/-- The same finite iteration keeps the actual converted member start
    and every surviving historical tail of the selected motive. -/
theorem memberJ_spine (tokens : List Nat) (code point motive method endpoint proof : RawTerm) :
    Replays source target change (applyTokens (.memberJ code point motive method endpoint proof) tokens)
      (term change.rename.index (applyTokens (.memberJ code point motive method endpoint proof) tokens)) :=
  spine_rechecks kernel change admitted converts applications tokens _
    (renamed_memberJ kernel converts applications operands change admitted code point motive method endpoint proof)

end Structural

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsPairedJProductReplay

import CubicalSignatureKaposiKovacsNativeHistoricalSmallReplay
import CubicalSignatureKaposiKovacsRecursiveBasedReplay

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsComputedProductReplay

open SignatureIdentityCompiler (Context Binder)
open SignatureExternalProducts (Product Argument)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsSyntax.ExternalTheory (pullArgument)
open SignatureKaposiKovacsExternalParameterReplay (ScopeChange)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsNativeHistoricalSmallReplay (SameProduct ComputedHeads ComputedRead)
open SignatureLexicalRecheckAssembly (ReadAgrees)
open SignatureSurface (Term MemberAt Synthesized)
open SignatureLexicalTypeClosure (Value)
open SignatureBasedSourceReindex (binderOf pointed)
open SignatureFormedValueReplay (CoreChart)
open SignatureFormedMotiveReplay (motive_replays)
open SignatureFormedJKernelReplay (kernel_recheck)
open SignatureMemberConversionReplay (ConversionReplay)
open SignatureKaposiKovacsRecursiveBasedReplay (ValueReplay)
open SignatureKaposiKovacsMemberIdentityReplay (checkedMember_rechecks)

universe u

noncomputable section

variable {Γ Δ Θ Λ : Context.{u}}

/-- The actual checked domain pullback and name of the opened body of
    a small external product. This retains its original typed body
    without comparing the two written expressions. -/
structure ProductAlong (change : Map Δ Γ) (first : Product Γ) (next : Product Δ) : Prop where
  domain : first.domain.reindex change = next.domain
  body : next.body.name =
    (first.domain.family.realizedMap change (congrArg Fibrant.family domain)).value.thenMap first.body.name

namespace ProductAlong

def opening {change : Map Δ Γ} {first : Product Γ} {next : Product Δ} (chart : ProductAlong change first next) :
    FamilyMap next.domain.family.projection first.domain.family.projection change :=
  first.domain.family.realizedMap change (congrArg Fibrant.family chart.domain)

theorem code {change : Map Δ Γ} {first : Product Γ} {next : Product Δ} (chart : ProductAlong change first next) :
    next.form.name = change.thenMap first.form.name := by
  rcases next with ⟨nextDomain, nextBody⟩
  have same : first.domain.reindex change = nextDomain := chart.domain
  subst nextDomain
  exact (congrArg (fun name => SmallDisplayedProducts.code (first.domain.reindex change)
    (Russell.decodeFibrant name)) chart.body).trans (first.form_reindex change)

end ProductAlong

section Substitutions

variable {change : Map Δ Γ} {first : Product Γ} {next : Product Δ}
  (chart : ProductAlong change first next) (prior : Map Θ Γ) (later : Map Λ Δ)
  (move : Map Λ Θ) (square : later.thenMap change = move.thenMap prior)

include chart square in
theorem current_domain :
    (first.domain.reindex prior).reindex move = next.domain.reindex later := by
  exact (first.domain.reindex_compose prior move).trans
    ((congrArg first.domain.reindex square.symm).trans
      ((first.domain.reindex_compose change later).symm.trans
        (congrArg (fun domain => domain.reindex later) chart.domain)))

abbrev currentOpening : FamilyMap (next.domain.reindex later).family.projection (first.domain.reindex prior).family.projection move :=
  (first.domain.reindex prior).family.realizedMap move
    (congrArg Fibrant.family (current_domain chart prior later move square))

theorem current_opening_square :
    (next.domain.family.reindexFamilyMap later).value.thenMap chart.opening.value =
      (currentOpening chart prior later move square).value.thenMap (first.domain.family.reindexFamilyMap prior).value := by
  apply Map.equal_of_apply_eq
  intro d point
  let left := (next.domain.family.reindexFamilyMap later).thenFamily chart.opening
  let right := (currentOpening chart prior later move square).thenFamily (first.domain.family.reindexFamilyMap prior)
  have root := (left.over point).trans ((congrArg (fun map => map.apply point.1) square).trans (right.over point).symm)
  exact Sigma.ext root
    ((first.domain.family.realizedMap_value change (congrArg Fibrant.family chart.domain) _).trans
      (((first.domain.reindex prior).family.realizedMap_value move
        (congrArg Fibrant.family (current_domain chart prior later move square)) point).symm))

private theorem body_heq {domain shifted : Fibrant.{u+1,u} Λ} (same : domain = shifted)
    (before : Map domain.family.total russellUniverse.{u}) (after : Map shifted.family.total russellUniverse.{u})
    (names : (show Map shifted.family.total russellUniverse.{u} from same ▸ before) = after) : HEq before after := by
  cases same
  exact heq_of_eq names

private theorem reindex_body_retag (domain : Fibrant.{u+1,u} Θ) (move : Map Λ Θ)
    {shifted : Fibrant.{u+1,u} Λ} (same : domain.reindex move = shifted)
    (body : Map domain.family.total russellUniverse.{u}) :
    (show Map shifted.family.total russellUniverse.{u} from same ▸ (domain.family.reindexFamilyMap move).value.thenMap body) =
      (domain.family.realizedMap move (congrArg Fibrant.family same)).value.thenMap body := by
  cases same
  rfl

include chart square in
theorem pulled_products :
    SameProduct ((first.reindex prior).reindex move) (next.reindex later) := by
  let same := current_domain chart prior later move square
  refine ⟨same, body_heq same _ _ ?_⟩
  have canonical :
      (show Map (next.domain.reindex later).family.total russellUniverse.{u} from
        same ▸ ((first.reindex prior).reindex move).body.name) =
      (currentOpening chart prior later move square).value.thenMap (first.reindex prior).body.name := by
    exact reindex_body_retag (first.domain.reindex prior) move same (first.reindex prior).body.name
  rw [canonical]
  change ((currentOpening chart prior later move square).value.thenMap (first.domain.family.reindexFamilyMap prior).value).thenMap
    first.body.name = (next.domain.family.reindexFamilyMap later).value.thenMap next.body.name
  rw [← current_opening_square chart prior later move square, chart.body]
  rfl

end Substitutions

variable {old next : Scope.{u}}

/-- The retained head keeps both its historical product chart and the
    actual square of its native substitutions. -/
structure HeadAlong (change : Map next.total old.total)
    (first : Host.ComputedProductHead old) (shifted : Host.ComputedProductHead next) where
  historical : Map shifted.origin first.origin
  product : ProductAlong historical first.product shifted.product
  substitution : shifted.substitution.thenMap historical = change.thenMap first.substitution

theorem HeadAlong.normalized {change : Map next.total old.total} {first : Host.ComputedProductHead old}
    {shifted : Host.ComputedProductHead next} (compared : HeadAlong change first shifted) :
    SameProduct ((first.product.reindex first.substitution).reindex change)
      (shifted.product.reindex shifted.substitution) :=
  pulled_products compared.product first.substitution shifted.substitution change compared.substitution

section Formation

variable {source target : Host.{u}} {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
variable (kernel : Kernel source target Admits) (change : ScopeChange old next) (admitted : Admits change.base)

include kernel admitted in
/-- Reconstruct the actual retained product at a written external
    formation from its selected domain and proper child's code read. -/
theorem formation_rechecks {body movedBody : RawTerm} {token : Nat}
    (bodies : ∀ {domain : Fibrant.{u+1,u} old.base}, source.external.type old.base token = some domain →
      ReadAgrees (fun first shifted : Term _ russellUniverse.{u} =>
        shifted.name = (change.underExternal domain).rename.change.thenMap first.name)
        (RawTerm.code source (old.underExternal domain) body)
        (RawTerm.code target (next.underExternal (change.nextExternal domain)) movedBody)) :
    ReadAgrees (fun first shifted : Host.ProductReading _ => ProductAlong change.rename.change first.product shifted.product)
      (RawTerm.readProductFormation source old (.infinitaryProduct token body))
      (RawTerm.readProductFormation target next (.infinitaryProduct token movedBody)) := by
  intro formation found
  rw [RawTerm.readProductFormation] at found ⊢
  obtain ⟨domain, domainAt, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨before, beforeAt, rfl⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨after, afterAt, named⟩ := bodies domainAt before beforeAt
  refine ⟨_, Option.bind_eq_some_iff.mpr ⟨change.nextExternal domain, kernel.domains admitted domainAt,
    Option.map_eq_some_iff.mpr ⟨after, afterAt, rfl⟩⟩, ⟨change.domain_eq domain, named⟩⟩

end Formation

section Based

variable {source target : Host.{u}} (change : ScopeChange old next)

/-- Recover the actual product selected by a based eliminator from
    rechecked starts, opened product formation, and proper children.
    The kernel's argument square supplies the historical substitution. -/
theorem basedProvenance_rechecks (converts : ConversionReplay source.identity target.identity)
    {start : Synthesized old.total} {movedStart : Synthesized next.total}
    (starts : CoreChart change.rename.change start movedStart)
    (products : (binder : Binder old.total) → Option (Host.ProductReading binder.scope))
    (movedProducts : (binder : Binder next.total) → Option (Host.ProductReading binder.scope))
    (formed : ∀ binder : Binder old.total,
      ReadAgrees (fun first shifted => ProductAlong (pointed change.rename.change binder).basedMap first.product shifted.product)
        (products binder) (movedProducts (binderOf change.rename.change binder)))
    {method endpoint proof : Option (Synthesized old.total)} {movedMethod movedEnd movedProof : Option (Synthesized next.total)}
    (methods : ReadAgrees (CoreChart change.rename.change) method movedMethod)
    (ends : ReadAgrees (CoreChart change.rename.change) endpoint movedEnd)
    (proofs : ReadAgrees (CoreChart change.rename.change) proof movedProof) :
    ReadAgrees (fun first shifted => Nonempty (HeadAlong change.rename.change first.head shifted.head))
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
  obtain ⟨later, laterAt, charts⟩ := formed bound.val prior priorAt
  obtain ⟨_, newBranch, branchChart⟩ := methods branch branchAt
  obtain ⟨_, newFinish, finishChart⟩ := ends finish finishAt
  obtain ⟨_, newPath, pathChart⟩ := proofs path pathAt
  have motive : CoreChart base.basedMap (.code prior.product.form) (.code later.product.form) := .code charts.code
  obtain ⟨⟨data', body', method'⟩, prepared', _, _⟩ :=
    motive_replays source.identity target.identity converts base motive branchChart prepared
  obtain ⟨selected', selectedAt', arguments⟩ := kernel_recheck source.identity target.identity converts
    change.rename.change starts finishChart pathChart bound.property binds data body checkedMethod data' body' method' selectedAt
  exact ⟨_, Host.readJProductWith_replays target next binds movedProducts later laterAt
    _ _ _ newBranch newFinish newPath prepared' selectedAt', ⟨⟨base.basedMap, charts, arguments⟩⟩⟩

end Based

section Written

variable (source target : Host.{u}) (change : ScopeChange old next)

abbrev ProvenanceReplay (written moved : RawTerm) : Prop :=
  ReadAgrees (fun first shifted => Nonempty (HeadAlong change.rename.change first.head shifted.head))
    (RawTerm.readComputedProductProvenance source old written) (RawTerm.readComputedProductProvenance target next moved)

theorem ProvenanceReplay.computedHeads {written moved : RawTerm}
    (replay : ProvenanceReplay source target change written moved) :
    ComputedHeads source target change written moved := by
  intro token selected cut
  obtain ⟨original, accepted, same⟩ := Option.map_eq_some_iff.mp cut.recovered
  obtain ⟨recovered, found, ⟨along⟩⟩ := replay original accepted
  exact ⟨recovered.head, Option.map_eq_some_iff.mpr ⟨recovered, found, rfl⟩, same ▸ along.normalized⟩

abbrev MotiveFormationReplay (written moved : RawTerm) : Prop :=
  ∀ binder : Binder old.total,
    ReadAgrees (fun first shifted => ProductAlong (pointed change.rename.change binder).basedMap first.product shifted.product)
      (RawTerm.readProductFormation source (old.underMotive binder) written)
      (RawTerm.readProductFormation target (next.underMotive (binderOf change.rename.change binder)) moved)

/-- The written code eliminator transports its actual retained product
    head. No auxiliary target product lookup is supplied. -/
theorem codeJ_rechecks (converts : ConversionReplay source.identity target.identity)
    {start motive method endpoint proof movedStart movedMotive movedMethod movedEnd movedProof : RawTerm}
    (starts : ValueReplay source target change start movedStart)
    (products : MotiveFormationReplay source target change motive movedMotive)
    (methods : ValueReplay source target change method movedMethod)
    (ends : ValueReplay source target change endpoint movedEnd)
    (proofs : ValueReplay source target change proof movedProof) :
    ProvenanceReplay source target change (.codeJ start motive method endpoint proof)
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

/-- Start from the actual converted member chosen by the written
    member eliminator, then recover its transported motive product. -/
theorem memberJ_rechecks (converts : ConversionReplay source.identity target.identity)
    {code point motive method endpoint proof movedCode movedPoint movedMotive movedMethod movedEnd movedProof : RawTerm}
    (types : ValueReplay source target change code movedCode)
    (starts : ValueReplay source target change point movedPoint)
    (products : MotiveFormationReplay source target change motive movedMotive)
    (methods : ValueReplay source target change method movedMethod)
    (ends : ValueReplay source target change endpoint movedEnd)
    (proofs : ValueReplay source target change proof movedProof) :
    ProvenanceReplay source target change (.memberJ code point motive method endpoint proof)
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

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsComputedProductReplay

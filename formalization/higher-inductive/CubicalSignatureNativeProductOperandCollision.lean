import CubicalSignatureKaposiKovacsProductOperandCatalogue
import CubicalSignatureKaposiKovacsDisplayedComputedDoubleProductNativeExample

namespace NatCubical.Glue.Sections.SignatureNativeProductOperandCollision

open SignatureIdentityCompiler (Arguments)
open SignatureSurface (Term)
open SignatureSurface.Binding (motive_succeeds reflectReflexivity)
open SignatureExternalProducts (Product)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedComputedDoubleProductApplyExample
open SignatureKaposiKovacsDisplayedExternal (sourceDomain)
open SignatureKaposiKovacsComputedProductReplay (ProductAlong)
open SignatureKaposiKovacsNativeHistoricalSmallReplay (SameProduct)
open SignatureKaposiKovacsProductOperandCatalogue (Catalogue operandCode next_not_last)
open SignatureKaposiKovacsPairedProductTails (Related)
open SignatureLexicalTypeClosure (Value)
open SignatureBasedJReplay (kernelCheck kernel_reflexivity)

noncomputable section

/-- A lexical alias for the inner product before opening the motive and
    the outer external argument. Its code is checked at both readings. -/
def innerAlias : Product base :=
  ⟨naturals base, shiftTerm (naturals base).family.projection A⟩

def extended : Scope.{0} :=
  {scope with locals := scope.locals ++ [.core (.code innerAlias.form)]}

abbrev opened := extended.underMotive bind
abbrev externalOpened := opened.underExternal external
abbrev aliasSource : RawTerm := .variable 4
def aliasMotive : RawTerm := .infinitaryProduct 7 aliasSource
def aliasOperand : RawTerm := .codeJ (.variable 1) aliasMotive (.variable 0) (.variable 1) (.codeRefl (.variable 1))

private abbrev currentProjection := (sourceDomain opened external).family.projection
private abbrev toBase := currentProjection.thenMap bind.forget

def aliasCode : Term externalOpened.total russellUniverse.{0} :=
  shiftTerm currentProjection (shiftTerm bind.forget innerAlias.form)

def aliasProduct : Product opened.total := ⟨product.domain, aliasCode⟩

theorem alias_reads : RawTerm.code host externalOpened aliasSource = some aliasCode := rfl

private theorem inner_domain : innerAlias.domain.reindex toBase = innerProduct.domain :=
  (naturals_reindex toBase).trans (naturals_reindex nativeInnerSite.parameters).symm

private theorem inner_chart : ProductAlong toBase innerAlias innerProduct where
  domain := inner_domain
  body := by
    apply Map.equal_of_apply_eq
    intro d point
    let compare := innerAlias.domain.family.realizedMap toBase (congrArg Fibrant.family inner_domain)
    exact (congrArg A.name.apply (compare.over point)).symm

theorem alias_names : aliasProduct.form.name = product.form.name := by
  have compared : SameProduct aliasProduct product := ⟨rfl, heq_of_eq inner_chart.code.symm⟩
  exact compared.code

abbrev aliasFormation : Host.ProductReading opened.total := ⟨aliasProduct, .last⟩

theorem alias_formation : RawTerm.readProductFormation host opened aliasMotive = some aliasFormation := by
  rw [aliasMotive, RawTerm.readProductFormation_replays host opened
    (external := external) rfl alias_reads]
  rfl

private theorem complete_leaf :
    RawTerm.code host (externalOpened.underExternal innerExternal) (.variable 3) = some terminalLeaf := rfl

private theorem complete_inner :
    RawTerm.readProductFormation host externalOpened innerSource = some innerFormation :=
  RawTerm.readProductFormation_replays host externalOpened rfl complete_leaf

private theorem complete_body : RawTerm.code host externalOpened innerSource = some innerProduct.form := by
  have formed := (RawTerm.infinitary_product_iff host externalOpened 8 (.variable 3) _).mpr
    ⟨innerExternal, rfl, terminalLeaf, complete_leaf, rfl⟩
  exact Option.bind_eq_some_iff.mpr ⟨_, formed, rfl⟩

theorem complete_formation :
    RawTerm.readProductFormation host opened motiveSource = some outerFormation := by
  rw [motiveSource, RawTerm.readProductFormation_replays host opened
    (external := external) rfl complete_body, complete_inner]
  exact congrArg (fun tail => some (⟨product, tail⟩ : Host.ProductReading opened.total))
    (Host.ProductTail.ofBody_replays product innerFormation rfl)

private def written (motive : RawTerm) : RawTerm :=
  .codeJ (.variable 1) motive (.variable 0) (.variable 1) (.codeRefl (.variable 1))

private def atReflexivity (read : Host.ProductReading opened.total) : Host.ComputedProductProvenance extended :=
  ⟨⟨opened.total, read.product, bind.refl⟩, read.tail⟩

private theorem alias_motive_code : RawTerm.code host opened aliasMotive = some aliasProduct.form := rfl

private theorem complete_motive_code : RawTerm.code host opened motiveSource = some product.form := rfl

private theorem j_retains {motive : RawTerm} {read : Host.ProductReading opened.total}
    (formed : RawTerm.readProductFormation host opened motive = some read)
    (codeAt : RawTerm.code host opened motive = some read.product.form)
    (bodyName : read.product.form.name = product.form.name) :
    RawTerm.readComputedProductProvenance host extended (written motive) = some (atReflexivity read) ∧
      ∃ output, RawTerm.elaborate host extended (written motive) = some (.core output) := by
  have fits : SignatureSurface.Binding.MethodPremise host.identity bind read.product.form rawMethod :=
    congrArg bind.refl.thenMap bodyName.symm
  obtain ⟨⟨data, body, method⟩, prepared⟩ :=
    (motive_succeeds host.identity bind read.product.form rawMethod).mpr fits
  have someKernel := (SignatureNativeOccurrenceChecks.kernel_accepts_iff host.identity rawStart
    (rfl : SignatureSurface.Binding.fromPoint rawStart = some bind) data body method rawStart rawProof).mpr ⟨rfl, rfl⟩
  have computed := (Option.some_get someKernel).symm
  have proofAt : (RawTerm.elaborate host extended (.codeRefl (.variable 1))).bind Value.eraseCore = some rawProof := rfl
  have actual := host.readJProductWith_replays extended
    (rfl : SignatureSurface.Binding.fromPoint rawStart = some bind)
    (fun bound => RawTerm.readProductFormation host (extended.underMotive bound) motive)
    read formed _ _ _ rfl rfl proofAt prepared computed
  have reflexivity := kernel_reflexivity host.identity rawStart
    (rfl : SignatureSurface.Binding.fromPoint rawStart = some bind) data body method
    (show reflectReflexivity rawStart = some rawProof from rfl) computed
  have startAt : RawTerm.code host extended (.variable 1) = some A := rfl
  let call : SignatureKaposiKovacsDisplayedTermIdentity.JRead host extended rawStart motive
      (.variable 0) (.variable 1) (.codeRefl (.variable 1)) :=
    ⟨bind, rfl, ⟨read.product.form, codeAt, rawMethod, rfl, data, body, method, prepared⟩,
      rawStart, rfl, rawProof, proofAt, Option.get _ someKernel, computed⟩
  refine ⟨?_, ⟨call.result.output, SignatureKaposiKovacsDisplayedTermIdentity.codeJ_replay startAt call⟩⟩
  unfold written
  rw [RawTerm.readComputedProductProvenance]
  change (RawTerm.code host extended (.variable 1)).bind _ = _
  rw [startAt]
  erw [Option.bind_some]
  exact actual.trans (congrArg (fun arguments : Arguments bind =>
    some (⟨⟨opened.total, read.product, arguments.identity⟩, read.tail⟩ : Host.ComputedProductProvenance extended)) reflexivity)

def retaining : Host.ComputedProductProvenance extended := atReflexivity outerFormation
def stopping : Host.ComputedProductProvenance extended := atReflexivity aliasFormation

theorem retains : RawTerm.readComputedProductProvenance host extended functionSource = some retaining :=
  (j_retains complete_formation complete_motive_code rfl).1

theorem stops : RawTerm.readComputedProductProvenance host extended aliasOperand = some stopping :=
  (j_retains alias_formation alias_motive_code alias_names).1

theorem literal_accepts :
    ∃ output, RawTerm.elaborate host extended functionSource = some (.core output) :=
  (j_retains complete_formation complete_motive_code rfl).2

theorem alias_accepts :
    ∃ output, RawTerm.elaborate host extended aliasOperand = some (.core output) :=
  (j_retains alias_formation alias_motive_code alias_names).2

theorem same_code : operandCode retaining = operandCode stopping :=
  congrArg bind.refl.thenMap alias_names.symm

/-- Two actual accepted J operands hit the same exact native code, but
    only the literal nested product supplies the next cut's provenance. -/
theorem collision_has_no_tail_chart :
    ¬ Related (Map.identityMap extended.total) retaining stopping :=
  next_not_last rfl rfl

theorem alias_cannot_advance (token : Nat) (result : Value extended.total) :
    host.advanceProduct extended stopping token result = none := rfl

theorem no_catalogue_tracks_both (catalogue : Catalogue extended) :
    ¬ catalogue.Tracks host (fun raw => raw = functionSource ∨ raw = aliasOperand) := by
  intro tracks
  have first := tracks (.inl rfl) retains
  have second := tracks (.inr rfl) stops
  have equal := Catalogue.Registered.same catalogue first second same_code
  have tails := congrArg
    (fun entry : Host.ComputedProductProvenance extended => match entry.tail with
      | .last => false
      | .next .. | .transported .. => true) equal
  cases tails

open SignatureKaposiKovacsExternalParameterReplay (ScopeChange)
open SignatureKaposiKovacsComputedProductReplay (HeadAlong)
open SignatureKaposiKovacsPairedProductTails (TailChart)

def extensionChange : ScopeChange scope extended where
  base := Map.identityMap _
  rename := ⟨Map.identityMap _, id, fun {slot value} read => by
    rcases slot with _ | _ | slot
    · have same : Value.core rawMethod = value := Option.some.inj read
      subst value
      exact ⟨_, rfl, .core (.member ⟨rfl, rfl⟩)⟩
    · have same : Value.core rawStart = value := Option.some.inj read
      subst value
      exact ⟨_, rfl, .core (.code rfl)⟩
    · cases read⟩
  parameters := rfl

private theorem identityProduct {Γ : SignatureIdentityCompiler.Context.{u}} (entry : Product Γ) :
    ProductAlong (Map.identityMap Γ) entry entry where
  domain := entry.domain.reindex_identity
  body := by
    apply Map.equal_of_apply_eq
    intro d point
    let same : entry.domain.family.reindex (Map.identityMap Γ) = entry.domain.family :=
      entry.domain.family.reindex_identity
    let opening := entry.domain.family.realizedMap (Map.identityMap Γ) same
    exact (congrArg entry.body.name.apply (Sigma.ext (opening.over point)
      (entry.domain.family.realizedMap_value _ _ point))).symm

private theorem identityOpening {Γ : SignatureIdentityCompiler.Context.{u}} (entry : Product Γ) :
    (identityProduct entry).opening.value = Map.identityMap entry.domain.family.total :=
  Map.equal_of_apply_eq fun point => Sigma.ext ((identityProduct entry).opening.over point)
    (entry.domain.family.realizedMap_value _ _ point)

theorem original_related : Related extensionChange.rename.change initialProvenance retaining := by
  let head : HeadAlong extensionChange.rename.change initialProvenance.head retaining.head :=
    ⟨Map.identityMap _, identityProduct product, outer_substitution.symm⟩
  have inner : ProductAlong head.product.opening.value innerProduct innerProduct := by
    change ProductAlong (identityProduct product).opening.value innerProduct innerProduct
    rw [identityOpening]
    exact identityProduct innerProduct
  exact ⟨head, .next inner (.last inner)⟩

theorem original_alias_misses :
    RawTerm.readComputedProductProvenance host scope aliasOperand = none := rfl

/-- A two-position native operand search. Both checked operands are
    inspected by the original auxiliary source lookup. -/
def candidates : RawTerm := .positiveApply (.positiveApply (.variable 0) functionSource) aliasOperand

theorem original_chooses_literal :
    RawTerm.readCodeProductOperand host scope (operandCode initialProvenance) candidates = some initialProvenance := by
  rw [candidates, RawTerm.readCodeProductOperand, original_alias_misses]
  exact RawTerm.readCodeProductOperand_positive_replays host scope initial_native_provenance rfl

theorem changed_chooses_alias :
    RawTerm.readCodeProductOperand host extended
      (extensionChange.rename.change.thenMap (operandCode initialProvenance)) candidates = some stopping := by
  have named := SignatureKaposiKovacsProductOperandCatalogue.related_code original_related
  exact RawTerm.readCodeProductOperand_positive_replays host extended stops (same_code.symm.trans named)

/-- The changed auxiliary search reaches an earlier equal-code operand.
    The expected operand still rechecks, but the chosen replacement
    lacks its retained next cut. -/
theorem selected_collision :
    ¬ Related extensionChange.rename.change initialProvenance stopping :=
  next_not_last rfl rfl

end
end NatCubical.Glue.Sections.SignatureNativeProductOperandCollision

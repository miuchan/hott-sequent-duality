import CubicalSignatureKaposiKovacsNativeSmallReplay

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsNativeHistoricalSmallReplay

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term MemberAt)
open SignatureExternalProducts (Argument Product ProductHead)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsSyntax.ExternalTheory (pullArgument)
open SignatureKaposiKovacsExternalKernelReplay (Kernel)
open SignatureKaposiKovacsExternalParameterReplay (ScopeChange)
open SignatureLargeApplication (Over)
open SignatureLexicalTypeClosure (Value)
open SignatureFormedValueReplay (ValueChart)
open SignatureLexicalRecheckAssembly (ReadAgrees)
open SignatureLexicalChartReindex (MemberChart observeMember member_name_of_observe)
open SignatureSmallExternalRecheck (forwardFunction forwardFunction_observe forward_cut apply_observe_congr smallCut_chart)
open SignatureKaposiKovacsNativeSmallReplay (argument_type argument_name originalArgument targetArgument functions_along)

universe u

noncomputable section

section Presentation

variable {X Γ : Context.{u}} (product : Product X) (prior : Map Γ X)
  {type : Map Γ russellUniverse.{u}} (name : prior.thenMap product.form.name = type)

abbrev currentHead : ProductHead type :=
  ⟨product.reindex prior, (product.form_reindex prior).trans name⟩

private theorem cast_twice_member {C : Context.{u}} {a b c : Map C russellUniverse.{u}}
    (ab : a = b) (bc : b = c) (value : MemberAt a) :
    (bc ▸ (ab ▸ value : MemberAt b) : MemberAt c) = ((ab.trans bc) ▸ value : MemberAt c) := by
  cases ab
  cases bc
  rfl

private theorem applyAlong_observe {first next : MemberAt (prior.thenMap product.form.name)}
    (names : first.term.name = next.term.name) (argument : Argument (product.domain.reindex prior)) :
    observeMember (product.applyAlong prior first argument) =
      observeMember (product.applyAlong prior next argument) :=
  apply_observe_congr (product.reindex prior)
    (congrArg (fun map => map.thenMap (product.form_reindexIso prior).backward.value) names) argument

/-- A historical small cut reads the same member as its canonical
    current product, including the entire function at the same code. -/
theorem historical_cut_observes (member : MemberAt type) (argument : Argument (product.domain.reindex prior)) :
    observeMember (product.headAlong prior name member argument) =
      observeMember ((product.reindex prior).apply ((currentHead product prior name).formed.symm ▸ member) argument) := by
  let normal : MemberAt (product.reindex prior).form.name := (currentHead product prior name).formed.symm ▸ member
  have exactFunction : (product.form_reindex prior ▸ normal : MemberAt (prior.thenMap product.form.name)) =
      (name.symm ▸ member : MemberAt (prior.thenMap product.form.name)) :=
    cast_twice_member (currentHead product prior name).formed.symm (product.form_reindex prior) member
  have observed := (forwardFunction_observe product prior normal).trans (congrArg observeMember exactFunction)
  have named := member_name_of_observe _ _ observed
  exact (applyAlong_observe product prior named.symm argument).trans (forward_cut product prior normal argument)

end Presentation

/-- The canonical current product coordinates of two independently
    recovered historical heads agree. Equality of written body terms
    is not required, only equality of their complete code names. -/
structure SameProduct {Γ : Context.{u}} (first next : Product Γ) : Prop where
  domain : first.domain = next.domain
  body : HEq first.body.name next.body.name

namespace SameProduct

variable {Γ : Context.{u}} {first next : Product Γ} (same : SameProduct first next)

include same in
theorem code : first.form.name = next.form.name := by
  rcases first with ⟨domain, ⟨code, expr⟩⟩
  rcases next with ⟨domain', ⟨code', expr'⟩⟩
  have domains : domain = domain' := same.domain
  subst domain'
  have names : code = code' := eq_of_heq same.body
  subst code'
  rfl

theorem cut_code (argument : Argument first.domain) :
    argument.term.name.thenMap first.body.name =
      (same.domain ▸ argument : Argument next.domain).term.name.thenMap next.body.name := by
  rcases first with ⟨domain, ⟨code, expr⟩⟩
  rcases next with ⟨domain', ⟨code', expr'⟩⟩
  have domains : domain = domain' := same.domain
  subst domain'
  have names : code = code' := eq_of_heq same.body
  subst code'
  rfl

theorem cut_observes (fn : MemberAt first.form.name) (argument : Argument first.domain) :
    observeMember (first.apply fn argument) =
      observeMember (next.apply (same.code ▸ fn) (same.domain ▸ argument)) := by
  rcases first with ⟨domain, ⟨code, expr⟩⟩
  rcases next with ⟨domain', ⟨code', expr'⟩⟩
  have domains : domain = domain' := same.domain
  subst domain'
  have names : code = code' := eq_of_heq same.body
  subst code'
  rfl

end SameProduct

private theorem cast_twice_argument {C : Context.{u}} {a b c : Fibrant.{u+1,u} C}
    (ab : a = b) (bc : b = c) (value : Argument a) :
    (bc ▸ (ab ▸ value : Argument b) : Argument c) = ((ab.trans bc) ▸ value : Argument c) := by
  cases ab
  cases bc
  rfl

section Replay

variable {old next : Scope.{u}} (change : ScopeChange old next)
variable {X Y : Context.{u}} (first : Product X) (shifted : Product Y)
variable (prior : Map old.total X) (later : Map next.total Y)
variable (same : SameProduct ((first.reindex prior).reindex change.rename.change) (shifted.reindex later))
variable {firstCode : Map old.total russellUniverse.{u}} {nextCode : Map next.total russellUniverse.{u}}
variable (oldName : prior.thenMap first.form.name = firstCode) (newName : later.thenMap shifted.form.name = nextCode)
variable {firstFn : MemberAt firstCode} {nextFn : MemberAt nextCode} (functions : MemberChart change.rename.change firstFn nextFn)
variable (external : Fibrant.{u+1,u} old.base) (argument : Argument external)
variable (aligns : external.reindex old.parameters = first.domain.reindex prior)

include same aligns in
theorem moved_domain_exact :
    (change.nextExternal external).reindex next.parameters = shifted.domain.reindex later :=
  (argument_type change (first.reindex prior) external aligns).trans same.domain

abbrev beforeArgument : Argument (first.domain.reindex prior) :=
  originalArgument (first.reindex prior) external argument aligns

abbrev afterArgument : Argument (shifted.domain.reindex later) :=
  moved_domain_exact change first shifted prior later same external aligns ▸
    pullArgument next.parameters (change.externalArgument external argument)

include functions in
/-- A checked historical cut replays from the two actual selected
    products, the whole erased function comparison and the canonical
    external token argument. The result keeps its dependent code and
    all observations in the universal decoded chart. -/
theorem historical_result :
    MemberChart change.rename.change
      (first.headAlong prior oldName firstFn (beforeArgument first prior external argument aligns))
      (shifted.headAlong later newName nextFn (afterArgument change first shifted prior later same external argument aligns)) := by
  let oldProduct := first.reindex prior
  let nextProduct := shifted.reindex later
  let compare := change.rename.change
  let a := beforeArgument first prior external argument aligns
  let canonical := targetArgument change oldProduct external argument aligns
  let b := afterArgument change first shifted prior later same external argument aligns
  let oldHead := currentHead first prior oldName
  let newHead := currentHead shifted later newName
  have name : (oldProduct.reindex compare).form.name = nextCode := same.code.trans newHead.formed
  let firstNormal : MemberAt oldProduct.form.name := oldHead.formed.symm ▸ firstFn
  let nextNormal : MemberAt (oldProduct.reindex compare).form.name := name.symm ▸ nextFn
  have cut := smallCut_chart oldProduct compare firstNormal nextNormal
    (functions_along change functions oldHead name) a canonical
    (argument_name change oldProduct external argument aligns)
  have args : (same.domain ▸ canonical : Argument nextProduct.domain) = b :=
    cast_twice_argument (argument_type change oldProduct external aligns) same.domain _
  have functions' : (same.code ▸ nextNormal : MemberAt nextProduct.form.name) =
      (newHead.formed.symm ▸ nextFn : MemberAt nextProduct.form.name) :=
    cast_twice_member name.symm same.code nextFn
  have named : canonical.term.name.thenMap (oldProduct.reindex compare).body.name =
      b.term.name.thenMap nextProduct.body.name :=
    (same.cut_code canonical).trans (congrArg (fun arg => arg.term.name.thenMap nextProduct.body.name) args)
  have observed := same.cut_observes nextNormal canonical
  rw [args, functions'] at observed
  exact ⟨named.symm.trans cut.code_exact,
    (historical_cut_observes shifted later newName nextFn b).trans
      (observed.symm.trans (cut.observed.trans
        (congrArg compare.thenMap (historical_cut_observes first prior oldName firstFn a).symm)))⟩

end Replay

section Origin

variable {source target : Host.{u}} {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
variable (kernel : Kernel source target Admits)
variable {old next : Scope.{u}} (change : ScopeChange old next) (admitted : Admits change.base)

/-- A successful lookup in the original formation moves along the
    very historical context map selected by the bound function chart.
    Compare the products after the two actual lexical substitutions. -/
def OriginHeads (source target : Host.{u}) (change : ScopeChange old next) : Prop :=
  ∀ {X Y : Context.{u}} {oldCode : Term X russellUniverse.{u}} {newCode : Term Y russellUniverse.{u}}
    {base : Map Y X} {prior : Map old.total X} {later : Map next.total Y}
    {oldHead : ProductHead oldCode.name},
    newCode.name = base.thenMap oldCode.name →
    later.thenMap base = change.rename.change.thenMap prior →
    source.smallProduct X oldCode.name = some oldHead →
    ∃ newHead : ProductHead newCode.name,
      target.smallProduct Y newCode.name = some newHead ∧
      SameProduct ((oldHead.product.reindex prior).reindex change.rename.change)
        (newHead.product.reindex later)

include kernel admitted in
private theorem origin_at_recheck (heads : OriginHeads source target change)
    {X Y : Context.{u}} {oldCode : Term X russellUniverse.{u}} {newCode : Term Y russellUniverse.{u}}
    {base : Map Y X} {prior : Map old.total X} {later : Map next.total Y}
    {first : Term old.total (Russell.decodeFibrant oldCode.name).family.total}
    {shifted : Term next.total (Russell.decodeFibrant newCode.name).family.total}
    {firstAt : Over (Russell.decodeFibrant oldCode.name).family.projection prior first}
    {shiftedAt : Over (Russell.decodeFibrant newCode.name).family.projection later shifted}
    (names : newCode.name = base.thenMap oldCode.name)
    (parameters : later.thenMap base = change.rename.change.thenMap prior)
    (members : MemberChart change.rename.change
      (SignatureLexical.member prior oldCode.name first.name firstAt)
      (SignatureLexical.member later newCode.name shifted.name shiftedAt))
    {token : Nat} {result : Value old.total}
    (cut : source.smallApplyAtOrigin old (.bound ⟨X, .decoded oldCode, prior⟩ first firstAt) token = some result) :
    ∃ moved, target.smallApplyAtOrigin next (.bound ⟨Y, .decoded newCode, later⟩ shifted shiftedAt) token = some moved ∧
      ValueChart change.rename.change result moved := by
  obtain ⟨external, argument, oldHead, aligns, tokenAt, originalAt, rfl⟩ :=
    (source.smallApplyAtOrigin_iff old oldCode prior first firstAt token result).mp cut
  obtain ⟨newHead, movedAt, compared⟩ := heads names parameters originalAt
  have movedDomain := moved_domain_exact change oldHead.product newHead.product prior later compared external aligns
  have chart := historical_result change oldHead.product newHead.product prior later compared
    (congrArg prior.thenMap oldHead.formed) (congrArg later.thenMap newHead.formed) members external argument aligns
  refine ⟨_, (target.smallApplyAtOrigin_iff next newCode later shifted shiftedAt token _).mpr
    ⟨_, change.externalArgument external argument, newHead, movedDomain, kernel.arguments admitted tokenAt, movedAt, rfl⟩,
    .core (.member chart)⟩

include kernel admitted in
theorem originApply_recheck (heads : OriginHeads source target change)
    {selected : Value old.total} {shifted : Value next.total}
    (functions : ValueChart change.rename.change selected shifted) {token : Nat} {result : Value old.total}
    (cut : source.smallApplyAtOrigin old selected token = some result) :
    ∃ moved, target.smallApplyAtOrigin next shifted token = some moved ∧
      ValueChart change.rename.change result moved := by
  cases functions with
  | core values =>
    rw [Host.smallApplyAtOrigin_core] at cut
    cases cut
  | bound historical =>
    have compared := historical.erase
    cases historical with
    | @along X Y oldForm nextForm prior later base first shifted firstAt shiftedAt formation parameters named =>
      cases formation with
      | @decoded _ _ base oldCode nextCode names =>
        obtain ⟨erased, read, chart⟩ := compared _ rfl
        cases Option.some.inj read
        cases chart with
        | member members => exact origin_at_recheck kernel change admitted heads names parameters members cut
      | «universe» | codeIdentity | inductiveProduct | externalProduct =>
        unfold Host.smallApplyAtOrigin at cut
        obtain ⟨⟨_, _⟩, _, impossible⟩ := Option.bind_eq_some_iff.mp cut
        cases impossible

include kernel admitted in
/-- Preserve the actual origin fallback and its whole result.  The
    raw checker uses it whenever the higher-priority current cut misses. -/
theorem infinitaryApply_origin_recheck (heads : OriginHeads source target change)
    {movedFunction : RawTerm} {selected : Value old.total} {shifted : Value next.total}
    (functions : ValueChart change.rename.change selected shifted)
    (shiftedAt : RawTerm.elaborate target next movedFunction = some shifted)
    {token : Nat} {result : Value old.total}
    (targetMiss : target.smallApply next shifted token = none)
    (cut : source.smallApplyAtOrigin old selected token = some result) :
    ∃ moved, RawTerm.elaborate target next (.infinitaryApply movedFunction token) = some moved ∧
      ValueChart change.rename.change result moved := by
  obtain ⟨moved, found, chart⟩ := originApply_recheck kernel change admitted heads functions cut
  exact ⟨moved, RawTerm.infinitary_apply_of_origin target next shiftedAt targetMiss found, chart⟩

end Origin

section Computed

variable {source target : Host.{u}} {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
variable (kernel : Kernel source target Admits)
variable {old next : Scope.{u}} (change : ScopeChange old next) (admitted : Admits change.base)

/-- The actual fallback selections obtained from a successful native
    cut. The product witness comes from the original source read. -/
structure ComputedRead (host : Host.{u}) (scope : Scope.{u}) (function : RawTerm)
    (selected : Value scope.total) (token : Nat) where
  code : Map scope.total russellUniverse.{u}
  member : MemberAt code
  operand : selected = .core (.member code member)
  head : Host.ComputedProductHead scope
  recovered : RawTerm.readComputedProduct host scope function = some head
  exactCode : head.substitution.thenMap head.product.form.name = code
  external : Fibrant.{u+1,u} scope.base
  argument : Argument external
  tokenAt : host.external.term scope.base token = some ⟨external, argument⟩
  domain : external.reindex scope.parameters = head.product.domain.reindex head.substitution

namespace ComputedRead

variable {host : Host.{u}} {scope : Scope.{u}} {function : RawTerm} {selected : Value scope.total}
  {token : Nat} (read : ComputedRead host scope function selected token)

abbrev pulled : Argument (read.head.product.domain.reindex read.head.substitution) :=
  read.domain ▸ pullArgument scope.parameters read.argument

abbrev value : Value scope.total :=
  .core (.member (read.pulled.term.name.thenMap (read.head.product.reindex read.head.substitution).body.name)
    (read.head.product.headAlong read.head.substitution read.exactCode read.member read.pulled))

theorem exists_of_cut {result : Value scope.total}
    (read : host.smallApplyComputed scope selected token (fun _ => RawTerm.readComputedProduct host scope function) = some result) :
    ∃ actual : ComputedRead host scope function selected token, result = actual.value := by
  classical
  unfold Host.smallApplyComputed at read
  obtain ⟨⟨external, arg⟩, tokenRead, tail⟩ := Option.bind_eq_some_iff.mp read
  cases selected with
  | bound _ _ _ => cases tail
  | core synthesized =>
    cases synthesized with
    | code _ => cases tail
    | codePath _ _ => cases tail
    | member code member =>
      obtain ⟨head, recovered, residual⟩ := Option.bind_eq_some_iff.mp tail
      by_cases exactCode : head.substitution.thenMap head.product.form.name = code
      · rw [dite_eq_left exactCode] at residual
        by_cases aligns : external.reindex scope.parameters = head.product.domain.reindex head.substitution
        · rw [dite_eq_left aligns] at residual
          exact ⟨⟨code, member, rfl, head, recovered, exactCode, external, arg, tokenRead, aligns⟩,
            (Option.some.inj residual).symm⟩
        · rw [dite_eq_right aligns] at residual
          cases residual
      · rw [dite_eq_right exactCode] at residual
        cases residual

end ComputedRead

/-- Recheck the actual auxiliary product reader. The compared domains
    and names are those of the products after their original native
    substitutions. This places no premise on the target cut result. -/
def ComputedHeads (source target : Host.{u}) (change : ScopeChange old next)
    (function movedFunction : RawTerm) : Prop :=
  ∀ {token} {selected : Value old.total}
    (read : ComputedRead source old function selected token),
    ∃ nextHead : Host.ComputedProductHead next,
      RawTerm.readComputedProduct target next movedFunction = some nextHead ∧
      SameProduct ((read.head.product.reindex read.head.substitution).reindex change.rename.change)
        (nextHead.product.reindex nextHead.substitution)

include kernel admitted in
theorem computedApply_recheck {function movedFunction : RawTerm}
    (heads : ComputedHeads source target change function movedFunction)
    {selected : Value old.total} {shifted : Value next.total}
    (functions : ValueChart change.rename.change selected shifted) {token : Nat} {result : Value old.total}
    (cut : source.smallApplyComputed old selected token (fun _ => RawTerm.readComputedProduct source old function) =
      some result) :
    ∃ moved,
      target.smallApplyComputed next shifted token (fun _ => RawTerm.readComputedProduct target next movedFunction) =
      some moved ∧ ValueChart change.rename.change result moved := by
  obtain ⟨read, rfl⟩ := ComputedRead.exists_of_cut cut
  obtain ⟨movedHead, movedAt, compared⟩ := heads read
  have inputs : ValueChart change.rename.change (.core (.member read.code read.member)) shifted :=
    read.operand ▸ functions
  cases inputs with
  | bound impossible => cases impossible
  | core observed =>
    cases observed with
    | @member _ nextCode _ nextMember charts =>
      let prior := read.head.product.reindex read.head.substitution
      let later := movedHead.product.reindex movedHead.substitution
      have previousName : prior.form.name = read.code :=
        (read.head.product.form_reindex read.head.substitution).trans read.exactCode
      have nextName : later.form.name = nextCode :=
        compared.code.symm.trans ((prior.form_reindex change.rename.change).trans
          ((congrArg change.rename.change.thenMap previousName).trans charts.code_exact.symm))
      have exactCode : movedHead.substitution.thenMap movedHead.product.form.name = nextCode :=
        (movedHead.product.form_reindex movedHead.substitution).symm.trans nextName
      have domain := moved_domain_exact change read.head.product movedHead.product read.head.substitution
        movedHead.substitution compared read.external read.domain
      have checked := Host.smallApplyComputed_replays target next nextMember
        (fun _ => RawTerm.readComputedProduct target next movedFunction) movedHead movedAt exactCode
        (change.externalArgument read.external read.argument) (kernel.arguments admitted read.tokenAt) domain
      exact ⟨_, checked, .core (.member
        (historical_result change read.head.product movedHead.product read.head.substitution movedHead.substitution
          compared read.exactCode exactCode charts read.external read.argument read.domain))⟩

include kernel admitted in
/-- Preserve the original computed fallback where the independent
    target head tests still decline. The target fallback's own
    acceptance follows from the moved provenance and typed cut. -/
theorem infinitaryApply_computed_recheck {function movedFunction : RawTerm}
    (heads : ComputedHeads source target change function movedFunction)
    {selected : Value old.total} {shifted : Value next.total}
    (functions : ValueChart change.rename.change selected shifted)
    (shiftedAt : RawTerm.elaborate target next movedFunction = some shifted)
    {token : Nat} {result : Value old.total}
    (targetMiss : target.smallApplyWithOrigin next shifted token = none)
    (cut : source.smallApplyComputed old selected token (fun _ => RawTerm.readComputedProduct source old function) =
      some result) :
    ∃ moved, RawTerm.elaborate target next (.infinitaryApply movedFunction token) = some moved ∧
      ValueChart change.rename.change result moved := by
  obtain ⟨moved, found, chart⟩ := computedApply_recheck kernel change admitted heads functions cut
  exact ⟨moved, RawTerm.infinitary_apply_of_computed target next shiftedAt targetMiss found, chart⟩

end Computed

section InfinitaryApplication

open SignatureKaposiKovacsNativeSmallReplay (CurrentHeads currentApply_recheck)

variable {source target : Host.{u}} {Admits : ∀ {next old : Context.{u}}, Map next old → Prop}
variable (kernel : Kernel source target Admits)
variable {old next : Scope.{u}} (change : ScopeChange old next) (admitted : Admits change.base)

/-- A transport can expose a new earlier product lookup. Require the
    earlier misses only when the original application actually cuts
    by the corresponding fallback. -/
structure FallbackPriority (source target : Host.{u}) (change : ScopeChange old next)
    (function : RawTerm) (token : Nat) : Prop where
  origin : ∀ {first : Value old.total} {shifted : Value next.total} {result : Value old.total},
    ValueChart change.rename.change first shifted → source.smallApply old first token = none →
    source.smallApplyAtOrigin old first token = some result → target.smallApply next shifted token = none
  computed : ∀ {first : Value old.total} {shifted : Value next.total} {result : Value old.total},
    ValueChart change.rename.change first shifted → source.smallApplyWithOrigin old first token = none →
    source.smallApplyComputed old first token (fun _ => RawTerm.readComputedProduct source old function) = some result →
    target.smallApplyWithOrigin next shifted token = none

include kernel admitted in
/-- Replay the actual ordered native cut once a recursive function
    read has selected the two checked functions. -/
theorem smallCut_rechecks {function movedFunction : RawTerm} {token : Nat}
    (current : CurrentHeads source target change) (origin : OriginHeads source target change)
    (computed : ComputedHeads source target change function movedFunction)
    (priority : FallbackPriority source target change function token)
    {first : Value old.total} {shifted : Value next.total}
    (chart : ValueChart change.rename.change first shifted) :
    ReadAgrees (ValueChart change.rename.change)
      ((source.smallApplyWithOrigin old first token).orElse
        (fun _ => source.smallApplyComputed old first token (fun _ => RawTerm.readComputedProduct source old function)))
      ((target.smallApplyWithOrigin next shifted token).orElse
        (fun _ => target.smallApplyComputed next shifted token (fun _ => RawTerm.readComputedProduct target next movedFunction))) := by
  intro result cut
  cases earlier : source.smallApplyWithOrigin old first token with
  | none =>
    rw [earlier, Option.orElse_none] at cut
    rw [priority.computed chart earlier cut, Option.orElse_none]
    exact computedApply_recheck kernel change admitted computed chart cut
  | some chosen =>
    rw [earlier, Option.orElse_some] at cut
    have same := Option.some.inj cut
    subst chosen
    rcases (source.smallApplyWithOrigin_iff old first token result).mp earlier with firstCut | ⟨misses, fallback⟩
    · obtain ⟨moved, movedAt, compared⟩ := currentApply_recheck kernel change admitted current chart token result firstCut
      exact ⟨moved, by rw [(target.smallApplyWithOrigin_iff next shifted token moved).mpr (.inl movedAt)]; rfl, compared⟩
    · obtain ⟨moved, movedAt, compared⟩ := originApply_recheck kernel change admitted origin chart fallback
      have picked := (target.smallApplyWithOrigin_iff next shifted token moved).mpr
        (.inr ⟨priority.origin chart misses fallback, movedAt⟩)
      exact ⟨moved, by rw [picked]; rfl, compared⟩

include kernel admitted in
/-- Recheck the written application from its recursive function read. -/
theorem infinitaryApply_recheck {function movedFunction : RawTerm} {token : Nat}
    (current : CurrentHeads source target change) (origin : OriginHeads source target change)
    (computed : ComputedHeads source target change function movedFunction)
    (priority : FallbackPriority source target change function token)
    (functions : ReadAgrees (ValueChart change.rename.change) (RawTerm.elaborate source old function)
      (RawTerm.elaborate target next movedFunction)) :
    ReadAgrees (ValueChart change.rename.change) (RawTerm.elaborate source old (.infinitaryApply function token))
      (RawTerm.elaborate target next (.infinitaryApply movedFunction token)) := by
  intro result accepted
  rw [RawTerm.elaborate] at accepted
  obtain ⟨first, firstAt, cut⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨shifted, shiftedAt, chart⟩ := functions first firstAt
  obtain ⟨moved, movedAt, compared⟩ := smallCut_rechecks kernel change admitted current origin computed priority chart result cut
  rw [RawTerm.elaborate, shiftedAt]
  exact ⟨moved, movedAt, compared⟩

end InfinitaryApplication

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsNativeHistoricalSmallReplay

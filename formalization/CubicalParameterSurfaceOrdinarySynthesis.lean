import CubicalParameterSurfaceReading
import CubicalParameterEtaReadback

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)

namespace SurfaceReading

variable {context : Presheaf.{0}} {scope : Telescope context count}

structure ProductHead {context : Presheaf.{0}} (scope : Telescope context count) where
  domain : Small context
  codomain : Small domain.family.total
  head : Derivation context domain
  tail : Derivation domain.family.total codomain
  member : Section (domain.pi codomain)
  term : ParameterDecorated scope member
  formation : term.read.formation = .pi head tail

structure SumHead {context : Presheaf.{0}} (scope : Telescope context count) where
  domain : Small context
  codomain : Small domain.family.total
  head : Derivation context domain
  tail : Derivation domain.family.total codomain
  member : Section (domain.sigma codomain)
  term : ParameterDecorated scope member
  formation : term.read.formation = .sigma head tail

def ProductHead.inferredMember (product : ProductHead scope) : InferredMember context :=
  ⟨_, product.member, .pi product.head product.tail⟩

def SumHead.inferredMember (sum : SumHead scope) : InferredMember context :=
  ⟨_, sum.member, .sigma sum.head sum.tail⟩

def productAt :
    {type : Small context} → (form : Derivation context type) →
    {member : Section type} → (term : ParameterDecorated scope member) → term.read.formation = form →
    Option {head : ProductHead scope // head.inferredMember = ⟨type, member, form⟩}
  | _, .pi head tail, member, term, exactForm => some ⟨⟨_, _, head, tail, member, term, exactForm⟩, rfl⟩
  | _, _, _, _, _ => none

def sumAt :
    {type : Small context} → (form : Derivation context type) →
    {member : Section type} → (term : ParameterDecorated scope member) → term.read.formation = form →
    Option {head : SumHead scope // head.inferredMember = ⟨type, member, form⟩}
  | _, .sigma head tail, member, term, exactForm => some ⟨⟨_, _, head, tail, member, term, exactForm⟩, rfl⟩
  | _, _, _, _, _ => none

private theorem productAt_tree {type : Small context} (form : Derivation context type) {member : Section type}
    (term : ParameterDecorated scope member) (recorded : term.read.formation = form)
    {found : {head : ProductHead scope // head.inferredMember = ⟨type, member, form⟩}}
    (picked : productAt form term recorded = some found) : found.val.term.ruleTree = term.ruleTree := by
  cases form <;> try contradiction
  case pi => cases Option.some.inj picked; rfl

private theorem sumAt_tree {type : Small context} (form : Derivation context type) {member : Section type}
    (term : ParameterDecorated scope member) (recorded : term.read.formation = form)
    {found : {head : SumHead scope // head.inferredMember = ⟨type, member, form⟩}}
    (picked : sumAt form term recorded = some found) : found.val.term.ruleTree = term.ruleTree := by
  cases form <;> try contradiction
  case sigma => cases Option.some.inj picked; rfl

def visibleProduct (operand : SurfaceReading scope) :
    Option {head : ProductHead scope // head.inferredMember = operand.inferredMember} :=
  productAt operand.formation operand.term rfl

def visibleSum (operand : SurfaceReading scope) :
    Option {head : SumHead scope // head.inferredMember = operand.inferredMember} :=
  sumAt operand.formation operand.term rfl

private theorem productAt_operand {type : Small context} (form : Derivation context type)
    {member : Section type} (term : ParameterDecorated scope member) (recorded : term.read.formation = form)
    {found : {head : ProductHead scope // head.inferredMember = ⟨type, member, form⟩}}
    (picked : productAt form term recorded = some found) : ofDecorated found.val.term = ofDecorated term := by
  cases form <;> try contradiction
  case pi => cases Option.some.inj picked; rfl

private theorem sumAt_operand {type : Small context} (form : Derivation context type)
    {member : Section type} (term : ParameterDecorated scope member) (recorded : term.read.formation = form)
    {found : {head : SumHead scope // head.inferredMember = ⟨type, member, form⟩}}
    (picked : sumAt form term recorded = some found) : ofDecorated found.val.term = ofDecorated term := by
  cases form <;> try contradiction
  case sigma => cases Option.some.inj picked; rfl

theorem visibleProduct_operand {operand : SurfaceReading scope}
    {found : {head : ProductHead scope // head.inferredMember = operand.inferredMember}}
    (picked : operand.visibleProduct = some found) : ofDecorated found.val.term = operand := by
  cases operand
  exact productAt_operand _ _ rfl picked

theorem visibleSum_operand {operand : SurfaceReading scope}
    {found : {head : SumHead scope // head.inferredMember = operand.inferredMember}}
    (picked : operand.visibleSum = some found) : ofDecorated found.val.term = operand := by
  cases operand
  exact sumAt_operand _ _ rfl picked

def productHead (operand : SurfaceReading scope) : Option (ProductHead scope) :=
  match operand.visibleProduct with
  | some exact => some exact.val
  | none => operand.expose.visibleProduct.map Subtype.val

def sumHead (operand : SurfaceReading scope) : Option (SumHead scope) :=
  match operand.visibleSum with
  | some exact => some exact.val
  | none => operand.expose.visibleSum.map Subtype.val

theorem productHead_source (operand : SurfaceReading scope) (head : ProductHead scope) :
    operand.productHead = some head ↔
      (∃ found, operand.visibleProduct = some found ∧ found.val = head) ∨
        (operand.visibleProduct = none ∧ ∃ found,
          operand.expose.visibleProduct = some found ∧ found.val = head) := by
  unfold productHead
  cases operand.visibleProduct with
  | none =>
    simp only [true_and, Option.map_eq_some_iff]
    exact ⟨Or.inr, fun cases => cases.elim
      (fun ⟨_, impossible, _⟩ => (Option.some_ne_none _ impossible.symm).elim) id⟩
  | some found =>
    simp only [Option.some.injEq, Option.some_ne_none, false_and, or_false]
    exact ⟨fun same => ⟨found, rfl, same⟩, fun ⟨_, rfl, same⟩ => same⟩

theorem sumHead_source (operand : SurfaceReading scope) (head : SumHead scope) :
    operand.sumHead = some head ↔
      (∃ found, operand.visibleSum = some found ∧ found.val = head) ∨
        (operand.visibleSum = none ∧ ∃ found,
          operand.expose.visibleSum = some found ∧ found.val = head) := by
  unfold sumHead
  cases operand.visibleSum with
  | none =>
    simp only [true_and, Option.map_eq_some_iff]
    exact ⟨Or.inr, fun cases => cases.elim
      (fun ⟨_, impossible, _⟩ => (Option.some_ne_none _ impossible.symm).elim) id⟩
  | some found =>
    simp only [Option.some.injEq, Option.some_ne_none, false_and, or_false]
    exact ⟨fun same => ⟨found, rfl, same⟩, fun ⟨_, rfl, same⟩ => same⟩

theorem productHead_exact (operand : SurfaceReading scope) {head : ProductHead scope}
    (picked : operand.productHead = some head) :
    head.inferredMember = operand.inferredMember ∨ head.inferredMember = operand.expose.inferredMember := by
  rcases (productHead_source _ _).mp picked with ⟨found, _, rfl⟩ | ⟨_, found, _, rfl⟩
  · exact .inl found.property
  · exact .inr found.property

theorem sumHead_exact (operand : SurfaceReading scope) {head : SumHead scope}
    (picked : operand.sumHead = some head) :
    head.inferredMember = operand.inferredMember ∨ head.inferredMember = operand.expose.inferredMember := by
  rcases (sumHead_source _ _).mp picked with ⟨found, _, rfl⟩ | ⟨_, found, _, rfl⟩
  · exact .inl found.property
  · exact .inr found.property

theorem productHead_tree (operand : SurfaceReading scope) {head : ProductHead scope}
    (picked : operand.productHead = some head) : head.term.ruleTree = operand.term.ruleTree := by
  rcases (productHead_source _ _).mp picked with ⟨found, direct, rfl⟩ | ⟨_, found, exposed, rfl⟩
  · exact productAt_tree operand.formation operand.term rfl direct
  · exact (productAt_tree operand.expose.formation operand.expose.term rfl exposed).trans operand.expose_tree

theorem sumHead_tree (operand : SurfaceReading scope) {head : SumHead scope}
    (picked : operand.sumHead = some head) : head.term.ruleTree = operand.term.ruleTree := by
  rcases (sumHead_source _ _).mp picked with ⟨found, direct, rfl⟩ | ⟨_, found, exposed, rfl⟩
  · exact sumAt_tree operand.formation operand.term rfl direct
  · exact (sumAt_tree operand.expose.formation operand.expose.term rfl exposed).trans operand.expose_tree

theorem productHead_none_iff (operand : SurfaceReading scope) :
    operand.productHead = none ↔ operand.visibleProduct = none ∧ operand.expose.visibleProduct = none := by
  unfold productHead
  cases operand.visibleProduct <;> simp

theorem sumHead_none_iff (operand : SurfaceReading scope) :
    operand.sumHead = none ↔ operand.visibleSum = none ∧ operand.expose.visibleSum = none := by
  unfold sumHead
  cases operand.visibleSum <;> simp

private theorem productAt_shape {type : Small context} (form : Derivation context type) {member : Section type}
    (term : ParameterDecorated scope member) (recorded : term.read.formation = form) (leaves : form.leafPulls) :
    (productAt form term recorded).isSome = true ↔ ∃ body, form.ordinaryEtaShape = .function body := by
  cases form with
  | pull prior change =>
    cases prior <;> first | (simp [productAt, Derivation.ordinaryEtaShape]; done) | cases leaves
  | _ => simp [productAt, Derivation.ordinaryEtaShape]

private theorem sumAt_shape {type : Small context} (form : Derivation context type) {member : Section type}
    (term : ParameterDecorated scope member) (recorded : term.read.formation = form) (leaves : form.leafPulls) :
    (sumAt form term recorded).isSome = true ↔ ∃ first next, form.ordinaryEtaShape = .pair first next := by
  cases form with
  | pull prior change =>
    cases prior <;> first | (simp [sumAt, Derivation.ordinaryEtaShape]; done) | cases leaves
  | _ => simp [sumAt, Derivation.ordinaryEtaShape]

/-- The selector finds every written Pi formation, even beneath a
sequence of structural pulls. The shape of an opaque supplied type
is left opaque. -/
theorem productHead_available (operand : SurfaceReading scope) :
    operand.productHead.isSome = true ↔ ∃ body, operand.formation.ordinaryEtaShape = .function body := by
  cases direct : operand.visibleProduct with
  | none =>
    have leaves : operand.expose.formation.leafPulls :=
      (operand.formation.rebuild (Map.identityMap context)).leaves
    have shape : operand.expose.formation.ordinaryEtaShape = operand.formation.ordinaryEtaShape :=
      operand.formation.rebuild_ordinaryEtaShape (Map.identityMap context)
    rw [productHead, direct, Option.isSome_map]
    exact (productAt_shape operand.expose.formation operand.expose.term rfl leaves).trans (by rw [shape])
  | some found =>
    simp only [productHead, direct, Option.isSome_some, true_iff]
    exact ⟨_, (congrArg (fun reading : InferredMember context => reading.formation.ordinaryEtaShape) found.property).symm⟩

theorem sumHead_available (operand : SurfaceReading scope) :
    operand.sumHead.isSome = true ↔ ∃ first next, operand.formation.ordinaryEtaShape = .pair first next := by
  cases direct : operand.visibleSum with
  | none =>
    have leaves : operand.expose.formation.leafPulls :=
      (operand.formation.rebuild (Map.identityMap context)).leaves
    have shape : operand.expose.formation.ordinaryEtaShape = operand.formation.ordinaryEtaShape :=
      operand.formation.rebuild_ordinaryEtaShape (Map.identityMap context)
    rw [sumHead, direct, Option.isSome_map]
    exact (sumAt_shape operand.expose.formation operand.expose.term rfl leaves).trans (by rw [shape])
  | some found =>
    simp only [sumHead, direct, Option.isSome_some, true_iff]
    exact ⟨_, _, (congrArg (fun reading : InferredMember context => reading.formation.ordinaryEtaShape) found.property).symm⟩

/-- An argument already checked at the actual domain needs no registry
query. The unannotated surface entry uses the registry to obtain one. -/
def ProductHead.applyExact (product : ProductHead scope) {argument : Section product.domain}
    (arg : ParameterDecorated scope argument) : SurfaceReading scope :=
  ofDecorated (.apply product.tail product.term arg)

def SumHead.firstExact (sum : SumHead scope) : SurfaceReading scope :=
  ofDecorated (.first sum.head sum.term)

def SumHead.secondExact (sum : SumHead scope) : SurfaceReading scope :=
  ofDecorated (.second sum.tail sum.term)

theorem ProductHead.applyExact_reading (product : ProductHead scope) {argument : Section product.domain}
    (arg : ParameterDecorated scope argument) :
    (product.applyExact arg).inferredMember =
      ⟨product.codomain.reindex argument.member, application product.member argument, .pull product.tail argument.member⟩ :=
  rfl

theorem SumHead.firstExact_reading (sum : SumHead scope) :
    sum.firstExact.inferredMember = ⟨sum.domain, sigmaFirst sum.member, sum.head⟩ :=
  rfl

theorem SumHead.secondExact_reading (sum : SumHead scope) :
    sum.secondExact.inferredMember = ⟨sum.codomain.reindex (sigmaFirst sum.member).member, sigmaSecond sum.member,
      .pull sum.tail (sigmaFirst sum.member).member⟩ :=
  rfl

def apply (registry : Conversions) (fn arg : SurfaceReading scope) : Option (SurfaceReading scope) := do
  let actual ← fn.productHead
  let argument ← arg.coerce registry actual.head
  return actual.applyExact argument.term

def first (operand : SurfaceReading scope) : Option (SurfaceReading scope) :=
  operand.sumHead.map SumHead.firstExact

def second (operand : SurfaceReading scope) : Option (SurfaceReading scope) :=
  operand.sumHead.map SumHead.secondExact

theorem apply_exact (registry : Conversions) (fn arg result : SurfaceReading scope) :
    apply registry fn arg = some result ↔ ∃ (product : ProductHead scope), fn.productHead = some product ∧
      ∃ argument : SurfaceAt scope product.head, arg.coerce registry product.head = some argument ∧
        result = product.applyExact argument.term := by
  unfold apply
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq]
  constructor <;> rintro ⟨product, head, argument, picked, same⟩
  · exact ⟨product, head, argument, picked, same.symm⟩
  · exact ⟨product, head, argument, picked, same.symm⟩

theorem apply_none_iff (registry : Conversions) (fn arg : SurfaceReading scope) :
    apply registry fn arg = none ↔
      ∀ product, fn.productHead = some product → arg.coerce registry product.head = none := by
  unfold apply
  cases found : fn.productHead with
  | none => simp
  | some product =>
    cases selected : arg.coerce registry product.head <;> simp [selected]

theorem first_exact (operand result : SurfaceReading scope) :
    operand.first = some result ↔ ∃ sum, operand.sumHead = some sum ∧ sum.firstExact = result :=
  Option.map_eq_some_iff

theorem second_exact (operand result : SurfaceReading scope) :
    operand.second = some result ↔ ∃ sum, operand.sumHead = some sum ∧ sum.secondExact = result :=
  Option.map_eq_some_iff

theorem first_none_iff (operand : SurfaceReading scope) :
    operand.first = none ↔ operand.sumHead = none :=
  Option.map_eq_none_iff

theorem second_none_iff (operand : SurfaceReading scope) :
    operand.second = none ↔ operand.sumHead = none :=
  Option.map_eq_none_iff

theorem apply_tree (registry : Conversions) {fn arg result : SurfaceReading scope}
    (read : apply registry fn arg = some result) :
    result.term.ruleTree = .node .apply [fn.term.ruleTree, arg.term.ruleTree] := by
  obtain ⟨product, picked, argument, checked, rfl⟩ := (apply_exact registry fn arg result).mp read
  obtain ⟨iso, _, rfl⟩ := (coerce_exact arg registry product.head argument).mp checked
  change NativeJudgement.RuleTree.node .apply [product.term.ruleTree, arg.term.ruleTree] = _
  rw [productHead_tree fn picked]

theorem first_tree {operand result : SurfaceReading scope} (read : operand.first = some result) :
    result.term.ruleTree = .node .first [operand.term.ruleTree] := by
  obtain ⟨sum, picked, same⟩ := (first_exact operand result).mp read
  subst result
  change NativeJudgement.RuleTree.node .first [sum.term.ruleTree] = _
  rw [sumHead_tree operand picked]

theorem second_tree {operand result : SurfaceReading scope} (read : operand.second = some result) :
    result.term.ruleTree = .node .second [operand.term.ruleTree] := by
  obtain ⟨sum, picked, same⟩ := (second_exact operand result).mp read
  subst result
  change NativeJudgement.RuleTree.node .second [sum.term.ruleTree] = _
  rw [sumHead_tree operand picked]

end SurfaceReading

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

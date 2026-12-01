import CubicalFaithfulQuotientSource

namespace NatCubical.Glue.Sections.FaithfulCodeQuotient

open BoundSides (CubeSub Dimension)
open ComposedKanInference (Family Unary Binary Term PiPresentation)

variable {domain : Family}

/-- Preserve the registered dependent product as a presentation over
the quotient domain. Its actual codomain and evaluation remain those
of the original product. -/
abbrev piPresentation (original : PiPresentation domain) : PiPresentation (family domain) where
  codomain := original.codomain
  formation := original.formation
  outputs := codes original.outputs
  outputKernel := kernel original.outputKernel
  functions := codes original.functions
  functionKernel := kernel original.functionKernel
  application := (binary original.rule).code
  application_sound := (binary original.rule).sound

theorem pi_functionFamily (original : PiPresentation domain) :
    (piPresentation original).functionFamily = family original.functionFamily := rfl

theorem pi_resultFamily (original : PiPresentation domain) :
    (piPresentation original).resultFamily = family original.resultFamily := rfl

private theorem binary_ext {left right result : Family} {a b : Binary left right result}
    (valid : @Binary.valid left right result a = @Binary.valid left right result b)
    (check : @Binary.check left right result a = @Binary.check left right result b)
    (evaluate : HEq (@Binary.evaluate left right result a) (@Binary.evaluate left right result b))
    (code : HEq (@Binary.code left right result a) (@Binary.code left right result b)) : a = b := by
  cases a
  cases b
  cases valid
  cases check
  cases eq_of_heq evaluate
  cases eq_of_heq code
  rfl

/-- The dependent product's native base check and the quotient lift of
the old base check give the same registered application rule. -/
theorem pi_rule (original : PiPresentation domain) :
    (piPresentation original).rule = binary original.rule := by
  have same :
      ((piPresentation original).rule.check : {d : Nat} → (piPresentation original).functionFamily.Code d →
        (family domain).Code d → Bool) =
      ((binary original.rule).check : {d : Nat} → (piPresentation original).functionFamily.Code d →
        (family domain).Code d → Bool) := by
    funext d fn arg
    refine Quotient.inductionOn₂ fn arg ?_
    intro f a
    rfl
  exact binary_ext rfl same HEq.rfl HEq.rfl

/-- Signed restriction changes both registered operands, with the
pushed relational premise supplied by the original binary rule. -/
theorem binary_code_reindex {left right target : Family} (rule : Binary left right target)
    (first : (family left).Code d) (next : (family right).Code d)
    (ready : (binary rule).valid ((family left).codes.denote first) ((family right).codes.denote next))
    (sub : CubeSub d e) :
    (family target).codes.rename ((binary rule).code first next ready) sub =
      (binary rule).code ((family left).codes.rename first sub) ((family right).codes.rename next sub)
        (by
          rw [(family left).codes.rename_denote, (family right).codes.rename_denote]
          exact (binary rule).valid_restrict ready sub) := by
  have pushed : (binary rule).valid ((family left).codes.denote ((family left).codes.rename first sub))
      ((family right).codes.denote ((family right).codes.rename next sub)) := by
    rw [(family left).codes.rename_denote, (family right).codes.rename_denote]
    exact (binary rule).valid_restrict ready sub
  have stable := (binary rule).natural ready sub
  have evalEq (a b : left.At e) (x y : right.At e) (sameA : a = b) (sameB : x = y)
      (first : rule.valid a x) (next : rule.valid b y) :
      rule.evaluate a x first = rule.evaluate b y next := by
    subst b
    subst y
    rfl
  have agree := evalEq _ _ _ _ ((family left).codes.rename_denote first sub).symm
    ((family right).codes.rename_denote next sub).symm ((binary rule).valid_restrict ready sub) pushed
  apply denote_injective target.codes.language
  exact ((family target).codes.rename_denote ((binary rule).code first next ready) sub).trans
    ((congrArg (fun point => target.restrict point sub) ((binary rule).sound first next ready)).trans
      (stable.trans (agree.trans ((binary rule).sound ((family left).codes.rename first sub)
        ((family right).codes.rename next sub) pushed).symm)))

theorem pi_application_quote (original : PiPresentation domain) (fn : original.functions.Code d)
    (arg : domain.Code d)
    (atBase : domain.type.family.projection.apply (domain.codes.denote arg) = (original.functions.denote fn).1) :
    (piPresentation original).application (quote original.functions.language fn) (quote domain.codes.language arg) atBase =
      quote original.outputs.language (original.application fn arg atBase) := by
  apply denote_injective original.outputs.language
  change (piPresentation original).outputs.denote
      ((piPresentation original).application (quote original.functions.language fn) (quote domain.codes.language arg) atBase) =
    original.outputs.denote (original.application fn arg atBase)
  exact ((piPresentation original).application_sound (quote original.functions.language fn)
    (quote domain.codes.language arg) atBase).trans (original.application_sound fn arg atBase).symm

/-- The output is in the actual codomain fibre above the quotient
argument, with the original argument member as base. -/
theorem pi_application_at (original : PiPresentation domain) (fn : (piPresentation original).functions.Code d)
    (arg : (family domain).Code d)
    (atBase : domain.type.family.projection.apply ((family domain).codes.denote arg) =
      ((piPresentation original).functions.denote fn).1) :
    original.codomain.family.projection.apply
      ((piPresentation original).outputs.denote ((piPresentation original).application fn arg atBase)) =
      (family domain).codes.denote arg := by
  exact (congrArg original.codomain.family.projection.apply
    ((piPresentation original).application_sound fn arg atBase)).trans
    (DependentProduct.evaluate_at _ _ atBase)

/-- Signed substitution commutes literally with application of
quotient codes, by naturality of actual dependent evaluation. -/
theorem pi_application_reindex (original : PiPresentation domain) (fn : (piPresentation original).functions.Code d)
    (arg : (family domain).Code d)
    (atBase : domain.type.family.projection.apply ((family domain).codes.denote arg) =
      ((piPresentation original).functions.denote fn).1)
    (sub : CubeSub d e) :
    (piPresentation original).outputs.rename ((piPresentation original).application fn arg atBase) sub =
      (piPresentation original).application ((piPresentation original).functions.rename fn sub)
        ((family domain).codes.rename arg sub)
        (by
          rw [(piPresentation original).functions.rename_denote, (family domain).codes.rename_denote]
          exact (piPresentation original).rule.valid_restrict atBase sub) := by
  exact binary_code_reindex original.rule fn arg atBase sub

/-- The native quotient application's actual recursive term inference
is the quotient of the old recursive application inference. -/
theorem pi_application_infer (original : PiPresentation domain) (fn : Term original.functionFamily d)
    (arg : Term domain d) :
    (Term.binary (piPresentation original).rule (quoteTerm fn) (quoteTerm arg)).inferCode =
      (Term.binary original.rule fn arg).inferCode.map (quote original.outputs.language) := by
  rw [pi_rule]
  exact quoteTerm_infer (Term.binary original.rule fn arg)


/-- If a code represents an actual abstraction and another represents
its dependent body at the actual argument, beta holds at literal
quotient code level. This uses only the registered reification. -/
theorem pi_abstraction_beta (original : PiPresentation domain)
    (body : Map domain.type.family.total original.codomain.family.total)
    (over : ∀ {e} (arg : domain.At e), original.codomain.family.projection.apply (body.apply arg) = arg)
    (fn : (piPresentation original).functions.Code d) (arg : (family domain).Code d)
    (atBase : domain.type.family.projection.apply ((family domain).codes.denote arg) =
      ((piPresentation original).functions.denote fn).1)
    (result : (piPresentation original).outputs.Code d)
    (abstracted : (piPresentation original).functions.denote fn =
      (DependentProduct.abstract (a := domain.type.family.projection) body over).apply
        (domain.type.family.projection.apply ((family domain).codes.denote arg)))
    (representsBody : (piPresentation original).outputs.denote result = body.apply ((family domain).codes.denote arg)) :
    (piPresentation original).application fn arg atBase = result := by
  apply denote_injective original.outputs.language
  exact ((piPresentation original).application_sound fn arg atBase).trans
    ((DependentProduct.evaluate_eq abstracted rfl atBase rfl).trans representsBody.symm)

theorem unary_code_reindex {input output : Family} (rule : Unary input output) (code : (family input).Code d)
    (sub : CubeSub d e) :
    (family output).codes.rename ((unary rule).code code) sub =
      (unary rule).code ((family input).codes.rename code sub) := by
  apply denote_injective output.codes.language
  exact ((family output).codes.rename_denote ((unary rule).code code) sub).trans
    ((congrArg (fun point => output.restrict point sub) ((unary rule).sound code)).trans
      ((rule.value.natural ((family input).codes.denote code) sub).trans
        ((congrArg rule.value.apply ((family input).codes.rename_denote code sub).symm).trans
          ((unary rule).sound ((family input).codes.rename code sub)).symm)))

namespace VertexElimination

open AnnotatedJudgementCheck (Language terminalLanguage)
open VertexLabelKernel (Vertex)
open VertexLabelPiKernel (domainFamily)
open VertexLabelSigmaKernel (tailDisplay tail sum sumCodes sumKernel)
open VertexLabelPathKernel (pathFamily positionsFamily tailFamily applyRule)

variable {a : Type} {b : a → Type}
variable [DecidableEq a] [BEq a] [LawfulBEq a] [BEq (Sigma b)] [LawfulBEq (Sigma b)]

noncomputable abbrev sumFamily (default : (x : a) → b x) : Family :=
  ⟨terminalLanguage, sum b default, .sigma (domainFamily a).formation (tailFamily default).formation,
    sumCodes b default, sumKernel b default⟩

noncomputable def sigmaFirst (default : (x : a) → b x) : Unary (sumFamily default) (domainFamily a) where
  value := (((domainFamily a).type.family).sigmaNested (tail b default).family).value.thenMap
    (tail b default).family.projection
  code table vertex := (table vertex).1
  sound _ := rfl

noncomputable def sigmaSecond (default : (x : a) → b x) : Unary (sumFamily default) (tailFamily default) where
  value := ((domainFamily a).type.family.sigmaNested (tail b default).family).value
  code table := table
  sound _ := rfl

/-- Second projection remains over the actual first projection in
the quotient of the native dependent-pair presentation. -/
theorem sigma_actual_fibre (default : (x : a) → b x) (pair : (family (sumFamily default)).Code d) :
    (tail b default).family.projection.apply
      ((family (tailFamily default)).codes.denote ((unary (sigmaSecond default)).code pair)) =
    (family (domainFamily a)).codes.denote ((unary (sigmaFirst default)).code pair) := by
  exact (congrArg (tail b default).family.projection.apply ((unary (sigmaSecond default)).sound pair)).trans
    ((unary (sigmaFirst default)).sound pair).symm

theorem sigma_projection_quotes (default : (x : a) → b x) (pair : (sumFamily default).Code d) :
    (unary (sigmaFirst default)).code (quote (sumFamily default).codes.language pair) =
      quote (domainFamily a).codes.language (fun vertex => (pair vertex).1) ∧
    (unary (sigmaSecond default)).code (quote (sumFamily default).codes.language pair) =
      quote (tailFamily default).codes.language pair :=
  ⟨rfl, rfl⟩

/-- The existing PathP registry action still evaluates the actual
path member at the signed position represented by its vertex table. -/
theorem path_actual (context : Language) (line : PathLine context.family (tailDisplay b).projection)
    (default : (x : a) → b x) (path : (family (pathFamily context line default)).Code d) (position : Dimension d) :
    (family (tailFamily default)).codes.denote
      ((binary (applyRule context line default)).code path
        (quote positionsFamily.codes.language (fun vertex => VertexLabelKernel.evaluate vertex position)) True.intro) =
      ((family (pathFamily context line default)).codes.denote path).2.evaluate position := by
  exact ((binary (applyRule context line default)).sound path
      (quote positionsFamily.codes.language (fun vertex => VertexLabelKernel.evaluate vertex position)) True.intro).trans
    (VertexLabelPathKernel.applyRule_signed context line default
      ((family (pathFamily context line default)).codes.denote path) position)

theorem path_signed_reindex (context : Language) (line : PathLine context.family (tailDisplay b).projection)
    (default : (x : a) → b x) (path : (family (pathFamily context line default)).Code d)
    (position : (family positionsFamily).Code d) (sub : CubeSub d e) :
    (family (tailFamily default)).codes.rename ((binary (applyRule context line default)).code path position True.intro) sub =
      (binary (applyRule context line default)).code ((family (pathFamily context line default)).codes.rename path sub)
        ((family positionsFamily).codes.rename position sub) True.intro :=
  binary_code_reindex (applyRule context line default) path position True.intro sub

end VertexElimination

namespace PiQuotientExample

open VertexLabelKernel (Vertex)
open VertexLabelPiKernel (presentation domainFamily finiteFunctionBEq finiteFunctionLawful)

private abbrev Grade : Bool → Type
  | false => Fin 2
  | true => Fin 3

private instance (grade : Bool) : DecidableEq (Grade grade) := by
  cases grade <;> (unfold Grade; infer_instance)

private abbrev gradeBEq (grade : Bool) : BEq (Grade grade) := inferInstance
private theorem gradeLawful (grade : Bool) : @LawfulBEq (Grade grade) (gradeBEq grade) := by
  unfold gradeBEq
  infer_instance

private instance : BEq ((grade : Bool) → Grade grade) := finiteFunctionBEq [false, true] gradeBEq
private instance : LawfulBEq ((grade : Bool) → Grade grade) :=
  finiteFunctionLawful [false, true] (fun grade => by cases grade <;> simp) gradeBEq gradeLawful

private def fallback : (grade : Bool) → Grade grade
  | false => 0
  | true => 0

private def body : (grade : Bool) → Grade grade
  | false => 1
  | true => 2

private noncomputable abbrev original := presentation fallback
private noncomputable abbrev lifted := piPresentation original
private def argument (vertex : Vertex 1) : Bool := vertex 0

private noncomputable def expression : Term lifted.resultFamily 1 :=
  .binary lifted.rule (.given (quote original.functions.language (fun _ => body)))
    (.given (quote (domainFamily Bool).codes.language argument))

private def pair (grade : Bool) : Sigma Grade := ⟨grade, body grade⟩
private def reverse : CubeSub 1 1 := fun name => .literal name false

theorem native_application :
    expression.inferCode = some (quote original.outputs.language (fun vertex => pair (vertex 0))) :=
  (pi_application_infer original (.given (fun _ => body)) (.given argument)).trans rfl

/-- The true and false fibres exchange vertices after signed reversal. -/
theorem native_reversal :
    (expression.reindex reverse).inferCode =
      some (quote original.outputs.language (fun vertex => pair (!vertex 0))) := by
  obtain ⟨code, accepted, actual⟩ := expression.inferCode_reindex reverse native_application
  have exactCode : code = quote original.outputs.language (fun vertex => pair (!vertex 0)) := by
    apply denote_injective original.outputs.language
    exact actual
  rw [accepted, exactCode]

end PiQuotientExample
end NatCubical.Glue.Sections.FaithfulCodeQuotient

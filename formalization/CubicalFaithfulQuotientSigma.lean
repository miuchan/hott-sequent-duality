import CubicalFaithfulQuotientPi

namespace NatCubical.Glue.Sections.ComposedKanInference

open BoundSides (CubeSub)
open ScheduledRussellProducts (Small)
open RecursiveKanJudgements (Codes Kernel)

/-- A registered dependent sum has actual sum and tail kernels and
reifies both directions of the nested total-space isomorphism. -/
structure SigmaPresentation (domain : Family) where
  tail : Small domain.type.family.total
  formation : FormationCompiler.Derivation domain.type.family.total tail
  outputs : Codes domain.codes.language tail
  outputKernel : Kernel outputs
  sums : Codes domain.context (domain.type.sigma tail)
  sumKernel : Kernel sums
  pack : {d : Nat} → outputs.Code d → sums.Code d
  pack_sound : ∀ {d} (code : outputs.Code d),
    let value := outputs.denote code
    sums.denote (pack code) = ⟨value.1.1, ⟨value.1.2, value.2⟩⟩
  unpack : {d : Nat} → sums.Code d → outputs.Code d
  unpack_sound : ∀ {d} (code : sums.Code d),
    let value := sums.denote code
    outputs.denote (unpack code) = ⟨⟨value.1, value.2.1⟩, value.2.2⟩

namespace SigmaPresentation

variable {domain : Family} (presentation : SigmaPresentation domain)

abbrev sumFamily : Family :=
  ⟨domain.context, domain.type.sigma presentation.tail, .sigma domain.formation presentation.formation,
    presentation.sums, presentation.sumKernel⟩

abbrev tailFamily : Family :=
  ⟨domain.codes.language, presentation.tail, presentation.formation, presentation.outputs, presentation.outputKernel⟩

def packValue : Map presentation.tail.family.total presentation.sumFamily.type.family.total :=
  ⟨fun value => ⟨value.1.1, ⟨value.1.2, value.2⟩⟩, fun _ _ => rfl⟩

def unpackValue : Map presentation.sumFamily.type.family.total presentation.tail.family.total :=
  (domain.type.family.sigmaNested presentation.tail.family).value

theorem pack_unpack (value : presentation.sumFamily.At d) :
    presentation.packValue.apply (presentation.unpackValue.apply value) = value := by
  obtain ⟨_, _, _⟩ := value
  rfl

theorem unpack_pack (value : presentation.tailFamily.At d) :
    presentation.unpackValue.apply (presentation.packValue.apply value) = value := by
  obtain ⟨⟨_, _⟩, _⟩ := value
  rfl

def assembly : Unary presentation.tailFamily presentation.sumFamily where
  value := presentation.packValue
  code := presentation.pack
  sound := presentation.pack_sound

def second : Unary presentation.sumFamily presentation.tailFamily where
  value := presentation.unpackValue
  code := presentation.unpack
  sound := presentation.unpack_sound

def first : Unary presentation.sumFamily domain where
  value := presentation.unpackValue.thenMap presentation.tail.family.projection
  code code := presentation.outputs.encode (presentation.unpack code)
  sound code := (presentation.outputs.sound (presentation.unpack code)).trans
    (congrArg presentation.tail.family.projection.apply (presentation.unpack_sound code))

/-- Assemble two independently checked operands after testing that
the supplied head is the actual base of the stored tail. -/
def pair : Binary domain presentation.tailFamily presentation.sumFamily where
  valid head tail := presentation.tail.family.projection.apply tail = head
  check head tail := domain.codes.equal (presentation.outputs.encode tail) head
  check_iff head tail := by
    change domain.codes.equal (presentation.outputs.encode tail) head = true ↔ _
    have actual : domain.codes.denote (presentation.outputs.encode tail) =
        presentation.tail.family.projection.apply (presentation.outputs.denote tail) :=
      presentation.outputs.sound tail
    rw [domain.codes.equal_iff, actual]
  evaluate _ tail _ := presentation.packValue.apply tail
  code _ tail _ := presentation.pack tail
  sound _ tail _ := presentation.pack_sound tail
  valid_restrict {d e head tail} agree sub :=
    (presentation.tail.family.projection.natural tail sub).symm.trans
      (congrArg (fun point => domain.restrict point sub) agree)
  natural {_ _ _ tail} _ sub := presentation.packValue.natural tail sub

theorem pair_fibre (head : domain.At d) (tail : presentation.tailFamily.At d)
    (ready : presentation.pair.valid head tail) :
    presentation.first.value.apply (presentation.pair.evaluate head tail ready) = head := by
  change presentation.tail.family.projection.apply (presentation.unpackValue.apply
    (presentation.packValue.apply tail)) = head
  rw [presentation.unpack_pack]
  exact ready

end SigmaPresentation
end NatCubical.Glue.Sections.ComposedKanInference

namespace NatCubical.Glue.Sections.FaithfulCodeQuotient

open BoundSides (CubeSub)
open ComposedKanInference (Family Unary Binary Term SigmaPresentation)

variable {domain : Family}

abbrev sigmaPresentation (original : SigmaPresentation domain) : SigmaPresentation (family domain) where
  tail := original.tail
  formation := original.formation
  outputs := codes original.outputs
  outputKernel := kernel original.outputKernel
  sums := codes original.sums
  sumKernel := kernel original.sumKernel
  pack := (unary original.assembly).code
  pack_sound := (unary original.assembly).sound
  unpack := (unary original.second).code
  unpack_sound := (unary original.second).sound

theorem sigma_sumFamily (original : SigmaPresentation domain) :
    (sigmaPresentation original).sumFamily = family original.sumFamily := rfl

theorem sigma_tailFamily (original : SigmaPresentation domain) :
    (sigmaPresentation original).tailFamily = family original.tailFamily := rfl

theorem sigma_assembly (original : SigmaPresentation domain) :
    (sigmaPresentation original).assembly = unary original.assembly := rfl

theorem sigma_second (original : SigmaPresentation domain) :
    (sigmaPresentation original).second = unary original.second := rfl


private theorem unary_ext {left right : Family} {first next : Unary left right}
    (value : first.value = next.value) (code : @Unary.code left right first = @Unary.code left right next) :
    first = next := by
  cases first
  cases next
  cases value
  cases code
  rfl

theorem sigma_first (original : SigmaPresentation domain) :
    (sigmaPresentation original).first = unary original.first := by
  refine unary_ext (first := (sigmaPresentation original).first) (next := unary original.first) rfl ?_
  funext d pair
  refine Quotient.inductionOn pair ?_
  intro raw
  rfl

private theorem binary_ext {left right result : Family} {first next : Binary left right result}
    (valid : @Binary.valid left right result first = @Binary.valid left right result next)
    (check : @Binary.check left right result first = @Binary.check left right result next)
    (evaluate : HEq (@Binary.evaluate left right result first) (@Binary.evaluate left right result next))
    (code : HEq (@Binary.code left right result first) (@Binary.code left right result next)) : first = next := by
  cases first
  cases next
  cases valid
  cases check
  cases eq_of_heq evaluate
  cases eq_of_heq code
  rfl

/-- Both native pair assembly and registry translation check the
same actual head equation and compute the same literal quotient code. -/
theorem sigma_pair (original : SigmaPresentation domain) :
    (sigmaPresentation original).pair = binary original.pair := by
  let lifted := sigmaPresentation original
  have checks : @Binary.check (family domain) lifted.tailFamily lifted.sumFamily lifted.pair =
      @Binary.check (family domain) lifted.tailFamily lifted.sumFamily (binary original.pair) := by
    funext d first next
    refine Quotient.inductionOn₂ first next ?_
    intro head tail
    rfl
  have literal : @Binary.code (family domain) lifted.tailFamily lifted.sumFamily lifted.pair =
      @Binary.code (family domain) lifted.tailFamily lifted.sumFamily (binary original.pair) := by
    funext d first next ready
    apply denote_injective original.sums.language
    exact (lifted.pair.sound first next ready).trans ((binary original.pair).sound first next ready).symm
  exact binary_ext rfl checks HEq.rfl (heq_of_eq literal)

theorem sigma_assembly_quote (original : SigmaPresentation domain) (tail : original.outputs.Code d) :
    (sigmaPresentation original).assembly.code (quote original.outputs.language tail) =
      quote original.sums.language (original.pack tail) := rfl

theorem sigma_first_quote (original : SigmaPresentation domain) (pair : original.sums.Code d) :
    (sigmaPresentation original).first.code (quote original.sums.language pair) =
      quote domain.codes.language (original.outputs.encode (original.unpack pair)) := rfl

theorem sigma_second_quote (original : SigmaPresentation domain) (pair : original.sums.Code d) :
    (sigmaPresentation original).second.code (quote original.sums.language pair) =
      quote original.outputs.language (original.unpack pair) := rfl

theorem sigma_pair_infer (original : SigmaPresentation domain) (head : Term domain d)
    (tail : Term original.tailFamily d) :
    (Term.binary (sigmaPresentation original).pair (quoteTerm head) (quoteTerm tail)).inferCode =
      (Term.binary original.pair head tail).inferCode.map (quote original.sums.language) := by
  rw [sigma_pair]
  exact quoteTerm_infer (Term.binary original.pair head tail)

/-- The represented second member lies over the actual first
projection of the quotient pair, in its displayed tail family. -/
theorem sigma_projection_fibre (original : SigmaPresentation domain)
    (pair : (sigmaPresentation original).sumFamily.Code d) :
    original.tail.family.projection.apply
      ((sigmaPresentation original).outputs.denote ((sigmaPresentation original).second.code pair)) =
    (family domain).codes.denote ((sigmaPresentation original).first.code pair) := by
  let lifted := sigmaPresentation original
  exact (congrArg lifted.tail.family.projection.apply (lifted.second.sound pair)).trans
    (lifted.first.sound pair).symm

theorem sigma_unpack_pack (original : SigmaPresentation domain) (tail : (sigmaPresentation original).tailFamily.Code d) :
    (sigmaPresentation original).second.code ((sigmaPresentation original).assembly.code tail) = tail := by
  let lifted := sigmaPresentation original
  apply denote_injective original.outputs.language
  exact (lifted.second.sound (lifted.assembly.code tail)).trans
    ((congrArg lifted.unpackValue.apply (lifted.assembly.sound tail)).trans
      (lifted.unpack_pack (lifted.outputs.denote tail)))

theorem sigma_pack_unpack (original : SigmaPresentation domain) (pair : (sigmaPresentation original).sumFamily.Code d) :
    (sigmaPresentation original).assembly.code ((sigmaPresentation original).second.code pair) = pair := by
  let lifted := sigmaPresentation original
  apply denote_injective original.sums.language
  exact (lifted.assembly.sound (lifted.second.code pair)).trans
    ((congrArg lifted.packValue.apply (lifted.second.sound pair)).trans
      (lifted.pack_unpack (lifted.sums.denote pair)))

/-- The supplied head and tail are recovered literally after the
checked binary constructor. -/
theorem sigma_pair_beta (original : SigmaPresentation domain)
    (head : (family domain).Code d) (tail : (sigmaPresentation original).tailFamily.Code d)
    (ready : (sigmaPresentation original).pair.valid
      ((family domain).codes.denote head) ((sigmaPresentation original).outputs.denote tail)) :
    (sigmaPresentation original).first.code ((sigmaPresentation original).pair.code head tail ready) = head ∧
    (sigmaPresentation original).second.code ((sigmaPresentation original).pair.code head tail ready) = tail := by
  let lifted := sigmaPresentation original
  refine ⟨?_, sigma_unpack_pack original tail⟩
  apply denote_injective domain.codes.language
  exact (lifted.first.sound (lifted.pair.code head tail ready)).trans
    ((congrArg lifted.first.value.apply (lifted.pair.sound head tail ready)).trans
      (lifted.pair_fibre ((family domain).codes.denote head) (lifted.outputs.denote tail) ready))


/-- Projection of a successfully checked pair recovers the literal
codes inferred independently for its two operands. -/
theorem sigma_pair_term_beta (original : SigmaPresentation domain)
    (head : Term (family domain) d) (tail : Term (sigmaPresentation original).tailFamily d)
    {first : (family domain).Code d} {second : (sigmaPresentation original).tailFamily.Code d}
    (readHead : head.inferCode = some first) (readTail : tail.inferCode = some second)
    (ready : (sigmaPresentation original).pair.valid
      ((family domain).codes.denote first) ((sigmaPresentation original).outputs.denote second)) :
    (Term.unary (sigmaPresentation original).first
      (Term.binary (sigmaPresentation original).pair head tail)).inferCode = some first ∧
    (Term.unary (sigmaPresentation original).second
      (Term.binary (sigmaPresentation original).pair head tail)).inferCode = some second := by
  let lifted := sigmaPresentation original
  let paired := Term.binary lifted.pair head tail
  have checked := (lifted.pair.check_iff first second).mpr ready
  have inferred : paired.inferCode = some (lifted.pair.code first second ready) := by
    simp [paired, Term.inferCode, readHead, readTail, checked]
  have beta := sigma_pair_beta original first second ready
  constructor
  · change (paired.inferCode.map lifted.first.code) = some first
    rw [inferred, Option.map_some, beta.1]
  · change (paired.inferCode.map lifted.second.code) = some second
    rw [inferred, Option.map_some, beta.2]

theorem sigma_first_infer (original : SigmaPresentation domain) (pair : Term original.sumFamily d) :
    (Term.unary (sigmaPresentation original).first (quoteTerm pair)).inferCode =
      (Term.unary original.first pair).inferCode.map (quote domain.codes.language) := by
  rw [sigma_first]
  exact quoteTerm_infer (Term.unary original.first pair)

theorem sigma_second_infer (original : SigmaPresentation domain) (pair : Term original.sumFamily d) :
    (Term.unary (sigmaPresentation original).second (quoteTerm pair)).inferCode =
      (Term.unary original.second pair).inferCode.map (quote original.outputs.language) :=
  quoteTerm_infer (Term.unary original.second pair)

theorem sigma_first_reindex (original : SigmaPresentation domain) (pair : (sigmaPresentation original).sumFamily.Code d)
    (sub : CubeSub d e) :
    (family domain).codes.rename ((sigmaPresentation original).first.code pair) sub =
      (sigmaPresentation original).first.code ((sigmaPresentation original).sums.rename pair sub) := by
  rw [sigma_first]
  exact unary_code_reindex original.first pair sub

theorem sigma_second_reindex (original : SigmaPresentation domain) (pair : (sigmaPresentation original).sumFamily.Code d)
    (sub : CubeSub d e) :
    (sigmaPresentation original).outputs.rename ((sigmaPresentation original).second.code pair) sub =
      (sigmaPresentation original).second.code ((sigmaPresentation original).sums.rename pair sub) :=
  unary_code_reindex original.second pair sub

/-- Signed restriction commutes literally with the native paired
code and carries its actual head equation to the new cube. -/
theorem sigma_pair_reindex (original : SigmaPresentation domain)
    (head : (family domain).Code d) (tail : (sigmaPresentation original).tailFamily.Code d)
    (ready : (sigmaPresentation original).pair.valid
      ((family domain).codes.denote head) ((sigmaPresentation original).outputs.denote tail))
    (sub : CubeSub d e) :
    (sigmaPresentation original).sums.rename ((sigmaPresentation original).pair.code head tail ready) sub =
      (sigmaPresentation original).pair.code ((family domain).codes.rename head sub)
        ((sigmaPresentation original).outputs.rename tail sub)
        (by
          rw [(family domain).codes.rename_denote, (sigmaPresentation original).outputs.rename_denote]
          exact (sigmaPresentation original).pair.valid_restrict ready sub) :=
  unary_code_reindex original.assembly tail sub

namespace SigmaQuotientExample

open VertexLabelKernel (Vertex)
open VertexLabelPiKernel (domainFamily)
open VertexLabelSigmaKernel (tail tailCodes tailKernel sumCodes sumKernel)

private abbrev Grade : Bool → Type
  | false => Fin 2
  | true => Fin 4

private instance (grade : Bool) : DecidableEq (Grade grade) := by
  cases grade <;> (unfold Grade; infer_instance)

private def fallback : (grade : Bool) → Grade grade
  | false => 0
  | true => 0

private def payload : (grade : Bool) → Grade grade
  | false => 1
  | true => 3

private def pair (grade : Bool) : Sigma Grade := ⟨grade, payload grade⟩

private noncomputable abbrev original : SigmaPresentation (domainFamily Bool) where
  tail := tail Grade fallback
  formation := .given _
  outputs := tailCodes Grade fallback
  outputKernel := tailKernel Grade fallback
  sums := sumCodes Grade fallback
  sumKernel := sumKernel Grade fallback
  pack := id
  pack_sound _ := rfl
  unpack := id
  unpack_sound _ := rfl

private noncomputable abbrev lifted := sigmaPresentation original

private noncomputable def headTerm : Term (domainFamily Bool) 1 :=
  .compose () (.given fun vertex => vertex 0) .nil

private noncomputable def tailTerm : Term original.tailFamily 1 :=
  .given fun vertex => pair (vertex 0)

private noncomputable def written : Term lifted.sumFamily 1 :=
  .binary lifted.pair (quoteTerm headTerm) (quoteTerm tailTerm)

private def reverse : CubeSub 1 1 := fun index => .literal index false

theorem inferred_pair :
    written.inferCode = some (quote original.sums.language (fun vertex => pair (vertex 0))) :=
  (sigma_pair_infer original headTerm tailTerm).trans rfl

/-- A separately supplied head with the opposite grade is rejected. -/
theorem mismatched_head :
    (Term.binary lifted.pair (quoteTerm (.given fun vertex : Vertex 1 => !vertex 0)) (quoteTerm tailTerm)).inferCode =
      none :=
  (sigma_pair_infer original (.given fun vertex => !vertex 0) tailTerm).trans rfl

theorem inferred_reversal :
    (written.reindex reverse).inferCode =
      some (quote original.sums.language (fun vertex => pair (!vertex 0))) := by
  obtain ⟨code, checked, observed⟩ := written.inferCode_reindex reverse inferred_pair
  have exactCode : code = quote original.sums.language (fun vertex => pair (!vertex 0)) :=
    denote_injective original.sums.language observed
  exact checked.trans (congrArg some exactCode)

end SigmaQuotientExample
end NatCubical.Glue.Sections.FaithfulCodeQuotient

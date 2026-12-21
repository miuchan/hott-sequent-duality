import CubicalNativeDirectedCutElimination
import CubicalLexicalDirectNormalizedPrincipal
import CubicalLexicalDirectCheckedNormalForms

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open FormationCompiler (Comparison Derivation)
open Lexical (SubstitutionContext)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionPath)
open NativeJudgement (InnermostCut)

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
variable {host : Host}

/-- The checker has read the original annotation and checked both
operands at the literal formation selected by that annotation. -/
structure PreparedEquality (host : Host) (written : Expr .formation count scope.dimensionCount)
    (first next : CutSource scope decls) where
  formed : Lexical.TypeReading context
  typeAt : Forms host scope decls written formed
  firstRead : SurfaceReading scope
  nextRead : SurfaceReading scope
  firstAt : Derives host first firstRead
  nextAt : Derives host next nextRead
  left : SurfaceAt scope formed.expected.form
  right : SurfaceAt scope formed.expected.form
  leftSelected : firstRead.coerce host.lexical.conversions formed.expected.form = some left
  rightSelected : nextRead.coerce host.lexical.conversions formed.expected.form = some right

variable {written : Expr .formation count scope.dimensionCount} {first next : CutSource scope decls}

def prepareEquality (host : Host) (written : Expr .formation count scope.dimensionCount)
    (first next : CutSource scope decls) : Option (PreparedEquality host written first next) := do
  let formed ← (infer host scope decls written).attach
  let firstRead ← (eliminate host first).attach
  let nextRead ← (eliminate host next).attach
  let left ← (firstRead.val.coerce host.lexical.conversions formed.val.expected.form).attach
  let right ← (nextRead.val.coerce host.lexical.conversions formed.val.expected.form).attach
  return ⟨formed.val, (infer_iff host scope decls written formed.val).mp formed.property,
    firstRead.val, nextRead.val, eliminate_reflects host first firstRead.val firstRead.property,
    eliminate_reflects host next nextRead.val nextRead.property, left.val, right.val, left.property, right.property⟩

theorem prepareEquality_exact (checked : PreparedEquality host written first next) :
    prepareEquality host written first next = some checked := by
  unfold prepareEquality
  rw [Option.attach_eq_some _ ⟨checked.formed, checked.typeAt.accepts⟩]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Option.attach_eq_some _ ⟨checked.firstRead, checked.firstAt.accepts⟩]
  simp only [Option.bind_some]
  rw [Option.attach_eq_some _ ⟨checked.nextRead, checked.nextAt.accepts⟩]
  simp only [Option.bind_some]
  rw [Option.attach_eq_some _ ⟨checked.left, checked.leftSelected⟩]
  simp only [Option.bind_some]
  rw [Option.attach_eq_some _ ⟨checked.right, checked.rightSelected⟩]
  rfl

theorem PreparedEquality.checkedLeft (checked : PreparedEquality host written first next) :
    Derives host (.ascribeBuilt written first) (.ofDecorated checked.left.term) :=
  .ascribeBuilt checked.typeAt checked.firstAt checked.leftSelected

theorem PreparedEquality.checkedRight (checked : PreparedEquality host written first next) :
    Derives host (.ascribeBuilt written next) (.ofDecorated checked.right.term) :=
  .ascribeBuilt checked.typeAt checked.nextAt checked.rightSelected

private theorem literal_member_eq_iff {type : Small context} (form : Derivation context type)
    (left right : Section type) :
    InferredMember.mk type left form = InferredMember.mk type right form ↔ left = right := by
  constructor
  · intro same
    exact eq_of_heq ((InferredMember.mk.injEq ..).mp same).2.1
  · intro same
    exact congrArg (fun member => InferredMember.mk _ member form) same

/-- Formation has already been checked and is literally shared.
The remaining comparison is equality of sections of that type. -/
theorem PreparedEquality.contextual_iff (checked : PreparedEquality host written first next) :
    ContextualEquality host (.ascribeBuilt written first) (.ascribeBuilt written next) ↔
      checked.left.member = checked.right.member := by
  rw [ContextualEquality.iff_inferredMember_eq checked.checkedLeft checked.checkedRight]
  simp only [SurfaceReading.ofDecorated_inferredMember, SurfaceAt.literalReading, literal_member_eq_iff]

theorem prepareEquality_isSome_iff :
    (prepareEquality host written first next).isSome = true ↔
      (∃ left, Derives host (.ascribeBuilt written first) left) ∧
      (∃ right, Derives host (.ascribeBuilt written next) right) := by
  constructor
  · intro accepted
    obtain ⟨checked, _⟩ := Option.isSome_iff_exists.mp accepted
    exact ⟨⟨_, checked.checkedLeft⟩, ⟨_, checked.checkedRight⟩⟩
  · rintro ⟨⟨_, left⟩, ⟨_, right⟩⟩
    cases left with
    | ascribeBuilt formed firstAt leftSelected =>
      cases right with
      | ascribeBuilt same nextAt rightSelected =>
        have exactForm := Option.some.inj (formed.accepts.symm.trans same.accepts)
        cases exactForm
        have accepted : PreparedEquality host written first next :=
          ⟨_, formed, _, _, firstAt, nextAt, _, _, leftSelected, rightSelected⟩
        rw [prepareEquality_exact accepted]
        rfl

/-- Distinguish failure to check either term from inequality of two
checked terms. The only equality tests are in the actual fibres at
the selected generating cubes of the common expected type. -/
def checkAnnotatedEquality (host : Host) (written : Expr .formation count scope.dimensionCount)
    (first next : CutSource scope decls) (generators : FiniteGenerators context)
    (tests : ∀ checked : PreparedEquality host written first next,
      ∀ site ∈ generators.sites, DecidableEq (checked.formed.expected.type.family.total.At site.1)) : Option Bool :=
  (prepareEquality host written first next).map fun checked =>
    compareSelectedSections generators (tests checked) checked.left.member checked.right.member

theorem checkAnnotatedEquality_exact (generators : FiniteGenerators context)
    (tests : ∀ checked : PreparedEquality host written first next,
      ∀ site ∈ generators.sites, DecidableEq (checked.formed.expected.type.family.total.At site.1)) :
    checkAnnotatedEquality host written first next generators tests = some true ↔
      (∃ left, Derives host (.ascribeBuilt written first) left) ∧
      (∃ right, Derives host (.ascribeBuilt written next) right) ∧
      ContextualEquality host (.ascribeBuilt written first) (.ascribeBuilt written next) := by
  constructor
  · intro passes
    unfold checkAnnotatedEquality at passes
    obtain ⟨checked, _, matched⟩ := Option.map_eq_some_iff.mp passes
    exact ⟨⟨_, checked.checkedLeft⟩, ⟨_, checked.checkedRight⟩,
      checked.contextual_iff.mpr ((compareSelectedSections_exact generators (tests checked) _ _).mp matched)⟩
  · rintro ⟨left, right, same⟩
    obtain ⟨checked, found⟩ := Option.isSome_iff_exists.mp (prepareEquality_isSome_iff.mpr ⟨left, right⟩)
    unfold checkAnnotatedEquality
    rw [found]
    exact congrArg some ((compareSelectedSections_exact generators (tests checked) _ _).mpr
      (checked.contextual_iff.mp same))

theorem checkAnnotatedEquality_rejects_iff (generators : FiniteGenerators context)
    (tests : ∀ checked : PreparedEquality host written first next,
      ∀ site ∈ generators.sites, DecidableEq (checked.formed.expected.type.family.total.At site.1)) :
    checkAnnotatedEquality host written first next generators tests = some false ↔
      (∃ left, Derives host (.ascribeBuilt written first) left) ∧
      (∃ right, Derives host (.ascribeBuilt written next) right) ∧
      ¬ ContextualEquality host (.ascribeBuilt written first) (.ascribeBuilt written next) := by
  have exactTrue := checkAnnotatedEquality_exact generators tests
  have checked : (checkAnnotatedEquality host written first next generators tests).isSome = true ↔
      (∃ left, Derives host (.ascribeBuilt written first) left) ∧
      (∃ right, Derives host (.ascribeBuilt written next) right) := by
    unfold checkAnnotatedEquality
    rw [Option.isSome_map]
    exact prepareEquality_isSome_iff
  constructor
  · intro negative
    have present := checked.mp (by rw [negative]; rfl)
    exact ⟨present.1, present.2, fun equality => by
      have positive := exactTrue.mpr ⟨present.1, present.2, equality⟩
      rw [negative] at positive
      cases positive⟩
  · rintro ⟨left, right, different⟩
    obtain ⟨answer, found⟩ := Option.isSome_iff_exists.mp (checked.mpr ⟨left, right⟩)
    cases answer
    · exact found
    · exact (different (exactTrue.mp found).2.2).elim

/-- Reindex both certified operands by the actual mixed substitution.
Equality in the new scope compares only the pulled sections. -/
theorem PreparedEquality.contextualAfterCut_iff {ctx : SubstitutionContext}
    {written : Expr .formation ctx.n ctx.source.dimensionCount} {first next : CutSource ctx.source ctx.sourceDecls}
    (checked : PreparedEquality host written first next) :
    ContextualEquality host (.cut ctx (.ascribeBuilt written first)) (.cut ctx (.ascribeBuilt written next)) ↔
      checked.left.member.pull ctx.geometry.map = checked.right.member.pull ctx.geometry.map := by
  rw [ContextualEquality.iff_inferredMember_eq (.cut checked.checkedLeft) (.cut checked.checkedRight)]
  simp only [SurfaceReading.pull_reading, SurfaceReading.formation, SurfaceReading.ofDecorated,
    checked.left.formation, checked.right.formation, literal_member_eq_iff]

def checkPreparedAfterCut {ctx : SubstitutionContext}
    {written : Expr .formation ctx.n ctx.source.dimensionCount} {first next : CutSource ctx.source ctx.sourceDecls}
    (checked : PreparedEquality host written first next) (generators : FiniteGenerators ctx.new)
    (tests : ∀ site ∈ generators.sites,
      DecidableEq ((checked.formed.expected.type.reindex ctx.geometry.map).family.total.At site.1)) : Bool :=
  compareSelectedSections generators tests
    (checked.left.member.pull ctx.geometry.map) (checked.right.member.pull ctx.geometry.map)

theorem checkPreparedAfterCut_exact {ctx : SubstitutionContext}
    {written : Expr .formation ctx.n ctx.source.dimensionCount} {first next : CutSource ctx.source ctx.sourceDecls}
    (checked : PreparedEquality host written first next) (generators : FiniteGenerators ctx.new)
    (tests : ∀ site ∈ generators.sites,
      DecidableEq ((checked.formed.expected.type.reindex ctx.geometry.map).family.total.At site.1)) :
    checkPreparedAfterCut checked generators tests = true ↔
      ContextualEquality host (.cut ctx (.ascribeBuilt written first)) (.cut ctx (.ascribeBuilt written next)) :=
  (compareSelectedSections_exact generators tests _ _).trans checked.contextualAfterCut_iff.symm

/-- An actual mixed substitution that is surjective on every cube
reflects the same comparison at the original expected formation. -/
theorem PreparedEquality.contextualAfterSurjectiveCut_iff {ctx : SubstitutionContext}
    {written : Expr .formation ctx.n ctx.source.dimensionCount} {first next : CutSource ctx.source ctx.sourceDecls}
    (checked : PreparedEquality host written first next)
    (surjective : ∀ {d} (site : ctx.old.At d), ∃ localSite : ctx.new.At d, ctx.geometry.map.apply localSite = site) :
    ContextualEquality host (.cut ctx (.ascribeBuilt written first)) (.cut ctx (.ascribeBuilt written next)) ↔
      ContextualEquality host (.ascribeBuilt written first) (.ascribeBuilt written next) := by
  rw [checked.contextualAfterCut_iff, checked.contextual_iff]
  constructor
  · intro exactPull
    apply section_eq_of_member
    apply Map.equal_of_apply_eq
    intro d site
    obtain ⟨localSite, rfl⟩ := surjective site
    let comparison := Comparison.canonical checked.formed.expected.type ctx.geometry.map
    have left := Section.recover_compares comparison checked.left.member localSite
    have right := Section.recover_compares comparison checked.right.member localSite
    exact left.symm.trans ((congrArg
      (fun localSection => comparison.map.value.apply (localSection.member.apply localSite)) exactPull).trans right)
  · intro same
    exact congrArg (fun sectionValue => sectionValue.pull ctx.geometry.map) same

/-- Compare by the full checked readings of the two reached native
normal proofs. The rule trees of the proofs may carry different
evidence for the same section. -/
theorem PreparedEquality.nativeReadbacks (checked : PreparedEquality host written first next) :
    ∃ (lt : NativeTrace.OfReading (.ofDecorated checked.left.term) (CutSource.ascribeBuilt written first).explicitCuts)
      (rt : NativeTrace.OfReading (.ofDecorated checked.right.term) (CutSource.ascribeBuilt written next).explicitCuts)
      (lhs : ParameterDecorated scope (SurfaceReading.ofDecorated checked.left.term).member)
      (rhs : ParameterDecorated scope (SurfaceReading.ofDecorated checked.right.term).member),
      ReductionPath InnermostCut lt.proof lhs.read.allowCuts ∧
      ReductionPath InnermostCut rt.proof rhs.read.allowCuts ∧
      (∀ candidate, ¬ InnermostCut lhs.read.allowCuts candidate) ∧
      (∀ candidate, ¬ InnermostCut rhs.read.allowCuts candidate) ∧
      (ContextualEquality host (.ascribeBuilt written first) (.ascribeBuilt written next) ↔
        lhs.inferredMember = rhs.inferredMember) := by
  obtain ⟨leftTrace, lhs, leftPath, leftNormal, leftExact, _⟩ := checked.checkedLeft.directed_native_cutReadback
  obtain ⟨rightTrace, rhs, rightPath, rightNormal, rightExact, _⟩ := checked.checkedRight.directed_native_cutReadback
  refine ⟨leftTrace, rightTrace, lhs, rhs, leftPath, rightPath, leftNormal, rightNormal, ?_⟩
  rw [leftExact, rightExact]
  exact ContextualEquality.iff_inferredMember_eq checked.checkedLeft checked.checkedRight

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

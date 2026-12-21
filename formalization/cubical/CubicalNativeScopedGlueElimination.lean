import CubicalNativeScopedPathApplication

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.ScopedGlueElimination

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open GeneratedFormation (Names Resolver Certificate certify certify_complete)
open NativeCutProof (GlueBeta glueRedex)
open NativeCutProof.NatNormalization
open FiniteOrdinaryNormalization (Execution)
open ScopedPathApplication (Selected)
open SimpleFunctions (ReductionPath)

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c} {a : Section A}
variable {names : Names} (forms : Resolver names)

private def glueFields : GeneratedFormation.Packed →
    Option (GeneratedFormation.Packed × GeneratedFormation.Packed × GeneratedFormation.Payload)
  | ⟨_, ⟨_, .glue (input := input) base part extension⟩⟩ =>
    some (GeneratedFormation.pack base, GeneratedFormation.pack part, .glue input extension)
  | _ => none

private theorem sameDerivation {old : Presheaf.{0}} {B : Small old}
    {x y : Derivation old B} (same : GeneratedFormation.pack x = GeneratedFormation.pack y) : x = y := by
  have typed := eq_of_heq (Sigma.mk.inj same).2
  exact eq_of_heq (ExpectedType.mk.inj typed).2

/-- Equality of registered Glue formations retains the exact input,
    face and chosen extension, as well as both local derivations. -/
theorem formation_eq {left right : DependentGlue.Formation c}
    (same : GeneratedFormation.pack left.tree = GeneratedFormation.pack right.tree) : left = right := by
  obtain ⟨input, base, part, extension⟩ := left
  obtain ⟨nextInput, nextBase, nextPart, nextExtension⟩ := right
  have keys := congrArg glueFields same
  change some (GeneratedFormation.pack base, GeneratedFormation.pack part, GeneratedFormation.Payload.glue input extension) =
    some (GeneratedFormation.pack nextBase, GeneratedFormation.pack nextPart,
      GeneratedFormation.Payload.glue nextInput nextExtension) at keys
  have fields := Option.some.inj keys
  obtain ⟨_, inputEq, extensionEq⟩ := GeneratedFormation.Payload.glue.inj (congrArg (fun field => field.2.2) fields)
  have inputSame : input = nextInput := eq_of_heq inputEq
  subst nextInput
  have basePacked : GeneratedFormation.pack base = GeneratedFormation.pack nextBase :=
    congrArg (fun field : GeneratedFormation.Packed × GeneratedFormation.Packed × GeneratedFormation.Payload => field.1) fields
  have partPacked : GeneratedFormation.pack part = GeneratedFormation.pack nextPart :=
    congrArg (fun field : GeneratedFormation.Packed × GeneratedFormation.Packed × GeneratedFormation.Payload => field.2.1) fields
  have baseSame : base = nextBase := sameDerivation basePacked
  have partSame : part = nextPart := sameDerivation partPacked
  have extensionSame : extension = nextExtension := eq_of_heq extensionEq
  subst nextBase
  subst nextPart
  subst nextExtension
  rfl

private theorem base_known (formed : DependentGlue.Formation c) {key : Certificate names formed.tree}
    (found : certify forms formed.tree = some key) : (certify forms formed.base).isSome = true := by
  obtain ⟨input, base, part, extension⟩ := formed
  cases head : certify forms base with
  | none => simp only [DependentGlue.Formation.tree, certify, Option.bind_eq_bind, head, Option.bind_none,
      reduceCtorEq] at found
  | some _ => rfl

/-- Both premises are retained at the actual base and face-selected
    local types of the native introduction. -/
structure Introduction (scope : Telescope c n) where
  formed : DependentGlue.Formation c
  whole : Section formed.input.base
  side : Section formed.input.part
  base : NativeJudgement false scope whole
  part : NativeJudgement false (.face scope formed.input.face) side
  fits : DependentGlue.Compatible formed.input whole side

abbrev Introduction.operand (intro : Introduction scope) : NativeCutProof scope :=
  pack (.glue intro.formed intro.base.allowCuts intro.part.allowCuts intro.fits)

def readIntroduction : {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} →
    {A : Small c} → {a : Section A} → (proof : NativeJudgement true scope a) →
    Option {intro : Introduction scope // intro.operand = pack proof}
  | _, _, _, _, _, .glue formed base part valid => do
    let left ← AutomaticOrdinary.cutFree base
    let right ← AutomaticOrdinary.cutFree part
    return ⟨⟨formed, _, _, left.val, right.val, valid⟩, by
      change pack (.glue formed left.val.allowCuts right.val.allowCuts valid) = pack (.glue formed base part valid)
      rw [left.property, right.property]⟩
  | _, _, _, _, _, _ => none

private theorem read_literal {formed : DependentGlue.Formation c}
    {whole : Section formed.input.base} {side : Section formed.input.part}
    (base : NativeJudgement false scope whole) (part : NativeJudgement false (.face scope formed.input.face) side)
    (valid : DependentGlue.Compatible formed.input whole side) :
    readIntroduction (.glue formed base.allowCuts part.allowCuts valid) =
      some ⟨⟨formed, whole, side, base, part, valid⟩, rfl⟩ := by
  simp only [readIntroduction, AutomaticOrdinary.cutFree_replays, Option.bind_eq_bind, Option.bind_some]
  rfl

/-- A checked Glue head is indexed by the whole original elimination
    proof, including its actual introduction and both premises. -/
inductive Head : NativeCutProof scope → Type 1 where
  | checked (formed : DependentGlue.Formation c)
      {whole : Section formed.input.base} {side : Section formed.input.part}
      (base : NativeJudgement false scope whole)
      (part : NativeJudgement false (.face scope formed.input.face) side)
      (valid : DependentGlue.Compatible formed.input whole side)
      (selected : base.formation = formed.base) :
      Head (glueRedex formed base part valid)

private def aligned (formed : DependentGlue.Formation c) {member : Section formed.type}
    (operand : NativeJudgement true scope member) (intro : Introduction scope)
    (sourceRead : intro.operand = pack operand) (same : intro.formed = formed)
    (baseRead : intro.base.formation = intro.formed.base) :
    Head (pack (.unglue formed operand)) := by
  subst formed
  have fields := NativeCutProof.mk.inj sourceRead
  have membership : DependentGlue.introduce intro.formed.input intro.formed.extension
      intro.whole intro.side intro.fits = member := eq_of_heq fields.2.1
  subst member
  have proofRead : NativeJudgement.glue intro.formed intro.base.allowCuts intro.part.allowCuts intro.fits = operand :=
    eq_of_heq fields.2.2
  subst operand
  exact .checked intro.formed intro.base intro.part intro.fits baseRead

/-- Compare the exact checked Glue formations through their registered
    descriptors, then match the base proof against the selected base
    formation before admitting the whole elimination. -/
def expose : {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} →
    {A : Small c} → {a : Section A} → (proof : NativeJudgement true scope a) → Option (Head (pack proof))
  | _, _, _, _, _, .unglue formed operand => do
    let intro ← readIntroduction operand
    let wanted ← certify forms formed.tree
    let actual ← certify forms intro.val.formed.tree
    if agrees : actual.compare wanted = true then
      let same := formation_eq ((actual.compare_iff wanted).mp agrees)
      let found ← certify forms intro.val.base.formation
      let required ← certify forms intro.val.formed.base
      match found.decideFormation required with
      | isFalse _ => none
      | isTrue baseRead => some (aligned formed operand intro.val intro.property same baseRead)
    else none
  | _, _, _, _, _, _ => none

set_option allowUnsafeReducibility true in
attribute [local reducible] pack

/-- A literal admitted Glue introduction is detected by the finite
    formation registrations. This returns the exact indexed witness. -/
theorem expose_checked (formed : DependentGlue.Formation c)
    {whole : Section formed.input.base} {side : Section formed.input.part}
    (base : NativeJudgement false scope whole) (part : NativeJudgement false (.face scope formed.input.face) side)
    (valid : DependentGlue.Compatible formed.input whole side)
    (selected : base.formation = formed.base)
    (complete : forms.Complete) (named : Certificate names formed.tree) :
    expose forms (glueRedex formed base part valid).proof = some (.checked formed base part valid selected) := by
  obtain ⟨key, found⟩ := Option.isSome_iff_exists.mp (certify_complete forms complete named)
  obtain ⟨required, requiredFound⟩ := Option.isSome_iff_exists.mp (base_known forms formed found)
  obtain ⟨baseKey, baseFound⟩ := Option.isSome_iff_exists.mp
    (certify_complete forms complete (selected.symm ▸ required))
  simp only [glueRedex, expose, read_literal, found, Option.bind_eq_bind, Option.bind_some]
  rw [dite_eq_left ((key.compare_iff key).mpr rfl)]
  rw [baseFound, requiredFound]
  simp only [Option.bind_some]
  split
  · rename_i refused _
    exact (refused selected).elim
  · rfl

theorem glue_exact {first next : NativeCutProof scope} (step : GlueBeta first next) :
    Integrated.Exact first next :=
  .inl (.inl (step.contextual.imp id (fun moved =>
    moved.weakenRoots (larger := Rebuilt.exactRoots) (fun root => .inl (.inl root)))))

def Head.target {source : NativeCutProof scope} : Head source → NativeCutProof scope
  | .checked _ base _ _ _ => pack base.allowCuts

theorem Head.beta {source : NativeCutProof scope} (head : Head source) : GlueBeta source head.target := by
  cases head with
  | checked formed base part valid selected => exact .checked formed base part valid selected

def Head.selected {source : NativeCutProof scope} (head : Head source) : Selected source :=
  ⟨head.target, glue_exact head.beta⟩

def find (source : NativeCutProof scope) : Option (Selected source) :=
  (expose forms source.proof).map Head.selected

/-- Emit the original exact Glue contraction at any native proof
    premise. The residual scheduler supplies the enclosing frame. -/
def hints : ResidualReceiptDiscovery.Hints := fun proof =>
  (expose forms proof).map fun head =>
    CertifiedResidualReplay.PrefixReceipt.ofPacked (.single (glue_exact head.beta)) (fun same => by
      have progress := head.beta.treeSize_lt
      rw [← same] at progress
      exact (Nat.lt_irrefl _) progress)

theorem hints_ready_iff (proof : NativeJudgement true scope a) :
    ResidualReceiptDiscovery.ready (hints forms) proof ↔ (expose forms proof).isSome = true := by
  unfold ResidualReceiptDiscovery.ready hints
  rw [Option.isSome_map]

/-- Perform the chosen Glue contraction and normalize the actual
    resulting base proof with the scoped evaluator. -/
def execute (source : NativeCutProof scope) : Option (Execution source.proof) :=
  (find forms source).bind (ScopedPathApplication.follow forms)

theorem execute_complete (complete : forms.Complete)
    {source target : NativeCutProof scope} {selected : Selected source}
    (choice : find forms source = some selected)
    (plan : ScopedOrdinaryNormalization.Plan names selected.target.proof target) :
    ∃ result, execute forms source = some result ∧ pack result.reduct = target := by
  obtain ⟨result, found, same⟩ := ScopedPathApplication.follow_complete forms complete selected plan
  exact ⟨result, by simp only [execute, choice, Option.bind_some, found], same⟩

/-- At a registered literal elimination the scoped continuation can
    start at the original checked base, without a separate membership
    claim about the search result. -/
theorem execute_checked (formed : DependentGlue.Formation c)
    {whole : Section formed.input.base} {side : Section formed.input.part}
    (base : NativeJudgement false scope whole) (part : NativeJudgement false (.face scope formed.input.face) side)
    (valid : DependentGlue.Compatible formed.input whole side)
    (selected : base.formation = formed.base)
    (complete : forms.Complete) (named : Certificate names formed.tree)
    {target : NativeCutProof scope}
    (plan : ScopedOrdinaryNormalization.Plan names base.allowCuts target) :
    ∃ result, execute forms (glueRedex formed base part valid) = some result ∧ pack result.reduct = target := by
  let head := Head.checked formed base part valid selected
  have chosen : find forms (glueRedex formed base part valid) = some head.selected := by
    simp only [find, expose_checked forms formed base part valid selected complete named, Option.map_some, head]
  exact execute_complete forms complete chosen plan

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.ScopedGlueElimination

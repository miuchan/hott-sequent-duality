import CubicalNativeUnifiedFormationCertificates
import CubicalLexicalDirectGuardQuotientSelection

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.ExtendedHeadDecision

open BoundSides (Dimension)
open CutBoundary (KanPremises FullWall)
open DependentPaths (Ambient)
open NativeCutProof.NatNormalization (strategyRoots)
open NativeCutProof.NatNormalization.PartialPrincipalSearch (Query)
open NativeCutProof.NatNormalization.PrincipalHeadDecision (lambdaQuery kanQuery)
open NativeJudgement.StepSearch (Inspection)
open Russell.UATransport (intervalProduct)
open ScheduledRussellProducts (Small)
open Scoped (Read)
open WrittenNat (Recognizer checkNat recReading chosenMethods)

variable {c : Presheaf.{0}} {n width : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
  {host : Host} {recognizer : Recognizer}

/-- The real checked recursor, with the old source of each method
retained in its actual dependent telescope. -/
structure RecursorHead (host : Host) (recognizer : Recognizer) (decls : VariableDeclarations scope)
    (motive : Source (.russell .formation) (n + 1) scope.dimensionCount)
    (base : Source .check n scope.dimensionCount) (step : Source .check (n + 2) scope.dimensionCount)
    (input : Source .synth n scope.dimensionCount) where
  family : Lexical.TypeReading (natural c).family.total
  atZero : SurfaceAt scope (.pull family.expected.form zero.member)
  atStep : SurfaceAt (stepScope scope family.expected.type) (.pull family.expected.form (stepIndex family.expected.type))
  argument : SurfaceReading scope
  natMember : Read scope
  motiveAt : Derives host recognizer (_decls := decls.termExtension (naturalForm c)) motive (.russell .formation) family
  zeroAt : Derives host recognizer (_decls := decls) base (.check ⟨⟨_, .pull family.expected.form zero.member⟩, none⟩) atZero
  stepAt : Derives host recognizer (_decls := stepDecls decls family.expected.form) step
    (.check ⟨⟨_, .pull family.expected.form (stepIndex family.expected.type)⟩, none⟩) atStep
  inputAt : Derives host recognizer (_decls := decls) input .synth argument
  recognized : checkNat recognizer argument = some natMember

namespace RecursorHead

variable {motive : Source (.russell .formation) (n + 1) scope.dimensionCount}
  {base : Source .check n scope.dimensionCount} {step : Source .check (n + 2) scope.dimensionCount}
  {input : Source .synth n scope.dimensionCount}

abbrev reading (head : RecursorHead host recognizer decls motive base step input) : SurfaceReading scope :=
  recReading head.family.expected.form head.atZero head.atStep head.natMember

theorem accepts (head : RecursorHead host recognizer decls motive base step input) :
    Derives host recognizer (_decls := decls) (.recursor motive base step input) .synth head.reading :=
  .recursor head.motiveAt head.zeroAt head.stepAt head.inputAt head.recognized

/-- Read the original generated operand premises and retain their
acceptance judgments. There is no generic native-head oracle. -/
noncomputable def check (host : Host) (recognizer : Recognizer) (decls : VariableDeclarations scope)
    (motive : Source (.russell .formation) (n + 1) scope.dimensionCount)
    (base : Source .check n scope.dimensionCount) (step : Source .check (n + 2) scope.dimensionCount)
    (input : Source .synth n scope.dimensionCount) :
    Option (RecursorHead host recognizer decls motive base step input) := do
  let family ← (run host recognizer (.term scope (natural c)) (decls.termExtension (naturalForm c))
    motive (.russell .formation)).attach
  let expected := family.val.expected
  let initial ← (run host recognizer scope decls base (.check ⟨⟨_, .pull expected.form zero.member⟩, none⟩)).attach
  let next ← (run host recognizer (stepScope scope expected.type) (stepDecls decls expected.form)
    step (.check ⟨⟨_, .pull expected.form (stepIndex expected.type)⟩, none⟩)).attach
  let argument ← (run host recognizer scope decls input .synth).attach
  let natural ← (checkNat recognizer argument.val).attach
  return ⟨family.val, initial.val, next.val, argument.val, natural.val,
    (run_iff host recognizer _ _ _).mp family.property,
    (run_iff host recognizer _ _ _).mp initial.property,
    (run_iff host recognizer _ _ _).mp next.property,
    (run_iff host recognizer _ _ _).mp argument.property, natural.property⟩

theorem check_complete (head : RecursorHead host recognizer decls motive base step input) :
    check host recognizer decls motive base step input = some head := by
  unfold check
  rw [Option.attach_eq_some _ ⟨head.family, (run_iff _ _ _ _ _).mpr head.motiveAt⟩]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Option.attach_eq_some _ ⟨head.atZero, (run_iff _ _ _ _ _).mpr head.zeroAt⟩]
  simp only [Option.bind_some]
  rw [Option.attach_eq_some _ ⟨head.atStep, (run_iff _ _ _ _ _).mpr head.stepAt⟩]
  simp only [Option.bind_some]
  rw [Option.attach_eq_some _ ⟨head.argument, (run_iff _ _ _ _ _).mpr head.inputAt⟩]
  simp only [Option.bind_some, Option.attach_eq_some _ ⟨head.natMember, head.recognized⟩]
  cases head
  rfl

theorem check_reads (host : Host) (recognizer : Recognizer) (decls : VariableDeclarations scope)
    (motive : Source (.russell .formation) (n + 1) scope.dimensionCount)
    (base : Source .check n scope.dimensionCount) (step : Source .check (n + 2) scope.dimensionCount)
    (input : Source .synth n scope.dimensionCount) :
    (check host recognizer decls motive base step input).map reading =
      run host recognizer scope decls (.recursor motive base step input) .synth := by
  cases selected : check host recognizer decls motive base step input with
  | none =>
    cases accepted : run host recognizer scope decls (.recursor motive base step input) .synth with
    | none => rfl
    | some output =>
      have derives := (run_iff host recognizer _ _ _).mp accepted
      cases derives with
      | recursor motiveAt zeroAt stepAt argumentAt recognized =>
        rw [check_complete ⟨_, _, _, _, _, motiveAt, zeroAt, stepAt, argumentAt, recognized⟩] at selected
        contradiction
  | some head => exact ((run_iff host recognizer _ _ _).mpr head.accepts).symm

/-- Emit a deterministic native head consultation for the exact
generated recursor reading. The actual converted or otherwise checked
scrutinee participates in the native lambda cut. -/
def answer (head : RecursorHead host recognizer decls motive base step input) :
    Inspection strategyRoots.moves (NativeCutProof.ofReading head.reading).proof :=
  let form := head.family.expected.form
  let methods := chosenMethods form head.atZero head.atStep
  let argument := head.natMember.proof.normalizeCuts
  let proof := pack (eliminateProof form methods head.natMember.proof)
  let transported := NativeCutProof.ofReading_normalReading proof
  Eq.rec (motive := fun arrival _ => Inspection strategyRoots.moves arrival.proof)
    (lambdaQuery (naturalForm c) form (.supplied form methods.recursor) argument (.isTrue rfl)) transported.symm

end RecursorHead

/-- The unified checking premises and the selected whole-wall table
are kept together, before the original result is emitted. -/
structure KanHead (host : Host) (recognizer : Recognizer) (decls : VariableDeclarations scope)
    (family : Source (.russell .formation) n (scope.dimensionCount + 1)) (cap : Source .synth n scope.dimensionCount)
    (guards : Fin width → Dimension scope.dimensionCount) (walls : Fin width → Source .synth n (scope.dimensionCount + 1)) where
  ambient : Lexical.TypeReading (intervalProduct c)
  lower : SurfaceReading scope
  sides : (i : Fin width) → SurfaceReading (.dimension (.face scope (WrittenFace.ofScoped scope (guards i)).interpret.face))
  familyAt : Derives host recognizer (_decls := decls.dimensionExtension) family (.russell .formation) ambient
  capAt : Derives host recognizer (_decls := decls) cap .synth lower
  wallsAt : ∀ i, Derives host recognizer (_decls := (decls.faceExtension
    (WrittenFace.ofScoped scope (guards i)).interpret.face).dimensionExtension) (walls i) .synth (sides i)
  boundary : KanPremises host.lexical ambient lower ⟨width, fun i => WrittenFace.ofScoped scope (guards i), sides⟩

namespace KanHead

variable {family : Source (.russell .formation) n (scope.dimensionCount + 1)}
  {cap : Source .synth n scope.dimensionCount} {guards : Fin width → Dimension scope.dimensionCount}
  {walls : Fin width → Source .synth n (scope.dimensionCount + 1)}

abbrev reading (head : KanHead host recognizer decls family cap guards walls) := head.boundary.result

theorem accepts (head : KanHead host recognizer decls family cap guards walls) :
    Derives host recognizer (_decls := decls) (.compose family cap guards walls) .synth head.reading :=
  .compose head.familyAt head.capAt head.wallsAt head.boundary

/-- Retain the proof-producing checks performed by the unified
compiler, reading each wall in the same restricted dimension context. -/
noncomputable def check (host : Host) (recognizer : Recognizer) (decls : VariableDeclarations scope)
    (family : Source (.russell .formation) n (scope.dimensionCount + 1)) (cap : Source .synth n scope.dimensionCount)
    (guards : Fin width → Dimension scope.dimensionCount) (walls : Fin width → Source .synth n (scope.dimensionCount + 1)) :
    Option (KanHead host recognizer decls family cap guards walls) := do
  let ambient ← (run host recognizer scope.dimension decls.dimensionExtension family (.russell .formation)).attach
  let lower ← (run host recognizer scope decls cap .synth).attach
  let sides ← (allTable (fun i =>
    let face := (WrittenFace.ofScoped scope (guards i)).interpret.face
    run host recognizer (scope.face face).dimension (decls.faceExtension face).dimensionExtension (walls i) .synth)).attach
  let boundary ← checkKanPremises host.lexical ambient.val lower.val ⟨width, fun i => WrittenFace.ofScoped scope (guards i), sides.val⟩
  return ⟨ambient.val, lower.val, sides.val,
    (run_iff host recognizer _ _ _).mp ambient.property, (run_iff host recognizer _ _ _).mp lower.property,
    fun i => (run_iff host recognizer _ _ _).mp (allTable_get sides.property i), boundary⟩

theorem check_complete (head : KanHead host recognizer decls family cap guards walls) :
    check host recognizer decls family cap guards walls = some head := by
  have rows := allTable_complete _ head.sides (fun i => (run_iff host recognizer _ _ _).mpr (head.wallsAt i))
  unfold check
  rw [Option.attach_eq_some _ ⟨head.ambient, (run_iff _ _ _ _ _).mpr head.familyAt⟩]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Option.attach_eq_some _ ⟨head.lower, (run_iff _ _ _ _ _).mpr head.capAt⟩]
  simp only [Option.bind_some]
  rw [Option.attach_eq_some _ ⟨head.sides, rows⟩]
  simp only [Option.bind_some, checkKanPremises_complete head.boundary]
  cases head
  rfl

theorem check_reads (host : Host) (recognizer : Recognizer) (decls : VariableDeclarations scope)
    (family : Source (.russell .formation) n (scope.dimensionCount + 1)) (cap : Source .synth n scope.dimensionCount)
    (guards : Fin width → Dimension scope.dimensionCount) (walls : Fin width → Source .synth n (scope.dimensionCount + 1)) :
    (check host recognizer decls family cap guards walls).map reading =
      run host recognizer scope decls (.compose family cap guards walls) .synth := by
  cases selected : check host recognizer decls family cap guards walls with
  | none =>
    cases accepted : run host recognizer scope decls (.compose family cap guards walls) .synth with
    | none => rfl
    | some output =>
      have derives := (run_iff host recognizer _ _ _).mp accepted
      cases derives with
      | compose familyAt capAt wallsAt boundary =>
        rw [check_complete ⟨_, _, _, familyAt, capAt, wallsAt, boundary⟩] at selected
        contradiction
  | some head => exact ((run_iff host recognizer _ _ _).mpr head.accepts).symm

/-- Exhaust the original native wall table with a finite test on
each actual written guard. Independent quotient probes are permitted
at each row. -/
def answer (head : KanHead host recognizer decls family cap guards walls)
    (probes : ∀ i, GuardQuotient (WrittenFace.ofScoped scope (guards i))) :
    Inspection strategyRoots.moves (NativeCutProof.ofReading head.reading).proof :=
  kanQuery (host := host) decls head.boundary (fun i => (probes i).decides)

end KanHead

private def glueBaseExpected {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A} :
    NativeJudgement true s a → Option (ExpectedType c)
  | .glue _ base _ _ => some ⟨_, base.formation⟩
  | _ => none

private def unglueExpected {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A} :
    NativeJudgement true s a → Prop
  | .unglue formed introduction => glueBaseExpected introduction = some ⟨_, formed.base⟩
  | _ => True

private theorem allowCuts_formation {A : Small c} {a : Section A}
    (proof : NativeJudgement false scope a) : proof.allowCuts.formation = proof.formation := by
  rw [← proof.allowCuts.eliminate_formation, NativeJudgement.allowCuts_eliminate]

open NativeCutProof (ComputedPathBeta OrdinaryBeta DeclaredPathRoot GlueBeta KanFullBeta glueRedex)
open NativeCutProof.NatNormalization (LeafRoot)

private theorem packed_unglueExpected {first next : NativeCutProof scope}
    (move : (((ComputedPathBeta first next ∨ OrdinaryBeta first next) ∨ DeclaredPathRoot first next) ∨
      (GlueBeta first next ∨ KanFullBeta first next)) ∨ LeafRoot first next) : unglueExpected first.proof := by
  rcases move with (((computed | ordinary) | declared) | (glue | kan)) | nat
  · cases computed; exact True.intro
  · cases ordinary <;> exact True.intro
  · cases declared <;> exact True.intro
  · cases glue with
    | checked formed base part fits selected =>
      exact congrArg (fun form => some (ExpectedType.mk _ form)) ((allowCuts_formation base).trans selected)
    | identity formed base part fits selected => rfl
  · cases kan; exact True.intro
  · cases nat <;> exact True.intro

/-- Both actual Glue rules require the given introduction proof to
select the literal base formation. The identity special case cannot
rescue a mismatch at this immediate native redex. -/
def checkGlue (formed : DependentGlue.Formation c) {whole : Section formed.input.base}
    {side : Section formed.input.part} (base : NativeJudgement false scope whole)
    (part : NativeJudgement false (.face scope formed.input.face) side)
    (fits : DependentGlue.Compatible formed.input whole side) (decide : Decidable (base.formation = formed.base)) :
    Inspection strategyRoots.moves (glueRedex formed base part fits).proof :=
  match decide with
  | .isTrue selected =>
    NativeCutProof.NatNormalization.PrincipalHeadDecision.glueHit formed base part fits selected
  | .isFalse refused => .absent fun _ step => by
    have founded := packed_unglueExpected (first := glueRedex formed base part fits) step
    change some (ExpectedType.mk _ base.allowCuts.formation) = some (ExpectedType.mk _ formed.base) at founded
    have forms := eq_of_heq (ExpectedType.mk.inj (Option.some.inj founded)).2
    exact refused ((allowCuts_formation base).symm.trans forms)

section Exposure

open NativeCutProof (computedPathRedex declaredPathRedex)
open GeneratedFormation (Names Resolver certify)
open NativeCutProof.NatNormalization.PrincipalHeadDecision (computedPathQuery declaredPathQuery)

/-- Local evidence at the literal typed proof head. Converted or
otherwise unrecovered heads can be left pending by the caller. -/
inductive Exposure : {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} →
    {A : Small c} → {a : Section A} → NativeJudgement true scope a → Type 1
  | computedPath {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {ambient : Ambient c} {value : Section ambient}
      (body : NativeJudgement false scope.dimension value) (position : Map c DependentPaths.Interval) :
      Exposure (computedPathRedex body position).proof
  | declaredPath {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {ambient : Ambient c} {value : Section ambient}
      {ends : DependentPaths.Endpoints ambient} (boundary : ∀ side, NativeJudgement false scope (ends side))
      (body : NativeJudgement false scope.dimension value) (fit : DependentPaths.BoundaryMatches value ends)
      (position : Map c DependentPaths.Interval) :
      Exposure (declaredPathRedex boundary body fit position).proof
  | glue {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n}
      (formed : DependentGlue.Formation c) {whole : Section formed.input.base} {side : Section formed.input.part}
      (base : NativeJudgement false scope whole) (part : NativeJudgement false (.face scope formed.input.face) side)
      (fits : DependentGlue.Compatible formed.input whole side) :
      Exposure (glueRedex formed base part fits).proof
  | kan {c : Presheaf.{0}} {n width : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {host : Host} {recognizer : Recognizer}
      {family : Source (.russell .formation) n (scope.dimensionCount + 1)} {cap : Source .synth n scope.dimensionCount}
      {guards : Fin width → Dimension scope.dimensionCount} {walls : Fin width → Source .synth n (scope.dimensionCount + 1)}
      (head : KanHead host recognizer decls family cap guards walls)
      (probes : ∀ i, GuardQuotient (WrittenFace.ofScoped scope (guards i))) :
      Exposure (NativeCutProof.ofReading head.reading).proof
  | nat {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
      {host : Host} {recognizer : Recognizer}
      {motive : Source (.russell .formation) (n + 1) scope.dimensionCount}
      {base : Source .check n scope.dimensionCount} {step : Source .check (n + 2) scope.dimensionCount}
      {input : Source .synth n scope.dimensionCount}
      (head : RecursorHead host recognizer decls motive base step input) :
      Exposure (NativeCutProof.ofReading head.reading).proof

def Exposure.answer {names : Names} (resolve : Resolver names) {A : Small c} {a : Section A}
    {before : NativeJudgement true scope a} : Exposure before → Option (Inspection strategyRoots.moves before)
  | .computedPath body position => some (computedPathQuery body position)
  | .declaredPath boundary body fit position => some (declaredPathQuery boundary body fit position)
  | .glue formed base part fits => do
    let recorded ← certify resolve base.formation
    let wanted ← certify resolve formed.base
    return checkGlue formed base part fits (recorded.decideFormation wanted)
  | .kan head probes => some (head.answer probes)
  | .nat head => some head.answer

abbrev Expose :=
  ∀ {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c} {a : Section A}
    (proof : NativeJudgement true scope a), Option (Exposure proof)

/-- Use checked generated evidence in the partial strategy. A
declined exposure or unresolved canonical name does not count as
proof that the head is irreducible. -/
def query {names : Names} (resolve : Resolver names) (expose : Expose) : Query :=
  fun before _ => (expose before).bind (Exposure.answer resolve)

def Exposure.Registered (names : Names) {A : Small c} {a : Section A} {before : NativeJudgement true scope a} :
    Exposure before → Prop
  | .glue formed base _ _ => Nonempty (GeneratedFormation.Certificate names base.formation) ∧
      Nonempty (GeneratedFormation.Certificate names formed.base)
  | _ => True

theorem Exposure.answer_complete {names : Names} (resolve : Resolver names) (complete : resolve.Complete)
    {A : Small c} {a : Section A} {before : NativeJudgement true scope a}
    (head : Exposure before) (registered : head.Registered names) :
    (head.answer resolve).isSome = true := by
  cases head with
  | computedPath => rfl
  | declaredPath => rfl
  | kan => rfl
  | nat => rfl
  | glue formed base part fit =>
    obtain ⟨⟨recorded⟩, ⟨required⟩⟩ := registered
    obtain ⟨_, actualFound⟩ := Option.isSome_iff_exists.mp (GeneratedFormation.certify_complete resolve complete recorded)
    obtain ⟨_, requiredFound⟩ := Option.isSome_iff_exists.mp (GeneratedFormation.certify_complete resolve complete required)
    simp [Exposure.answer, actualFound, requiredFound]

theorem query_complete_at {names : Names} (resolve : Resolver names) (complete : resolve.Complete)
    (expose : Expose) {A : Small c} {a : Section A} {before : NativeJudgement true scope a}
    (eligible : NativeCutProof.NatNormalization.principalHead before = true) {head : Exposure before}
    (selected : expose before = some head) (registered : head.Registered names) :
    (query resolve expose before eligible).isSome = true := by
  change ((expose before).bind (Exposure.answer resolve)).isSome = true
  rw [selected, Option.bind_some]
  exact head.answer_complete resolve complete registered

end Exposure

abbrev generatedGuard (scope : Telescope c n) (expression : Dimension scope.dimensionCount) :=
  WrittenFace.ofScoped scope expression

/-- Generated faces inspect only dimension coordinates. A section of a
new term declaration suffices to preserve a finite quotient for an old
guard, even if the extended presheaf has infinitely many elements. -/
def extendTermGuard {A : Small c} (member : Section A) (expression : Dimension scope.dimensionCount)
    (prior : GuardQuotient (generatedGuard scope expression)) :
    GuardQuotient (generatedGuard (.term scope A) expression) where
  image := prior.image
  probes := prior.probes
  projection := A.family.projection.thenMap prior.projection
  onto site := by
    obtain ⟨old, reads⟩ := prior.onto site
    exact ⟨member.member.apply old, (congrArg prior.projection.apply (member.indexed old)).trans reads⟩
  exterior := prior.exterior
  factors site := prior.factors site.1

def extendNatGuard (expression : Dimension scope.dimensionCount)
    (prior : GuardQuotient (generatedGuard scope expression)) :
    GuardQuotient (generatedGuard (.term scope (natural c)) expression) :=
  extendTermGuard zero expression prior

/-- A finite guard test can be inherited through any finite sequence
of displayed term declarations with sections. Only the original
context needs finite generators. -/
inductive GuardBasis : {c : Presheaf.{0}} → {n : Nat} → Telescope c n → Type 1
  | finite {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n}
      (probes : FiniteGenerators c) : GuardBasis scope
  | split {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c}
      (prior : GuardBasis scope) (member : Section A) : GuardBasis (.term scope A)

def GuardBasis.quotient : {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} →
    (basis : GuardBasis scope) → (expression : Dimension scope.dimensionCount) →
      GuardQuotient (generatedGuard scope expression)
  | _, _, _, .finite probes, expression => GuardQuotient.sameContext probes (generatedGuard _ expression)
  | _, _, _, .split prior member, expression => extendTermGuard member expression (quotient prior expression)

def KanHead.answerGenerated {family : Source (.russell .formation) n (scope.dimensionCount + 1)}
    {cap : Source .synth n scope.dimensionCount} {guards : Fin width → Dimension scope.dimensionCount}
    {walls : Fin width → Source .synth n (scope.dimensionCount + 1)}
    (head : KanHead host recognizer decls family cap guards walls) (basis : GuardBasis scope) :
    Inspection strategyRoots.moves (NativeCutProof.ofReading head.reading).proof :=
  head.answer (fun i => basis.quotient (guards i))

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.ExtendedHeadDecision

import CubicalNativeUnifiedRebuiltPathEndpoint
import CubicalNativeWrittenCutSpine
import CubicalGeneratedFormationDescriptors

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.QuotedPathEndpoint

open BoundSides (Dimension)
open DependentPaths (Ambient BoundaryMatches Endpoints Interval endpointPosition endpointSite formPath line pathType)
open ExpectedType (introducePath)
open ExtendedHeadDecision (GuardBasis)
open FormationCompiler (Derivation)
open GeneratedFormation (Names Resolver Certificate certify)
open Lexical (IntroductionSite SubstitutionContext TypeReading choosePath)
open NativeCutProof (Compatible ofReading)
open NestedKanFull (Chain)
open PathGlueRetag (codeIso inverse PrincipalRetagComputation)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionPath)
open WrittenNat (Recognizer)

set_option maxHeartbeats 850000

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
  {host : Host} {recognizer : Recognizer} {ctx : SubstitutionContext}

private structure ExpectedMatch (first next : ExpectedType c) : Type 1 where
  agrees : first = next

private def compareExpected {names : Names} (resolve : Resolver names) (first next : ExpectedType c) :
    Option (ExpectedMatch first next) := do
  let left ← certify resolve first.form
  let right ← certify resolve next.form
  match left.decideExpected right with
  | .isTrue agrees => some ⟨agrees⟩
  | .isFalse _ => none

private theorem compareExpected_complete {names : Names} (resolve : Resolver names) {first next : ExpectedType c}
    (agrees : first = next) (known : (certify resolve next.form).isSome = true) :
    (compareExpected resolve first next).isSome = true := by
  subst first
  obtain ⟨certificate, chosen⟩ := Option.isSome_iff_exists.mp known
  unfold compareExpected
  simp only [chosen, Option.bind_eq_bind, Option.bind_some]
  cases certificate.decideExpected certificate with
  | isTrue _ => rfl
  | isFalse denied => exact (denied rfl).elim

private theorem iso_eq_of_forward {A B : Small c} {first next : FibrantIso A B}
    (same : first.forward.value = next.forward.value) : first = next := by
  have forward : first.forward = next.forward := FamilyMap.equal_of_value_eq
    (fun member => congrArg (fun map : Map A.family.total B.family.total => map.apply member) same)
  have backward : first.backward = next.backward := FamilyMap.equal_of_value_eq (fun member => by
    calc
      first.backward.value.apply member =
          first.backward.value.apply (next.forward.value.apply (next.backward.value.apply member)) :=
        congrArg first.backward.value.apply (next.forward_backward member).symm
      _ = first.backward.value.apply (first.forward.value.apply (next.backward.value.apply member)) :=
        congrArg first.backward.value.apply (congrArg (fun map : Map A.family.total B.family.total =>
          map.apply (next.backward.value.apply member)) same.symm)
      _ = next.backward.value.apply member := first.backward_forward _)
  cases first
  cases next
  cases forward
  cases backward
  rfl

private theorem readPayload {A B : Presheaf.{0}} {first next : Map A B}
    (same : GeneratedFormation.Payload.pull first = .pull next) : first = next := by
  cases same
  rfl

/-- Verify the actual offered conversion by comparing primitive map
names. This tests the whole Kan-preserving isomorphism, without a
decider for arbitrary fibrant families or terms. -/
def checkInverse {names : Names} (resolve : Resolver names) (registry : Conversions) (code : Reading c) :
    Option (PLift (registry.query code.asType.form code.formed.expected.form = some (inverse (codeIso code)))) :=
  match (registry.query code.asType.form code.formed.expected.form).attach with
  | none => none
  | some offered => do
    let actual ← resolve (.pull offered.val.forward.value)
    let wanted ← resolve (.pull (inverse (codeIso code)).forward.value)
    if agrees : actual.name = wanted.name then
      some ⟨offered.property.trans (congrArg some (iso_eq_of_forward (readPayload (actual.payload_eq wanted agrees))))⟩
    else none

theorem checkInverse_complete {names : Names} (resolve : Resolver names) (registry : Conversions) (code : Reading c)
    (offer : registry.query code.asType.form code.formed.expected.form = some (inverse (codeIso code)))
    (named : (resolve (.pull (inverse (codeIso code)).forward.value)).isSome = true) :
    (checkInverse resolve registry code).isSome = true := by
  unfold checkInverse
  rw [Option.attach_eq_some _ ⟨_, offer⟩]
  obtain ⟨located, reads⟩ := Option.isSome_iff_exists.mp named
  simp only [reads, Option.bind_eq_bind, Option.bind_some]
  rfl

/-- A checked Path introduction and the particular conversion pair
inserted by native code ascription followed by explicit conversion. -/
structure Head (scope : Telescope c n) where
  ambient : Ambient c
  form : Derivation _ ambient
  ends : Endpoints ambient
  inside : SurfaceAt scope.dimension form
  fits : BoundaryMatches inside.member ends
  position : Dimension scope.dimensionCount
  middle : ExpectedType c
  iso : FibrantIso (pathType ends) middle.type

namespace Head

def endpointProof (head : Head scope) (side : Bool) : NativeJudgement false scope (head.ends side) :=
  .supplied (.pull head.form (endpointSite c side)) (head.ends side)

def direct (head : Head scope) : MixedPathEndpoint.Head scope :=
  ⟨head.ambient, head.inside.member, head.ends, head.endpointProof, head.inside.term.read, head.fits,
    (WrittenPosition.ofScoped scope head.position).interpret⟩

def introduction (head : Head scope) : SurfaceAt scope (formPath head.form head.ends) :=
  introducePath head.form head.ends head.inside head.fits

def reading (head : Head scope) : SurfaceReading scope :=
  let written := WrittenPosition.ofScoped scope head.position
  let restored := ParameterDecorated.convert (formPath head.form head.ends) (inverse head.iso)
    (.convert head.middle.form head.iso head.introduction.term)
  .ofDecorated (.pathApply head.inside.term.read.formation (line head.ends) restored written written.interpret rfl)

def native (head : Head scope) : NativeCutProof scope := ofReading head.reading

private theorem allowCuts_form {A : Small c} {a : Section A} (body : NativeJudgement false scope a) :
    body.allowCuts.formation = body.formation := by
  rw [← body.allowCuts.eliminate_formation, NativeJudgement.allowCuts_eliminate]

theorem cancels (head : Head scope) : PrincipalRetagComputation head.native head.direct.native :=
  PathGlueRetag.pathApply_cancel_principal head.inside.term.read.formation (line head.ends) head.direct.position
    head.iso head.middle.form (formPath head.form head.ends) head.introduction.term.read.allowCuts
    ((allowCuts_form head.introduction.term.read).trans head.introduction.formation).symm

def bodyReduct (head : Head scope) : NativeCutProof scope :=
  NativeCutProof.computedPathCut head.inside.term.read
    (MixedSubstitution.Code.factor scope.dimension (DependentPaths.siteMap head.direct.position))

theorem body_beta (head : Head scope) : PrincipalRetagComputation head.direct.native head.bodyReduct :=
  PathGlueRetag.boundary_to_principalRetag (NativeCutProof.boundaryComputation_of_principal
    (NativeCutProof.DeclaredPathRoot.contextual (.beta head.endpointProof head.inside.term.read head.fits head.direct.position
      (MixedSubstitution.Code.factor scope.dimension (DependentPaths.siteMap head.direct.position)))))

theorem cancels_reads (head : Head scope) : head.native.inferredMember = head.direct.native.inferredMember :=
  PathGlueRetag.retag_trace_reads (.single (PathGlueRetag.principal_retag_is_retag head.cancels))

theorem sameTree (head : Head scope) : head.native.proof.tree = head.direct.native.proof.tree := rfl

end Head

section Checker

variable {outer : Source (.russell .formation) n scope.dimensionCount} {sourceCode : Source (.russell .code) n scope.dimensionCount}
  {body : Source .check n (scope.dimensionCount + 1)} {position : Dimension scope.dimensionCount}

abbrev rawSource (outer : Source (.russell .formation) n dimensions) (sourceCode : Source (.russell .code) n dimensions)
    (body : Source .check n (dimensions + 1)) (position : Dimension dimensions) : Source .synth n dimensions :=
  .pathApply (.ascribe outer (.convert (.ascribeCode sourceCode (.path body)))) position

structure Packet (host : Host) (recognizer : Recognizer) (decls : VariableDeclarations scope)
    (outer : Source (.russell .formation) n scope.dimensionCount) (sourceCode : Source (.russell .code) n scope.dimensionCount)
    (body : Source .check n (scope.dimensionCount + 1)) (position : Dimension scope.dimensionCount) where
  head : Head scope
  spelling : head.position = position
  accepts : Derives host recognizer (_decls := decls) (rawSource outer sourceCode body position) .synth head.reading

private structure DirectChoice {original selected : ExpectedType c} (site : IntroductionSite original selected) : Type 1 where
  goal : original = selected
  exactSite : HEq site (IntroductionSite.direct : IntroductionSite original original)

private def actualDirect {original selected : ExpectedType c} (site : IntroductionSite original selected)
    (checked : PathGlueExposure.directSite site = true) : DirectChoice site :=
  match site, checked with
  | .direct, _ => ⟨rfl, HEq.rfl⟩

private def assemble {outerRead : TypeReading c} {code : Reading c}
    (outerAt : Derives host recognizer (_decls := decls) outer (.russell .formation) outerRead)
    (codeAt : Derives host recognizer (_decls := decls) sourceCode (.russell .code) code)
    (same : outerRead.expected = code.formed.expected)
    {ambient : Ambient c} (form : Derivation _ ambient) (ends : Endpoints ambient)
    (site : IntroductionSite code.formed.expected ⟨pathType ends, formPath form ends⟩)
    (chosen : choosePath host.lexical code.formed = some ⟨_, site, .formed form ends⟩)
    (direct : PathGlueExposure.directSite site = true)
    (inside : SurfaceAt scope.dimension form)
    (bodyAt : Derives host recognizer (_decls := decls.dimensionExtension) body (.check ⟨⟨_, form⟩, none⟩) inside)
    {test : DependentPaths.BoundaryCheck ambient} (boundary : host.lexical.pathBoundary ambient = some test)
    (fits : BoundaryMatches inside.member ends)
    (offer : host.lexical.conversions.query code.asType.form code.formed.expected.form = some (inverse (codeIso code)))
    (position : Dimension scope.dimensionCount) : Packet host recognizer decls outer sourceCode body position := by
  obtain ⟨goal, actual⟩ := actualDirect site direct
  obtain ⟨value, ⟨original, metadata⟩, decodes⟩ := code
  change original = _ at goal
  subst original
  have exactSite := eq_of_heq actual
  subst site
  obtain ⟨requested, annotation⟩ := outerRead
  change requested = _ at same
  subst requested
  let code : Reading c := ⟨value, ⟨⟨pathType ends, formPath form ends⟩, metadata⟩, decodes⟩
  let head : Head scope := ⟨ambient, form, ends, inside, fits, position, code.asType, codeIso code⟩
  let restored := PathGlueRetag.restoreCode code head.introduction
  have inner := Derives.ascribeCode codeAt (Derives.path chosen bodyAt boundary fits)
  have converted := PathGlueRetag.coerceCode_inverse host.lexical.conversions code head.introduction offer
  have operand := Derives.ascribe outerAt (Derives.convert inner converted)
  let written := WrittenPosition.ofScoped scope position
  have selected : (SurfaceReading.ofDecorated restored.term).pathApplyScoped position = some head.reading :=
    SurfaceReading.pathApply_visible inside.term.read.formation (line ends) restored.term
      (congrArg (fun formation => formPath formation ends) inside.formation.symm) written
  exact ⟨head, rfl, .pathApply operand selected⟩

private noncomputable def readSelected {names : Names} (resolve : Resolver names) {outerRead : TypeReading c} {code : Reading c}
    (outerAt : Derives host recognizer (_decls := decls) outer (.russell .formation) outerRead)
    (codeAt : Derives host recognizer (_decls := decls) sourceCode (.russell .code) code)
    (same : outerRead.expected = code.formed.expected)
    (body : Source .check n (scope.dimensionCount + 1)) (position : Dimension scope.dimensionCount)
    {selected : ExpectedType c} (shape : ExpectedType.StandardPathHead selected) (site : IntroductionSite code.formed.expected selected)
    (chosen : choosePath host.lexical code.formed = some ⟨_, site, shape⟩) : Option (Packet host recognizer decls outer sourceCode body position) :=
  match shape, site, chosen with
  | .formed (ambient := ambient) form ends, site, chosen =>
    if direct : PathGlueExposure.directSite site = true then do
      let inside ← (run host recognizer scope.dimension decls.dimensionExtension body (.check ⟨⟨_, form⟩, none⟩)).attach
      match (host.lexical.pathBoundary ambient).attach, checkInverse resolve host.lexical.conversions code with
      | some boundary, some offered =>
        if fits : boundary.val.test inside.val.member ends = true then
          some (assemble outerAt codeAt same form ends site chosen direct inside.val
            ((run_iff host recognizer _ _ _).mp inside.property) boundary.property
            ((boundary.val.exact _ _).mp fits) offered.down position)
        else none
      | _, _ => none
    else none

/-- Read the actual type and code independently. A quoted type is
one source of the code. The outer formation and inverse conversion
are verified from their actual registered primitive data. -/
noncomputable def read {names : Names} (resolve : Resolver names) (host : Host) (recognizer : Recognizer)
    (decls : VariableDeclarations scope) (outer : Source (.russell .formation) n scope.dimensionCount)
    (sourceCode : Source (.russell .code) n scope.dimensionCount)
    (body : Source .check n (scope.dimensionCount + 1)) (position : Dimension scope.dimensionCount) :
    Option (Packet host recognizer decls outer sourceCode body position) := do
  let outerRead ← (run host recognizer scope decls outer (.russell .formation)).attach
  let code ← (run host recognizer scope decls sourceCode (.russell .code)).attach
  let same ← compareExpected resolve outerRead.val.expected code.val.formed.expected
  let selected ← (choosePath host.lexical code.val.formed).attach
  readSelected resolve ((run_iff host recognizer _ _ _).mp outerRead.property)
    ((run_iff host recognizer _ _ _).mp code.property) same.agrees body position
    selected.val.head selected.val.site selected.property

theorem read_complete {names : Names} (resolve : Resolver names) {outerRead : TypeReading c} {code : Reading c}
    (outerAt : Derives host recognizer (_decls := decls) outer (.russell .formation) outerRead)
    (codeAt : Derives host recognizer (_decls := decls) sourceCode (.russell .code) code)
    (same : outerRead.expected = code.formed.expected) (known : (certify resolve code.formed.expected.form).isSome = true)
    {ambient : Ambient c} (form : Derivation _ ambient) (ends : Endpoints ambient)
    (site : IntroductionSite code.formed.expected ⟨pathType ends, formPath form ends⟩)
    (chosen : choosePath host.lexical code.formed = some ⟨_, site, .formed form ends⟩)
    (direct : PathGlueExposure.directSite site = true)
    (inside : SurfaceAt scope.dimension form)
    (bodyAt : Derives host recognizer (_decls := decls.dimensionExtension) body (.check ⟨⟨_, form⟩, none⟩) inside)
    {test : DependentPaths.BoundaryCheck ambient} (boundary : host.lexical.pathBoundary ambient = some test)
    (fits : BoundaryMatches inside.member ends)
    (offer : host.lexical.conversions.query code.asType.form code.formed.expected.form = some (inverse (codeIso code)))
    (named : (resolve (.pull (inverse (codeIso code)).forward.value)).isSome = true) :
    ∃ packet, read resolve host recognizer decls outer sourceCode body position = some packet := by
  unfold read
  rw [Option.attach_eq_some _ ⟨outerRead, (run_iff _ _ _ _ _).mpr outerAt⟩]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Option.attach_eq_some _ ⟨code, (run_iff _ _ _ _ _).mpr codeAt⟩]
  simp only [Option.bind_some]
  obtain ⟨aligned, ready⟩ := Option.isSome_iff_exists.mp (compareExpected_complete resolve same known)
  rw [ready, Option.bind_some, Option.attach_eq_some _ ⟨⟨_, site, .formed form ends⟩, chosen⟩]
  simp only [Option.bind_some, readSelected, dite_eq_left direct]
  rw [Option.attach_eq_some _ ⟨inside, (run_iff _ _ _ _ _).mpr bodyAt⟩]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Option.attach_eq_some _ ⟨test, boundary⟩]
  obtain ⟨certified, offerRead⟩ := Option.isSome_iff_exists.mp (checkInverse_complete resolve host.lexical.conversions code offer named)
  rw [offerRead]
  dsimp only
  rw [dite_eq_left ((test.exact _ _).mpr fits)]
  exact ⟨_, rfl⟩

theorem Packet.compiles_raw (packet : Packet host recognizer decls outer sourceCode body position) :
    NativeTerms.compile host recognizer (.raw (rawSource outer sourceCode body position) : Written scope decls .synth) =
      some packet.head.native := by
  rw [NativeTerms.compile, (run_iff _ _ _ _ _).mpr packet.accepts]
  rfl

end Checker

section Nested

def Head.compiled (head : Head ctx.source) (chain : Chain ctx) : NativeCutProof ctx.target := chain.applyNative head.native

def Head.pushed (head : Head ctx.source) (chain : Chain ctx) : NativeCutProof ctx.target := ofReading (head.compiled chain).normalReading

def Head.reduct (head : Head ctx.source) (chain : Chain ctx) (side : Bool)
    (selected : ctx.geometry.map.thenMap head.direct.position = endpointPosition ctx.new side) : NativeCutProof ctx.target :=
  head.direct.reduct chain side selected

private theorem compatible_along {roots : NativeJudgement.RootRelation} (chain : Chain ctx)
    {first next : NativeCutProof ctx.source} (move : Compatible roots first next) :
    Compatible roots (chain.applyNative first) (chain.applyNative next) := by
  induction chain with
  | single ctx => exact move.underSubstitution ctx.target ctx.geometry.code
  | append prior target targetDecls geometry ih => exact (ih move).underSubstitution target geometry.code

private theorem retag_along (chain : Chain ctx) {first next : NativeCutProof ctx.source} (move : PrincipalRetagComputation first next) :
    PrincipalRetagComputation (chain.applyNative first) (chain.applyNative next) :=
  NativeCutProof.contextualComputation_iff_compatible.mpr
    (compatible_along chain (NativeCutProof.contextualComputation_iff_compatible.mp move))

theorem Head.compiled_cancels (head : Head ctx.source) (chain : Chain ctx) :
    PrincipalRetagComputation (head.compiled chain) (head.direct.compiled chain) := retag_along chain head.cancels

theorem Head.compiled_body_beta (head : Head ctx.source) (chain : Chain ctx) :
    PrincipalRetagComputation (head.direct.compiled chain) (chain.applyNative head.bodyReduct) := retag_along chain head.body_beta

theorem Head.body_trace (head : Head ctx.source) (chain : Chain ctx) :
    ReductionPath PrincipalRetagComputation (head.compiled chain) (chain.applyNative head.bodyReduct) :=
  .more (head.compiled_cancels chain) (.single (head.compiled_body_beta chain))

theorem Head.signed_test (head : Head ctx.source) (chain : Chain ctx) (basis : GuardBasis ctx.target) (side : Bool) :
    MixedPathEndpoint.endpointTest basis (chain.signed head.position) side = true ↔
      ctx.geometry.map.thenMap head.direct.position = endpointPosition ctx.new side := by
  have old := WrittenPosition.interpret_scoped ctx.source head.position
  have moved : ctx.geometry.map.thenMap head.direct.position = DependentPaths.scopedPosition ctx.target (chain.signed head.position) :=
    (congrArg (ctx.geometry.map.thenMap ·) old).trans ((ctx.geometry.position head.position).trans
      (congrArg (DependentPaths.scopedPosition ctx.target) (chain.signed_composite head.position).symm))
  rw [moved]
  exact MixedPathEndpoint.endpointTest_exact basis (chain.signed head.position) side

theorem Head.compiled_reads (head : Head ctx.source) (chain : Chain ctx) (side : Bool)
    (selected : ctx.geometry.map.thenMap head.direct.position = endpointPosition ctx.new side) :
    (head.compiled chain).inferredMember = (head.reduct chain side selected).inferredMember :=
  (PathGlueRetag.retag_trace_reads (.single (PathGlueRetag.principal_retag_is_retag (head.compiled_cancels chain)))).trans
    (head.direct.reduct_reads chain side selected)

private theorem structural_reads {first next : NativeCutProof scope} (trace : ReductionPath NativeCutProof.Step first next) :
    first.inferredMember = next.inferredMember := by
  induction trace with
  | refl => rfl
  | more move tail later => exact (NativeCutProof.PathComputation.preserves_inferredMember (.inl move)).trans later

theorem Head.pushed_reads (head : Head ctx.source) (chain : Chain ctx) (side : Bool)
    (selected : ctx.geometry.map.thenMap head.direct.position = endpointPosition ctx.new side) :
    (head.pushed chain).inferredMember = (head.reduct chain side selected).inferredMember :=
  (structural_reads (head.compiled chain).reaches_normalReading).symm.trans (head.compiled_reads chain side selected)

private theorem Head.pushed_tree (head : Head ctx.source) (chain : Chain ctx) :
    (head.pushed chain).proof.tree = (head.compiled chain).proof.tree := by
  let original := head.compiled chain
  change (ofReading original.normalReading).proof.tree = original.proof.tree
  rw [NativeCutProof.ofReading_normalReading original]
  change original.proof.normalizeCuts.allowCuts.tree = original.proof.tree
  rw [← original.proof.normalizeCuts.allowCuts.eliminate_tree, NativeJudgement.allowCuts_eliminate,
    NativeJudgement.normalizeCuts_tree]

private theorem Head.reduct_decreases (head : Head ctx.source) (chain : Chain ctx) (side : Bool)
    (selected : ctx.geometry.map.thenMap head.direct.position = endpointPosition ctx.new side) :
    sizeOf (head.reduct chain side selected).proof.tree < sizeOf (head.compiled chain).proof.tree := by
  unfold compiled
  rw [chain.tree, head.sameTree]
  change sizeOf (head.endpointProof side).allowCuts.tree <
    sizeOf (NativeJudgement.RuleTree.node .pathApply [.node .pathAt
      [(head.endpointProof false).allowCuts.tree, (head.endpointProof true).allowCuts.tree, head.inside.term.read.allowCuts.tree]])
  cases side <;> simp only [NativeJudgement.RuleTree.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec] <;> omega

inductive Root : {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} →
    NativeCutProof scope → NativeCutProof scope → Prop where
  | compiled {ctx : SubstitutionContext} (head : Head ctx.source) (chain : Chain ctx) (side : Bool)
      (selected : ctx.geometry.map.thenMap head.direct.position = endpointPosition ctx.new side) :
      Root (head.compiled chain) (head.reduct chain side selected)
  | pushed {ctx : SubstitutionContext} (head : Head ctx.source) (chain : Chain ctx) (side : Bool)
      (selected : ctx.geometry.map.thenMap head.direct.position = endpointPosition ctx.new side) :
      Root (head.pushed chain) (head.reduct chain side selected)

theorem Root.reads {first next : NativeCutProof scope} (move : Root first next) : first.inferredMember = next.inferredMember := by
  cases move with
  | compiled head chain side selected => exact head.compiled_reads chain side selected
  | pushed head chain side selected => exact head.pushed_reads chain side selected

def roots : NativeCutProof.PackedRoots := ⟨Root⟩

theorem decreasesTree : roots.align.DecreasesTree := by
  apply roots.align_decreasesTree
  intro context count scope first next step
  change Root first next at step
  cases step with
  | compiled head chain side selected => exact head.reduct_decreases chain side selected
  | pushed head chain side selected =>
    rw [head.pushed_tree]
    exact head.reduct_decreases chain side selected

theorem Root.replays {first next : NativeCutProof scope} (move : Root first next) :
    NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization first next :=
  NativeCutProof.symmetricCutSpecialization_iff_unital.mpr (congrArg InferredMember.unital move.reads)

abbrev OlderReplay (first next : NativeCutProof scope) := PrincipalRetagComputation first next ∨ MixedPathEndpoint.Root first next

/-- Expand the new root to actual inverse cancellation and the old
direct signed endpoint root for the same original checked Path. -/
theorem Root.expands {first next : NativeCutProof scope} (move : Root first next) : NativeCutProof.SymmetricConversion OlderReplay first next := by
  have old {ctx : SubstitutionContext} (head : Head ctx.source) (chain : Chain ctx) (side : Bool)
      (selected : ctx.geometry.map.thenMap head.direct.position = endpointPosition ctx.new side) :
      NativeCutProof.SymmetricConversion OlderReplay (head.compiled chain) (head.reduct chain side selected) :=
    .more (.inl (.inl (head.compiled_cancels chain))) (.single (.inl (.inr (.compiled head.direct chain side selected))))
  cases move with
  | compiled head chain side selected => exact old head chain side selected
  | pushed head chain side selected =>
    have structural : NativeCutProof.SymmetricConversion OlderReplay (head.compiled chain) (head.pushed chain) :=
      (head.compiled chain).reaches_normalReading.lift id (fun step => .single (.inl (.inl (.inl step))))
    exact structural.reverse.trans (old head chain side selected)

private theorem mixed_head (head : Head ctx.source) (chain : Chain ctx) : MixedPathEndpoint.mixedPathHead (head.compiled chain) = true := by
  unfold MixedPathEndpoint.mixedPathHead Head.compiled
  rw [chain.tree, head.sameTree]
  rfl

theorem Root.mixedPathHead {first next : NativeCutProof scope} (move : Root first next) : MixedPathEndpoint.mixedPathHead first = true := by
  cases move with
  | compiled head chain side selected => exact mixed_head head chain
  | pushed head chain side selected => unfold MixedPathEndpoint.mixedPathHead; rw [head.pushed_tree]; exact mixed_head head chain

variable {outer : Source (.russell .formation) ctx.n ctx.source.dimensionCount}
  {sourceCode : Source (.russell .code) ctx.n ctx.source.dimensionCount}
  {body : Source .check ctx.n (ctx.source.dimensionCount + 1)} {position : Dimension ctx.source.dimensionCount}

abbrev written (chain : Chain ctx) (outer : Source (.russell .formation) ctx.n ctx.source.dimensionCount)
    (sourceCode : Source (.russell .code) ctx.n ctx.source.dimensionCount)
    (body : Source .check ctx.n (ctx.source.dimensionCount + 1)) (position : Dimension ctx.source.dimensionCount) :=
  chain.applyWritten (.raw (rawSource outer sourceCode body position))

theorem Packet.compiles (packet : Packet host recognizer ctx.sourceDecls outer sourceCode body position) (chain : Chain ctx) :
    NativeTerms.compile host recognizer (written chain outer sourceCode body position) = some (packet.head.compiled chain) :=
  (chain.compiles host recognizer _).trans (congrArg (Option.map chain.applyNative) packet.compiles_raw)

inductive Selection (head : Head ctx.source) where
  | endpoint (side : Bool) (selected : ctx.geometry.map.thenMap head.direct.position = endpointPosition ctx.new side)
  | openPosition (absent : ∀ side, ctx.geometry.map.thenMap head.direct.position ≠ endpointPosition ctx.new side)

def Head.select (head : Head ctx.source) (chain : Chain ctx) (basis : GuardBasis ctx.target) : Selection (ctx := ctx) head :=
  if lower : MixedPathEndpoint.endpointTest basis (chain.signed head.position) false = true then
    .endpoint false ((head.signed_test chain basis false).mp lower)
  else if upper : MixedPathEndpoint.endpointTest basis (chain.signed head.position) true = true then
    .endpoint true ((head.signed_test chain basis true).mp upper)
  else .openPosition fun side found => by
    cases side
    · exact lower ((head.signed_test chain basis false).mpr found)
    · exact upper ((head.signed_test chain basis true).mpr found)

def Packet.reduct (packet : Packet host recognizer ctx.sourceDecls outer sourceCode body position) (chain : Chain ctx)
    (basis : GuardBasis ctx.target) : Option {next // Root (packet.head.compiled chain) next} :=
  match packet.head.select chain basis with
  | .endpoint side checked => some ⟨_, .compiled packet.head chain side checked⟩
  | .openPosition _ => none

def Packet.pushedReduct (packet : Packet host recognizer ctx.sourceDecls outer sourceCode body position) (chain : Chain ctx)
    (basis : GuardBasis ctx.target) : Option {next // Root (packet.head.pushed chain) next} :=
  match packet.head.select chain basis with
  | .endpoint side checked => some ⟨_, .pushed packet.head chain side checked⟩
  | .openPosition _ => none

theorem Packet.reduct_iff (packet : Packet host recognizer ctx.sourceDecls outer sourceCode body position) (chain : Chain ctx)
    (basis : GuardBasis ctx.target) :
    (packet.reduct chain basis).isSome = true ↔
      ∃ side, ctx.geometry.map.thenMap packet.head.direct.position = endpointPosition ctx.new side := by
  unfold reduct
  split
  · rename_i side checked branch
    exact ⟨fun _ => ⟨side, checked⟩, fun _ => rfl⟩
  · rename_i absent branch
    exact ⟨fun impossible => by contradiction, fun ⟨side, found⟩ => (absent side found).elim⟩

end Nested

abbrev GuardBases := ∀ { c : Presheaf.{0}} {n : Nat} (scope : Telescope c n), Option (GuardBasis scope)

structure Candidate (host : Host) (recognizer : Recognizer) {mode : Judgement} {goal : Goal c mode}
    (source : Written scope decls goal) where
  initial : NativeCutProof scope
  target : NativeCutProof scope
  compiles : NativeTerms.compile host recognizer source = some initial
  endpoint : Root initial target

private noncomputable def cutCandidate {names : Names} (resolve : Resolver names) (host : Host) (recognizer : Recognizer)
    (bases : GuardBases) (chain : Chain ctx) (term : Source .synth ctx.n ctx.source.dimensionCount) :
    Option (Candidate host recognizer (chain.applyWritten (.raw term))) :=
  match term with
  | .pathApply (.ascribe outer (.convert (.ascribeCode sourceCode (.path body)))) position => do
    let basis ← bases ctx.target
    let packet ← read resolve host recognizer ctx.sourceDecls outer sourceCode body position
    let found ← packet.reduct chain basis
    some ⟨packet.head.compiled chain, found.val, packet.compiles chain, found.property⟩
  | _ => none

/-- Locate the actual explicit conversion underneath all original
written cuts, then use the composed signed coordinate for the test. -/
noncomputable def readWritten {names : Names} (resolve : Resolver names) (host : Host) (recognizer : Recognizer)
    (bases : GuardBases) {mode : Judgement} {goal : Goal c mode} (source : Written scope decls goal) :
    Option (Candidate host recognizer source) :=
  (WrittenCutSpine.read source).bind fun found =>
    match found with
    | .raw _ => none
    | .cuts chain term => cutCandidate resolve host recognizer bases chain term

theorem readWritten_endpoint {names : Names} (resolve : Resolver names) (bases : GuardBases) (chain : Chain ctx)
    {outer : Source (.russell .formation) ctx.n ctx.source.dimensionCount}
    {sourceCode : Source (.russell .code) ctx.n ctx.source.dimensionCount}
    {body : Source .check ctx.n (ctx.source.dimensionCount + 1)} {position : Dimension ctx.source.dimensionCount}
    {packet : Packet host recognizer ctx.sourceDecls outer sourceCode body position}
    (readback : read resolve host recognizer ctx.sourceDecls outer sourceCode body position = some packet)
    (basis : GuardBasis ctx.target) (available : bases ctx.target = some basis) :
    (readWritten resolve host recognizer bases (written chain outer sourceCode body position)).isSome = true ↔
      ∃ side, ctx.geometry.map.thenMap packet.head.direct.position = endpointPosition ctx.new side := by
  unfold readWritten
  rw [WrittenCutSpine.read_chain, Option.bind_some]
  simp only [cutCandidate, available, readback, Option.bind_eq_bind, Option.bind_some]
  rw [← packet.reduct_iff chain basis]
  cases packet.reduct chain basis <;> rfl

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.QuotedPathEndpoint

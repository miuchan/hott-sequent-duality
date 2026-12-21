import CubicalNativeUnifiedPathGlueExposure
import CubicalNativeContextualIdentityErasure

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.PathGlueRetag

open BoundSides (Dimension)
open DependentPaths (Ambient Endpoints BoundaryMatches Interval endpointSite formPath pathType)
open FormationCompiler (Derivation)
open ExpectedType (introducePath introduceGlue)
open Lexical (TypeReading IntroductionSite choosePath chooseGlue)
open NativeCutProof (ofReading declaredPathRedex glueRedex ContextualComputation ContextualNatBoundaryComputation
  natBoundaryRoots natBoundaryRoots_preservesFormation)
open NativeCutProof.NatNormalization (Strategy strategyRoots)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionPath)
open WrittenNat (Recognizer)

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope}
  {host : Host} {recognizer : Recognizer}

theorem decoded_pathApply_none (code : Reading c) (term : SurfaceAt scope code.formed.expected.form)
    (position : Dimension scope.dimensionCount) :
    (SurfaceReading.ofDecorated (code.atDecodedFormation term).term).pathApplyScoped position = none :=
  rfl

theorem decoded_unglue_none (code : Reading c) (term : SurfaceAt scope code.formed.expected.form) :
    (SurfaceReading.ofDecorated (code.atDecodedFormation term).term).unglue = none :=
  rfl

/-- Direct elimination of a code-ascribed term cannot select a Path
head: both the original and rebuilt formations still have the
native Russell decoding constructor. -/
theorem direct_path_code_rejected (host : Host) (recognizer : Recognizer) (decls : VariableDeclarations scope)
    (code : Source (.russell .code) n scope.dimensionCount) (term : Source .check n scope.dimensionCount)
    (position : Dimension scope.dimensionCount) :
    run host recognizer scope decls (.pathApply (.ascribeCode code term) position) .synth = none := by
  cases actual : run host recognizer scope decls (.pathApply (.ascribeCode code term) position) .synth with
  | none => rfl
  | some result =>
    have accepted := (run_iff host recognizer _ _ _).mp actual
    cases accepted with
    | pathApply bodyAt selected =>
      cases bodyAt with
      | ascribeCode formed checked =>
        rw [decoded_pathApply_none] at selected
        contradiction

theorem direct_unglue_code_rejected (host : Host) (recognizer : Recognizer) (decls : VariableDeclarations scope)
    (code : Source (.russell .code) n scope.dimensionCount) (term : Source .check n scope.dimensionCount) :
    run host recognizer scope decls (.unglue (.ascribeCode code term)) .synth = none := by
  cases actual : run host recognizer scope decls (.unglue (.ascribeCode code term)) .synth with
  | none => rfl
  | some result =>
    have accepted := (run_iff host recognizer _ _ _).mp actual
    cases accepted with
    | unglue bodyAt selected =>
      cases bodyAt with
      | ascribeCode formed checked =>
        rw [decoded_unglue_none] at selected
        contradiction

def inverse {A B : Small c} (iso : FibrantIso A B) : FibrantIso B A :=
  ⟨iso.backward, iso.forward, iso.forward_backward, iso.backward_forward,
    iso.backward_preserves, iso.forward_preserves⟩

theorem roundtrip_member {A B : Small c} (iso : FibrantIso A B) (member : Section A) :
    convert (inverse iso) (convert iso member) = member :=
  section_eq_of_member (Map.equal_of_apply_eq fun site => iso.backward_forward (member.member.apply site))

def roundtripProof {A B : Small c} {a : Section A} (iso : FibrantIso A B)
    (middle : Derivation c B) (outer : Derivation c A) (body : NativeJudgement true scope a) :
    NativeJudgement true scope (convert (inverse iso) (convert iso a)) :=
  .convert outer (inverse iso) (.convert middle iso body)

/-- Remove a pair of actual mutually inverse native conversions,
provided the outer formation agrees literally with the old premise.
This does not identify different chosen presentations of the type. -/
inductive CancelRoundtrip : NativeCutProof scope → NativeCutProof scope → Prop where
  | cancel {A B : Small c} {a : Section A} (iso : FibrantIso A B) (middle : Derivation c B)
      (outer : Derivation c A) (body : NativeJudgement true scope a) (restores : outer = body.formation) :
      CancelRoundtrip (pack (roundtripProof iso middle outer body)) (pack body)

theorem CancelRoundtrip.reads {first next : NativeCutProof scope} (step : CancelRoundtrip first next) :
    first.inferredMember = next.inferredMember := by
  cases step with
  | cancel iso middle outer body restores =>
    change InferredMember.mk _ _ outer = InferredMember.mk _ _ body.formation
    rw [restores]
    exact congrArg (fun member => InferredMember.mk _ member body.formation) (roundtrip_member iso _)

def roundtripPacked : NativeCutProof.PackedRoots := ⟨CancelRoundtrip⟩

def retagRoots : NativeJudgement.RootRelation := natBoundaryRoots.union roundtripPacked.align

abbrev RetagComputation := ContextualComputation (scope := scope) retagRoots

def principalRetagRoots : NativeJudgement.RootRelation :=
  NativeCutProof.boundaryPrincipalRoots.union roundtripPacked.align

abbrev PrincipalRetagComputation := ContextualComputation (scope := scope) principalRetagRoots

theorem principal_retag_is_retag {first next : NativeCutProof scope} (step : PrincipalRetagComputation first next) :
    RetagComputation first next :=
  step.imp id (fun move => move.weakenRoots (roots := principalRetagRoots) (larger := retagRoots)
    (fun edge => edge.imp Or.inl id))

theorem boundary_to_principalRetag {first next : NativeCutProof scope}
    (step : NativeCutProof.ContextualBoundaryComputation first next) : PrincipalRetagComputation first next :=
  step.imp id (fun move => move.weakenRoots (larger := principalRetagRoots) Or.inl)

theorem retagRoots_preservesFormation : retagRoots.PreservesFormation :=
  NativeJudgement.RootRelation.union_preservesFormation NativeCutProof.natBoundaryRoots_preservesFormation
    (roundtripPacked.align_preservesFormation CancelRoundtrip.reads)

theorem CancelRoundtrip.compatible {first next : NativeCutProof scope} (step : CancelRoundtrip first next) :
    NativeCutProof.Compatible retagRoots first next :=
  (roundtripPacked.compatible step step.reads).weakenRoots (larger := retagRoots) (fun moved => .inr moved)

theorem combined_to_retag {first next : NativeCutProof scope} (step : ContextualNatBoundaryComputation first next) :
    RetagComputation first next :=
  step.elim Or.inl (fun native => .inr (native.weakenRoots (larger := retagRoots) (fun moved => .inl moved)))

theorem retag_trace_reads {first next : NativeCutProof scope} (trace : ReductionPath RetagComputation first next) :
    first.inferredMember = next.inferredMember := by
  induction trace with
  | refl => rfl
  | more step tail previous =>
    exact (NativeCutProof.contextualComputation_preserves_inferredMember retagRoots_preservesFormation step).trans previous

theorem retag_trace_replays {first next : NativeCutProof scope} (trace : ReductionPath RetagComputation first next) :
    NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization first next :=
  NativeCutProof.symmetricCutSpecialization_iff_unital.mpr (congrArg InferredMember.unital (retag_trace_reads trace))

private theorem applyCompatible {roots : NativeJudgement.RootRelation} {lineContext : Presheaf.{0}} {family : Small lineContext}
    (form : Derivation lineContext family) (line : PathLine c family.family.projection)
    (position : Map c Interval) {before after : Section (line.fibrant family.kan)}
    {first : NativeJudgement true scope before} {next : NativeJudgement true scope after}
    (step : NativeCutProof.Compatible roots (pack first) (pack next)) :
    NativeCutProof.Compatible roots
      (pack (.pathApply form line first position)) (pack (.pathApply form line next position)) := by
  cases step with
  | atProof move => exact .atProof (.pathApply form line position move)

private theorem unglueCompatible {roots : NativeJudgement.RootRelation}
    (formed : DependentGlue.Formation c) {before after : Section formed.type}
    {first : NativeJudgement true scope before} {next : NativeJudgement true scope after}
    (step : NativeCutProof.Compatible roots (pack first) (pack next)) :
    NativeCutProof.Compatible roots (pack (.unglue formed first)) (pack (.unglue formed next)) := by
  cases step with
  | atProof move => exact .atProof (.unglue formed move)

theorem pathApply_cancel_principal {lineContext : Presheaf.{0}} {family : Small lineContext}
    (form : Derivation lineContext family) (line : PathLine c family.family.projection)
    (position : Map c Interval) {B : Small c} {a : Section (line.fibrant family.kan)}
    (iso : FibrantIso (line.fibrant family.kan) B) (middle : Derivation c B)
    (outer : Derivation c (line.fibrant family.kan)) (body : NativeJudgement true scope a)
    (restores : outer = body.formation) :
    PrincipalRetagComputation (pack (.pathApply form line (roundtripProof iso middle outer body) position))
      (pack (.pathApply form line body position)) :=
  .inr (applyCompatible form line position ((roundtripPacked.compatible
    (CancelRoundtrip.cancel iso middle outer body restores)
    (CancelRoundtrip.cancel iso middle outer body restores).reads).weakenRoots
      (larger := principalRetagRoots) Or.inr))

theorem unglue_cancel_principal (formed : DependentGlue.Formation c) {B : Small c} {a : Section formed.type}
    (iso : FibrantIso formed.type B) (middle : Derivation c B) (outer : Derivation c formed.type)
    (body : NativeJudgement true scope a) (restores : outer = body.formation) :
    PrincipalRetagComputation (pack (.unglue formed (roundtripProof iso middle outer body))) (pack (.unglue formed body)) :=
  .inr (unglueCompatible formed ((roundtripPacked.compatible
    (CancelRoundtrip.cancel iso middle outer body restores)
    (CancelRoundtrip.cancel iso middle outer body restores).reads).weakenRoots
      (larger := principalRetagRoots) Or.inr))

theorem pathApply_cancel {lineContext : Presheaf.{0}} {family : Small lineContext}
    (form : Derivation lineContext family) (line : PathLine c family.family.projection)
    (position : Map c Interval) {B : Small c} {a : Section (line.fibrant family.kan)}
    (iso : FibrantIso (line.fibrant family.kan) B) (middle : Derivation c B)
    (outer : Derivation c (line.fibrant family.kan)) (body : NativeJudgement true scope a)
    (restores : outer = body.formation) :
    RetagComputation (pack (.pathApply form line (roundtripProof iso middle outer body) position))
      (pack (.pathApply form line body position)) :=
  principal_retag_is_retag (pathApply_cancel_principal form line position iso middle outer body restores)

theorem unglue_cancel (formed : DependentGlue.Formation c) {B : Small c} {a : Section formed.type}
    (iso : FibrantIso formed.type B) (middle : Derivation c B) (outer : Derivation c formed.type)
    (body : NativeJudgement true scope a) (restores : outer = body.formation) :
    RetagComputation (pack (.unglue formed (roundtripProof iso middle outer body))) (pack (.unglue formed body)) :=
  principal_retag_is_retag (unglue_cancel_principal formed iso middle outer body restores)

/-- The literal transport inserted by the original code ascription. -/
def codeIso (code : Reading c) : FibrantIso code.formed.expected.type code.asType.type :=
  cast (congrArg (FibrantIso code.formed.expected.type) code.decodes.symm) (FibrantIso.identity _)

def restoreCode (code : Reading c) (body : SurfaceAt scope code.formed.expected.form) :
    SurfaceAt scope code.formed.expected.form :=
  ⟨convert (inverse (codeIso code)) (code.atDecodedFormation body).member,
    .convert code.formed.expected.form (inverse (codeIso code)) (code.atDecodedFormation body).term, rfl⟩

theorem coerceCode_inverse (registry : Conversions) (code : Reading c)
    (body : SurfaceAt scope code.formed.expected.form)
    (offered : registry.query code.asType.form code.formed.expected.form = some (inverse (codeIso code))) :
    (SurfaceReading.ofDecorated (code.atDecodedFormation body).term).coerce registry code.formed.expected.form =
      some (restoreCode code body) := by
  unfold SurfaceReading.coerce
  change (registry.query code.asType.form code.formed.expected.form).map _ = _
  rw [offered]
  rfl

/-- The explicit written bridge keeps the generated formation at the
outer ascription and quotes the very same type for the inner code
ascription. The usual checked conversion supplies the inverse. -/
def quoteRetag (type : Source (.russell .formation) n d) (body : Source .check n d) : Source .synth n d :=
  .ascribe type (.convert (.ascribeCode (.quote type) body))

theorem quoteRetag_accepts {type : Source (.russell .formation) n scope.dimensionCount}
    {body : Source .check n scope.dimensionCount} {formed : TypeReading c}
    (typeAt : Derives host recognizer (_decls := decls) type (.russell .formation) formed)
    {entry : SurfaceAt scope formed.expected.form}
    (bodyAt : Derives host recognizer (_decls := decls) body (.check formed) entry)
    (offered : host.lexical.conversions.query (Reading.fromFormation formed).asType.form formed.expected.form =
      some (inverse (codeIso (Reading.fromFormation formed)))) :
    Derives host recognizer (_decls := decls) (quoteRetag type body) .synth
      (.ofDecorated (restoreCode (Reading.fromFormation formed) entry).term) :=
  .ascribe typeAt (.convert (.ascribeCode (.quote typeAt) bodyAt)
    (coerceCode_inverse host.lexical.conversions (Reading.fromFormation formed) entry offered))

structure Packet (host : Host) (recognizer : Recognizer) (decls : VariableDeclarations scope)
    (written : Source .synth n scope.dimensionCount) where
  reading : SurfaceReading scope
  accepts : Derives host recognizer (_decls := decls) written .synth reading
  reduct : NativeCutProof scope
  principalTrace : ReductionPath PrincipalRetagComputation (ofReading reading) reduct

theorem Packet.trace {written : Source .synth n scope.dimensionCount} (packet : Packet host recognizer decls written) :
    ReductionPath RetagComputation (ofReading packet.reading) packet.reduct :=
  packet.principalTrace.lift id (fun step => .single (principal_retag_is_retag step))

theorem Packet.reads {written : Source .synth n scope.dimensionCount} (packet : Packet host recognizer decls written) :
    run host recognizer scope decls written .synth = some packet.reading :=
  (run_iff host recognizer written _ _).mpr packet.accepts

theorem Packet.compiled {written : Source .synth n scope.dimensionCount} (packet : Packet host recognizer decls written) :
    NativeTerms.compile host recognizer (.raw written : Written scope decls .synth) = some (ofReading packet.reading) := by
  simp only [NativeTerms.compile, packet.reads, NativeTerms.termReading, Option.bind_some, Option.map_some]

theorem Packet.reduct_reads {written : Source .synth n scope.dimensionCount} (packet : Packet host recognizer decls written) :
    packet.reduct.inferredMember = packet.reading.inferredMember :=
  (retag_trace_reads packet.trace).symm.trans (NativeCutProof.ofReading_inferred_exact _)

/-- The explicit code retag recovers the actual checked Path
introduction. One inverse-pair cancellation exposes the native
Path beta redex, which contracts by the genuine written dimension cut. -/
def quotePathPacket {type : Source (.russell .formation) n scope.dimensionCount}
    {body : Source .check n (scope.dimensionCount + 1)}
    {ambient : Ambient c} (form : Derivation _ ambient) (ends : Endpoints ambient)
    (metadata : Option (ExpectedType.StandardPathHead ⟨pathType ends, formPath form ends⟩))
    (typeAt : Derives host recognizer (_decls := decls) type (.russell .formation)
      ⟨⟨pathType ends, formPath form ends⟩, metadata⟩)
    (chosen : choosePath host.lexical ⟨⟨pathType ends, formPath form ends⟩, metadata⟩ =
      some ⟨_, .direct, .formed form ends⟩)
    (inside : SurfaceAt scope.dimension form)
    (bodyAt : Derives host recognizer (_decls := decls.dimensionExtension) body (.check ⟨⟨_, form⟩, none⟩) inside)
    {test : DependentPaths.BoundaryCheck ambient} (boundary : host.lexical.pathBoundary ambient = some test)
    (fits : BoundaryMatches inside.member ends)
    (offered : host.lexical.conversions.query
      (Reading.fromFormation ⟨⟨pathType ends, formPath form ends⟩, metadata⟩).asType.form (formPath form ends) =
        some (inverse (codeIso (Reading.fromFormation ⟨⟨pathType ends, formPath form ends⟩, metadata⟩))))
    (position : Dimension scope.dimensionCount) :
    Packet host recognizer decls (.pathApply (quoteRetag type (.path body)) position) := by
  let code := Reading.fromFormation ⟨⟨pathType ends, formPath form ends⟩, metadata⟩
  let original := introducePath form ends inside fits
  let restored := restoreCode code original
  let written := WrittenPosition.ofScoped scope position
  let reading := SurfaceReading.ofDecorated (.pathApply inside.term.read.formation (DependentPaths.line ends)
    restored.term written written.interpret rfl)
  let endpointProof (side : Bool) : NativeJudgement false scope (ends side) :=
    .supplied (.pull form (endpointSite c side)) (ends side)
  let cut := MixedSubstitution.Code.factor scope.dimension (DependentPaths.siteMap written.interpret)
  have selected : (SurfaceReading.ofDecorated restored.term).pathApplyScoped position = some reading :=
    SurfaceReading.pathApply_visible inside.term.read.formation (DependentPaths.line ends) restored.term
      (congrArg (fun formation => formPath formation ends) inside.formation.symm) written
  have restoredAt := quoteRetag_accepts typeAt (.path chosen bodyAt boundary fits) offered
  refine ⟨reading, .pathApply restoredAt selected, NativeCutProof.computedPathCut inside.term.read cut, ?_⟩
  have erased : PrincipalRetagComputation (ofReading reading)
      (declaredPathRedex endpointProof inside.term.read fits written.interpret) :=
    pathApply_cancel_principal inside.term.read.formation (DependentPaths.line ends) written.interpret (codeIso code)
      code.asType.form (formPath form ends) original.term.read.allowCuts
      (by
        simp only [original, introducePath, NativeJudgement.allowCuts, ParameterDecorated.read, NativeJudgement.formation]
        have unchanged : inside.term.read.allowCuts.formation = inside.term.read.formation := by
          rw [← inside.term.read.allowCuts.eliminate_formation, NativeJudgement.allowCuts_eliminate]
        rw [unchanged, inside.formation])
  have reduced := NativeCutProof.DeclaredPathRoot.contextual
    (.beta endpointProof inside.term.read fits written.interpret cut)
  exact .more erased (.single (boundary_to_principalRetag (NativeCutProof.boundaryComputation_of_principal reduced)))

def quoteGluePacket {type : Source (.russell .formation) n scope.dimensionCount}
    {base part : Source .check n scope.dimensionCount} (formed : DependentGlue.Formation c)
    (metadata : Option (ExpectedType.StandardPathHead ⟨formed.type, formed.tree⟩))
    (typeAt : Derives host recognizer (_decls := decls) type (.russell .formation) ⟨⟨formed.type, formed.tree⟩, metadata⟩)
    (whole : SurfaceAt scope formed.base) (localPart : SurfaceAt (scope.face formed.input.face) formed.part)
    (baseAt : Derives host recognizer (_decls := decls) base (.check ⟨⟨_, formed.base⟩, none⟩) whole)
    (partAt : Derives host recognizer (_decls := decls.faceExtension formed.input.face)
      part (.check ⟨⟨_, formed.part⟩, none⟩) localPart)
    {test : DependentGlue.BoundaryCheck formed.input} (boundary : host.lexical.glueBoundary formed.input = some test)
    (fits : DependentGlue.Compatible formed.input whole.member localPart.member)
    (offered : host.lexical.conversions.query
      (Reading.fromFormation ⟨⟨formed.type, formed.tree⟩, metadata⟩).asType.form formed.tree =
        some (inverse (codeIso (Reading.fromFormation ⟨⟨formed.type, formed.tree⟩, metadata⟩)))) :
    Packet host recognizer decls (.unglue (quoteRetag type (.glue base part))) := by
  let code := Reading.fromFormation ⟨⟨formed.type, formed.tree⟩, metadata⟩
  let original := introduceGlue formed whole localPart fits
  let restored := restoreCode code original
  let reading := SurfaceReading.ofDecorated (.unglue formed restored.term)
  have selected : (SurfaceReading.ofDecorated restored.term).unglue = some reading :=
    SurfaceReading.unglue_visible formed restored.term rfl
  have restoredAt := quoteRetag_accepts typeAt (.glue rfl baseAt partAt boundary fits) offered
  refine ⟨reading, .unglue restoredAt selected, pack whole.term.read.allowCuts, ?_⟩
  have erased : PrincipalRetagComputation (ofReading reading)
      (glueRedex formed whole.term.read localPart.term.read fits) :=
    unglue_cancel_principal formed (codeIso code) code.asType.form formed.tree original.term.read.allowCuts rfl
  have reduced := NativeCutProof.GlueBeta.contextual (.checked formed whole.term.read localPart.term.read fits whole.formation)
  exact .more erased (.single (boundary_to_principalRetag reduced))

abbrev rebuiltGoal (goal : ExpectedType c) : ExpectedType c :=
  ⟨goal.rebuilt.type, goal.rebuilt.form⟩

def rebuiltSite {goal selected : ExpectedType c} (same : selected = rebuiltGoal goal) :
    IntroductionSite goal selected :=
  same.symm ▸ IntroductionSite.rebuilt

def rebuildIso {goal selected : ExpectedType c} (same : selected = rebuiltGoal goal) :
    FibrantIso selected.type goal.type :=
  cast (congrArg (fun type => FibrantIso type goal.type) (congrArg ExpectedType.type same.symm)) goal.rebuilt.comparison

def reexposedTerm {goal selected : ExpectedType c} (same : selected = rebuiltGoal goal)
    (checked : SurfaceAt scope selected.form) :
    ParameterDecorated scope (convert (inverse (rebuildIso same)) (convert (rebuildIso same) checked.member)) :=
  .convert selected.form (inverse (rebuildIso same)) (.convert goal.form (rebuildIso same) checked.term)

/-- The actual restored reading followed by head exposure inserts
mutually inverse conversions of the same rebuilt formation. -/
theorem expose_restored {goal selected : ExpectedType c} (same : selected = rebuiltGoal goal)
    (checked : SurfaceAt scope selected.form) :
    (SurfaceReading.ofDecorated ((rebuiltSite same).finish checked).term).expose =
      .ofDecorated (reexposedTerm same checked) := by
  subst selected
  rfl

private theorem pathAtHead_pull {A : Small c} (form : Derivation c A) {a : Section A}
    (proof : ParameterDecorated scope a) (position : WrittenPosition scope) (hidden : form.rootIsPull = true) :
    SurfaceReading.pathAtHead position form proof = none := by
  cases form <;> first | exact rfl | contradiction

private theorem unglueAtHead_pull {A : Small c} (form : Derivation c A) {a : Section A}
    (proof : ParameterDecorated scope a) (hidden : form.rootIsPull = true) :
    SurfaceReading.unglueAtHead form proof = none := by
  cases form <;> first | exact rfl | contradiction

theorem pathApply_restored {goal : ExpectedType c} {ambient : Ambient c}
    (form : Derivation _ ambient) (ends : Endpoints ambient)
    (same : (⟨pathType ends, formPath form ends⟩ : ExpectedType c) = rebuiltGoal goal)
    (hidden : goal.form.rootIsPull = true) (checked : SurfaceAt scope (formPath form ends))
    (position : WrittenPosition scope) :
    (SurfaceReading.ofDecorated ((rebuiltSite same).finish checked).term).pathApply position =
      some (.ofDecorated (.pathApply form (DependentPaths.line ends) (reexposedTerm same checked)
        position position.interpret rfl)) := by
  have oldForm : (SurfaceReading.ofDecorated ((rebuiltSite same).finish checked).term).formation = goal.form :=
    ((rebuiltSite same).finish checked).formation
  have pulls : (SurfaceReading.ofDecorated ((rebuiltSite same).finish checked).term).formation.rootIsPull = true := by
    rw [oldForm]
    exact hidden
  unfold SurfaceReading.pathApply
  rw [pathAtHead_pull _ _ _ pulls, expose_restored]
  rfl

theorem unglue_restored {goal : ExpectedType c} (formed : DependentGlue.Formation c)
    (same : (⟨formed.type, formed.tree⟩ : ExpectedType c) = rebuiltGoal goal)
    (hidden : goal.form.rootIsPull = true) (checked : SurfaceAt scope formed.tree) :
    (SurfaceReading.ofDecorated ((rebuiltSite same).finish checked).term).unglue =
      some (.ofDecorated (.unglue formed (reexposedTerm same checked))) := by
  have oldForm : (SurfaceReading.ofDecorated ((rebuiltSite same).finish checked).term).formation = goal.form :=
    ((rebuiltSite same).finish checked).formation
  have pulls : (SurfaceReading.ofDecorated ((rebuiltSite same).finish checked).term).formation.rootIsPull = true := by
    rw [oldForm]
    exact hidden
  unfold SurfaceReading.unglue
  rw [unglueAtHead_pull _ _ pulls, expose_restored]
  rfl

private theorem allowCuts_form {A : Small c} {a : Section A}
    (body : NativeJudgement false scope a) : body.allowCuts.formation = body.formation := by
  rw [← body.allowCuts.eliminate_formation, NativeJudgement.allowCuts_eliminate]

/-- A generated Path introduced at the actual rebuilt head of a
pulled expected type. Its subsequent application exposes the precise
inverse pair and then computes at the written signed coordinate. -/
def rebuiltPathPacket {type : Source (.russell .formation) n scope.dimensionCount}
    {body : Source .check n (scope.dimensionCount + 1)} {typeRead : TypeReading c}
    (typeAt : Derives host recognizer (_decls := decls) type (.russell .formation) typeRead)
    {ambient : Ambient c} (form : Derivation _ ambient) (ends : Endpoints ambient)
    (same : (⟨pathType ends, formPath form ends⟩ : ExpectedType c) = rebuiltGoal typeRead.expected)
    (hidden : typeRead.expected.form.rootIsPull = true)
    (chosen : choosePath host.lexical typeRead = some ⟨_, rebuiltSite same, .formed form ends⟩)
    (inside : SurfaceAt scope.dimension form)
    (bodyAt : Derives host recognizer (_decls := decls.dimensionExtension) body (.check ⟨⟨_, form⟩, none⟩) inside)
    {test : DependentPaths.BoundaryCheck ambient} (boundary : host.lexical.pathBoundary ambient = some test)
    (fits : BoundaryMatches inside.member ends) (position : Dimension scope.dimensionCount) :
    Packet host recognizer decls (.pathApply (.ascribe type (.path body)) position) := by
  let original := introducePath form ends inside fits
  let written := WrittenPosition.ofScoped scope position
  let reading := SurfaceReading.ofDecorated (.pathApply inside.term.read.formation (DependentPaths.line ends)
    (reexposedTerm same original) written written.interpret rfl)
  let endpointProof (side : Bool) : NativeJudgement false scope (ends side) :=
    .supplied (.pull form (endpointSite c side)) (ends side)
  let cut := MixedSubstitution.Code.factor scope.dimension (DependentPaths.siteMap written.interpret)
  have selected : (SurfaceReading.ofDecorated ((rebuiltSite same).finish original).term).pathApplyScoped position = some reading := by
    unfold SurfaceReading.pathApplyScoped reading
    rw [pathApply_restored form ends same hidden original written, inside.formation]
  refine ⟨reading, .pathApply (.ascribe typeAt (.path chosen bodyAt boundary fits)) selected,
    NativeCutProof.computedPathCut inside.term.read cut, ?_⟩
  have erased : PrincipalRetagComputation (ofReading reading) (declaredPathRedex endpointProof inside.term.read fits written.interpret) :=
    pathApply_cancel_principal inside.term.read.formation (DependentPaths.line ends) written.interpret (rebuildIso same)
      typeRead.expected.form (formPath form ends) original.term.read.allowCuts
      (congrArg (fun chosen => formPath chosen ends) ((allowCuts_form inside.term.read).trans inside.formation).symm)
  have reduced := NativeCutProof.DeclaredPathRoot.contextual (.beta endpointProof inside.term.read fits written.interpret cut)
  exact .more erased (.single (boundary_to_principalRetag (NativeCutProof.boundaryComputation_of_principal reduced)))

def rebuiltGluePacket {type : Source (.russell .formation) n scope.dimensionCount}
    {base part : Source .check n scope.dimensionCount} {typeRead : TypeReading c}
    (typeAt : Derives host recognizer (_decls := decls) type (.russell .formation) typeRead)
    (formed : DependentGlue.Formation c)
    (same : (⟨formed.type, formed.tree⟩ : ExpectedType c) = rebuiltGoal typeRead.expected)
    (hidden : typeRead.expected.form.rootIsPull = true)
    (chosen : chooseGlue typeRead.expected = some ⟨_, rebuiltSite same, .formed formed⟩)
    (whole : SurfaceAt scope formed.base) (localPart : SurfaceAt (scope.face formed.input.face) formed.part)
    (baseAt : Derives host recognizer (_decls := decls) base (.check ⟨⟨_, formed.base⟩, none⟩) whole)
    (partAt : Derives host recognizer (_decls := decls.faceExtension formed.input.face)
      part (.check ⟨⟨_, formed.part⟩, none⟩) localPart)
    {test : DependentGlue.BoundaryCheck formed.input} (boundary : host.lexical.glueBoundary formed.input = some test)
    (fits : DependentGlue.Compatible formed.input whole.member localPart.member) :
    Packet host recognizer decls (.unglue (.ascribe type (.glue base part))) := by
  let original := introduceGlue formed whole localPart fits
  let reading := SurfaceReading.ofDecorated (.unglue formed (reexposedTerm same original))
  refine ⟨reading, .unglue (.ascribe typeAt (.glue chosen baseAt partAt boundary fits))
    (unglue_restored formed same hidden original), pack whole.term.read.allowCuts, ?_⟩
  have erased : PrincipalRetagComputation (ofReading reading) (glueRedex formed whole.term.read localPart.term.read fits) :=
    unglue_cancel_principal formed (rebuildIso same) typeRead.expected.form formed.tree original.term.read.allowCuts rfl
  have reduced := NativeCutProof.GlueBeta.contextual (.checked formed whole.term.read localPart.term.read fits whole.formation)
  exact .more erased (.single (boundary_to_principalRetag reduced))

private structure RebuiltChoice {original selected : ExpectedType c} (site : IntroductionSite original selected) : Type 1 where
  exactGoal : selected = rebuiltGoal original
  exactSite : site = rebuiltSite exactGoal

private def rebuiltChoice {original selected : ExpectedType c} (site : IntroductionSite original selected) :
    Option (RebuiltChoice site) :=
  match site with
  | .direct => none
  | .rebuilt => some ⟨rfl, rfl⟩

private noncomputable def readSelectedPath (host : Host) (recognizer : Recognizer) (decls : VariableDeclarations scope)
    {type : Source (.russell .formation) n scope.dimensionCount} {typeRead : TypeReading c}
    (typeAt : Derives host recognizer (_decls := decls) type (.russell .formation) typeRead)
    (body : Source .check n (scope.dimensionCount + 1)) (position : Dimension scope.dimensionCount)
    {selected : ExpectedType c} (head : ExpectedType.StandardPathHead selected)
    (site : IntroductionSite typeRead.expected selected) (chosen : choosePath host.lexical typeRead = some ⟨_, site, head⟩) :
    Option (Packet host recognizer decls (.pathApply (.ascribe type (.path body)) position)) :=
  match head, site, chosen with
  | .formed (ambient := ambient) form ends, site, chosen =>
    if hidden : typeRead.expected.form.rootIsPull = true then do
      let actual ← rebuiltChoice site
      let inside ← (run host recognizer scope.dimension decls.dimensionExtension body (.check ⟨⟨_, form⟩, none⟩)).attach
      match (host.lexical.pathBoundary ambient).attach with
      | none => none
      | some boundary =>
        if fits : boundary.val.test inside.val.member ends = true then
          have canonical : choosePath host.lexical typeRead =
              some ⟨_, rebuiltSite actual.exactGoal, .formed form ends⟩ :=
            chosen.trans (congrArg (fun entry => some (Lexical.Introduction.mk _ entry (ExpectedType.StandardPathHead.formed form ends))) actual.exactSite)
          some (rebuiltPathPacket typeAt form ends actual.exactGoal hidden canonical inside.val
            ((run_iff host recognizer _ _ _).mp inside.property) boundary.property
            ((boundary.val.exact _ _).mp fits) position)
        else none
    else none

/-- Discover the actual rebuilt generated Path case from native
selection metadata, and reconstruct the checked body and endpoints. -/
noncomputable def readRebuiltPath (host : Host) (recognizer : Recognizer) (decls : VariableDeclarations scope)
    (type : Source (.russell .formation) n scope.dimensionCount) (body : Source .check n (scope.dimensionCount + 1))
    (position : Dimension scope.dimensionCount) :
    Option (Packet host recognizer decls (.pathApply (.ascribe type (.path body)) position)) := do
  let found ← (run host recognizer scope decls type (.russell .formation)).attach
  let selected ← (choosePath host.lexical found.val).attach
  readSelectedPath host recognizer decls ((run_iff host recognizer _ _ _).mp found.property) body position
    selected.val.head selected.val.site selected.property

private noncomputable def readSelectedGlue (host : Host) (recognizer : Recognizer) (decls : VariableDeclarations scope)
    {type : Source (.russell .formation) n scope.dimensionCount} {typeRead : TypeReading c}
    (typeAt : Derives host recognizer (_decls := decls) type (.russell .formation) typeRead)
    (base part : Source .check n scope.dimensionCount)
    {selected : ExpectedType c} (head : ExpectedType.GlueHead selected)
    (site : IntroductionSite typeRead.expected selected) (chosen : chooseGlue typeRead.expected = some ⟨_, site, head⟩) :
    Option (Packet host recognizer decls (.unglue (.ascribe type (.glue base part)))) :=
  match head, site, chosen with
  | .formed formed, site, chosen =>
    if hidden : typeRead.expected.form.rootIsPull = true then do
      let actual ← rebuiltChoice site
      let whole ← (run host recognizer scope decls base (.check ⟨⟨_, formed.base⟩, none⟩)).attach
      let localPart ← (run host recognizer (scope.face formed.input.face) (decls.faceExtension formed.input.face)
        part (.check ⟨⟨_, formed.part⟩, none⟩)).attach
      match (host.lexical.glueBoundary formed.input).attach with
      | none => none
      | some boundary =>
        if fits : boundary.val.test whole.val.member localPart.val.member = true then
          have canonical : chooseGlue typeRead.expected = some ⟨_, rebuiltSite actual.exactGoal, .formed formed⟩ :=
            chosen.trans (congrArg (fun entry => some (Lexical.Introduction.mk _ entry (ExpectedType.GlueHead.formed formed))) actual.exactSite)
          some (rebuiltGluePacket typeAt formed actual.exactGoal hidden canonical whole.val localPart.val
            ((run_iff host recognizer _ _ _).mp whole.property) ((run_iff host recognizer _ _ _).mp localPart.property)
            boundary.property ((boundary.val.exact _ _).mp fits))
        else none
    else none

noncomputable def readRebuiltGlue (host : Host) (recognizer : Recognizer) (decls : VariableDeclarations scope)
    (type : Source (.russell .formation) n scope.dimensionCount) (base part : Source .check n scope.dimensionCount) :
    Option (Packet host recognizer decls (.unglue (.ascribe type (.glue base part)))) := do
  let found ← (run host recognizer scope decls type (.russell .formation)).attach
  let selected ← (chooseGlue found.val.expected).attach
  readSelectedGlue host recognizer decls ((run_iff host recognizer _ _ _).mp found.property) base part
    selected.val.head selected.val.site selected.property

noncomputable def exposeRebuilt (host : Host) (recognizer : Recognizer) (decls : VariableDeclarations scope) :
    (written : Source .synth n scope.dimensionCount) → Option (Packet host recognizer decls written)
  | .pathApply (.ascribe type (.path body)) position => readRebuiltPath host recognizer decls type body position
  | .unglue (.ascribe type (.glue base part)) => readRebuiltGlue host recognizer decls type base part
  | _ => none

theorem exposeRebuilt_reads {written : Source .synth n scope.dimensionCount}
    {packet : Packet host recognizer decls written} (_found : exposeRebuilt host recognizer decls written = some packet) :
    run host recognizer scope decls written .synth = some packet.reading :=
  packet.reads

private theorem rebuiltChoice_exact {original selected : ExpectedType c} (same : selected = rebuiltGoal original) :
    rebuiltChoice (rebuiltSite same) = some ⟨same, rfl⟩ := by
  cases same
  rfl

theorem readRebuiltPath_complete {type : Source (.russell .formation) n scope.dimensionCount}
    {body : Source .check n (scope.dimensionCount + 1)} {typeRead : TypeReading c}
    (typeAt : Derives host recognizer (_decls := decls) type (.russell .formation) typeRead)
    {ambient : Ambient c} (form : Derivation _ ambient) (ends : Endpoints ambient)
    (same : (⟨pathType ends, formPath form ends⟩ : ExpectedType c) = rebuiltGoal typeRead.expected)
    (hidden : typeRead.expected.form.rootIsPull = true)
    (chosen : choosePath host.lexical typeRead = some ⟨_, rebuiltSite same, .formed form ends⟩)
    (inside : SurfaceAt scope.dimension form)
    (bodyAt : Derives host recognizer (_decls := decls.dimensionExtension) body (.check ⟨⟨_, form⟩, none⟩) inside)
    {test : DependentPaths.BoundaryCheck ambient} (boundary : host.lexical.pathBoundary ambient = some test)
    (fits : BoundaryMatches inside.member ends) (position : Dimension scope.dimensionCount) :
    ∃ packet, readRebuiltPath host recognizer decls type body position = some packet := by
  unfold readRebuiltPath
  rw [Option.attach_eq_some _ ⟨typeRead, (run_iff _ _ _ _ _).mpr typeAt⟩]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Option.attach_eq_some _ ⟨⟨_, rebuiltSite same, .formed form ends⟩, chosen⟩]
  simp only [Option.bind_some, readSelectedPath, dite_eq_left hidden, rebuiltChoice_exact]
  rw [Option.attach_eq_some _ ⟨inside, (run_iff _ _ _ _ _).mpr bodyAt⟩]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Option.attach_eq_some _ ⟨test, boundary⟩]
  simp only [dite_eq_left ((test.exact _ _).mpr fits)]
  exact ⟨_, rfl⟩

theorem readRebuiltGlue_complete {type : Source (.russell .formation) n scope.dimensionCount}
    {base part : Source .check n scope.dimensionCount} {typeRead : TypeReading c}
    (typeAt : Derives host recognizer (_decls := decls) type (.russell .formation) typeRead)
    (formed : DependentGlue.Formation c)
    (same : (⟨formed.type, formed.tree⟩ : ExpectedType c) = rebuiltGoal typeRead.expected)
    (hidden : typeRead.expected.form.rootIsPull = true)
    (chosen : chooseGlue typeRead.expected = some ⟨_, rebuiltSite same, .formed formed⟩)
    (whole : SurfaceAt scope formed.base) (localPart : SurfaceAt (scope.face formed.input.face) formed.part)
    (baseAt : Derives host recognizer (_decls := decls) base (.check ⟨⟨_, formed.base⟩, none⟩) whole)
    (partAt : Derives host recognizer (_decls := decls.faceExtension formed.input.face)
      part (.check ⟨⟨_, formed.part⟩, none⟩) localPart)
    {test : DependentGlue.BoundaryCheck formed.input} (boundary : host.lexical.glueBoundary formed.input = some test)
    (fits : DependentGlue.Compatible formed.input whole.member localPart.member) :
    ∃ packet, readRebuiltGlue host recognizer decls type base part = some packet := by
  unfold readRebuiltGlue
  rw [Option.attach_eq_some _ ⟨typeRead, (run_iff _ _ _ _ _).mpr typeAt⟩]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Option.attach_eq_some _ ⟨⟨_, rebuiltSite same, .formed formed⟩, chosen⟩]
  simp only [Option.bind_some, readSelectedGlue, dite_eq_left hidden, rebuiltChoice_exact]
  rw [Option.attach_eq_some _ ⟨whole, (run_iff _ _ _ _ _).mpr baseAt⟩]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Option.attach_eq_some _ ⟨localPart, (run_iff _ _ _ _ _).mpr partAt⟩]
  simp only [Option.bind_some]
  rw [Option.attach_eq_some _ ⟨test, boundary⟩]
  simp only [dite_eq_left ((test.exact _ _).mpr fits)]
  exact ⟨_, rfl⟩

open NativeCutProof.NatNormalization (principalHead)

/-- The strict head dispatcher cannot contract an eliminator through
even a certified inverse pair until it is explicitly cancelled. -/
theorem strict_path_head_blocked {old : Presheaf.{0}} {family : Small old}
    (form : Derivation old family) (line : PathLine c family.family.projection) (position : Map c Interval)
    {B : Small c} {a : Section (line.fibrant family.kan)} (iso : FibrantIso (line.fibrant family.kan) B)
    (middle : Derivation c B) (outer : Derivation c (line.fibrant family.kan))
    (body : NativeJudgement true scope a) :
    principalHead (.pathApply form line (roundtripProof iso middle outer body) position) = false :=
  rfl

theorem strict_glue_head_blocked (formed : DependentGlue.Formation c) {B : Small c} {a : Section formed.type}
    (iso : FibrantIso formed.type B) (middle : Derivation c B) (outer : Derivation c formed.type)
    (body : NativeJudgement true scope a) :
    principalHead (.unglue formed (roundtripProof iso middle outer body)) = false :=
  rfl

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.PathGlueRetag

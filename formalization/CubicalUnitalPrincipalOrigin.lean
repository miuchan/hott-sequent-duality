import CubicalCheckedPrincipalOriginCompletion
import CubicalUnitalWrittenNativeAdequacy

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionPath ReductionJoin)
open CertifiedPeakCompletion (RankOrder)
open BoundSides (Dimension)
open DependentPaths (Ambient line computedEndpoints siteMap scopedPosition)
open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open NativeCutProof (CompiledReadingConversion ofReading)
open RankedOriginCompletion (NativeJoin emitted legacyCompiled_mixedJoin)
open OriginCompletion (canonicalCompiler Compiler)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s}
  {host : Host}

/-- A normalized-premise reading has an unchanged formation under
one further unital preparation. -/
theorem eliminateUnital_formation_fixed {body : CutSource s decls} {read : SurfaceReading s}
    (accepted : eliminateUnital host body = some read) : read.formation.unital = read.formation := by
  have observed := eliminateUnital_exact host body
  rw [accepted] at observed
  have exactObserved : observeUnital host body = some read.inferredMember := observed.symm
  have normalized := observeUnital_fixed host body
  rw [exactObserved] at normalized
  exact eq_of_heq (InferredMember.mk.inj (Option.some.inj normalized)).2.2

private theorem fixed_unital_compiledConversion {read : SurfaceReading s} (fixed : read.formation.unital = read.formation) :
    CompiledReadingConversion (unitalReading read) read := by
  have literal : read.term.read.allowCuts.formation = read.formation :=
    eq_of_heq (InferredMember.mk.inj (NativeCutProof.ofReading_inferred_exact read)).2.2
  have erase : NativeCutProof.IdentityErasure (ofReading (unitalReading read)) (ofReading read) := by
    change NativeCutProof.IdentityErasure
      ⟨_, _, .convert read.formation.unital (FibrantIso.identity read.type) read.term.read.allowCuts⟩
      ⟨_, _, read.term.read.allowCuts⟩
    rw [fixed, ← literal]
    exact .erase read.term.read.allowCuts
  exact .single (.inl (NativeCutProof.withIdentityErasure_iff_compatible.mp (.inr erase.contextual)))

private theorem pathFrame {lineContext : Presheaf.{0}} {family : Small lineContext}
    (form : Derivation lineContext family) (line : PathLine c family.family.projection)
    (position : WrittenPosition s) {first next : Section (line.fibrant family.kan)}
    {left : ParameterDecorated s first} {right : ParameterDecorated s next}
    (move : CompiledReadingConversion (SurfaceReading.ofDecorated left) (SurfaceReading.ofDecorated right)) :
    CompiledReadingConversion
      (SurfaceReading.ofDecorated (.pathApply form line left position position.interpret rfl))
      (SurfaceReading.ofDecorated (.pathApply form line right position position.interpret rfl)) := by
  have same : first = next := eq_of_heq (InferredMember.mk.inj move.preserves_inferred).2.1
  subst next
  exact NativeCutProof.symmetricConversion_underPremise move
    (fun proof => NativeJudgement.pathApply form line proof position.interpret)
    (fun step => .pathApply form line position.interpret step)

private theorem ordinaryComputation_in_legacy {first next : NativeCutProof s}
    (move : NativeCutProof.OrdinaryPathComputation first next) :
    NativeCutProof.ContextualComputation NativeCutProof.writtenReplayNativeRoots first next := by
  have old := NativeCutProof.boundaryComputation_of_principal
    (NativeCutProof.ContextualOrdinaryPathComputation.principal move.contextual)
  exact NativeCutProof.withIdentityErasure_iff_compatible.mp
    (.inl (NativeCutProof.repairedBoundary_in_specialized (NativeCutProof.boundaryComputation_in_repaired old)))

/-- This Path contraction acts on an already checked decorated body.
No claim about how a particular host obtained that body is used. -/
private theorem computedPath_compiled_replay (read : SurfaceReading s.dimension)
    (position : Dimension s.dimensionCount) :
    CompiledReadingConversion
      (SurfaceReading.ofDecorated (read.term.inferredPathRedex (WrittenPosition.ofScoped s position)))
      (read.pull s (siteMap (scopedPosition s position))) := by
  let written := WrittenPosition.ofScoped s position
  let actual := scopedPosition s position
  let code : MixedSubstitution.Code c s.dimension (siteMap actual) := MixedSubstitution.Code.factor _ _
  let checked := read.term.read
  let cut := NativeCutProof.computedPathCut checked code
  have root : NativeCutProof.ComputedPathBeta (ofReading (SurfaceReading.ofDecorated
      (read.term.inferredPathRedex written))) cut := by
    have literal : ofReading (SurfaceReading.ofDecorated (read.term.inferredPathRedex written)) =
        NativeCutProof.computedPathRedex checked actual := by
      change NativeCutProof.computedPathRedex checked written.interpret = NativeCutProof.computedPathRedex checked actual
      rw [WrittenPosition.interpret_scoped]
    rw [literal]
    exact .contract checked actual code
  have discharge : NativeCutProof.Step cut (ofReading (read.pull s (siteMap actual))) := by
    have target : ofReading (read.pull s (siteMap actual)) =
        ⟨_, _, (checked.eliminateAlong s (siteMap actual)).allowCuts⟩ :=
      congrArg (fun proof => NativeCutProof.mk _ _ proof.allowCuts)
        (NativeJudgement.eliminateDecoratedAlong_read checked s (siteMap actual))
    rw [target]
    exact .atProof (.contract code checked)
  exact .more (.inl (ordinaryComputation_in_legacy (.inl (.inr root))))
    (.single (.inl (ordinaryComputation_in_legacy (.inl (.inl discharge)))))

/-- The actual normalized-premise compiler performs computed Path
beta. The inserted identity conversion at the introduction has
an exact native erasure certificate, before the real dimension cut. -/
theorem eliminateUnital_computedPath {body : CutSource s.dimension decls.dimensionExtension}
    {read : SurfaceReading s.dimension} (accepted : eliminateUnital host body = some read)
    (position : Dimension s.dimensionCount) :
    ∃ before after,
      eliminateUnital host (.pathApply (.pathAbstract body) position) = some before ∧
      eliminateUnital host (.cut (Lexical.SubstitutionContext.singleDimension decls position) body) = some after ∧
      NativeJoin (emitted before) (emitted after) := by
  let abstracted : SurfaceReading s := .ofDecorated (.pathAbstract read.term)
  let data := line (computedEndpoints read.member)
  let atPosition := WrittenPosition.ofScoped s position
  let raw := SurfaceReading.ofDecorated (read.term.inferredPathRedex atPosition)
  let selected := unitalReading abstracted
  have fixed : abstracted.formation.unital = abstracted.formation := by
    change Derivation.path read.formation.unital data = Derivation.path read.formation data
    rw [eliminateUnital_formation_fixed accepted]
  have held : selected.term.read.formation = .path read.formation data := fixed
  let applied := SurfaceReading.ofDecorated (.pathApply read.formation data selected.term atPosition atPosition.interpret rfl)
  have found : selected.pathApplyScoped position = some applied :=
    SurfaceReading.pathApply_visible read.formation data selected.term held atPosition
  have erase : CompiledReadingConversion applied raw :=
    pathFrame read.formation data atPosition (fixed_unital_compiledConversion fixed)
  have reduces := computedPath_compiled_replay (s := s) read position
  let pulled := read.pull s (siteMap (scopedPosition s position))
  refine ⟨unitalReading applied,unitalReading pulled,?_,?_,
    unitalReading_preserves_completedMixedJoin (legacyCompiled_mixedJoin (erase.trans reduces))⟩
  · change eliminateWith host unitalReading (.pathApply (.pathAbstract body) position) = _
    simp only [eliminateWith]
    change ((((eliminateUnital host body).map (fun read => SurfaceReading.ofDecorated (.pathAbstract read.term))).map
      unitalReading).bind (fun read => read.pathApplyScoped position)).map unitalReading = _
    rw [accepted]
    exact congrArg (Option.map unitalReading) found
  · change eliminateWith host unitalReading (.cut (Lexical.SubstitutionContext.singleDimension decls position) body) = _
    simp only [eliminateWith]
    change ((eliminateUnital host body).map (fun read => read.pull s (siteMap (scopedPosition s position)))).map
      unitalReading = _
    rw [accepted]
    rfl

private theorem visibleProduct_at {type : Small c} {member : Section type}
    (term : ParameterDecorated s member) (form : Derivation c type) (same : term.read.formation = form) :
    (SurfaceReading.ofDecorated term).visibleProduct.map Subtype.val =
      (SurfaceReading.productAt form term same).map Subtype.val := by
  subst form
  rfl

private theorem normalizedProductHead {domain : Small c} {family : Small domain.family.total}
    (head : Derivation c domain) (tail : Derivation domain.family.total family)
    {member : Section (domain.pi family)} (term : ParameterDecorated s member)
    (formed : term.read.formation = .pi head tail) :
    (SurfaceReading.ofDecorated term).productHead = some ⟨_,_,head,tail,member,term,formed⟩ := by
  have found := visibleProduct_at term (.pi head tail) formed
  change (SurfaceReading.ofDecorated term).visibleProduct.map Subtype.val = some _ at found
  unfold SurfaceReading.productHead
  cases choices : (SurfaceReading.ofDecorated term).visibleProduct with
  | none => rw [choices] at found; cases found
  | some exact =>
    rw [choices] at found
    exact found

private theorem applicationFrame {domain : Small c} {family : Small domain.family.total}
    (tail : Derivation domain.family.total family) {argument : Section domain} (operand : ParameterDecorated s argument)
    {a b : Section (domain.pi family)} {left : ParameterDecorated s a} {right : ParameterDecorated s b}
    (move : CompiledReadingConversion (SurfaceReading.ofDecorated left) (SurfaceReading.ofDecorated right)) :
    CompiledReadingConversion (SurfaceReading.ofDecorated (.apply tail left operand))
      (SurfaceReading.ofDecorated (.apply tail right operand)) := by
  have same : a = b := eq_of_heq (InferredMember.mk.inj move.preserves_inferred).2.1
  subst b
  exact NativeCutProof.symmetricConversion_underPremise move
    (fun proof => NativeJudgement.apply tail proof operand.read.allowCuts)
    (fun step => .applyFn tail operand.read.allowCuts step)

private theorem lambda_compiled_replay {domain : Small c} (head : Derivation c domain)
    (body : SurfaceReading (.term s domain)) {argument : Section domain}
    (operand : ParameterDecorated s argument)
    (code : MixedSubstitution.Code c (.term s domain) argument.member) :
    CompiledReadingConversion
      (SurfaceReading.ofDecorated (.apply body.formation (.lambda head body.term) operand))
      (body.pull s argument.member) := by
  let cut := NativeCutProof.lambdaCut body.term.read code
  have beta : NativeCutProof.OrdinaryBeta
      (ofReading (SurfaceReading.ofDecorated (.apply body.formation (.lambda head body.term) operand))) cut :=
    .lambda head body.term.read operand.read code
  have discharge : NativeCutProof.Step cut (ofReading (body.pull s argument.member)) := by
    have target : ofReading (body.pull s argument.member) =
        ⟨_,_,(body.term.read.eliminateAlong s argument.member).allowCuts⟩ :=
      congrArg (fun proof => NativeCutProof.mk _ _ proof.allowCuts)
        (NativeJudgement.eliminateDecoratedAlong_read body.term.read s argument.member)
    rw [target]
    exact .atProof (.contract code body.term.read)
  exact .more (.inl (ordinaryComputation_in_legacy (.inr beta)))
    (.single (.inl (ordinaryComputation_in_legacy (.inl (.inl discharge)))))

/-- Ordinary beta replays through the normalized-premise checker
when the actual domain formation is fixed and the actual argument
conversion has supplied a section at that domain. -/
theorem eliminateUnital_lambda {domain : Small c} {head : Derivation c domain}
    {body : CutSource (.term s domain) (decls.termExtension head)} {arg : CutSource s decls}
    {bodyRead : SurfaceReading (.term s domain)} {argRead : SurfaceReading s} {used : SurfaceAt s head}
    (bodyAt : eliminateUnital host body = some bodyRead) (argAt : eliminateUnital host arg = some argRead)
    (selected : argRead.coerce host.lexical.conversions head = some used)
    (fixedDomain : head.unital = head) (script : LexicalTerm n s.dimensionCount) :
    ∃ before after,
      eliminateUnital host (.apply (.lambda head body) arg) = some before ∧
      eliminateUnital host (.cut (Lexical.SubstitutionContext.singleTerm decls head script used.member) body) = some after ∧
      NativeJoin (emitted before) (emitted after) := by
  let introduction : SurfaceReading s := .ofDecorated (.lambda head bodyRead.term)
  let normalized := unitalReading introduction
  have fixed : introduction.formation.unital = introduction.formation := by
    change Derivation.pi head.unital bodyRead.formation.unital = Derivation.pi head bodyRead.formation
    rw [fixedDomain, eliminateUnital_formation_fixed bodyAt]
  have retained : normalized.term.read.formation = .pi head bodyRead.formation := fixed
  let picked : SurfaceReading.ProductHead s := ⟨_,_,head,bodyRead.formation,normalized.member,normalized.term,retained⟩
  have headFound : normalized.productHead = some picked :=
    normalizedProductHead head bodyRead.formation normalized.term retained
  have found : normalized.apply host.lexical.conversions argRead = some (picked.applyExact used.term) :=
    (SurfaceReading.apply_exact _ _ _ _).mpr ⟨picked,headFound,used,selected,rfl⟩
  let ctx := Lexical.SubstitutionContext.singleTerm decls head script used.member
  let pulled := bodyRead.pull s used.member.member
  have erases := applicationFrame bodyRead.formation used.term (fixed_unital_compiledConversion fixed)
  have computes := lambda_compiled_replay head bodyRead used.term ctx.geometry.code
  refine ⟨unitalReading (picked.applyExact used.term),unitalReading pulled,?_,?_,
    unitalReading_preserves_completedMixedJoin (legacyCompiled_mixedJoin (erases.trans computes))⟩
  · change eliminateWith host unitalReading (.apply (.lambda head body) arg) = _
    simp only [eliminateWith]
    change ((do
      let fn ← ((eliminateUnital host body).map (fun read => SurfaceReading.ofDecorated (.lambda head read.term))).map unitalReading
      let actual ← eliminateUnital host arg
      fn.apply host.lexical.conversions actual) : Option _).map unitalReading = _
    rw [bodyAt,argAt]
    exact congrArg (Option.map unitalReading) found
  · change eliminateWith host unitalReading (.cut ctx body) = _
    simp only [eliminateWith]
    change ((eliminateUnital host body).map (fun read => read.pull s used.member.member)).map unitalReading = _
    rw [bodyAt]
    rfl

private def GeometryAllowsCutRoot : ∀ {context : Presheaf.{0}} {k : Nat} {scope : Telescope context k}
    {variables : VariableDeclarations scope}, CutSource scope variables → Prop
  | _,_,_,_,.cut ctx body =>
    (ctx.n = ctx.m ∧ ctx.source.dimensionCount = ctx.target.dimensionCount) ∨ ¬ body.SourceCutFree
  | _,_,_,_,_ => False

private theorem geometric_root_shape {first next : CutSource s decls} (root : GeometricUnitalCut first next) :
    GeometryAllowsCutRoot first := by
  cases root with
  | erase geometry unit term => exact .inl ⟨rfl,rfl⟩
  | fuse site variables geometry term => exact .inr id

private theorem free_noGeometricStep {first next : CutSource s decls} (step : ContextStep geometricUnitalRoots first next) :
    first.SourceCutFree → False := by
  induction step with
  | root redex =>
    cases (show GeometricUnitalCut _ _ from redex) <;> exact id
  | cut => exact id
  | applyFn _ _ ih | pairLeft _ _ _ _ ih | glueBase _ _ _ ih | composeCap _ _ _ _ ih =>
    exact fun clear => ih clear.1
  | applyArg _ _ ih | pairRight _ _ _ _ ih | gluePart _ _ _ ih => exact fun clear => ih clear.2
  | pathLower _ _ _ _ ih => exact fun clear => ih clear.1
  | pathUpper _ _ _ _ ih => exact fun clear => ih clear.2.1
  | pathBody _ _ _ _ ih => exact fun clear => ih clear.2.2
  | composeWall _ _ _ index _ _ ih => exact fun clear => ih (clear.2 index)
  | _ => assumption

theorem SourceCutFree.canonicalUnital_eq {first : CutSource s decls} (free : first.SourceCutFree) :
    canonicalUnitalClass (scriptClass first) = scriptClass first := by
  symm
  apply canonicalUnitalClass_unique (.refl _)
  exact (unitalClass_terminal_iff_noGeometricStep _).mpr (fun after move => free_noGeometricStep move free)

/-- A single cut between telescopes of different ordinary or cubical
widths cannot be an identity; a cut-free child rules out fusion. -/
theorem canonicalUnital_single_nondegenerate_cut {ctx : Lexical.SubstitutionContext}
    {body : CutSource ctx.source ctx.sourceDecls} (free : body.SourceCutFree)
    (width : ¬ (ctx.n = ctx.m ∧ ctx.source.dimensionCount = ctx.target.dimensionCount)) :
    canonicalUnitalClass (scriptClass (.cut ctx body)) = scriptClass (.cut ctx body) := by
  symm
  apply canonicalUnitalClass_unique (.refl _)
  apply (unitalClass_terminal_iff_noGeometricStep _).mpr
  intro _ move
  rcases move.cut_view with root | ⟨_,inside,_⟩
  · have possible := geometric_root_shape (show GeometricUnitalCut _ _ from root)
    change (ctx.n = ctx.m ∧ ctx.source.dimensionCount = ctx.target.dimensionCount) ∨ ¬ body.SourceCutFree at possible
    rcases possible with impossible | cuts
    · exact width impossible
    · exact cuts free
  · exact free_noGeometricStep inside free

private theorem dimensionCut_canonical {body : CutSource s.dimension decls.dimensionExtension}
    (free : body.SourceCutFree) (position : Dimension s.dimensionCount) :
    canonicalUnitalClass (scriptClass (.cut (Lexical.SubstitutionContext.singleDimension decls position) body)) =
      scriptClass (.cut (Lexical.SubstitutionContext.singleDimension decls position) body) :=
  canonicalUnital_single_nondegenerate_cut free (by
    rintro ⟨_,same⟩
    change s.dimensionCount + 1 = s.dimensionCount at same
    omega)

namespace UnitalPrincipalOrigin

/-- Each supported principal step is already an actual step of the
old checked principal relation at a written position. Its extra
certificate relates the two proofs emitted by the canonical checker. -/
def CanonicalPrincipalStep (host : Host) (first next : ScriptClass s decls) : Prop :=
  QuotientScriptStep (principalRules host) first next ∧
    ∃ left right, canonicalCompiler host first = some left ∧ canonicalCompiler host next = some right ∧
      NativeJoin (emitted left) (emitted right)

def mixedSystem (host : Host) : RankedOriginCompletion.WrittenSystem s decls Nat where
  moves first next := QuotientScriptStep unitalCutRoots first next ∨ CanonicalPrincipalStep host first next
  rank := scriptClassWeight
  decreases := by
    intro first next move
    rcases move with ⟨origin,target,atTerm,rfl,rfl⟩ | ⟨⟨origin,target,atTerm,rfl,rfl⟩,_⟩
    · exact atTerm.decreases (fun edge => UnitalCutShape.decreases edge)
    · exact atTerm.decreases (principalRules_decrease host)

theorem mixed_signedReplay (host : Host) :
    RankedOriginCompletion.SignedReplay (mixedSystem (s := s) (decls := decls) host) (canonicalCompiler host) := by
  intro first next read edge checked
  have keep {origin target : ScriptClass s decls} (move : QuotientScriptStep unitalCutRoots origin target) :
      canonicalCompiler host origin = canonicalCompiler host target :=
    congrArg (eliminateUnitalClass host) (canonicalUnitalClass_eq_iff_join.mpr ⟨_, .single move, .refl _⟩)
  rcases edge with (unit | ⟨actual,left,right,acceptedL,acceptedR,replay⟩) |
    (unit | ⟨actual,left,right,acceptedL,acceptedR,replay⟩)
  · exact ⟨read,(keep unit).symm.trans checked,ReductionJoin.refl _ _⟩
  · exact ⟨right,acceptedR,Option.some.inj (acceptedL.symm.trans checked) ▸ replay⟩
  · exact ⟨read,(keep unit).trans checked,ReductionJoin.refl _ _⟩
  · exact ⟨left,acceptedL,Option.some.inj (acceptedR.symm.trans checked) ▸ replay.symm⟩

/-- A computed Path root with a cut-free body is a real principal
step of the mixed graph. Canonicalization retains the exact body
and does not erase its signed dimension cut. -/
theorem computedPath {body : CutSource s.dimension decls.dimensionExtension}
    {old checked : SurfaceReading s.dimension} (bodyAt : Derives host body old)
    (normalized : eliminateUnital host body = some checked) (free : body.SourceCutFree)
    (position : Dimension s.dimensionCount) :
    CanonicalPrincipalStep host
      (scriptClass (.pathApply (.pathAbstract body) position))
      (scriptClass (.cut (Lexical.SubstitutionContext.singleDimension decls position) body)) := by
  let ctx := Lexical.SubstitutionContext.singleDimension decls position
  let first : CutSource s decls := .pathApply (.pathAbstract body) position
  let next : CutSource s decls := .cut ctx body
  have firstFree : first.SourceCutFree := free
  have finalFixed : canonicalUnitalClass (scriptClass next) = scriptClass next :=
    dimensionCut_canonical free position
  obtain ⟨left,right,before,after,native⟩ := eliminateUnital_computedPath normalized position
  refine ⟨⟨first,next,.root (.path bodyAt position),rfl,rfl⟩,left,right,?_,?_,native⟩
  · unfold canonicalCompiler
    rw [firstFree.canonicalUnital_eq]
    exact before
  · unfold canonicalCompiler
    rw [finalFixed]
    exact after

/-- On a cut-free body, this new principal edge cannot already
be supplied by any zigzag of written unit and fusion alone. -/
theorem computedPath_not_unital {body : CutSource s.dimension decls.dimensionExtension}
    (free : body.SourceCutFree) (position : Dimension s.dimensionCount) :
    unitalScriptClass (.pathApply (.pathAbstract body) position) ≠
      unitalScriptClass (.cut (Lexical.SubstitutionContext.singleDimension decls position) body) := by
  intro same
  have normal := canonicalUnitalClass_eq_iff_join.mpr (unitalScriptClass_eq_iff_join.mp same)
  have sourceFree : (CutSource.pathApply (.pathAbstract body) position).SourceCutFree := free
  have equalClasses := sourceFree.canonicalUnital_eq.symm.trans (normal.trans (dimensionCut_canonical free position))
  have weight := congrArg scriptClassWeight equalClasses
  change body.reductionWeight + 1 + 1 = body.reductionWeight + 1 at weight
  omega

/-- The normal checker and the legacy rule may store different
operand proofs. Their selected argument sections must agree so that
the actual cut in both cases has exactly the same geometry. -/
theorem lambda {domain : Small c} {head : Derivation c domain}
    {body : CutSource (.term s domain) (decls.termExtension head)} {arg : CutSource s decls}
    {legacyBody : SurfaceReading (.term s domain)} {legacyArg : SurfaceReading s} {legacy : SurfaceAt s head}
    {newBody : SurfaceReading (.term s domain)} {newArg : SurfaceReading s} {used : SurfaceAt s head}
    (oldBody : Derives host body legacyBody) (oldArg : Derives host arg legacyArg)
    (oldSelected : legacyArg.coerce host.lexical.conversions head = some legacy)
    (bodyAt : eliminateUnital host body = some newBody) (argAt : eliminateUnital host arg = some newArg)
    (selected : newArg.coerce host.lexical.conversions head = some used)
    (agrees : legacy.member = used.member) (fixedDomain : head.unital = head)
    (bodyFree : body.SourceCutFree) (argFree : arg.SourceCutFree) (code : LexicalTerm n s.dimensionCount) :
    CanonicalPrincipalStep host
      (scriptClass (.apply (.lambda head body) arg))
      (scriptClass (.cut (Lexical.SubstitutionContext.singleTerm decls head code used.member) body)) := by
  let ctx := Lexical.SubstitutionContext.singleTerm decls head code used.member
  let first : CutSource s decls := .apply (.lambda head body) arg
  let next : CutSource s decls := .cut ctx body
  have firstFree : first.SourceCutFree := ⟨bodyFree,argFree⟩
  have finalFixed : canonicalUnitalClass (scriptClass next) = scriptClass next :=
    canonicalUnital_single_nondegenerate_cut bodyFree (by
      rintro ⟨same,_⟩
      change n + 1 = n at same
      omega)
  obtain ⟨left,right,before,after,native⟩ := eliminateUnital_lambda bodyAt argAt selected fixedDomain code
  have root : PrincipalRoot host first
      (.cut (Lexical.SubstitutionContext.singleTerm decls head code legacy.member) body) :=
    .lambda oldBody oldArg oldSelected code
  have target : CutSource.cut (Lexical.SubstitutionContext.singleTerm decls head code legacy.member) body = next := by
    let cutWith (member : Section domain) : CutSource s decls :=
      .cut (Lexical.SubstitutionContext.singleTerm decls head code member) body
    change cutWith legacy.member = cutWith used.member
    exact congrArg cutWith agrees
  refine ⟨⟨first,next,.root (target ▸ root),rfl,rfl⟩,left,right,?_,?_,native⟩
  · unfold canonicalCompiler
    rw [firstFree.canonicalUnital_eq]
    exact before
  · unfold canonicalCompiler
    rw [finalFixed]
    exact after

/-- Any finite mixed written conversion transports an actual accepted
canonical emission and a native join. No acceptance hypothesis at
the far endpoint is needed. -/
theorem mixed_replays_writtenConversion {first next : ScriptClass s decls}
    (path : RankedOriginCompletion.WrittenConversion (mixedSystem host) first next)
    {read : SurfaceReading s} (checked : canonicalCompiler host first = some read) :
    ∃ result, canonicalCompiler host next = some result ∧ NativeJoin (emitted read) (emitted result) := by
  let start := OriginCompletion.compileState checked
  obtain ⟨finish,written,keeps,_⟩ := RankedOriginCompletion.lift_writtenConversion (mixed_signedReplay host)
    (input := start) path
  obtain ⟨result,accepted,joined⟩ := finish.fits
  rw [keeps] at joined
  exact ⟨result,written ▸ accepted,joined.symm⟩

/-- The new joint completion is exact for written conversions using
both original unit/fusion moves and certified canonical principal
moves, including both orientations. -/
theorem emissions_join_iff_written {first next : CutSource s decls}
    {left right : SurfaceReading s} (atLeft : eliminateCanonicalUnital host first = some left)
    (atRight : eliminateCanonicalUnital host next = some right) :
    ReductionJoin RankedOriginCompletion.Step
      (RankedOriginCompletion.complete (mixedSystem host) (OriginCompletion.compileState
        (check := canonicalCompiler host) (origin := scriptClass first) atLeft))
      (RankedOriginCompletion.complete (mixedSystem host) (OriginCompletion.compileState
        (check := canonicalCompiler host) (origin := scriptClass next) atRight)) ↔
      RankedOriginCompletion.WrittenConversion (mixedSystem host) (scriptClass first) (scriptClass next) :=
  RankedOriginCompletion.join_iff_written (mixed_signedReplay host)

end UnitalPrincipalOrigin

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

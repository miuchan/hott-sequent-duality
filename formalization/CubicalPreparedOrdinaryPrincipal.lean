import CubicalCanonicalUnitalReplay
import CubicalUnitalPairPrincipalReplay

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open FormationCompiler (Derivation UnitalPullStep)
open ScheduledRussellProducts (Small)
open CodeExposurePrincipalOrigin (presented)
open NativeCutProof (CompiledReadingConversion ofReading canonicalFormation_join_of_mixed
  canonicalFormation_join_trans canonicalFormation_join_under_unitalReading)
open RankedOriginCompletion (legacyCompiled_mixedJoin)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s} {host : Host}

/-- The prepared compiler has an accepted reading with the actual
legacy type, section, and formation after unit normalization. -/
def PreparedObservation (host : Host) (term : CutSource s decls) (legacy : SurfaceReading s) : Prop :=
  (eliminateUnital host (presented term)).map (fun read => read.inferredMember.unital) =
    some legacy.inferredMember.unital

theorem PreparedObservation.accepted {term : CutSource s decls} {legacy : SurfaceReading s}
    (observed : PreparedObservation host term legacy) :
    ∃ read, eliminateUnital host (presented term) = some read ∧ legacy.inferredMember.unital = read.inferredMember.unital := by
  obtain ⟨read,compiled,equal⟩ := Option.map_eq_some_iff.mp observed
  exact ⟨read,compiled,equal.symm⟩

private theorem coerce_at_prepared_head {legacy prepared : SurfaceReading s} {A : Small c}
    {head : Derivation c A} {chosen : SurfaceAt s head}
    (stable : host.lexical.conversions.RespectsUnital)
    (same : legacy.inferredMember.unital = prepared.inferredMember.unital)
    (checked : legacy.coerce host.lexical.conversions head = some chosen) :
    ∃ next : SurfaceAt s head.unital, prepared.coerce host.lexical.conversions head.unital = some next ∧
      chosen.member = next.member := by
  obtain ⟨previous,offered,kept,_⟩ := SurfaceReading.coerce_of_unital_eq stable same checked
  obtain ⟨iso,found,rfl⟩ := (prepared.coerce_exact _ _ previous).mp offered
  have atUnital : host.lexical.conversions.query prepared.formation head.unital = some iso :=
    (stable.replay (source := prepared.formation) (source' := prepared.formation) (target := head) (target' := head.unital)
      rfl (UnitalPullStep.unital_idempotent head).symm).symm.trans found
  let next : SurfaceAt s head.unital := ⟨_,.convert head.unital iso prepared.term,rfl⟩
  exact ⟨next,(prepared.coerce_exact _ _ next).mpr ⟨_,atUnital,rfl⟩,kept⟩

private theorem visibleProduct_at {A : Small c} {value : Section A}
    (proof : ParameterDecorated s value) (form : Derivation c A) (same : proof.read.formation = form) :
    (SurfaceReading.ofDecorated proof).visibleProduct.map Subtype.val =
      (SurfaceReading.productAt form proof same).map Subtype.val := by
  subst form
  rfl

private theorem productHead_of_pi {A : Small c} {B : Small A.family.total}
    (head : Derivation c A) (tail : Derivation A.family.total B)
    {value : Section (A.pi B)} (proof : ParameterDecorated s value)
    (same : proof.read.formation = .pi head tail) :
    (SurfaceReading.ofDecorated proof).productHead = some ⟨_,_,head,tail,value,proof,same⟩ := by
  have found := visibleProduct_at proof (.pi head tail) same
  change (SurfaceReading.ofDecorated proof).visibleProduct.map Subtype.val = some _ at found
  unfold SurfaceReading.productHead
  cases chosen : (SurfaceReading.ofDecorated proof).visibleProduct with
  | none => rw [chosen] at found; cases found
  | some selected => rw [chosen] at found; exact found

private theorem application_erases_preparation {A : Small c} {B : Small A.family.total}
    (tail : Derivation A.family.total B)
    {function : Section (A.pi B)} (proof : ParameterDecorated s function)
    {argument : Section A} (operand : ParameterDecorated s argument) :
    CanonicalFormationOrigin.NativeJoin
      (CanonicalFormationOrigin.emitted (.ofDecorated (.apply tail (unitalReading (.ofDecorated proof)).term operand)))
      (CanonicalFormationOrigin.emitted (.ofDecorated (.apply tail proof operand))) := by
  let bare : SurfaceReading s := .ofDecorated proof
  have erase := NativeCutProof.canonicalFormation_of_unitalReading bare
  have moved := NativeCutProof.canonicalFormationIdentityRoots.compatible_of_unital erase erase.preserves_unital
  have application : NativeCutProof.NativeWithCanonicalFormation
      (ofReading (.ofDecorated (.apply tail (unitalReading bare).term operand)))
      (ofReading (.ofDecorated (.apply tail proof operand))) := by
    apply Or.inr
    cases moved with
    | atProof inner => exact .atProof (.applyFn tail operand.read.allowCuts inner)
  exact NativeCutProof.canonicalFormation_join_iff_conversion.mpr (.single (.inl application))

private theorem ordinary_in_legacy {first next : NativeCutProof s}
    (move : NativeCutProof.OrdinaryPathComputation first next) :
    NativeCutProof.ContextualComputation NativeCutProof.writtenReplayNativeRoots first next :=
  NativeCutProof.withIdentityErasure_iff_compatible.mp (.inl
    (NativeCutProof.repairedBoundary_in_specialized
      (NativeCutProof.boundaryComputation_in_repaired
        (NativeCutProof.boundaryComputation_of_principal
          (NativeCutProof.ContextualOrdinaryPathComputation.principal move.contextual)))))

private theorem actual_lambdaCut {A : Small c} (head : Derivation c A)
    (read : SurfaceReading (.term s A)) {argument : Section A}
    (operand : ParameterDecorated s argument)
    (code : MixedSubstitution.Code c (.term s A) argument.member) :
    CompiledReadingConversion
      (.ofDecorated (.apply read.formation (.lambda head read.term) operand))
      (read.pull s argument.member) := by
  let cut := NativeCutProof.lambdaCut read.term.read code
  have beta : NativeCutProof.OrdinaryBeta
      (ofReading (.ofDecorated (.apply read.formation (.lambda head read.term) operand))) cut :=
    .lambda head read.term.read operand.read code
  have finish : NativeCutProof.Step cut (ofReading (read.pull s argument.member)) := by
    have goal : ofReading (read.pull s argument.member) =
        ⟨_,_,(read.term.read.eliminateAlong s argument.member).allowCuts⟩ :=
      congrArg (fun proof => NativeCutProof.mk _ _ proof.allowCuts)
        (NativeJudgement.eliminateDecoratedAlong_read read.term.read s argument.member)
    rw [goal]
    exact .atProof (.contract code read.term.read)
  exact .more (.inl (ordinary_in_legacy (.inr beta))) (.single (.inl (ordinary_in_legacy (.inl (.inl finish)))))

/-- Recover the prepared lambda operand at the actual unital domain.
Its section is literally the one used by the legacy written cut.
The check on the body may also reject: both branches then reject. -/
theorem eliminateUnital_lambda_of_observed_argument {A : Small c} {head : Derivation c A}
    {body : CutSource (.term s A) (decls.termExtension head)} {arg : CutSource s decls}
    {legacy : SurfaceReading s} {used : SurfaceAt s head}
    (chosen : legacy.coerce host.lexical.conversions head = some used)
    (stable : host.lexical.conversions.RespectsUnital)
    (observed : (eliminateUnital host arg).map (fun read => read.inferredMember.unital) =
      some legacy.inferredMember.unital)
    (script : LexicalTerm n s.dimensionCount) :
    PresentationOptionReplay
      (eliminateUnital host (.apply (.lambda head body) arg))
      (eliminateUnital host (.cut (Lexical.SubstitutionContext.singleTerm decls head script used.member) body)) := by
  obtain ⟨argRead,argAt,reread⟩ := Option.map_eq_some_iff.mp observed
  obtain ⟨actual,selected,same⟩ := coerce_at_prepared_head stable reread.symm chosen
  let original := Lexical.SubstitutionContext.singleTerm decls head script used.member
  let target := Lexical.SubstitutionContext.singleTerm decls head script actual.member
  let residual (member : Section A) : CutSource s decls :=
    .cut (Lexical.SubstitutionContext.singleTerm decls head script member) body
  have preserves : residual used.member = residual actual.member := congrArg residual same
  have source_eq :
      eliminateUnital host (.apply (.lambda head body) arg) =
      ((do
        let fn ← ((eliminateUnital host body).map (fun read => SurfaceReading.ofDecorated (.lambda head read.term))).map unitalReading
        let arg ← eliminateUnital host arg
        fn.apply host.lexical.conversions arg) : Option _).map unitalReading := rfl
  have target_eq (ctx : Lexical.SubstitutionContext) (term : CutSource ctx.source ctx.sourceDecls) :
      eliminateUnital host (.cut ctx term) =
      ((eliminateUnital host term).map (fun read => read.pull ctx.target ctx.geometry.map)).map unitalReading := rfl
  cases bodyAt : eliminateUnital host body with
  | none =>
    have rejectsBefore : eliminateUnital host (.apply (.lambda head body) arg) = none := by
      rw [source_eq,bodyAt]
      rfl
    have rejectsAfter : eliminateUnital host (.cut original body) = none :=
      (target_eq original body).trans (congrArg (fun result : Option (SurfaceReading original.source) =>
        (result.map (fun read => read.pull original.target original.geometry.map)).map unitalReading) bodyAt)
    exact rejectsBefore.symm ▸ rejectsAfter.symm ▸ (show PresentationOptionReplay (s := s) none none from .none)
  | some bodyRead =>
    let raw : SurfaceReading s := .ofDecorated (.lambda head bodyRead.term)
    let fn := unitalReading raw
    have product : fn.term.read.formation = .pi head.unital bodyRead.formation := by
      change Derivation.pi head.unital bodyRead.formation.unital = Derivation.pi head.unital bodyRead.formation
      rw [eliminateUnital_formation_fixed bodyAt]
    let picked : SurfaceReading.ProductHead s :=
      ⟨_,_,head.unital,bodyRead.formation,fn.member,fn.term,product⟩
    have visible : fn.productHead = some picked := productHead_of_pi _ _ _ product
    have application : fn.apply host.lexical.conversions argRead = some (picked.applyExact actual.term) :=
      (SurfaceReading.apply_exact _ _ _ _).mpr ⟨picked,visible,actual,selected,rfl⟩
    have before : eliminateUnital host (.apply (.lambda head body) arg) = some (unitalReading (picked.applyExact actual.term)) := by
      rw [source_eq,bodyAt,argAt]
      exact congrArg (Option.map unitalReading) application
    let replaced := bodyRead.pull s actual.member.member
    have after : eliminateUnital host (residual actual.member) = some (unitalReading replaced) :=
      (target_eq target body).trans
        (congrArg (fun result : Option (SurfaceReading (.term s A)) =>
          (result.map (fun read => read.pull s actual.member.member)).map unitalReading) bodyAt)
    have joined := canonicalFormation_join_trans
      (application_erases_preparation bodyRead.formation raw.term actual.term)
      (canonicalFormation_join_of_mixed (legacyCompiled_mixedJoin
        (actual_lambdaCut head bodyRead actual.term target.geometry.code)))
    have legacyAfter : eliminateUnital host (residual used.member) = some (unitalReading replaced) :=
      (congrArg (fun term : CutSource s decls => eliminateUnital host term) preserves).trans after
    exact PresentationOptionReplay.of_checked_join before legacyAfter
      (canonicalFormation_join_under_unitalReading joined)

/-- A legacy lambda is a replayable root of the shared contextual
relation when its prepared argument gives the same complete unital
observation. The domain derivation itself need not be fixed. -/
theorem ReplayedPrincipalRoot.lambda_of_observation {A : Small c} {head : Derivation c A}
    {body : CutSource (.term s A) (decls.termExtension head)} {arg : CutSource s decls}
    {oldBody : SurfaceReading (.term s A)} {oldArg : SurfaceReading s} {used : SurfaceAt s head}
    (bodyAt : Derives host body oldBody) (argAt : Derives host arg oldArg)
    (chosen : oldArg.coerce host.lexical.conversions head = some used)
    (stable : host.lexical.conversions.RespectsUnital)
    (observed : PreparedObservation host arg oldArg) (script : LexicalTerm n s.dimensionCount) :
    ReplayedPrincipalRoot host (.apply (.lambda head body) arg)
      (.cut (Lexical.SubstitutionContext.singleTerm decls head script used.member) body) :=
  ⟨.lambda bodyAt argAt chosen script,
    eliminateUnital_lambda_of_observed_argument (body := presented body) chosen stable observed script⟩

section Sigma

variable {A : Small c} {B : Small A.family.total} {head : Derivation c A} {tail : Derivation A.family.total B}
  {lhs rhs : CutSource s decls}

/-- Recover the two prepared choices from the actual legacy pair.
The second query is transported into the fibre determined by the
first selected section. -/
theorem PairPremises.prepared_of_observations (legacy : PairPremises host head tail lhs rhs)
    (stable : host.lexical.conversions.RespectsUnital)
    (left : PreparedObservation host lhs legacy.firstReading)
    (right : PreparedObservation host rhs legacy.secondReading) :
    ∃ checked : UnitalPairPremises host head tail (presented lhs) (presented rhs),
      legacy.left.member = checked.left.member ∧ HEq legacy.right.member checked.right.member := by
  obtain ⟨first, firstAccepted, firstExact⟩ := left.accepted
  obtain ⟨next, nextAccepted, nextExact⟩ := right.accepted
  obtain ⟨left, leftSelected, leftSame,_⟩ := SurfaceReading.coerce_of_unital_eq stable firstExact legacy.leftSelected
  obtain ⟨right, rightSelected, rightSame,_⟩ := SurfaceReading.coerce_of_unital_eq stable nextExact legacy.rightSelected
  have inFibre (value : Section A) (same : legacy.left.member = value) :
      ∃ selected : SurfaceAt s (.pull tail value.member),
        next.coerce host.lexical.conversions (.pull tail value.member) = some selected ∧
          HEq legacy.right.member selected.member := by
    cases same
    exact ⟨right,rightSelected,heq_of_eq rightSame⟩
  obtain ⟨rightAt,chosen,kept⟩ := inFibre left.member leftSame
  exact ⟨⟨first,next,left,rightAt,firstAccepted,leftSelected,nextAccepted,chosen⟩,leftSame,kept⟩

private theorem visibleSum_at {type : Small c} {value : Section type}
    (proof : ParameterDecorated s value) (form : Derivation c type) (same : proof.read.formation = form) :
    (SurfaceReading.ofDecorated proof).visibleSum.map Subtype.val =
      (SurfaceReading.sumAt form proof same).map Subtype.val := by
  subst form
  rfl

private theorem sumHead_of_sigma (head : Derivation c A) (tail : Derivation A.family.total B)
    {value : Section (A.sigma B)} (proof : ParameterDecorated s value)
    (same : proof.read.formation = .sigma head tail) :
    (SurfaceReading.ofDecorated proof).sumHead = some ⟨_,_,head,tail,value,proof,same⟩ := by
  have found := visibleSum_at proof (.sigma head tail) same
  change (SurfaceReading.ofDecorated proof).visibleSum.map Subtype.val = some _ at found
  unfold SurfaceReading.sumHead
  cases chosen : (SurfaceReading.ofDecorated proof).visibleSum with
  | none => rw [chosen] at found; cases found
  | some selected => rw [chosen] at found; exact found

private theorem first_erases_preparation
    (head : Derivation c A) {value : Section (A.sigma B)} (proof : ParameterDecorated s value) :
    CanonicalFormationOrigin.NativeJoin
      (CanonicalFormationOrigin.emitted (.ofDecorated (.first head (unitalReading (.ofDecorated proof)).term)))
      (CanonicalFormationOrigin.emitted (.ofDecorated (.first head proof))) := by
  let bare : SurfaceReading s := .ofDecorated proof
  have erase := NativeCutProof.canonicalFormation_of_unitalReading bare
  have moved := NativeCutProof.canonicalFormationIdentityRoots.compatible_of_unital erase erase.preserves_unital
  have frame : NativeCutProof.NativeWithCanonicalFormation
      (ofReading (.ofDecorated (.first head (unitalReading bare).term))) (ofReading (.ofDecorated (.first head proof))) := by
    apply Or.inr
    cases moved with
    | atProof inner => exact .atProof (.first head inner)
  exact NativeCutProof.canonicalFormation_join_iff_conversion.mpr (.single (.inl frame))

private theorem first_pair_selectedNative (chosen : UnitalPairPremises host head tail lhs rhs) :
    CanonicalFormationOrigin.NativeJoin
      (CanonicalFormationOrigin.emitted (.ofDecorated (.first head.unital chosen.pairReading.term)))
      (CanonicalFormationOrigin.emitted (unitalReading (.ofDecorated chosen.left.term))) := by
  let left : SurfaceReading s := .ofDecorated chosen.left.term
  let wrapped := unitalReading left
  have erase := NativeCutProof.canonicalFormation_of_unitalReading left
  have changes := NativeCutProof.canonicalFormationIdentityRoots.compatible_of_unital erase erase.preserves_unital
  have frame : NativeCutProof.NativeWithCanonicalFormation
      (ofReading (.ofDecorated (.first head.unital (.pair tail wrapped.term chosen.right.term))))
      (ofReading (.ofDecorated (.first head.unital chosen.pairReading.term))) := by
    apply Or.inr
    cases changes with
    | atProof inner => exact .atProof (.first head.unital (.pairLeft tail chosen.right.term.read.allowCuts inner))
  have exactForm : wrapped.term.read.formation = head.unital :=
    congrArg Derivation.unital chosen.left.formation
  have beta : NativeCutProof.OrdinaryBeta
      (ofReading (.ofDecorated (.first head.unital (.pair tail wrapped.term chosen.right.term))))
      (ofReading wrapped) := by
    have compute := NativeCutProof.OrdinaryBeta.first tail wrapped.term.read chosen.right.term.read
    have source : NativeCutProof.firstRedex tail wrapped.term.read chosen.right.term.read =
        ofReading (.ofDecorated (.first head.unital (.pair tail wrapped.term chosen.right.term))) := by
      let projected (form : Derivation c A) : NativeCutProof s :=
        ofReading (.ofDecorated (.first form (.pair tail wrapped.term chosen.right.term)))
      change projected wrapped.term.read.formation = projected head.unital
      exact congrArg projected exactForm
    rw [source] at compute
    exact compute
  have contractions : CompiledReadingConversion
      (.ofDecorated (.first head.unital (.pair tail wrapped.term chosen.right.term))) wrapped :=
    .single (.inl (ordinary_in_legacy (.inr beta)))
  exact canonicalFormation_join_trans
    (NativeCutProof.canonicalFormation_join_iff_conversion.mpr (.single (.inr frame)))
    (canonicalFormation_join_of_mixed (legacyCompiled_mixedJoin contractions))

private theorem checkBuiltProjection {written : Expr .formation n s.dimensionCount}
    {body : CutSource s decls} {expected : Lexical.TypeReading c} {read : SurfaceReading s}
    {checked : SurfaceAt s expected.expected.form}
    (formed : Forms host s decls written expected) (accepted : eliminateUnital host body = some read)
    (selected : read.coerce host.lexical.conversions expected.expected.form = some checked) :
    eliminateUnital host (.ascribeBuilt written body) = some (unitalReading (.ofDecorated checked.term)) := by
  change eliminateWith host unitalReading (.ascribeBuilt written body) = _
  simp only [eliminateWith]
  change ((do
    let goal ← infer host s decls written
    let source ← eliminateUnital host body
    let actual ← source.coerce host.lexical.conversions goal.expected.form
    return SurfaceReading.ofDecorated actual.term) : Option _).map unitalReading = _
  rw [formed.accepts,accepted]
  simp only [Option.bind_eq_bind,Option.bind_some]
  rw [selected]
  rfl

/-- Even a nonfixed domain or tail can be checked for first
projection. The chosen first operand is presented at its unital
formation within the actual typed pair before taking the native beta. -/
theorem UnitalPairPremises.first_presentation_replays
    (checked : UnitalPairPremises host head tail lhs rhs)
    {written : Expr .formation n s.dimensionCount}
    {metadata : Option (ExpectedType.StandardPathHead ⟨A,head⟩)}
    (formed : Forms host s decls written ⟨⟨A,head⟩,metadata⟩) :
    PresentationOptionReplay
      (eliminateUnital host (.first (.pair head tail lhs rhs)))
      (eliminateUnital host (.ascribeBuilt written lhs)) := by
  let wrapped := unitalReading checked.pairReading
  have shape : wrapped.term.read.formation = .sigma head.unital tail.unital := by
    change Derivation.sigma checked.left.term.read.formation.unital tail.unital = _
    rw [checked.left.formation]
  let picked : SurfaceReading.SumHead s := ⟨_,_,head.unital,tail.unital,wrapped.member,wrapped.term,shape⟩
  have found : wrapped.sumHead = some picked := sumHead_of_sigma _ _ _ shape
  have before : eliminateUnital host (.first (.pair head tail lhs rhs)) = some (unitalReading picked.firstExact) := by
    change eliminateWith host unitalReading (.first (.pair head tail lhs rhs)) = _
    simp only [eliminateWith]
    change ((eliminateUnital host (.pair head tail lhs rhs)).bind SurfaceReading.first).map unitalReading = _
    rw [checked.pair_accepted]
    change ((wrapped.sumHead.map SurfaceReading.SumHead.firstExact)).map unitalReading = _
    rw [found]
    rfl
  have next := checkBuiltProjection formed checked.firstAccepted checked.leftSelected
  have witness := canonicalFormation_join_trans
    (NativeCutProof.canonicalFormation_join_unitalReading picked.firstExact)
    (canonicalFormation_join_trans
      (first_erases_preparation head.unital checked.pairReading.term) (first_pair_selectedNative checked))
  exact PresentationOptionReplay.of_checked_join before next witness

/-- The prepared first projection of a legacy checked pair joins the
originally typed ascription without requiring newly supplied operands. -/
theorem ReplayedPrincipalRoot.sigmaFirst_of_observations
    (legacy : PairPremises host head tail lhs rhs)
    (stable : host.lexical.conversions.RespectsUnital)
    (left : PreparedObservation host lhs legacy.firstReading)
    (right : PreparedObservation host rhs legacy.secondReading)
    {written : Expr .formation n s.dimensionCount}
    {metadata preparedMetadata : Option (ExpectedType.StandardPathHead ⟨A,head⟩)}
    (formed : Forms host s decls written ⟨⟨A,head⟩,metadata⟩)
    (prepared : Forms host s decls (UniverseReduction.normalize written) ⟨⟨A,head⟩,preparedMetadata⟩) :
    ReplayedPrincipalRoot host (.first (.pair head tail lhs rhs)) (.ascribeBuilt written lhs) := by
  obtain ⟨checked,_,_⟩ := legacy.prepared_of_observations stable left right
  exact ⟨.first legacy formed,checked.first_presentation_replays prepared⟩

private theorem second_erases_preparation
    (tail : Derivation A.family.total B) {value : Section (A.sigma B)}
    (proof : ParameterDecorated s value) :
    CanonicalFormationOrigin.NativeJoin
      (CanonicalFormationOrigin.emitted (.ofDecorated (.second tail (unitalReading (.ofDecorated proof)).term)))
      (CanonicalFormationOrigin.emitted (.ofDecorated (.second tail proof))) := by
  let bare : SurfaceReading s := .ofDecorated proof
  have erase := NativeCutProof.canonicalFormation_of_unitalReading bare
  have moved := NativeCutProof.canonicalFormationIdentityRoots.compatible_of_unital erase erase.preserves_unital
  have frame : NativeCutProof.NativeWithCanonicalFormation
      (ofReading (.ofDecorated (.second tail (unitalReading bare).term))) (ofReading (.ofDecorated (.second tail proof))) := by
    apply Or.inr
    cases moved with
    | atProof inner => exact .atProof (.second tail inner)
  exact NativeCutProof.canonicalFormation_join_iff_conversion.mpr (.single (.inl frame))

/-- Only the dependent tail needs to be fixed for the prepared
second projection. Its native rule keeps that tail and does not
consult the syntactic formation of the domain. -/
theorem UnitalPairPremises.second_presentation_replays
    (checked : UnitalPairPremises host head tail lhs rhs)
    {written : Expr .formation n s.dimensionCount}
    {metadata : Option (ExpectedType.StandardPathHead ⟨_,.pull tail checked.left.member.member⟩)}
    (formed : Forms host s decls written ⟨⟨_,.pull tail checked.left.member.member⟩,metadata⟩)
    (tailFixed : tail.unital = tail) :
    PresentationOptionReplay
      (eliminateUnital host (.second (.pair head tail lhs rhs)))
      (eliminateUnital host (.ascribeBuilt written rhs)) := by
  let wrapped := unitalReading checked.pairReading
  have shape : wrapped.term.read.formation = .sigma head.unital tail := by
    change Derivation.sigma checked.left.term.read.formation.unital tail.unital = _
    rw [checked.left.formation,tailFixed]
  let picked : SurfaceReading.SumHead s := ⟨_,_,head.unital,tail,wrapped.member,wrapped.term,shape⟩
  have found : wrapped.sumHead = some picked := sumHead_of_sigma _ _ _ shape
  have before : eliminateUnital host (.second (.pair head tail lhs rhs)) = some (unitalReading picked.secondExact) := by
    change eliminateWith host unitalReading (.second (.pair head tail lhs rhs)) = _
    simp only [eliminateWith]
    change ((eliminateUnital host (.pair head tail lhs rhs)).bind SurfaceReading.second).map unitalReading = _
    rw [checked.pair_accepted]
    change ((wrapped.sumHead.map SurfaceReading.SumHead.secondExact)).map unitalReading = _
    rw [found]
    rfl
  have next := checkBuiltProjection formed checked.secondAccepted checked.rightSelected
  let raw := SurfaceReading.ofDecorated (.second tail checked.pairReading.term)
  let target := SurfaceReading.ofDecorated checked.right.term
  have primitive : NativeCutProof.OrdinaryBeta (ofReading raw) (ofReading target) :=
    .second tail checked.left.term.read checked.right.term.read checked.right.formation
  have computation : CompiledReadingConversion raw target :=
    .single (.inl (ordinary_in_legacy (.inr primitive)))
  exact PresentationOptionReplay.of_checked_join before next (canonicalFormation_join_under_unitalReading
    (canonicalFormation_join_trans (second_erases_preparation tail checked.pairReading.term)
      (canonicalFormation_join_of_mixed (legacyCompiled_mixedJoin computation))))

/-- The prepared second projection also retains the exact checked
dependent fibre. The fixed tail keeps the projection head and the
stored pair tail literally the same. -/
theorem ReplayedPrincipalRoot.sigmaSecond_of_observations
    (legacy : PairPremises host head tail lhs rhs)
    (stable : host.lexical.conversions.RespectsUnital)
    (left : PreparedObservation host lhs legacy.firstReading)
    (right : PreparedObservation host rhs legacy.secondReading)
    {written : Expr .formation n s.dimensionCount}
    {metadata preparedMetadata : Option (ExpectedType.StandardPathHead ⟨_,.pull tail legacy.left.member.member⟩)}
    (formed : Forms host s decls written ⟨⟨_,.pull tail legacy.left.member.member⟩,metadata⟩)
    (prepared : Forms host s decls (UniverseReduction.normalize written)
      ⟨⟨_,.pull tail legacy.left.member.member⟩,preparedMetadata⟩)
    (fixedTail : tail.unital = tail) :
    ReplayedPrincipalRoot host (.second (.pair head tail lhs rhs)) (.ascribeBuilt written rhs) := by
  obtain ⟨checked,leftSame,_⟩ := legacy.prepared_of_observations stable left right
  have selectedFibre (value : Section A) (same : legacy.left.member = value) :
      ∃ info : Option (ExpectedType.StandardPathHead ⟨_,.pull tail value.member⟩),
        Forms host s decls (UniverseReduction.normalize written) ⟨⟨_,.pull tail value.member⟩,info⟩ := by
    cases same
    exact ⟨preparedMetadata,prepared⟩
  obtain ⟨_,atFibre⟩ := selectedFibre checked.left.member leftSame
  exact ⟨.second legacy formed, checked.second_presentation_replays atFibre fixedTail⟩

end Sigma

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

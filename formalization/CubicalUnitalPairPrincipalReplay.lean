import CubicalUnitalPrincipalOrigin
import CubicalUnitalAnnotationCompletion
import CubicalCodeExposurePrincipalOrigin

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionPath ReductionJoin)
open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open NativeCutProof (CompiledReadingConversion ofReading)
open RankedOriginCompletion (NativeJoin emitted legacyCompiled_mixedJoin)
open OriginCompletion (canonicalCompiler)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s} {host : Host}
  {domain : Small c} {family : Small domain.family.total}

/-- The actual successful premise checks of a pair in the normalized
compiler. The right query uses the left section selected by that checker. -/
structure UnitalPairPremises (host : Host) (head : Derivation c domain) (tail : Derivation _ family)
    (lhs rhs : CutSource s decls) where
  firstReading : SurfaceReading s
  secondReading : SurfaceReading s
  left : SurfaceAt s head
  right : SurfaceAt s (.pull tail left.member.member)
  firstAccepted : eliminateUnital host lhs = some firstReading
  leftSelected : firstReading.coerce host.lexical.conversions head = some left
  secondAccepted : eliminateUnital host rhs = some secondReading
  rightSelected : secondReading.coerce host.lexical.conversions (.pull tail left.member.member) = some right

private theorem visibleSum_at {type : Small c} {member : Section type}
    (term : ParameterDecorated s member) (form : Derivation c type) (same : term.read.formation = form) :
    (SurfaceReading.ofDecorated term).visibleSum.map Subtype.val =
      (SurfaceReading.sumAt form term same).map Subtype.val := by
  subst form
  rfl

private theorem fixedSumHead (head : Derivation c domain) (tail : Derivation _ family)
    {member : Section (domain.sigma family)} (term : ParameterDecorated s member)
    (formed : term.read.formation = .sigma head tail) :
    (SurfaceReading.ofDecorated term).sumHead = some ⟨_, _, head, tail, member, term, formed⟩ := by
  have found := visibleSum_at term (.sigma head tail) formed
  change (SurfaceReading.ofDecorated term).visibleSum.map Subtype.val = some _ at found
  unfold SurfaceReading.sumHead
  cases choices : (SurfaceReading.ofDecorated term).visibleSum with
  | none => rw [choices] at found; cases found
  | some exact => rw [choices] at found; exact found

private theorem unitalFixed_wrapper {read : SurfaceReading s} (fixed : read.formation.unital = read.formation) :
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

private theorem ordinaryBeta_compiled {first next : SurfaceReading s} (move : NativeCutProof.OrdinaryBeta (ofReading first) (ofReading next)) :
    CompiledReadingConversion first next := by
  have ordinary : NativeCutProof.OrdinaryPathComputation (ofReading first) (ofReading next) := .inr move
  have original := NativeCutProof.boundaryComputation_of_principal
    (NativeCutProof.ContextualOrdinaryPathComputation.principal ordinary.contextual)
  exact .single (.inl (NativeCutProof.withIdentityErasure_iff_compatible.mp
    (.inl (NativeCutProof.repairedBoundary_in_specialized (NativeCutProof.boundaryComputation_in_repaired original)))))

private theorem eliminateUnital_ascribed {type : Small c} {form : Derivation c type}
    {term : CutSource s decls} {written : Expr .formation n s.dimensionCount}
    {metadata : Option (ExpectedType.StandardPathHead ⟨type, form⟩)}
    (formed : Forms host s decls written ⟨⟨type, form⟩, metadata⟩)
    {raw : SurfaceReading s} (accepted : eliminateUnital host term = some raw)
    {picked : SurfaceAt s form} (selected : raw.coerce host.lexical.conversions form = some picked) :
    eliminateUnital host (.ascribeBuilt written term) = some (unitalReading (.ofDecorated picked.term)) := by
  change eliminateWith host unitalReading (.ascribeBuilt written term) = _
  simp only [eliminateWith]
  change ((do
    let expected ← infer host s decls written
    let read ← eliminateUnital host term
    let choice ← read.coerce host.lexical.conversions expected.expected.form
    return SurfaceReading.ofDecorated choice.term) : Option (SurfaceReading s)).map unitalReading = _
  rw [formed.accepts, accepted]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [selected]
  rfl

namespace UnitalPairPremises

variable {head : Derivation c domain} {tail : Derivation _ family} {lhs rhs : CutSource s decls}
  (pair : UnitalPairPremises host head tail lhs rhs)

def pairReading : SurfaceReading s := .ofDecorated (.pair tail pair.left.term pair.right.term)

theorem pair_accepted : eliminateUnital host (.pair head tail lhs rhs) = some (unitalReading pair.pairReading) := by
  change eliminateWith host unitalReading (.pair head tail lhs rhs) = _
  simp only [eliminateWith]
  change ((do
    let first ← eliminateUnital host lhs
    let left ← first.coerce host.lexical.conversions head
    let next ← eliminateUnital host rhs
    let right ← next.coerce host.lexical.conversions (.pull tail left.member.member)
    return SurfaceReading.ofDecorated (.pair tail left.term right.term)) : Option (SurfaceReading s)).map unitalReading = _
  rw [pair.firstAccepted, pair.secondAccepted]
  simp only [Option.bind_some, Option.bind_eq_bind]
  rw [pair.leftSelected]
  simp only [Option.bind_some]
  rw [pair.rightSelected]
  rfl

private theorem pair_formation : pair.pairReading.formation = .sigma head tail := by
  change Derivation.sigma pair.left.term.read.formation tail = _
  rw [pair.left.formation]

private theorem pair_fixed (headFixed : head.unital = head) (tailFixed : tail.unital = tail) :
    pair.pairReading.formation.unital = pair.pairReading.formation := by
  rw [pair.pair_formation]
  change Derivation.sigma head.unital tail.unital = _
  rw [headFixed, tailFixed]

private noncomputable def normalizedHead (fixed : pair.pairReading.formation.unital = pair.pairReading.formation) : SurfaceReading.SumHead s :=
  ⟨_, _, head, tail, (unitalReading pair.pairReading).member, (unitalReading pair.pairReading).term, fixed.trans pair.pair_formation⟩

private theorem selected_sumHead (fixed : pair.pairReading.formation.unital = pair.pairReading.formation) :
    (unitalReading pair.pairReading).sumHead = some (pair.normalizedHead fixed) :=
  fixedSumHead head tail (unitalReading pair.pairReading).term (fixed.trans pair.pair_formation)

include pair in
/-- The normalized-premise checker performs the actual first projection
and the same left query checks the written principal target. -/
theorem first_replays {written : Expr .formation n s.dimensionCount}
    {metadata : Option (ExpectedType.StandardPathHead ⟨domain, head⟩)}
    (formed : Forms host s decls written ⟨⟨domain, head⟩, metadata⟩)
    (headFixed : head.unital = head) (tailFixed : tail.unital = tail) :
    ∃ before after,
      eliminateUnital host (.first (.pair head tail lhs rhs)) = some before ∧
      eliminateUnital host (.ascribeBuilt written lhs) = some after ∧ NativeJoin (emitted before) (emitted after) := by
  let fixed := pair.pair_fixed headFixed tailFixed
  let raw := SurfaceReading.ofDecorated (.first head pair.pairReading.term)
  let target := SurfaceReading.ofDecorated pair.left.term
  have frame : CompiledReadingConversion (pair.normalizedHead fixed).firstExact raw :=
    NativeCutProof.symmetricConversion_underPremise (unitalFixed_wrapper fixed)
      (NativeJudgement.first head) (fun step => .first head step)
  have native : NativeCutProof.OrdinaryBeta (ofReading raw) (ofReading target) := by
    unfold raw target
    have checked : NativeCutProof.OrdinaryBeta (NativeCutProof.firstRedex tail pair.left.term.read pair.right.term.read)
        (ofReading (.ofDecorated pair.left.term)) := .first tail pair.left.term.read pair.right.term.read
    have source : NativeCutProof.firstRedex tail pair.left.term.read pair.right.term.read =
        ofReading (.ofDecorated (.first head pair.pairReading.term)) := by
      unfold NativeCutProof.firstRedex
      rw [pair.left.formation]
      rfl
    rwa [source] at checked
  refine ⟨unitalReading (pair.normalizedHead fixed).firstExact, unitalReading target, ?_, ?_,
    unitalReading_preserves_completedMixedJoin (legacyCompiled_mixedJoin (frame.trans (ordinaryBeta_compiled native)))⟩
  · change eliminateWith host unitalReading (.first (.pair head tail lhs rhs)) = _
    rw [eliminateWith]
    change ((eliminateUnital host (.pair head tail lhs rhs)).bind SurfaceReading.first).map unitalReading = _
    rw [pair.pair_accepted]
    change (((unitalReading pair.pairReading).sumHead.map SurfaceReading.SumHead.firstExact).map unitalReading) = _
    rw [pair.selected_sumHead fixed]
    rfl
  · exact eliminateUnital_ascribed formed pair.firstAccepted pair.leftSelected

/-- The second projection reuses the normalized checker’s actual
right-premise query at the dependent fibre along its selected left section. -/
theorem second_replays {written : Expr .formation n s.dimensionCount}
    {metadata : Option (ExpectedType.StandardPathHead ⟨_, .pull tail pair.left.member.member⟩)}
    (formed : Forms host s decls written ⟨⟨_, .pull tail pair.left.member.member⟩, metadata⟩)
    (headFixed : head.unital = head) (tailFixed : tail.unital = tail) :
    ∃ before after,
      eliminateUnital host (.second (.pair head tail lhs rhs)) = some before ∧
      eliminateUnital host (.ascribeBuilt written rhs) = some after ∧ NativeJoin (emitted before) (emitted after) := by
  let fixed := pair.pair_fixed headFixed tailFixed
  let raw := SurfaceReading.ofDecorated (.second tail pair.pairReading.term)
  let target := SurfaceReading.ofDecorated pair.right.term
  have frame : CompiledReadingConversion (pair.normalizedHead fixed).secondExact raw :=
    NativeCutProof.symmetricConversion_underPremise (unitalFixed_wrapper fixed)
      (NativeJudgement.second tail) (fun step => .second tail step)
  have native : NativeCutProof.OrdinaryBeta (ofReading raw) (ofReading target) :=
    .second tail pair.left.term.read pair.right.term.read pair.right.formation
  refine ⟨unitalReading (pair.normalizedHead fixed).secondExact, unitalReading target, ?_, ?_,
    unitalReading_preserves_completedMixedJoin (legacyCompiled_mixedJoin (frame.trans (ordinaryBeta_compiled native)))⟩
  · change eliminateWith host unitalReading (.second (.pair head tail lhs rhs)) = _
    rw [eliminateWith]
    change ((eliminateUnital host (.pair head tail lhs rhs)).bind SurfaceReading.second).map unitalReading = _
    rw [pair.pair_accepted]
    change (((unitalReading pair.pairReading).sumHead.map SurfaceReading.SumHead.secondExact).map unitalReading) = _
    rw [pair.selected_sumHead fixed]
    rfl
  · exact eliminateUnital_ascribed formed pair.secondAccepted pair.rightSelected

end UnitalPairPremises

/-- When the registry respects unital formation keys, corresponding
operand observations give the same selected left section and the same
dependent right section. Both normalized checks retain the actual query. -/
theorem PairPremises.unitalPremises_of_sameObservation {head : Derivation c domain} {tail : Derivation _ family}
    {lhs rhs : CutSource s decls} (legacy : PairPremises host head tail lhs rhs)
    (stable : host.lexical.conversions.RespectsUnital)
    {first next : SurfaceReading s} (firstAccepted : eliminateUnital host lhs = some first)
    (secondAccepted : eliminateUnital host rhs = some next)
    (leftObservation : legacy.firstReading.inferredMember.unital = first.inferredMember.unital)
    (rightObservation : legacy.secondReading.inferredMember.unital = next.inferredMember.unital) :
    ∃ normalized : UnitalPairPremises host head tail lhs rhs,
      legacy.left.member = normalized.left.member ∧ HEq legacy.right.member normalized.right.member := by
  obtain ⟨left, pickedLeft, leftFixed, _⟩ := SurfaceReading.coerce_of_unital_eq stable leftObservation legacy.leftSelected
  obtain ⟨right, pickedRight, rightFixed, _⟩ := SurfaceReading.coerce_of_unital_eq stable rightObservation legacy.rightSelected
  have moveRight (sectionValue : Section domain) (same : legacy.left.member = sectionValue) :
      ∃ actual : SurfaceAt s (.pull tail sectionValue.member),
        next.coerce host.lexical.conversions (.pull tail sectionValue.member) = some actual ∧
          HEq legacy.right.member actual.member := by
    cases same
    exact ⟨right, pickedRight, heq_of_eq rightFixed⟩
  obtain ⟨normalizedRight, normalizedQuery, rightAgrees⟩ := moveRight left.member leftFixed
  exact ⟨⟨first, next, left, normalizedRight, firstAccepted, pickedLeft, secondAccepted, normalizedQuery⟩,
    leftFixed, rightAgrees⟩

namespace UnitalPrincipalOrigin

variable {head : Derivation c domain} {tail : Derivation _ family} {lhs rhs : CutSource s decls}

/-- Add a genuine first projection of the originally checked pair to
the canonical mixed written graph. Both canonical compiler endpoints
are witnessed by the normalized-premise replay. -/
theorem firstProjection (legacy : PairPremises host head tail lhs rhs)
    (normalized : UnitalPairPremises host head tail lhs rhs) {written : Expr .formation n s.dimensionCount}
    {metadata : Option (ExpectedType.StandardPathHead ⟨domain, head⟩)}
    (formed : Forms host s decls written ⟨⟨domain, head⟩, metadata⟩)
    (headFixed : head.unital = head) (tailFixed : tail.unital = tail)
    (leftFree : lhs.SourceCutFree) (rightFree : rhs.SourceCutFree) :
    CanonicalPrincipalStep host (scriptClass (.first (.pair head tail lhs rhs)))
      (scriptClass (.ascribeBuilt written lhs)) := by
  let first := CutSource.first (.pair head tail lhs rhs)
  let next := CutSource.ascribeBuilt written lhs
  have firstFree : first.SourceCutFree := ⟨leftFree, rightFree⟩
  have nextFree : next.SourceCutFree := leftFree
  obtain ⟨left, right, leftAt, rightAt, joined⟩ := normalized.first_replays formed headFixed tailFixed
  refine ⟨⟨first, next, .root (.first legacy formed), rfl, rfl⟩, left, right, ?_, ?_, joined⟩
  · unfold canonicalCompiler
    rw [firstFree.canonicalUnital_eq]
    exact leftAt
  · unfold canonicalCompiler
    rw [nextFree.canonicalUnital_eq]
    exact rightAt

/-- The checked right projection also enters the mixed graph. Equality
of the previously selected and normalized left sections identifies the
literal dependent target formation without replacing its written code. -/
theorem secondProjection (legacy : PairPremises host head tail lhs rhs)
    (normalized : UnitalPairPremises host head tail lhs rhs) (leftAgrees : legacy.left.member = normalized.left.member)
    {written : Expr .formation n s.dimensionCount}
    {metadata : Option (ExpectedType.StandardPathHead ⟨_, .pull tail legacy.left.member.member⟩)}
    (formed : Forms host s decls written ⟨⟨_, .pull tail legacy.left.member.member⟩, metadata⟩)
    (headFixed : head.unital = head) (tailFixed : tail.unital = tail)
    (leftFree : lhs.SourceCutFree) (rightFree : rhs.SourceCutFree) :
    CanonicalPrincipalStep host (scriptClass (.second (.pair head tail lhs rhs)))
      (scriptClass (.ascribeBuilt written rhs)) := by
  have sameFibre (value : Section domain) (same : legacy.left.member = value) :
      ∃ info : Option (ExpectedType.StandardPathHead ⟨_, .pull tail value.member⟩),
        Forms host s decls written ⟨⟨_, .pull tail value.member⟩, info⟩ := by
    cases same
    exact ⟨metadata, formed⟩
  obtain ⟨_, preserved⟩ := sameFibre normalized.left.member leftAgrees
  let first := CutSource.second (.pair head tail lhs rhs)
  let next := CutSource.ascribeBuilt written rhs
  have firstFree : first.SourceCutFree := ⟨leftFree, rightFree⟩
  have nextFree : next.SourceCutFree := rightFree
  obtain ⟨left, right, leftAt, rightAt, joined⟩ := normalized.second_replays preserved headFixed tailFixed
  refine ⟨⟨first, next, .root (.second legacy formed), rfl, rfl⟩, left, right, ?_, ?_, joined⟩
  · unfold canonicalCompiler
    rw [firstFree.canonicalUnital_eq]
    exact leftAt
  · unfold canonicalCompiler
    rw [nextFree.canonicalUnital_eq]
    exact rightAt

end UnitalPrincipalOrigin

private theorem annotationNormalizer_cutFree_iff (written : CutSource s decls) :
    written.normalizeAnnotations.SourceCutFree ↔ written.SourceCutFree := by
  induction written <;> simp_all only [CutSource.normalizeAnnotations, mapAnnotations, SourceCutFree]

private theorem annotatedCompiler_cutFree_exact (written : CutSource s decls) (free : written.SourceCutFree) :
    eliminateUnitalAnnotated host (scriptClass written) = eliminateUnital host written.normalizeAnnotations := by
  change eliminateUnitalClass host (canonicalUnitalClass (scriptClass written.normalizeAnnotations)) = _
  rw [((annotationNormalizer_cutFree_iff written).mpr free).canonicalUnital_eq]
  rfl

namespace UnitalPairPremises

variable {head : Derivation c domain} {tail : Derivation _ family} {lhs rhs : CutSource s decls}
  (normalized : UnitalPairPremises host head tail lhs.normalizeAnnotations rhs.normalizeAnnotations)

include normalized in
/-- The latest compiler performs the exact first projection after
normalizing the written annotations of the premises and target. -/
theorem annotated_first_replays {written : Expr .formation n s.dimensionCount}
    {metadata : Option (ExpectedType.StandardPathHead ⟨domain, head⟩)}
    (formed : Forms host s decls (UniverseReduction.normalize written) ⟨⟨domain, head⟩, metadata⟩)
    (headFixed : head.unital = head) (tailFixed : tail.unital = tail)
    (leftFree : lhs.SourceCutFree) (rightFree : rhs.SourceCutFree) :
    ∃ before after,
      eliminateUnitalAnnotated host (scriptClass (.first (.pair head tail lhs rhs))) = some before ∧
      eliminateUnitalAnnotated host (scriptClass (.ascribeBuilt written lhs)) = some after ∧
      NativeJoin (emitted before) (emitted after) := by
  let first := CutSource.first (.pair head tail lhs rhs)
  let next := CutSource.ascribeBuilt written lhs
  have firstFree : first.SourceCutFree := ⟨leftFree, rightFree⟩
  have nextFree : next.SourceCutFree := leftFree
  change ∃ before after, eliminateUnitalAnnotated host (scriptClass first) = some before ∧
    eliminateUnitalAnnotated host (scriptClass next) = some after ∧ NativeJoin (emitted before) (emitted after)
  rw [annotatedCompiler_cutFree_exact first firstFree, annotatedCompiler_cutFree_exact next nextFree]
  exact normalized.first_replays formed headFixed tailFixed

/-- The latest compiler replays the right projection at its actual
normalized dependent fibre, using the already checked left section. -/
theorem annotated_second_replays {written : Expr .formation n s.dimensionCount}
    {metadata : Option (ExpectedType.StandardPathHead ⟨_, .pull tail normalized.left.member.member⟩)}
    (formed : Forms host s decls (UniverseReduction.normalize written) ⟨⟨_, .pull tail normalized.left.member.member⟩, metadata⟩)
    (headFixed : head.unital = head) (tailFixed : tail.unital = tail)
    (leftFree : lhs.SourceCutFree) (rightFree : rhs.SourceCutFree) :
    ∃ before after,
      eliminateUnitalAnnotated host (scriptClass (.second (.pair head tail lhs rhs))) = some before ∧
      eliminateUnitalAnnotated host (scriptClass (.ascribeBuilt written rhs)) = some after ∧
      NativeJoin (emitted before) (emitted after) := by
  let first := CutSource.second (.pair head tail lhs rhs)
  let next := CutSource.ascribeBuilt written rhs
  have firstFree : first.SourceCutFree := ⟨leftFree, rightFree⟩
  have nextFree : next.SourceCutFree := rightFree
  change ∃ before after, eliminateUnitalAnnotated host (scriptClass first) = some before ∧
    eliminateUnitalAnnotated host (scriptClass next) = some after ∧ NativeJoin (emitted before) (emitted after)
  rw [annotatedCompiler_cutFree_exact first firstFree, annotatedCompiler_cutFree_exact next nextFree]
  exact normalized.second_replays formed headFixed tailFixed

end UnitalPairPremises

namespace CodeExposurePrincipalOrigin

variable {head : Derivation c domain} {tail : Derivation _ family} {lhs rhs : CutSource s decls}
  (legacy : PairPremises host head tail lhs rhs)
  (checked : UnitalPairPremises host head tail (presented lhs) (presented rhs))

private theorem compiler_cutFree_presented (written : CutSource s decls) (free : written.SourceCutFree) :
    eliminateCanonicalExposure host (scriptClass written) = eliminateUnital host (presented written) := by
  rw [compiler_presents, canonicalCompiler, ((presented_cutFree written).mpr free).canonicalUnital_eq]
  rfl

include legacy checked in
/-- The first projection is a principal step in the joint system
that already contains code exposure, annotations and the cut equations. -/
theorem firstProjection {written : Expr .formation n s.dimensionCount}
    {metadata nextMetadata : Option (ExpectedType.StandardPathHead ⟨domain, head⟩)}
    (formed : Forms host s decls written ⟨⟨domain, head⟩, metadata⟩)
    (prepared : Forms host s decls (UniverseReduction.normalize written) ⟨⟨domain, head⟩, nextMetadata⟩)
    (headFixed : head.unital = head) (tailFixed : tail.unital = tail)
    (leftFree : lhs.SourceCutFree) (rightFree : rhs.SourceCutFree) :
    PrincipalStep host (scriptClass (.first (.pair head tail lhs rhs)))
      (scriptClass (.ascribeBuilt written lhs)) := by
  let first := CutSource.first (.pair head tail lhs rhs)
  let next := CutSource.ascribeBuilt written lhs
  obtain ⟨before, after, sourceAt, targetAt, replay⟩ := checked.first_replays prepared headFixed tailFixed
  exact ⟨⟨first, next, .root (.first legacy formed), rfl, rfl⟩, before, after,
    (compiler_cutFree_presented first ⟨leftFree, rightFree⟩).trans sourceAt,
    (compiler_cutFree_presented next leftFree).trans targetAt, replay⟩

/-- The selected first section identifies the same dependent fibre
before and after preparing the whole written presentation. -/
theorem secondProjection (leftAgrees : legacy.left.member = checked.left.member)
    {written : Expr .formation n s.dimensionCount}
    {metadata nextMetadata : Option (ExpectedType.StandardPathHead ⟨_, .pull tail legacy.left.member.member⟩)}
    (formed : Forms host s decls written ⟨⟨_, .pull tail legacy.left.member.member⟩, metadata⟩)
    (prepared : Forms host s decls (UniverseReduction.normalize written)
      ⟨⟨_, .pull tail legacy.left.member.member⟩, nextMetadata⟩)
    (headFixed : head.unital = head) (tailFixed : tail.unital = tail)
    (leftFree : lhs.SourceCutFree) (rightFree : rhs.SourceCutFree) :
    PrincipalStep host (scriptClass (.second (.pair head tail lhs rhs)))
      (scriptClass (.ascribeBuilt written rhs)) := by
  have atFibre (value : Section domain) (same : legacy.left.member = value) :
      ∃ info : Option (ExpectedType.StandardPathHead ⟨_, .pull tail value.member⟩),
        Forms host s decls (UniverseReduction.normalize written) ⟨⟨_, .pull tail value.member⟩, info⟩ := by
    cases same
    exact ⟨nextMetadata, prepared⟩
  obtain ⟨_, expected⟩ := atFibre checked.left.member leftAgrees
  let first := CutSource.second (.pair head tail lhs rhs)
  let next := CutSource.ascribeBuilt written rhs
  obtain ⟨before, after, sourceAt, targetAt, replay⟩ := checked.second_replays expected headFixed tailFixed
  exact ⟨⟨first, next, .root (.second legacy formed), rfl, rfl⟩, before, after,
    (compiler_cutFree_presented first ⟨leftFree, rightFree⟩).trans sourceAt,
    (compiler_cutFree_presented next rightFree).trans targetAt, replay⟩

end CodeExposurePrincipalOrigin

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

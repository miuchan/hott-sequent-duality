import CubicalPreparedOrdinaryPrincipal
import CubicalNativeCanonicalObservation

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open CodeExposurePrincipalOrigin (presented)
open NativeCutProof (ofReading)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s}
  {host : Host} {A : Small c} {B : Small A.family.total}

private theorem second_tail_observation (tail : Derivation A.family.total B) (prod : Section (A.sigma B)) :
    (⟨_,sigmaSecond prod,.pull tail.unital (sigmaFirst prod).member⟩ : InferredMember c).unital =
      (⟨_,sigmaSecond prod,.pull tail (sigmaFirst prod).member⟩ : InferredMember c).unital :=
  congrArg (InferredMember.mk _ (sigmaSecond prod)) (tail.unital_pull_unital (sigmaFirst prod).member)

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

private theorem checkAscribed {written : Expr .formation n s.dimensionCount}
    {body : CutSource s decls} {expected : Lexical.TypeReading c} {read : SurfaceReading s}
    {selected : SurfaceAt s expected.expected.form}
    (formed : Forms host s decls written expected) (accepted : eliminateUnital host body = some read)
    (checked : read.coerce host.lexical.conversions expected.expected.form = some selected) :
    eliminateUnital host (.ascribeBuilt written body) = some (unitalReading (.ofDecorated selected.term)) := by
  change eliminateWith host unitalReading (.ascribeBuilt written body) = _
  simp only [eliminateWith]
  change ((do
    let expected ← infer host s decls written
    let actual ← eliminateUnital host body
    let chosen ← actual.coerce host.lexical.conversions expected.expected.form
    return SurfaceReading.ofDecorated chosen.term) : Option _).map unitalReading = _
  rw [formed.accepts,accepted]
  simp only [Option.bind_eq_bind,Option.bind_some]
  rw [checked]
  rfl

variable {head : Derivation c A} {tail : Derivation A.family.total B} {lhs rhs : CutSource s decls}

/-- The normalized checker reads the second projection with the
unital tail, and the target with the stored, literal tail. Pulling
both tails along the same selected first section identifies their
complete normalized observations. -/
theorem UnitalPairPremises.second_observation_replays
    (checked : UnitalPairPremises host head tail lhs rhs)
    {written : Expr .formation n s.dimensionCount}
    {metadata : Option (ExpectedType.StandardPathHead ⟨_,.pull tail checked.left.member.member⟩)}
    (formed : Forms host s decls written ⟨⟨_,.pull tail checked.left.member.member⟩,metadata⟩) :
    ∃ before after,
      eliminateUnital host (.second (.pair head tail lhs rhs)) = some before ∧
      eliminateUnital host (.ascribeBuilt written rhs) = some after ∧ before.inferredMember = after.inferredMember := by
  let wrapped := unitalReading checked.pairReading
  have shape : wrapped.term.read.formation = .sigma head.unital tail.unital := by
    change Derivation.sigma checked.left.term.read.formation.unital tail.unital = _
    rw [checked.left.formation]
  let picked : SurfaceReading.SumHead s := ⟨_,_,head.unital,tail.unital,wrapped.member,wrapped.term,shape⟩
  have found : wrapped.sumHead = some picked := sumHead_of_sigma _ _ _ shape
  have before : eliminateUnital host (.second (.pair head tail lhs rhs)) = some (unitalReading picked.secondExact) := by
    change eliminateWith host unitalReading (.second (.pair head tail lhs rhs)) = _
    simp only [eliminateWith]
    change ((eliminateUnital host (.pair head tail lhs rhs)).bind SurfaceReading.second).map unitalReading = _
    rw [checked.pair_accepted]
    change ((wrapped.sumHead.map SurfaceReading.SumHead.secondExact)).map unitalReading = _
    rw [found]
    rfl
  let target : SurfaceReading s := .ofDecorated checked.right.term
  let diagonal : SurfaceReading s := .ofDecorated (.second tail checked.pairReading.term)
  have tailNormalized : picked.secondExact.inferredMember.unital = diagonal.inferredMember.unital :=
    second_tail_observation tail checked.pairReading.member
  have contracts : NativeCutProof.OrdinaryBeta (ofReading diagonal) (ofReading target) :=
    .second tail checked.left.term.read checked.right.term.read checked.right.formation
  have exactRead := contracts.preserves_inferredMember
  rw [NativeCutProof.ofReading_inferred_exact,NativeCutProof.ofReading_inferred_exact] at exactRead
  refine ⟨_,_,before,checkAscribed formed checked.secondAccepted checked.rightSelected,?_⟩
  rw [unitalReading_inferred,unitalReading_inferred]
  exact tailNormalized.trans (congrArg InferredMember.unital exactRead)

/-- The actual original principal step and equality of the two
prepared checks follow from the legacy pair observations, without
fixing either component formation. -/
theorem sigmaSecond_prepared_observation_of_legacy
    (legacy : PairPremises host head tail lhs rhs)
    (stable : host.lexical.conversions.RespectsUnital)
    (left : PreparedObservation host lhs legacy.firstReading)
    (right : PreparedObservation host rhs legacy.secondReading)
    {written : Expr .formation n s.dimensionCount}
    {metadata preparedMetadata : Option (ExpectedType.StandardPathHead ⟨_,.pull tail legacy.left.member.member⟩)}
    (formed : Forms host s decls written ⟨⟨_,.pull tail legacy.left.member.member⟩,metadata⟩)
    (prepared : Forms host s decls (UniverseReduction.normalize written)
      ⟨⟨_,.pull tail legacy.left.member.member⟩,preparedMetadata⟩) :
    PrincipalRoot host (.second (.pair head tail lhs rhs)) (.ascribeBuilt written rhs) ∧
      ∃ before after,
        eliminateUnital host (presented (.second (.pair head tail lhs rhs))) = some before ∧
        eliminateUnital host (presented (.ascribeBuilt written rhs)) = some after ∧ before.inferredMember = after.inferredMember := by
  obtain ⟨checked,leftSame,_⟩ := legacy.prepared_of_observations stable left right
  have selectedFibre (value : Section A) (same : legacy.left.member = value) :
      ∃ info : Option (ExpectedType.StandardPathHead ⟨_,.pull tail value.member⟩),
        Forms host s decls (UniverseReduction.normalize written) ⟨⟨_,.pull tail value.member⟩,info⟩ := by
    cases same
    exact ⟨preparedMetadata,prepared⟩
  obtain ⟨_,atFibre⟩ := selectedFibre checked.left.member leftSame
  exact ⟨.second legacy formed,checked.second_observation_replays atFibre⟩

private theorem sigmaSecond_readingJoin {first next : SurfaceReading s}
    (equal : first.inferredMember = next.inferredMember) :
    CanonicalFormationOrigin.NativeJoin (CanonicalFormationOrigin.emitted first)
      (CanonicalFormationOrigin.emitted next) := by
  apply NativeCutProof.canonicalFormation_join_iff_unital.mpr
  rw [NativeCutProof.ofReading_inferred_exact,NativeCutProof.ofReading_inferred_exact,equal]

/-- The original off-diagonal tail replays in every prepared
checking context using only the existing canonical native relation.
The higher source comparison retains its original principal edge. -/
theorem ReplayedPrincipalRoot.sigmaSecond_with_changing_tail
    (legacy : PairPremises host head tail lhs rhs)
    (stable : host.lexical.conversions.RespectsUnital)
    (left : PreparedObservation host lhs legacy.firstReading)
    (right : PreparedObservation host rhs legacy.secondReading)
    {written : Expr .formation n s.dimensionCount}
    {metadata preparedMetadata : Option (ExpectedType.StandardPathHead ⟨_,.pull tail legacy.left.member.member⟩)}
    (formed : Forms host s decls written ⟨⟨_,.pull tail legacy.left.member.member⟩,metadata⟩)
    (prepared : Forms host s decls (UniverseReduction.normalize written)
      ⟨⟨_,.pull tail legacy.left.member.member⟩,preparedMetadata⟩) :
    ReplayedPrincipalRoot host (.second (.pair head tail lhs rhs)) (.ascribeBuilt written rhs) := by
  obtain ⟨root,_,_,before,after,reads⟩ :=
    sigmaSecond_prepared_observation_of_legacy legacy stable left right formed prepared
  exact ReplayedPrincipalRoot.of_prepared_join root before after (sigmaSecond_readingJoin reads)

namespace CanonicalFormationOrigin

/-- Equality holds for the actual canonical compiler on the original
written endpoints, also when preparation fuses cuts inside the
checked pair premises. -/
theorem sigmaSecond_observation_of_legacy
    (legacy : PairPremises host head tail lhs rhs)
    (stable : host.lexical.conversions.RespectsUnital)
    (left : PreparedObservation host lhs legacy.firstReading)
    (right : PreparedObservation host rhs legacy.secondReading)
    {written : Expr .formation n s.dimensionCount}
    {metadata preparedMetadata : Option (ExpectedType.StandardPathHead ⟨_,.pull tail legacy.left.member.member⟩)}
    (formed : Forms host s decls written ⟨⟨_,.pull tail legacy.left.member.member⟩,metadata⟩)
    (prepared : Forms host s decls (UniverseReduction.normalize written)
      ⟨⟨_,.pull tail legacy.left.member.member⟩,preparedMetadata⟩) :
    PrincipalRoot host (.second (.pair head tail lhs rhs)) (.ascribeBuilt written rhs) ∧
      ∃ before after,
        eliminateCanonicalExposure host (scriptClass (.second (.pair head tail lhs rhs))) = some before ∧
        eliminateCanonicalExposure host (scriptClass (.ascribeBuilt written rhs)) = some after ∧
          before.inferredMember = after.inferredMember := by
  obtain ⟨root,before,after,leftRead,rightRead,same⟩ :=
    sigmaSecond_prepared_observation_of_legacy legacy stable left right formed prepared
  obtain ⟨canonicalLeft,leftAt,leftReplay⟩ :=
    (eliminateCanonicalExposure_prepared_replay host (.second (.pair head tail lhs rhs))).symm.recheck leftRead
  obtain ⟨canonicalRight,rightAt,rightReplay⟩ :=
    (eliminateCanonicalExposure_prepared_replay host (.ascribeBuilt written rhs)).symm.recheck rightRead
  exact ⟨root,canonicalLeft,canonicalRight,leftAt,rightAt,leftReplay.1.symm.trans (same.trans rightReplay.1)⟩

/-- Certify the actual nonfixed-tail second rule in the shared
graph directly from the legacy premise checks and the prepared
observations. The native witness uses the original backend. -/
theorem sigmaSecond_with_changing_tail
    (legacy : PairPremises host head tail lhs rhs)
    (stable : host.lexical.conversions.RespectsUnital)
    (left : PreparedObservation host lhs legacy.firstReading)
    (right : PreparedObservation host rhs legacy.secondReading)
    {written : Expr .formation n s.dimensionCount}
    {metadata preparedMetadata : Option (ExpectedType.StandardPathHead ⟨_,.pull tail legacy.left.member.member⟩)}
    (formed : Forms host s decls written ⟨⟨_,.pull tail legacy.left.member.member⟩,metadata⟩)
    (prepared : Forms host s decls (UniverseReduction.normalize written)
      ⟨⟨_,.pull tail legacy.left.member.member⟩,preparedMetadata⟩) :
    PrincipalStep host (scriptClass (.second (.pair head tail lhs rhs))) (scriptClass (.ascribeBuilt written rhs)) := by
  obtain ⟨root,before,after,leftAt,rightAt,reads⟩ :=
    sigmaSecond_observation_of_legacy legacy stable left right formed prepared
  exact ⟨⟨_,_,.root root,rfl,rfl⟩,before,after,leftAt,rightAt,sigmaSecond_readingJoin reads⟩

end CanonicalFormationOrigin

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

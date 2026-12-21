import CubicalNativePrincipalPremisePeaks

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

open FormationCompiler (Derivation)
open NativeJudgement (CompatibleStep)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionPath ReductionJoin)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n}

private theorem ordinary_root_included {core : NativeJudgement.RootRelation}
    (includes : ordinaryPackedRoots.align.Subset core) {first next : NativeCutProof s}
    (step : OrdinaryBeta first next) : ContextualComputation core first next :=
  .inr ((ordinaryPackedRoots.compatible step step.preserves_inferredMember).weakenRoots includes)

section Lambda

variable {domain : Small c} {family : Small domain.family.total}
  {body : Section family} {argument : Section domain}
  (head : Derivation c domain) (premise : NativeJudgement false (.term s domain) body)
  (operand : NativeJudgement false s argument)
  (code : MixedSubstitution.Code c (.term s domain) argument.member)
  {core : NativeJudgement.RootRelation} (sound : core.PreservesFormation)
  (includes : ordinaryPackedRoots.align.Subset core)
  {nextPremise : NativeJudgement true (.term s domain) body} {nextOperand : NativeJudgement true s argument}
  (bodyPath : ReductionPath (CompatibleStep core) premise.allowCuts nextPremise)
  (operandPath : ReductionPath (CompatibleStep core) operand.allowCuts nextOperand)

include sound includes bodyPath operandPath

/-- A principal lambda cut and compatible computation in either
actual premise join without changing the selected dependent code.
The body path is replayed under that same cut; argument proof changes
leave the section indexing the code fixed. -/
theorem lambda_premises_peak :
    let source := lambdaRedex head premise operand
    let rootTarget := lambdaCut premise code
    let nestedTarget : NativeCutProof s := ⟨_, _, .apply premise.formation (.lambda head nextPremise) nextOperand⟩
    let merged := lambdaCut nextPremise.normalizeCuts code
    OrdinaryBeta source rootTarget ∧ ReductionPath (ContextualComputation core) source nestedTarget ∧
      ReductionPath (ContextualComputation core) rootTarget merged ∧
      ReductionPath (ContextualComputation core) nestedTarget merged := by
  intro source rootTarget nestedTarget merged
  have headStep : OrdinaryBeta source rootTarget := .lambda head premise operand code
  have underLambda := bodyPath.lift
    (fun proof => NativeJudgement.apply premise.formation (.lambda head proof) operand.allowCuts)
    (fun step => ReductionPath.single (CompatibleStep.applyFn premise.formation operand.allowCuts (.lambda head step)))
  have underArgument := operandPath.lift
    (fun proof => NativeJudgement.apply premise.formation (.lambda head nextPremise) proof)
    (fun step => ReductionPath.single (CompatibleStep.applyArg premise.formation (.lambda head nextPremise) step))
  have innerTrail : ReductionPath (ContextualComputation core) source nestedTarget :=
    packed_premise_path (underLambda.trans underArgument)
  have newFormation : nextPremise.normalizeCuts.formation = premise.formation :=
    nextPremise.normalizeCuts_formation.trans ((premise_path_formation sound bodyPath).symm.trans (allowCuts_formation premise))
  let refreshed := lambdaRedex head nextPremise.normalizeCuts nextOperand.normalizeCuts
  have exactly : NativeCutProof.mk nestedTarget.type nestedTarget.member nestedTarget.proof.normalizeCuts.allowCuts = refreshed := by
    simp only [nestedTarget, refreshed, lambdaRedex, NativeJudgement.normalizeCuts, NativeJudgement.allowCuts, newFormation]
  have normalizeNested := structural_contractions (core := core) nestedTarget
  rw [exactly] at normalizeNested
  have finalRoot : OrdinaryBeta refreshed merged :=
    .lambda head nextPremise.normalizeCuts nextOperand.normalizeCuts code
  have inside := (packed_premise_path bodyPath).trans
    (structural_contractions (core := core) ⟨_, body, nextPremise⟩)
  have fromRoot : ReductionPath (ContextualComputation core) rootTarget merged :=
    contextualComputation_path_underPremise (fun proof => NativeJudgement.substitute (newScope := s) rfl code proof)
      (fun step => CompatibleStep.underCut code step) inside
  exact ⟨headStep, innerTrail, fromRoot, normalizeNested.trans (.single (ordinary_root_included includes finalRoot))⟩

end Lambda

section Sigma

variable {domain : Small c} {family : Small domain.family.total}
  {left : Section domain} {right : Section (family.reindex left.member)}
  (tail : Derivation _ family) (first : NativeJudgement false s left) (second : NativeJudgement false s right)
  {core : NativeJudgement.RootRelation} (sound : core.PreservesFormation)
  (includes : ordinaryPackedRoots.align.Subset core)
  {nextFirst : NativeJudgement true s left} {nextSecond : NativeJudgement true s right}
  (leftPath : ReductionPath (CompatibleStep core) first.allowCuts nextFirst)
  (rightPath : ReductionPath (CompatibleStep core) second.allowCuts nextSecond)

include sound includes leftPath rightPath

/-- The first projection discards the second proof, but still replays
its inner computation at the original dependent fibre on the
inner-first arm. Both schedules then select the same left proof. -/
theorem firstProjection_premises_peak :
    let source := firstRedex tail first second
    let rootTarget : NativeCutProof s := ⟨domain, left, first.allowCuts⟩
    let nestedTarget : NativeCutProof s := ⟨_, _, .first first.formation (.pair tail nextFirst nextSecond)⟩
    let merged : NativeCutProof s := ⟨domain, left, nextFirst.normalizeCuts.allowCuts⟩
    OrdinaryBeta source rootTarget ∧ ReductionPath (ContextualComputation core) source nestedTarget ∧
      ReductionPath (ContextualComputation core) rootTarget merged ∧
      ReductionPath (ContextualComputation core) nestedTarget merged := by
  intro source rootTarget nestedTarget merged
  have headStep : OrdinaryBeta source rootTarget := .first tail first second
  have underFirst := leftPath.lift
    (fun proof => NativeJudgement.first first.formation (.pair tail proof second.allowCuts))
    (fun step => ReductionPath.single (CompatibleStep.first first.formation (.pairLeft tail second.allowCuts step)))
  have underSecond := rightPath.lift
    (fun proof => NativeJudgement.first first.formation (.pair tail nextFirst proof))
    (fun step => ReductionPath.single (CompatibleStep.first first.formation (.pairRight tail nextFirst step)))
  have innerTrail : ReductionPath (ContextualComputation core) source nestedTarget :=
    packed_premise_path (underFirst.trans underSecond)
  have newFormation : nextFirst.normalizeCuts.formation = first.formation :=
    nextFirst.normalizeCuts_formation.trans ((premise_path_formation sound leftPath).symm.trans (allowCuts_formation first))
  let refreshed := firstRedex tail nextFirst.normalizeCuts nextSecond.normalizeCuts
  have exactly : NativeCutProof.mk nestedTarget.type nestedTarget.member nestedTarget.proof.normalizeCuts.allowCuts = refreshed := by
    simp only [nestedTarget, refreshed, firstRedex, NativeJudgement.normalizeCuts, NativeJudgement.allowCuts, newFormation]
  have normalizeNested := structural_contractions (core := core) nestedTarget
  rw [exactly] at normalizeNested
  have finalRoot : OrdinaryBeta refreshed merged := .first tail nextFirst.normalizeCuts nextSecond.normalizeCuts
  exact ⟨headStep, innerTrail, (packed_premise_path leftPath).trans (structural_contractions ⟨_, left, nextFirst⟩),
    normalizeNested.trans (.single (ordinary_root_included includes finalRoot))⟩

/-- The right component is rechecked at the literal pull along the
same selected left section. Both schedules then select the same
normalized right proof, even if the inner path creates cuts. -/
theorem secondProjection_premises_peak (selected : second.formation = .pull tail left.member) :
    let source := secondRedex tail first second
    let rootTarget : NativeCutProof s := ⟨_, right, second.allowCuts⟩
    let nestedTarget : NativeCutProof s := ⟨_, _, .second tail (.pair tail nextFirst nextSecond)⟩
    let merged : NativeCutProof s := ⟨_, right, nextSecond.normalizeCuts.allowCuts⟩
    OrdinaryBeta source rootTarget ∧ ReductionPath (ContextualComputation core) source nestedTarget ∧
      ReductionPath (ContextualComputation core) rootTarget merged ∧
      ReductionPath (ContextualComputation core) nestedTarget merged := by
  intro source rootTarget nestedTarget merged
  have headStep : OrdinaryBeta source rootTarget := .second tail first second selected
  have underFirst := leftPath.lift
    (fun proof => NativeJudgement.second tail (.pair tail proof second.allowCuts))
    (fun step => ReductionPath.single (CompatibleStep.second tail (.pairLeft tail second.allowCuts step)))
  have underSecond := rightPath.lift
    (fun proof => NativeJudgement.second tail (.pair tail nextFirst proof))
    (fun step => ReductionPath.single (CompatibleStep.second tail (.pairRight tail nextFirst step)))
  have innerTrail : ReductionPath (ContextualComputation core) source nestedTarget :=
    packed_premise_path (underFirst.trans underSecond)
  have newFormation : nextSecond.normalizeCuts.formation = .pull tail left.member :=
    nextSecond.normalizeCuts_formation.trans ((premise_path_formation sound rightPath).symm.trans
      ((allowCuts_formation second).trans selected))
  let refreshed := secondRedex tail nextFirst.normalizeCuts nextSecond.normalizeCuts
  have exactly : NativeCutProof.mk nestedTarget.type nestedTarget.member nestedTarget.proof.normalizeCuts.allowCuts = refreshed := rfl
  have normalizeNested := structural_contractions (core := core) nestedTarget
  rw [exactly] at normalizeNested
  have finalRoot : OrdinaryBeta refreshed merged :=
    .second tail nextFirst.normalizeCuts nextSecond.normalizeCuts newFormation
  exact ⟨headStep, innerTrail, (packed_premise_path rightPath).trans (structural_contractions ⟨_, right, nextSecond⟩),
    normalizeNested.trans (.single (ordinary_root_included includes finalRoot))⟩

end Sigma

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open FormationCompiler (Derivation)
open NativeJudgement (CompatibleStep)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionPath)
open NativeCutProof (ofReading)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s}
  {host : Host} {domain : Small c} {family : Small domain.family.total}
  {head : Derivation c domain} {core : NativeJudgement.RootRelation}

/-- Start from an actual accepted written lambda and argument. The
argument conversion is offered by that same host at the same
formation. Both native branches can finish at the exact decorated
readback of the advanced body specialized by the original term code. -/
theorem checkedLambda_premises_peak
    {body : CutSource (.term s domain) (decls.termExtension head)} {argument : CutSource s decls}
    {bodyRead : SurfaceReading (.term s domain)} {argumentRead : SurfaceReading s} {used : SurfaceAt s head}
    (bodyAt : Derives host body bodyRead) (argumentAt : Derives host argument argumentRead)
    (chosen : argumentRead.coerce host.lexical.conversions head = some used)
    (written : LexicalTerm n s.dimensionCount)
    (sound : core.PreservesFormation) (includes : NativeCutProof.ordinaryPackedRoots.align.Subset core)
    {nextBody : NativeJudgement true (.term s domain) bodyRead.member}
    {nextArg : NativeJudgement true s argumentRead.member}
    (bodyPath : ReductionPath (CompatibleStep core) bodyRead.term.read.allowCuts nextBody)
    (argumentPath : ReductionPath (CompatibleStep core) argumentRead.term.read.allowCuts nextArg) :
    ∃ replay : NativeCutProof.ConvertedPremiseReplay host.lexical.conversions head used,
      let move := principalLambda bodyAt argumentAt chosen written
      let cut := Lexical.SubstitutionContext.singleTerm decls head written used.member
      let source := ofReading move.before
      let rootTarget := NativeCutProof.lambdaCut bodyRead.term.read cut.geometry.code
      let nestedTarget : NativeCutProof s :=
        ⟨_, _, .apply bodyRead.formation (.lambda head nextBody) replay.proof⟩
      let bodyResult := SurfaceReading.ofDecorated nextBody.normalizeCuts.quoteDecorated
      let compiled := ofReading (bodyResult.pull s cut.geometry.map)
      ReductionPath (CompatibleStep core) used.term.read.allowCuts replay.proof ∧
      NativeCutProof.OrdinaryBeta source rootTarget ∧
      ReductionPath (NativeCutProof.ContextualComputation core) source nestedTarget ∧
      ReductionPath (NativeCutProof.ContextualComputation core) rootTarget compiled ∧
      ReductionPath (NativeCutProof.ContextualComputation core) nestedTarget compiled := by
  obtain ⟨replay, moved⟩ := NativeCutProof.replay_converted_premise host.lexical.conversions head argumentRead used chosen
    sound argumentPath
  refine ⟨replay, ?_⟩
  intro move cut source rootTarget nestedTarget bodyResult compiled
  obtain ⟨principal, inside, fromRoot, fromInside⟩ :=
    NativeCutProof.lambda_premises_peak head bodyRead.term.read used.term.read cut.geometry.code
      sound includes bodyPath moved
  let cutResult := NativeCutProof.lambdaCut nextBody.normalizeCuts cut.geometry.code
  have exactRead : cutResult.normalReading = bodyResult.pull s cut.geometry.map := by
    change SurfaceReading.ofDecorated
      ((nextBody.normalizeCuts.allowCuts.normalizeCuts.eliminateAlong s cut.geometry.map).quoteDecorated) = _
    rw [NativeJudgement.normalizeCuts_allowCuts]
    simp only [bodyResult, SurfaceReading.pull, SurfaceReading.ofDecorated, ParameterDecorated.pull,
      NativeJudgement.eliminateDecoratedAlong, NativeJudgement.quoteDecorated_read]
  have compiledTrail : ReductionPath (NativeCutProof.ContextualComputation core) cutResult compiled := by
    have normal := cutResult.reaches_normalReading
    rw [exactRead] at normal
    exact normal.lift id (fun edge => .single (.inl edge))
  exact ⟨moved, principal, inside, fromRoot.trans compiledTrail, fromInside.trans compiledTrail⟩

/-- Both projections start with the exact readings of the accepted
written pair. Each original host query can be replayed after its own
inner path. The right query still examines the fibre along the
literal original selected left section, and the join reifies the
complete normalized proof of the chosen operand. -/
theorem checkedPair_premises_peaks {tail : Derivation _ family} {lhs rhs : CutSource s decls}
    (pair : PairPremises host head tail lhs rhs)
    (sound : core.PreservesFormation) (includes : NativeCutProof.ordinaryPackedRoots.align.Subset core)
    {nextFirst : NativeJudgement true s pair.firstReading.member}
    {nextSecond : NativeJudgement true s pair.secondReading.member}
    (leftPath : ReductionPath (CompatibleStep core) pair.firstReading.term.read.allowCuts nextFirst)
    (rightPath : ReductionPath (CompatibleStep core) pair.secondReading.term.read.allowCuts nextSecond) :
    ∃ left : NativeCutProof.ConvertedPremiseReplay host.lexical.conversions head pair.left,
      ∃ right : NativeCutProof.ConvertedPremiseReplay host.lexical.conversions
          (.pull tail pair.left.member.member) pair.right,
      let firstSource := ofReading pair.firstReadingOfPair
      let secondSource := ofReading pair.secondReadingOfPair
      let firstRoot := ofReading (SurfaceReading.ofDecorated pair.left.term)
      let secondRoot := ofReading (SurfaceReading.ofDecorated pair.right.term)
      let firstNested : NativeCutProof s := ⟨_, _, .first pair.left.term.read.formation (.pair tail left.proof right.proof)⟩
      let secondNested : NativeCutProof s := ⟨_, _, .second tail (.pair tail left.proof right.proof)⟩
      let firstCompiled := ofReading (SurfaceReading.ofDecorated
        (NativeCutProof.recheckedAt head left.proof left.formation).term)
      let secondCompiled := ofReading (SurfaceReading.ofDecorated
        (NativeCutProof.recheckedAt (.pull tail pair.left.member.member) right.proof right.formation).term)
      ReductionPath (CompatibleStep core) pair.left.term.read.allowCuts left.proof ∧
      ReductionPath (CompatibleStep core) pair.right.term.read.allowCuts right.proof ∧
      NativeCutProof.OrdinaryBeta firstSource firstRoot ∧
      ReductionPath (NativeCutProof.ContextualComputation core) firstSource firstNested ∧
      ReductionPath (NativeCutProof.ContextualComputation core) firstRoot firstCompiled ∧
      ReductionPath (NativeCutProof.ContextualComputation core) firstNested firstCompiled ∧
      NativeCutProof.OrdinaryBeta secondSource secondRoot ∧
      ReductionPath (NativeCutProof.ContextualComputation core) secondSource secondNested ∧
      ReductionPath (NativeCutProof.ContextualComputation core) secondRoot secondCompiled ∧
      ReductionPath (NativeCutProof.ContextualComputation core) secondNested secondCompiled := by
  obtain ⟨left, leftMoved⟩ := NativeCutProof.replay_converted_premise host.lexical.conversions
    head pair.firstReading pair.left pair.leftSelected sound leftPath
  obtain ⟨right, rightMoved⟩ := NativeCutProof.replay_converted_premise host.lexical.conversions
    (.pull tail pair.left.member.member) pair.secondReading pair.right pair.rightSelected sound rightPath
  refine ⟨left, right, ?_⟩
  intro firstSource secondSource firstRoot secondRoot firstNested secondNested firstCompiled secondCompiled
  obtain ⟨firstBeta, firstInside, firstLeft, firstRight⟩ := NativeCutProof.firstProjection_premises_peak tail
    pair.left.term.read pair.right.term.read sound includes leftMoved rightMoved
  obtain ⟨secondBeta, secondInside, secondLeft, secondRight⟩ := NativeCutProof.secondProjection_premises_peak tail
    pair.left.term.read pair.right.term.read sound includes leftMoved rightMoved pair.right.formation
  have firstExact : (⟨_, _, left.proof.normalizeCuts.allowCuts⟩ : NativeCutProof s) = firstCompiled := by
    change NativeCutProof.mk _ _ _ = NativeCutProof.mk _ _ left.proof.normalizeCuts.quoteDecorated.read.allowCuts
    rw [NativeJudgement.quoteDecorated_read]
  have secondExact : (⟨_, _, right.proof.normalizeCuts.allowCuts⟩ : NativeCutProof s) = secondCompiled := by
    change NativeCutProof.mk _ _ _ = NativeCutProof.mk _ _ right.proof.normalizeCuts.quoteDecorated.read.allowCuts
    rw [NativeJudgement.quoteDecorated_read]
  exact ⟨leftMoved, rightMoved, firstBeta, firstInside, firstExact ▸ firstLeft, firstExact ▸ firstRight,
    secondBeta, secondInside, secondExact ▸ secondLeft, secondExact ▸ secondRight⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

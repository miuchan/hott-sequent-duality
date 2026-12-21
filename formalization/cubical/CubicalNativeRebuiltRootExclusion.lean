import CubicalNativeIntegratedPartialNormalization
import CubicalNativeSpecializationOverhead

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.RebuiltRootExclusion

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open NativeJudgement (CompatibleStep conversionCount normalizeCuts allowCuts eliminateAlong_conversionCount)
open NativeJudgement.StepSearch (Inspection OptionalQuery)
open NativeCutProof (Compatible OrdinaryBeta ordinaryPackedRoots ofReading_normalReading)
open NativeCutProof.NatNormalization
open PathGlueRetag (CancelRoundtrip roundtripPacked roundtripProof)

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n} {A : Small c} {a : Section A}

private theorem wallWeight_monotone {width : Nat} {first next : Fin width → Nat}
    (ordered : ∀ i, first i ≤ next i) : wallWeight first ≤ wallWeight next := by
  induction width with
  | zero => exact Nat.le_refl _
  | succ width ih =>
    simp only [wallWeight]
    exact Nat.add_le_add (ordered 0) (ih (fun i => ordered i.succ))

/-- Exhausting the actual structural cuts preserves every existing
    conversion occurrence counted by the native measure. Specializing
    a premise may insert further administrative conversions. -/
theorem normalize_conversionCount (proof : NativeJudgement true scope a) :
    proof.conversionCount ≤ proof.normalizeCuts.allowCuts.conversionCount := by
  induction proof with
  | substitute _ _ inside previous =>
    simp only [normalizeCuts, conversionCount, eliminateAlong_conversionCount]
    omega
  | pathAt ends body fits endsIH bodyIH =>
    have lower := endsIH false
    have upper := endsIH true
    simp only [normalizeCuts, allowCuts, conversionCount]
    omega
  | kan faces form cap walls fits capIH wallsIH =>
    simp only [normalizeCuts, allowCuts, conversionCount]
    exact Nat.add_le_add capIH (wallWeight_monotone wallsIH)
  | _ =>
    simp_all only [normalizeCuts, allowCuts, conversionCount] <;> omega

private theorem wallWeight_delta {width : Nat} {first next : Fin width → Nat}
    (row : Fin width) (amount : Nat) (changed : first row = next row + amount)
    (others : ∀ i, i ≠ row → first i = next i) : wallWeight first = wallWeight next + amount := by
  induction width with
  | zero => exact Fin.elim0 row
  | succ width ih =>
    cases row using Fin.cases with
    | zero =>
      have fixed : (fun i : Fin width => first i.succ) = fun i => next i.succ :=
        funext fun i => others i.succ (Fin.succ_ne_zero i)
      simp only [wallWeight, changed, fixed]
      omega
    | succ row =>
      have fixed := others 0 (Ne.symm (Fin.succ_ne_zero row))
      have tail := ih (first := fun i => first i.succ) (next := fun i => next i.succ) row changed
        (fun i different => others i.succ (fun same => different (Fin.succ_inj.mp same)))
      simp only [wallWeight, fixed, tail]
      omega

/-- A fixed conversion-count difference at a root is unchanged by any
    actual proof frame, including a selected endpoint or ordered wall. -/
theorem compatible_conversion_delta {roots : NativeJudgement.RootRelation} (amount : Nat)
    (changes : ∀ {ctx : Presheaf.{0}} {depth : Nat} {site : Telescope ctx depth} {B : Small ctx} {b : Section B}
      {before after : NativeJudgement true site b}, roots.moves before after →
        before.conversionCount = after.conversionCount + amount)
    {before after : NativeJudgement true scope a} (step : CompatibleStep roots before after) :
    before.conversionCount = after.conversionCount + amount := by
  induction step
  case root move => exact changes move
  case pathEndpoint body fit before after side step others ih =>
    cases side
    · have fixed := congrArg conversionCount (others true (by decide))
      simp only [conversionCount]
      omega
    · have fixed := congrArg conversionCount (others false (by decide))
      simp only [conversionCount]
      omega
  case kanWall faces ambient form cap sides base fit before after row step others ih =>
    have tail := wallWeight_delta (first := fun i => (before i).conversionCount)
      (next := fun i => (after i).conversionCount) row amount ih
      (fun i different => congrArg conversionCount (others i different))
    simp only [conversionCount, tail]
    omega
  all_goals simp only [conversionCount] <;> omega

private theorem raw_roundtrip_delta {first next : NativeCutProof scope} (step : CancelRoundtrip first next) :
    first.proof.conversionCount = next.proof.conversionCount + 2 := by
  cases step
  rfl

/-- The original compatible inverse-pair cancellation spends exactly
    two conversion nodes, regardless of the position of that pair. -/
theorem roundtrip_delta {first next : NativeCutProof scope} (step : Compatible roundtripPacked.align first next) :
    first.proof.conversionCount = next.proof.conversionCount + 2 := by
  cases step with
  | atProof move =>
    apply compatible_conversion_delta 2 _ move
    intro context count site type value first next root
    change CancelRoundtrip (pack first) (pack next) at root
    exact raw_roundtrip_delta root

theorem pi_has_conversions {first next : NativeCutProof scope} (step : RebuiltPiApplication.Root first next) :
    2 ≤ first.proof.conversionCount := by
  cases step with
  | compiled replay =>
    have count := roundtrip_delta replay.cancels
    omega
  | pushed replay =>
    rw [RebuiltSigmaProjection.pushed, ofReading_normalReading]
    have count := roundtrip_delta replay.cancels
    have retained := normalize_conversionCount replay.initial.proof
    change 2 ≤ replay.initial.proof.normalizeCuts.allowCuts.conversionCount
    omega

theorem sigma_has_conversions {first next : NativeCutProof scope} (step : RebuiltSigmaProjection.Root first next) :
    2 ≤ first.proof.conversionCount := by
  cases step with
  | compiled replay =>
    have count := roundtrip_delta replay.cancels
    omega
  | pushed replay =>
    rw [RebuiltSigmaProjection.pushed, ofReading_normalReading]
    have count := roundtrip_delta replay.cancels
    have retained := normalize_conversionCount replay.initial.proof
    change 2 ≤ replay.initial.proof.normalizeCuts.allowCuts.conversionCount
    omega

/-- Refine the existing logical application gate by a necessary
    condition on the actual proof syntax. -/
def piCandidate (first : NativeCutProof scope) : Bool :=
  RebuiltPiApplication.applicationHead first && decide (2 ≤ first.proof.conversionCount)

def sigmaCandidate (first : NativeCutProof scope) : Bool :=
  RebuiltSigmaProjection.projectionHead first && decide (2 ≤ first.proof.conversionCount)

theorem piCandidate_required {first next : NativeCutProof scope} (step : RebuiltPiApplication.Root first next) :
    piCandidate first = true :=
  Bool.and_eq_true_iff.mpr ⟨step.applicationHead, decide_eq_true (pi_has_conversions step)⟩

theorem sigmaCandidate_required {first next : NativeCutProof scope} (step : RebuiltSigmaProjection.Root first next) :
    sigmaCandidate first = true :=
  Bool.and_eq_true_iff.mpr ⟨step.projectionHead, decide_eq_true (sigma_has_conversions step)⟩

/-- A failed syntactic necessity test is a definitive absence. A
    passing test remains pending and is not a negative inspection. -/
def inspectPi : OptionalQuery Integrated.rebuiltPiRoots := fun proof =>
  if rejected : piCandidate (pack proof) = false then
    some (.absent fun _ move => Bool.false_ne_true (rejected.symm.trans (piCandidate_required move)))
  else none

def inspectSigma : OptionalQuery Integrated.rebuiltSigmaRoots := fun proof =>
  if rejected : sigmaCandidate (pack proof) = false then
    some (.absent fun _ move => Bool.false_ne_true (rejected.symm.trans (sigmaCandidate_required move)))
  else none

theorem inspectPi_pending (proof : NativeJudgement true scope a) (possible : piCandidate (pack proof) = true) :
    inspectPi proof = none := by
  simp only [inspectPi, possible, Bool.true_eq_false, dite_false]

theorem inspectSigma_pending (proof : NativeJudgement true scope a) (possible : sigmaCandidate (pack proof) = true) :
    inspectSigma proof = none := by
  simp only [inspectSigma, possible, Bool.true_eq_false, dite_false]

section Nonlocal

variable {domain : Small c} {family : Small domain.family.total}

/-- A literal identity conversion followed by its literal inverse.
    The written proof still contains both conversion constructors. -/
def identityEnvelope (term : NativeJudgement true scope a) : NativeJudgement true scope a :=
  roundtripProof (FibrantIso.identity A) term.formation term.formation term

theorem identityEnvelope_cancels (term : NativeJudgement true scope a) :
    CompatibleStep roundtripPacked.align (identityEnvelope term) term :=
  .root (.cancel (FibrantIso.identity A) term.formation term.formation term rfl)

/-- The actual rebuilt Π root admits cancellation in the argument
    while the immediate function is an unconverted λ. -/
def piArgumentReplay (formed : Derivation c domain)
    {value : Section family} {arg : Section domain}
    (body : NativeJudgement false (.term scope domain) value) (input : NativeJudgement false scope arg) :
    RebuiltPiApplication.Replay scope :=
  let code := MixedSubstitution.Code.factor (.term scope domain) arg.member
  let f := NativeJudgement.lambda formed body.allowCuts
  let reduct := NativeCutProof.lambdaCut body code
  let rule := OrdinaryBeta.lambda formed body input code
  ⟨pack (.apply body.formation f (identityEnvelope input.allowCuts)),
    pack (.apply body.formation f input.allowCuts), reduct,
    .atProof (.applyArg body.formation f (identityEnvelope_cancels input.allowCuts)),
    ordinaryPackedRoots.compatible rule rule.preserves_inferredMember, rfl⟩

theorem piArgument_root (formed : Derivation c domain)
    {value : Section family} {arg : Section domain}
    (body : NativeJudgement false (.term scope domain) value) (input : NativeJudgement false scope arg) :
    RebuiltPiApplication.Root
      (pack (.apply body.formation (.lambda formed body.allowCuts) (identityEnvelope input.allowCuts)))
      (NativeCutProof.lambdaCut body (MixedSubstitution.Code.factor (.term scope domain) arg.member)) :=
  .compiled (piArgumentReplay formed body input)

/-- The actual rebuilt Σ root admits cancellation in the right
    component while the immediate projected operand is a literal pair. -/
def sigmaRightReplay (formed : Derivation _ family)
    {left : Section domain} {right : Section (family.reindex left.member)}
    (lhs : NativeJudgement false scope left) (rhs : NativeJudgement false scope right) :
    RebuiltSigmaProjection.Replay scope :=
  let rule := OrdinaryBeta.first formed lhs rhs
  ⟨pack (.first lhs.formation (.pair formed lhs.allowCuts (identityEnvelope rhs.allowCuts))),
    pack (.first lhs.formation (.pair formed lhs.allowCuts rhs.allowCuts)), pack lhs.allowCuts,
    .atProof (.first lhs.formation (.pairRight formed lhs.allowCuts (identityEnvelope_cancels rhs.allowCuts))),
    ordinaryPackedRoots.compatible rule rule.preserves_inferredMember, rfl⟩

theorem sigmaRight_root (formed : Derivation _ family)
    {left : Section domain} {right : Section (family.reindex left.member)}
    (lhs : NativeJudgement false scope left) (rhs : NativeJudgement false scope right) :
    RebuiltSigmaProjection.Root
      (pack (.first lhs.formation (.pair formed lhs.allowCuts (identityEnvelope rhs.allowCuts))))
      (pack lhs.allowCuts) :=
  .compiled (sigmaRightReplay formed lhs rhs)

end Nonlocal

section Adjacent

private def conversionAtRoot :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {A : Small c} → {a : Section A} →
    NativeJudgement cuts scope a → Bool
  | _, _, _, _, _, .convert _ _ _ => true
  | _, _, _, _, _, _ => false

/-- Traverse the actual native proof, including the declared endpoint
    table and each ordered wall, looking for adjacent conversions. -/
def adjacentConversions :
    {c : Presheaf.{0}} → {n : Nat} → {scope : Telescope c n} → {A : Small c} → {a : Section A} →
      NativeJudgement cuts scope a → Bool
  | _, _, _, _, _, .convert _ _ child => conversionAtRoot child || adjacentConversions child
  | _, _, _, _, _, .substitute _ _ child | _, _, _, _, _, .lambda _ child
  | _, _, _, _, _, .first _ child | _, _, _, _, _, .second _ child | _, _, _, _, _, .path child
  | _, _, _, _, _, .pathApply _ _ child _ | _, _, _, _, _, .unglue _ child => adjacentConversions child
  | _, _, _, _, _, .apply _ left right | _, _, _, _, _, .pair _ left right
  | _, _, _, _, _, .glue _ left right _ | _, _, _, _, _, .russell _ left right =>
    adjacentConversions left || adjacentConversions right
  | _, _, _, _, _, .pathAt ends body _ =>
    adjacentConversions (ends false) || adjacentConversions (ends true) || adjacentConversions body
  | _, _, _, _, _, .kan _ _ cap walls _ =>
    adjacentConversions cap || (List.ofFn fun i => adjacentConversions (walls i)).any id
  | _, _, _, _, _, _ => false
termination_by structural _ _ _ _ _ proof => proof

private theorem scan_cast {first next : Section A} (same : first = next)
    (proof : NativeJudgement cuts scope first) :
    adjacentConversions (same ▸ proof : NativeJudgement cuts scope next) = adjacentConversions proof := by
  cases same
  rfl

private theorem root_cast {first next : Section A} (same : first = next)
    (proof : NativeJudgement cuts scope first) :
    conversionAtRoot (same ▸ proof : NativeJudgement cuts scope next) = conversionAtRoot proof := by
  cases same
  rfl

private theorem scan_atLine {context : Presheaf.{0}} {family : Small context}
    {first next : PathLine c family.family.projection} (same : first = next)
    {value : Section (first.fibrant family.kan)} (proof : NativeJudgement false scope value) :
    adjacentConversions (NativeJudgement.atLine same proof) = adjacentConversions proof := by
  cases same
  rfl

private theorem scan_walls {width : Nat} (walls : Fin width → Bool) :
    (List.ofFn walls).any id = true ↔ ∃ i, walls i = true := by
  simp only [List.any_eq_true, List.mem_ofFn, id_eq]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, selected⟩
    exact ⟨i, selected⟩
  · rintro ⟨i, selected⟩
    exact ⟨walls i, ⟨i, rfl⟩, selected⟩

private theorem root_eliminateAlong {new : Presheaf.{0}} {m : Nat} (proof : NativeJudgement false scope a)
    (target : Telescope new m) (change : Map new c) (present : conversionAtRoot proof = true) :
    conversionAtRoot (proof.eliminateAlong target change) = true := by
  cases proof
  case convert =>
    rename_i before member arg form iso
    unfold NativeJudgement.eliminateAlong
    exact root_cast (CutFreeJudgement.convert_pull iso member change)
      (.convert (.pull form change) (iso.reindex change) (arg.eliminateAlong target change))
  all_goals contradiction

private theorem scan_eliminateAlong {new : Presheaf.{0}} {m : Nat} (proof : NativeJudgement false scope a)
    (target : Telescope new m) (change : Map new c) (present : adjacentConversions proof = true) :
    adjacentConversions (proof.eliminateAlong target change) = true := by
  induction proof generalizing new m with
  | convert form iso body ih =>
    simp only [adjacentConversions, Bool.or_eq_true_iff] at present
    simp only [NativeJudgement.eliminateAlong, scan_cast, adjacentConversions, Bool.or_eq_true_iff]
    exact present.imp (root_eliminateAlong body target change) (ih target change)
  | kan faces form cap walls valid capIH wallIH =>
    simp only [adjacentConversions, Bool.or_eq_true_iff, scan_walls] at present
    simp only [NativeJudgement.eliminateAlong, NativeJudgement.pullKan, NativeJudgement.reassembleKan,
      NativeJudgement.finish, scan_cast, NativeJudgement.localizeProof, adjacentConversions, Bool.or_eq_true_iff, scan_walls]
    rcases present with capPresent | ⟨row, wallPresent⟩
    · have presentCap := capIH target change capPresent
      grind
    · have presentWall := wallIH row (NativeJudgement.pulledKanWallScope faces target change row)
        (NativeJudgement.kanWallChange faces change row) wallPresent
      right
      exact .inr ⟨row, .inr presentWall⟩
  | path body ih =>
    have inside := ih target.dimension (MixedSubstitution.liftDimension change) present
    simp only [NativeJudgement.eliminateAlong, NativeJudgement.pullPath, NativeJudgement.finish,
      scan_cast, adjacentConversions, Bool.or_eq_true_iff]
    right
    erw [scan_atLine]
    exact inside
  | pathAt ends body fits endsIH bodyIH =>
    simp only [adjacentConversions, Bool.or_eq_true_iff] at present
    simp only [NativeJudgement.eliminateAlong, NativeJudgement.pullPathAt, NativeJudgement.finish,
      scan_cast, adjacentConversions, Bool.or_eq_true_iff]
    right
    erw [scan_atLine]
    simp only [adjacentConversions, Bool.or_eq_true_iff, NativeJudgement.recoverPremise, NativeJudgement.localizeProof]
    rcases present with (lower | upper) | inside
    · exact .inl (.inl (.inr (endsIH false target change lower)))
    · exact .inl (.inr (.inr (endsIH true target change upper)))
    · exact .inr (bodyIH target.dimension (MixedSubstitution.liftDimension change) inside)
  | glue formed base part fits baseIH partIH =>
    simp only [adjacentConversions, Bool.or_eq_true_iff] at present
    simp only [NativeJudgement.eliminateAlong, NativeJudgement.pullGlue, NativeJudgement.finish,
      scan_cast, adjacentConversions, Bool.or_eq_true_iff]
    right
    rcases present with localBase | localPart
    · exact .inl (baseIH target change localBase)
    · exact .inr (partIH (.face target (formed.input.face.pull change)) (formed.input.face.contextMap change) localPart)
  | _ =>
    simp_all only [adjacentConversions, Bool.or_eq_true_iff, NativeJudgement.eliminateAlong,
      NativeJudgement.finish, scan_cast, NativeJudgement.localizeProof, NativeJudgement.pullPathApply,
      NativeJudgement.pullUnglue, NativeJudgement.pullRussell]
    all_goals grind

private theorem conversionAtRoot_allowCuts (proof : NativeJudgement false scope a) :
    conversionAtRoot proof.allowCuts = conversionAtRoot proof := by
  cases proof <;> first | rfl | contradiction

private theorem scan_allowCuts (proof : NativeJudgement false scope a) :
    adjacentConversions proof.allowCuts = adjacentConversions proof := by
  induction proof with
  | substitute impossible _ _ _ => cases impossible
  | _ => simp_all only [allowCuts, adjacentConversions, conversionAtRoot_allowCuts]

private theorem root_normalize (proof : NativeJudgement true scope a)
    (present : conversionAtRoot proof = true) : conversionAtRoot proof.normalizeCuts = true := by
  cases proof
  case convert => rfl
  all_goals contradiction

/-- An original adjacent pair of conversions remains adjacent
    somewhere in the actual structurally normalized proof. -/
theorem adjacent_normalize (proof : NativeJudgement true scope a)
    (present : adjacentConversions proof = true) : adjacentConversions proof.normalizeCuts = true := by
  induction proof with
  | substitute _ code body ih => exact scan_eliminateAlong body.normalizeCuts _ _ (ih present)
  | convert _ _ body ih =>
    simp only [adjacentConversions, normalizeCuts, Bool.or_eq_true_iff] at present ⊢
    exact present.imp (root_normalize body) ih
  | kan faces form cap walls fits capIH wallIH =>
    simp only [adjacentConversions, normalizeCuts, Bool.or_eq_true_iff, scan_walls] at present ⊢
    rcases present with validCap | ⟨row, validWall⟩
    · exact .inl (capIH validCap)
    · exact .inr ⟨row, wallIH row validWall⟩
  | _ =>
    simp_all only [adjacentConversions, normalizeCuts, Bool.or_eq_true_iff]
    all_goals grind

private theorem raw_roundtrip_pair {first next : NativeCutProof scope} (step : CancelRoundtrip first next) :
    adjacentConversions first.proof = true := by
  cases step
  rfl

theorem roundtrip_pair {first next : NativeCutProof scope}
    (step : Compatible roundtripPacked.align first next) : adjacentConversions first.proof = true := by
  cases step with
  | atProof move =>
    induction move
    case root edge => exact raw_roundtrip_pair edge
    case pathEndpoint body fit before after side step others ih =>
      cases side
      · exact Bool.or_eq_true_iff.mpr (.inl (Bool.or_eq_true_iff.mpr (.inl ih)))
      · exact Bool.or_eq_true_iff.mpr (.inl (Bool.or_eq_true_iff.mpr (.inr ih)))
    case kanWall faces ambient form cap sides base fit before after row step others ih =>
      exact Bool.or_eq_true_iff.mpr (.inr ((scan_walls _).mpr ⟨row, ih⟩))
    all_goals simp_all only [adjacentConversions, Bool.or_eq_true_iff, true_or, or_true]

theorem pi_has_adjacent {first next : NativeCutProof scope} (step : RebuiltPiApplication.Root first next) :
    adjacentConversions first.proof = true := by
  cases step with
  | compiled replay => exact roundtrip_pair replay.cancels
  | pushed replay =>
    rw [RebuiltSigmaProjection.pushed, ofReading_normalReading]
    change adjacentConversions replay.initial.proof.normalizeCuts.allowCuts = true
    rw [scan_allowCuts]
    exact adjacent_normalize replay.initial.proof (roundtrip_pair replay.cancels)

theorem sigma_has_adjacent {first next : NativeCutProof scope} (step : RebuiltSigmaProjection.Root first next) :
    adjacentConversions first.proof = true := by
  cases step with
  | compiled replay => exact roundtrip_pair replay.cancels
  | pushed replay =>
    rw [RebuiltSigmaProjection.pushed, ofReading_normalReading]
    change adjacentConversions replay.initial.proof.normalizeCuts.allowCuts = true
    rw [scan_allowCuts]
    exact adjacent_normalize replay.initial.proof (roundtrip_pair replay.cancels)

/-- Reject the rebuilt family when its actual proof contains no adjacent
    retags anywhere. An observed pair leaves the remaining semantic
    obligations pending. -/
def inspectPiAdjacent : OptionalQuery Integrated.rebuiltPiRoots := fun proof =>
  if rejected : adjacentConversions proof = false then
    some (.absent fun _ move => Bool.false_ne_true (rejected.symm.trans (pi_has_adjacent move)))
  else none

def inspectSigmaAdjacent : OptionalQuery Integrated.rebuiltSigmaRoots := fun proof =>
  if rejected : adjacentConversions proof = false then
    some (.absent fun _ move => Bool.false_ne_true (rejected.symm.trans (sigma_has_adjacent move)))
  else none

theorem inspectPiAdjacent_pending (proof : NativeJudgement true scope a) (possible : adjacentConversions proof = true) :
    inspectPiAdjacent proof = none := by
  simp only [inspectPiAdjacent, possible, Bool.true_eq_false, dite_false]

theorem inspectSigmaAdjacent_pending (proof : NativeJudgement true scope a) (possible : adjacentConversions proof = true) :
    inspectSigmaAdjacent proof = none := by
  simp only [inspectSigmaAdjacent, possible, Bool.true_eq_false, dite_false]

end Adjacent

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat.Unified.RebuiltRootExclusion

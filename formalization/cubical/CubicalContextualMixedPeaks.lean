import CubicalSpliceNormalization
import CubicalSplicePreparation
import CubicalBetaSplicePeaks

namespace NatCubical.SimpleFunctions

open BoundSides (Expr Typed)

def ReductionJoin (step : α → α → Prop) (left right : α) : Prop :=
  ∃ join, ReductionPath step left join ∧ ReductionPath step right join

theorem ReductionJoin.refl (step : α → α → Prop) (term : α) : ReductionJoin step term term :=
  ⟨term, .refl term, .refl term⟩

theorem ReductionJoin.symm {step : α → α → Prop} {left right : α}
    (joined : ReductionJoin step left right) : ReductionJoin step right left := by
  obtain ⟨term, fromLeft, fromRight⟩ := joined
  exact ⟨term, fromRight, fromLeft⟩

theorem ReductionJoin.map {before : α → α → Prop} {after : β → β → Prop}
    (map : α → β) (context : ∀ {left right}, before left right → after (map left) (map right))
    {left right : α} (joined : ReductionJoin before left right) : ReductionJoin after (map left) (map right) := by
  obtain ⟨term, fromLeft, fromRight⟩ := joined
  exact ⟨map term, fromLeft.lift map (fun move => .single (context move)),
    fromRight.lift map (fun move => .single (context move))⟩

/-- A well-founded one-step relation is confluent when all local peaks join. -/
theorem ReductionPath.newman {step : α → α → Prop}
    (terminates : WellFounded (fun next current => step current next))
    (localPeak : ∀ {source left right}, step source left → step source right → ReductionJoin step left right)
    {source left right : α} (toLeft : ReductionPath step source left) (toRight : ReductionPath step source right) :
    ReductionJoin step left right := by
  induction source using terminates.induction generalizing left right with
  | h source earlier =>
    cases toLeft with
    | refl => exact ⟨right, toRight, .refl right⟩
    | @more _ first _ leftStep leftRest =>
      cases toRight with
      | refl => exact ⟨left, .refl left, .more leftStep leftRest⟩
      | @more _ second _ rightStep rightRest =>
        obtain ⟨cross, fromFirst, fromSecond⟩ := localPeak leftStep rightStep
        obtain ⟨middle, fromLeft, fromCross⟩ := earlier first leftStep leftRest fromFirst
        obtain ⟨join, fromMiddle, fromRight⟩ := earlier second rightStep (fromSecond.trans fromCross) rightRest
        exact ⟨join, fromLeft.trans fromMiddle, fromRight⟩

theorem ReductionPath.eq_of_normal {step : α → α → Prop} {left right : α}
    (normal : ∀ next, ¬ step left next) (path : ReductionPath step left right) : left = right := by
  cases path with
  | refl => rfl
  | more move _ => exact (normal _ move).elim

abbrev SpliceMixedJoin {Γ : List Ty} {d : Nat} {A : Ty} :=
  ReductionJoin (SpliceMixedStep : Term Γ d A → Term Γ d A → Prop)

theorem MixedSteps.toSpliceMixed {left right : Term Γ d A} (path : MixedSteps left right) :
    SpliceMixedSteps left right :=
  path.lift id (fun move => ReductionPath.single (.mixed move))

theorem SpliceSteps.toSpliceMixed {left right : Term Γ d A} (path : SpliceSteps left right) :
    SpliceMixedSteps left right :=
  path.lift id (fun move => ReductionPath.single (.splice move))

theorem SpliceMixedJoin.lam {left right : Term (A :: Γ) d B} (joined : SpliceMixedJoin left right) :
    SpliceMixedJoin (.lam left) (.lam right) := joined.map Term.lam (fun step => step.lam)

theorem SpliceMixedJoin.appFun {left right : Term Γ d (.arrow A B)} (joined : SpliceMixedJoin left right)
    (argument : Term Γ d A) : SpliceMixedJoin (.app left argument) (.app right argument) :=
  joined.map (fun func => Term.app func argument) (fun step => step.appFun argument)

theorem SpliceMixedJoin.appArg {left right : Term Γ d A} (joined : SpliceMixedJoin left right)
    (function : Term Γ d (.arrow A B)) : SpliceMixedJoin (.app function left) (.app function right) :=
  joined.map (Term.app function) (fun step => step.appArg function)

private theorem updateNatArg_replace_same (args : Fin n → Term Γ d .nat) (i : Fin n)
    (first next : Term Γ d .nat) :
    updateNatArg (updateNatArg args i first) i next = updateNatArg args i next := by
  funext pos
  by_cases selected : pos = i <;> simp [updateNatArg, selected]

private theorem updateNatArg_comm (args : Fin n → Term Γ d .nat) {i j : Fin n} (apart : i ≠ j)
    (first next : Term Γ d .nat) :
    updateNatArg (updateNatArg args i first) j next =
      updateNatArg (updateNatArg args j next) i first := by
  funext k
  by_cases left : k = i
  · subst k
    simp [updateNatArg, apart]
  · simp [updateNatArg, left]

theorem SpliceMixedJoin.natArg (code : Expr n d) (typed : Typed code)
    (args : Fin n → Term Γ d .nat) (i : Fin n) {left right : Term Γ d .nat}
    (joined : SpliceMixedJoin left right) :
    SpliceMixedJoin (.natOp code typed (updateNatArg args i left)) (.natOp code typed (updateNatArg args i right)) := by
  apply joined.map (after := SpliceMixedStep) (fun term => Term.natOp code typed (updateNatArg args i term))
  intro source target step
  have lifted := SpliceMixedStep.natArg code typed (updateNatArg args i source) i
    (by simpa [updateNatArg] using step : SpliceMixedStep (updateNatArg args i source i) target)
  rwa [updateNatArg_replace_same] at lifted

theorem spliceMixed_disjoint_app {f g : Term Γ d (.arrow A B)} {a b : Term Γ d A}
    (funStep : SpliceMixedStep f g) (argStep : SpliceMixedStep a b) :
    SpliceMixedJoin (.app g a) (.app f b) :=
  ⟨.app g b, .single (argStep.appArg g), .single (funStep.appFun b)⟩

theorem spliceMixed_disjoint_nat (code : Expr n d) (typed : Typed code) (args : Fin n → Term Γ d .nat)
    {i j : Fin n} (apart : i ≠ j) {left right : Term Γ d .nat}
    (first : SpliceMixedStep (args i) left) (second : SpliceMixedStep (args j) right) :
    SpliceMixedJoin (.natOp code typed (updateNatArg args i left)) (.natOp code typed (updateNatArg args j right)) := by
  have leftEdge := SpliceMixedStep.natArg code typed (updateNatArg args i left) j
    (by simpa [updateNatArg, Ne.symm apart] using second : SpliceMixedStep (updateNatArg args i left j) right)
  have rightEdge := SpliceMixedStep.natArg code typed (updateNatArg args j right) i
    (by simpa [updateNatArg, apart] using first : SpliceMixedStep (updateNatArg args j right i) left)
  rw [updateNatArg_comm args apart left right] at leftEdge
  exact ⟨_, .single leftEdge, .single rightEdge⟩

/-- The two native steps at a principal Nat constructor. -/
inductive NativeRootStep {Γ : List Ty} {d : Nat} : Term Γ d .nat → Term Γ d .nat → Prop
  | prepare (code : Expr n d) (typed : Typed code) (args : Fin n → Term Γ d .nat)
      (changes : code ≠ BoundSides.prepareUniform code) :
      NativeRootStep (.natOp code typed args)
        (.natOp (BoundSides.prepareUniform code) (BoundSides.prepareUniform_sound code typed []).typed.right args)
  | splice (outerCode : Expr (n+1) d) (outerTyped : Typed outerCode) (outer : Fin (n+1) → Term Γ d .nat)
      (slot : Fin (n+1)) (innerCode : Expr m d) (innerTyped : Typed innerCode) (inner : Fin m → Term Γ d .nat)
      (selected : outer slot = .natOp innerCode innerTyped inner) :
      NativeRootStep (.natOp outerCode outerTyped outer)
        (spliceNative outerCode outerTyped outer slot innerCode innerTyped inner)

/-- Present a native step by its first constructor. The root conditions
    are separate from the contextual closure shared by both rules. -/
inductive NativeContextStep : {Γ : List Ty} → {d : Nat} → {A : Ty} → Term Γ d A → Term Γ d A → Prop
  | root {left right : Term Γ d .nat} : NativeRootStep left right → NativeContextStep left right
  | lam {left right : Term (A :: Γ) d B} : NativeContextStep left right → NativeContextStep (.lam left) (.lam right)
  | appFun {left right : Term Γ d (.arrow A B)} {argument : Term Γ d A} :
      NativeContextStep left right → NativeContextStep (.app left argument) (.app right argument)
  | appArg {function : Term Γ d (.arrow A B)} {left right : Term Γ d A} :
      NativeContextStep left right → NativeContextStep (.app function left) (.app function right)
  | natArg (code : Expr n d) (typed : Typed code) {args : Fin n → Term Γ d .nat}
      (index : Fin n) {result : Term Γ d .nat} : NativeContextStep (args index) result →
      NativeContextStep (.natOp code typed args) (.natOp code typed (updateNatArg args index result))

theorem NativeStep.contextView {left right : Term Γ d A} (step : NativeStep left right) :
    NativeContextStep left right := by
  induction step with
  | payload code typed args changes => exact .root (.prepare code typed args changes)
  | lam _ ih => exact .lam ih
  | appFun _ ih => exact .appFun ih
  | appArg _ ih => exact .appArg ih
  | natArg code typed i _ ih => exact .natArg code typed i ih

theorem SpliceStep.contextView {left right : Term Γ d A} (step : SpliceStep left right) :
    NativeContextStep left right := by
  induction step with
  | splice oc ot outer i ic it inner eq => exact .root (.splice oc ot outer i ic it inner eq)
  | lam _ ih => exact .lam ih
  | appFun _ ih => exact .appFun ih
  | appArg _ ih => exact .appArg ih
  | natArg code typed i _ ih => exact .natArg code typed i ih

theorem NativeContextStep.toSpliceMixed {left right : Term Γ d A} (step : NativeContextStep left right) :
    SpliceMixedStep left right := by
  induction step with
  | root move =>
    cases move with
    | prepare code typed args changes => exact .mixed (.native (.payload code typed args changes))
    | splice oc ot outer i ic it inner eq => exact .splice (.splice oc ot outer i ic it inner eq)
  | lam _ ih => exact ih.lam
  | appFun _ ih => exact ih.appFun _
  | appArg _ ih => exact ih.appArg _
  | natArg code typed i _ ih => exact ih.natArg code typed _ i

abbrev NativeRootPeaks := ∀ {Γ : List Ty} {d : Nat} {source left right : Term Γ d .nat},
  NativeRootStep source left → NativeContextStep source right → SpliceMixedJoin left right

theorem NativeContextStep.peak_of_root (atRoot : NativeRootPeaks) {source left right : Term Γ d A}
    (first : NativeContextStep source left) (second : NativeContextStep source right) : SpliceMixedJoin left right := by
  induction first with
  | root move => exact atRoot move second
  | lam _ ih =>
    cases second with
    | lam move => exact (ih move).lam
  | appFun move ih =>
    cases second with
    | root other => cases other
    | appFun other => exact (ih other).appFun _
    | appArg other => exact spliceMixed_disjoint_app move.toSpliceMixed other.toSpliceMixed
  | appArg move ih =>
    cases second with
    | root other => cases other
    | appFun other => exact (spliceMixed_disjoint_app other.toSpliceMixed move.toSpliceMixed).symm
    | appArg other => exact (ih other).appArg _
  | natArg code typed i move ih =>
    cases second with
    | root other => exact (atRoot other (.natArg code typed i move)).symm
    | natArg _ _ j other =>
      by_cases same : j = i
      · subst j
        exact (ih other).natArg code typed _ i
      · exact spliceMixed_disjoint_nat code typed _ (Ne.symm same) move.toSpliceMixed other.toSpliceMixed

abbrev BetaSplicePeaks := ∀ {Γ : List Ty} {d : Nat} {A : Ty} {source left right : Term Γ d A},
  BetaStep source left → SpliceStep source right → SpliceMixedJoin left right

/-- The unresolved obligations are principal native overlaps and the
    interaction of ordinary beta with splicing. The first two rules with
    each other already have a common literal normal form. -/
theorem SpliceMixedStep.peak_of_critical (native : NativeRootPeaks) (betaSplice : BetaSplicePeaks)
    {source left right : Term Γ d A} (first : SpliceMixedStep source left) (second : SpliceMixedStep source right) :
    SpliceMixedJoin left right := by
  cases first with
  | mixed first =>
    cases second with
    | mixed second =>
      obtain ⟨term, a, b⟩ := MixedSteps.confluent (ReductionPath.single first) (ReductionPath.single second)
      exact ⟨term, MixedSteps.toSpliceMixed a, MixedSteps.toSpliceMixed b⟩
    | splice second =>
      cases first with
      | beta move => exact betaSplice move second
      | native move => exact move.contextView.peak_of_root native second.contextView
  | splice first =>
    cases second with
    | splice second => exact first.contextView.peak_of_root native second.contextView
    | mixed second =>
      cases second with
      | beta move => exact (betaSplice move first).symm
      | native move => exact first.contextView.peak_of_root native move.contextView

/-- A root splice commutes with any step in a retained outer argument. -/
theorem splice_root_context_outer (outerCode : Expr (n+1) d) (outerTyped : Typed outerCode)
    (outer : Fin (n+1) → Term Γ d .nat) (slot index : Fin (n+1))
    (innerCode : Expr m d) (innerTyped : Typed innerCode) (inner : Fin m → Term Γ d .nat)
    (selected : outer slot = .natOp innerCode innerTyped inner) (other : index ≠ slot)
    {next : Term Γ d .nat} (move : SpliceMixedStep (outer index) next) :
    SpliceMixedJoin (spliceNative outerCode outerTyped outer slot innerCode innerTyped inner)
      (.natOp outerCode outerTyped (updateNatArg outer index next)) := by
  let newOuter := updateNatArg outer index next
  have stillSelected : newOuter slot = .natOp innerCode innerTyped inner := by
    simpa [newOuter, updateNatArg, Ne.symm other] using selected
  let fitted := spliceOuterIndex m slot index other
  have inside : SpliceMixedStep (spliceArgs outer slot inner fitted) next := by
    simpa only [fitted, spliceArgs_outer] using move
  have leftStep := SpliceMixedStep.natArg _ (outerTyped.replaceTerms _ (spliceEnvironment_typed slot innerTyped))
    (spliceArgs outer slot inner) fitted inside
  rw [show fitted = spliceOuterIndex m slot index other from rfl, ← spliceArgs_update_outer _ _ _ _ other] at leftStep
  exact ⟨_, .single leftStep, .single (.splice (.splice outerCode outerTyped newOuter slot innerCode innerTyped inner stillSelected))⟩

/-- A root splice commutes with any contextual step in an input of
    the selected inner operation. -/
theorem splice_root_context_inner (outerCode : Expr (n+1) d) (outerTyped : Typed outerCode)
    (outer : Fin (n+1) → Term Γ d .nat) (slot : Fin (n+1))
    (innerCode : Expr m d) (innerTyped : Typed innerCode) (inner : Fin m → Term Γ d .nat)
    (index : Fin m) {next : Term Γ d .nat} (move : SpliceMixedStep (inner index) next) :
    SpliceMixedJoin (spliceNative outerCode outerTyped outer slot innerCode innerTyped inner)
      (.natOp outerCode outerTyped (updateNatArg outer slot (.natOp innerCode innerTyped (updateNatArg inner index next)))) := by
  let newInner := updateNatArg inner index next
  let newOuter := updateNatArg outer slot (.natOp innerCode innerTyped newInner)
  have selected : newOuter slot = .natOp innerCode innerTyped newInner := by simp [newOuter, updateNatArg]
  let fitted := spliceInnerIndex slot index
  have inside : SpliceMixedStep (spliceArgs outer slot inner fitted) next := by
    simpa only [fitted, spliceArgs_inner] using move
  have leftStep := SpliceMixedStep.natArg _ (outerTyped.replaceTerms _ (spliceEnvironment_typed slot innerTyped))
    (spliceArgs outer slot inner) fitted inside
  have same : spliceArgs newOuter slot newInner = spliceArgs outer slot newInner := by
    apply spliceArgs_congr_outside
    intro pos away
    simp [newOuter, updateNatArg, away]
  rw [show fitted = spliceInnerIndex slot index from rfl, ← spliceArgs_update_inner, ← same] at leftStep
  exact ⟨_, .single leftStep, .single (.splice (.splice outerCode outerTyped newOuter slot innerCode innerTyped newInner selected))⟩

theorem prepare_root_context (code : Expr n d) (typed : Typed code) (args : Fin n → Term Γ d .nat)
    (changes : code ≠ BoundSides.prepareUniform code) (index : Fin n) {next : Term Γ d .nat}
    (move : SpliceMixedStep (args index) next) :
    SpliceMixedJoin
      (.natOp (BoundSides.prepareUniform code) (BoundSides.prepareUniform_sound code typed []).typed.right args)
      (.natOp code typed (updateNatArg args index next)) :=
  ⟨_, .single (move.natArg _ _ args index), .single (.mixed (.native (.payload code typed _ changes)))⟩

abbrev TwoRootSplices := ∀ {Γ : List Ty} {n m k d : Nat}
  (outerCode : Expr (n+1) d) (outerTyped : Typed outerCode) (outer : Fin (n+1) → Term Γ d .nat)
  (first : Fin (n+1)) (leftCode : Expr m d) (leftTyped : Typed leftCode) (left : Fin m → Term Γ d .nat)
  (second : Fin (n+1)) (rightCode : Expr k d) (rightTyped : Typed rightCode) (right : Fin k → Term Γ d .nat),
  outer first = .natOp leftCode leftTyped left → outer second = .natOp rightCode rightTyped right →
  SpliceMixedJoin (spliceNative outerCode outerTyped outer first leftCode leftTyped left)
    (spliceNative outerCode outerTyped outer second rightCode rightTyped right)

abbrev DistinctRootSplices := ∀ {Γ : List Ty} {n m k d : Nat}
  (outerCode : Expr (n+1) d) (outerTyped : Typed outerCode) (outer : Fin (n+1) → Term Γ d .nat)
  (first : Fin (n+1)) (leftCode : Expr m d) (leftTyped : Typed leftCode) (left : Fin m → Term Γ d .nat)
  (second : Fin (n+1)) (rightCode : Expr k d) (rightTyped : Typed rightCode) (right : Fin k → Term Γ d .nat),
  first ≠ second → outer first = .natOp leftCode leftTyped left → outer second = .natOp rightCode rightTyped right →
  SpliceMixedJoin (spliceNative outerCode outerTyped outer first leftCode leftTyped left)
    (spliceNative outerCode outerTyped outer second rightCode rightTyped right)

private def spliceResultAt (outerCode : Expr (n+1) d) (outerTyped : Typed outerCode)
    (outer : Fin (n+1) → Term Γ d .nat) (slot : Fin (n+1)) : Option (Term Γ d .nat) :=
  match outer slot with
  | .natOp code typed args => some (spliceNative outerCode outerTyped outer slot code typed args)
  | .var _ => none
  | .app _ _ => none

theorem twoRootSplices_of_distinct (apart : DistinctRootSplices) : TwoRootSplices := by
  intro Γ n m k d code typed args first a aTyped aArgs second b bTyped bArgs selectsA selectsB
  by_cases same : first = second
  · subst second
    have left : spliceResultAt code typed args first = some (spliceNative code typed args first a aTyped aArgs) := by
      simp [spliceResultAt, selectsA]
    have right : spliceResultAt code typed args first = some (spliceNative code typed args first b bTyped bArgs) := by
      simp [spliceResultAt, selectsB]
    have exactSame := Option.some.inj (left.symm.trans right)
    rw [exactSame]
    exact ReductionJoin.refl _ _
  · exact apart code typed args first a aTyped aArgs second b bTyped bArgs same selectsA selectsB

abbrev NestedRootSplices := ∀ {Γ : List Ty} {n m k d : Nat}
  (outerCode : Expr (n+1) d) (outerTyped : Typed outerCode) (outer : Fin (n+1) → Term Γ d .nat) (slot : Fin (n+1))
  (middleCode : Expr (m+1) d) (middleTyped : Typed middleCode) (middle : Fin (m+1) → Term Γ d .nat) (subslot : Fin (m+1))
  (innerCode : Expr k d) (innerTyped : Typed innerCode) (inner : Fin k → Term Γ d .nat),
  outer slot = .natOp middleCode middleTyped middle → middle subslot = .natOp innerCode innerTyped inner →
  SpliceMixedJoin (spliceNative outerCode outerTyped outer slot middleCode middleTyped middle)
    (.natOp outerCode outerTyped (updateNatArg outer slot (spliceNative middleCode middleTyped middle subslot innerCode innerTyped inner)))

/-- Every native overlap except the two configurations consisting of
    competing principal splices follows from contextual commutation or
    hereditary native preparation. -/
theorem nativeRootPeaks_of_splices (siblings : TwoRootSplices) (nested : NestedRootSplices) : NativeRootPeaks := by
  intro Γ d source left right first second
  cases first with
  | prepare code typed args changes =>
    cases second with
    | root other =>
      cases other with
      | prepare => exact ReductionJoin.refl _ _
      | splice outC outT args slot innerCode innerTyped inner selected =>
        exact splice_prepare_outer_peak outC outT args slot innerCode innerTyped inner selected
    | natArg _ _ index move => exact prepare_root_context code typed args changes index move.toSpliceMixed
  | splice outerCode outerTyped outer slot innerCode innerTyped inner selected =>
    cases second with
    | root other =>
      cases other with
      | prepare => exact ReductionJoin.symm (splice_prepare_outer_peak outerCode outerTyped outer slot innerCode innerTyped inner selected)
      | splice _ _ _ otherSlot otherCode otherTyped otherArgs otherSelected =>
        exact siblings outerCode outerTyped outer slot innerCode innerTyped inner
          otherSlot otherCode otherTyped otherArgs selected otherSelected
    | natArg _ _ index move =>
      by_cases same : index = slot
      · subst index
        rw [selected] at move
        cases move with
        | root rootMove =>
          cases rootMove with
          | prepare => exact ReductionJoin.symm (splice_prepare_inner_peak outerCode outerTyped outer slot innerCode innerTyped inner)
          | splice midC midT midArgs subslot deeperCode deeperTyped deeper deeperSelected =>
            exact nested outerCode outerTyped outer slot midC midT midArgs subslot
              deeperCode deeperTyped deeper selected deeperSelected
        | natArg _ _ subslot deeper =>
          exact splice_root_context_inner outerCode outerTyped outer slot innerCode innerTyped inner subslot deeper.toSpliceMixed
      · exact splice_root_context_outer outerCode outerTyped outer slot index innerCode innerTyped inner
          selected same move.toSpliceMixed

theorem betaSpliceMixedPeaks : BetaSplicePeaks := by
  intro Γ d A source left right betaStep spliceStep
  obtain ⟨join, afterBeta, afterSplice⟩ := beta_splice_peak betaStep spliceStep
  exact ⟨join, afterBeta.toSpliceMixed, .single (.mixed (.beta afterSplice))⟩

/-- Only the two arrangements of competing principal splices are needed
    to obtain literal confluence at every ordinary and dimension context. -/
theorem SpliceMixedSteps.confluent_of_splice_roots (apart : DistinctRootSplices) (nested : NestedRootSplices)
    {source left right : Term Γ d A} (toLeft : SpliceMixedSteps source left)
    (toRight : SpliceMixedSteps source right) : SpliceMixedJoin left right :=
  ReductionPath.newman (spliceMixedStep_wellFounded Γ d A)
    (SpliceMixedStep.peak_of_critical (nativeRootPeaks_of_splices (twoRootSplices_of_distinct apart) nested)
      betaSpliceMixedPeaks) toLeft toRight

/-- Any proof of the remaining local overlaps gives a unique literal
    result for the executable mixed normalization strategy. -/
theorem normalizeSpliceMixed_unique_of_local
    (localPeak : ∀ {source left right : Term Γ d A},
      SpliceMixedStep source left → SpliceMixedStep source right → SpliceMixedJoin left right)
    {source result : Term Γ d A} (reduced : SpliceMixedSteps source result)
    (normal : ∀ next, ¬ SpliceMixedStep result next) : (normalizeSpliceMixed source).result = result := by
  let computed := normalizeSpliceMixed source
  obtain ⟨joined, fromComputed, fromResult⟩ := ReductionPath.newman (spliceMixedStep_wellFounded Γ d A)
    localPeak computed.reached reduced
  exact (fromComputed.eq_of_normal computed.normal).trans (fromResult.eq_of_normal normal).symm

theorem normalizeSpliceMixed_unique_of_splice_roots (apart : DistinctRootSplices) (nested : NestedRootSplices)
    {source result : Term Γ d A} (reduced : SpliceMixedSteps source result)
    (normal : ∀ next, ¬ SpliceMixedStep result next) : (normalizeSpliceMixed source).result = result :=
  normalizeSpliceMixed_unique_of_local
    (SpliceMixedStep.peak_of_critical (nativeRootPeaks_of_splices (twoRootSplices_of_distinct apart) nested)
      betaSpliceMixedPeaks) reduced normal

end NatCubical.SimpleFunctions

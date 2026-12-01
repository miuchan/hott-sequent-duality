import CubicalLexicalDirectCertifiedKanOverlap

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionPath ReductionJoin)
open CutBoundary (FullWall)

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
variable {rule : RootRelation} {host : Host}

/-- A root/compatible overlap to be resolved by directed reductions
whose endpoints agree up to their written substitution scripts. -/
def ScriptRootContextPeaks (rule : RootRelation) : Prop :=
  ∀ {localContext : Presheaf.{0}} {n : Nat} {localScope : Telescope localContext n}
    {localDecls : VariableDeclarations localScope} {source left right : CutSource localScope localDecls},
    rule.moves source left → ContextStep rule source right → ScriptJoin rule left right

/-- Include the written script equations when passing between
representatives of a directed rule. -/
def withScriptChanges (rule : RootRelation) : RootRelation :=
  ⟨fun first next => rule.moves first next ∨ ScriptEquivalent first next⟩

private theorem ContextStep.toScriptChanges {first next : CutSource scope decls}
    (step : ContextStep rule first next) : ContextStep (withScriptChanges rule) first next :=
  step.weakenRoots (fun move => Or.inl move)

theorem ContextStep.scriptChanges_cases {first next : CutSource scope decls}
    (step : ContextStep (withScriptChanges rule) first next) :
    ContextStep rule first next ∨ ScriptEquivalent first next :=
  ContextStep.compareOrScript (base := rule) (fun move => move) step

private theorem ScriptJoin.literalWithScriptChanges {first next : CutSource scope decls}
    (joined : ScriptJoin rule first next) : ReductionJoin (ContextStep (withScriptChanges rule)) first next := by
  obtain ⟨left, right, fromFirst, fromNext, scripts⟩ := joined
  exact ⟨right, (fromFirst.lift id (fun edge => .single edge.toScriptChanges)).trans (.single (.root (.inr scripts))),
    fromNext.lift id (fun edge => .single edge.toScriptChanges)⟩

private theorem rootPeaks_withScriptChanges (replay : RootScriptReplay rule) (roots : ScriptRootContextPeaks rule) :
    RootContextPeaks (withScriptChanges rule) := by
  intro _ _ _ _ source first next rooted other
  rcases rooted with rootStep | sourceScripts <;> rcases other.scriptChanges_cases with proper | nextScripts
  · exact (roots rootStep proper).literalWithScriptChanges
  · obtain ⟨reached, actual, ends⟩ := replay rootStep nextScripts
    exact ⟨reached, .single (.root (.inr ends)), .single (.root (.inl actual))⟩
  · obtain ⟨reached, actual, ends⟩ := proper.replayScriptRepresentative replay sourceScripts
    exact ⟨reached, .single actual.toScriptChanges, .single (.root (.inr ends))⟩
  · exact ⟨next, .single (.root (.inr (sourceScripts.symm.trans nextScripts))), .refl _⟩

/-- The ordinary contextual peak decomposition applies also modulo
scripts. The extra script equations in the intermediate literal
diagram disappear on the quotient. -/
theorem ContextStep.scriptJoin_of_rootPeaks (replay : RootScriptReplay rule) (roots : ScriptRootContextPeaks rule)
    {source first next : CutSource scope decls} (left : ContextStep rule source first) (right : ContextStep rule source next) :
    ScriptJoin rule first next := by
  have literal := left.toScriptChanges.localPeak_of_rootPeaks (rootPeaks_withScriptChanges replay roots) right.toScriptChanges
  obtain ⟨common, firstPath, nextPath⟩ := (ScriptJoin.ofJoin literal).quotient
  apply (ScriptJoin.iff_quotientJoin replay first next).mpr
  exact ⟨common, QuotientScriptStep.mapPathDroppingScripts (fun move => move) firstPath,
    QuotientScriptStep.mapPathDroppingScripts (fun move => move) nextPath⟩

theorem quotientScriptLocalPeaks_of_rootPeaks (replay : RootScriptReplay rule) (roots : ScriptRootContextPeaks rule)
    {source first next : ScriptClass scope decls}
    (left : QuotientScriptStep rule source first) (right : QuotientScriptStep rule source next) :
    ReductionJoin (QuotientScriptStep rule) first next := by
  obtain ⟨written, leftTarget, leftMove, starts, leftEnds⟩ := left
  obtain ⟨rightTarget, rightMove, rightEnds⟩ :=
    (QuotientScriptStep.atRepresentative replay written next).mp (starts.symm ▸ right)
  exact leftEnds ▸ rightEnds ▸ (leftMove.scriptJoin_of_rootPeaks replay roots rightMove).quotient

private def weightRestrictedRoots (rule : RootRelation) (bound : Nat) : RootRelation :=
  ⟨fun first next => first.reductionWeight < bound ∧ rule.moves first next⟩

private theorem ContextStep.restrictRootWeight {first next : CutSource scope decls} {bound : Nat}
    (step : ContextStep rule first next) (small : first.reductionWeight < bound) :
    ContextStep (weightRestrictedRoots rule bound) first next := by
  induction step with
  | root move => exact .root ⟨small, move⟩
  | ascribeBuilt code _ ih => exact .ascribeBuilt code (ih (by simp only [reductionWeight] at small; omega))
  | ascribeBuiltCode code _ ih => exact .ascribeBuiltCode code (ih (by simp only [reductionWeight] at small; omega))
  | cut ctx _ ih => exact .cut ctx (ih (by simp only [reductionWeight] at small; omega))
  | lambda head _ ih => exact .lambda head (ih (by simp only [reductionWeight] at small; omega))
  | applyFn arg _ ih => exact .applyFn arg (ih (by simp only [reductionWeight] at small; omega))
  | applyArg fn _ ih => exact .applyArg fn (ih (by simp only [reductionWeight] at small; omega))
  | pairLeft head tail right _ ih => exact .pairLeft head tail right (ih (by simp only [reductionWeight] at small; omega))
  | pairRight head tail left _ ih => exact .pairRight head tail left (ih (by simp only [reductionWeight] at small; omega))
  | first _ ih => exact .first (ih (by simp only [reductionWeight] at small; omega))
  | second _ ih => exact .second (ih (by simp only [reductionWeight] at small; omega))
  | pathAbstract _ ih => exact .pathAbstract (ih (by simp only [reductionWeight] at small; omega))
  | pathLower family upper body _ ih =>
    exact .pathLower family upper body (ih (by simp only [reductionWeight] at small; omega))
  | pathUpper family lower body _ ih =>
    exact .pathUpper family lower body (ih (by simp only [reductionWeight] at small; omega))
  | pathBody family lower upper _ ih =>
    exact .pathBody family lower upper (ih (by simp only [reductionWeight] at small; omega))
  | pathApply position _ ih => exact .pathApply position (ih (by simp only [reductionWeight] at small; omega))
  | glueBase formed part _ ih => exact .glueBase formed part (ih (by simp only [reductionWeight] at small; omega))
  | gluePart formed main _ ih => exact .gluePart formed main (ih (by simp only [reductionWeight] at small; omega))
  | unglue _ ih => exact .unglue (ih (by simp only [reductionWeight] at small; omega))
  | composeCap family guards walls _ ih =>
    exact .composeCap family guards walls (ih (by simp only [reductionWeight] at small; omega))
  | @composeWall _ _ _ _ _ family cap guards walls after index _ unchanged ih =>
    exact .composeWall family cap guards index
      (ih (Nat.lt_trans (wall_reductionWeight_lt family cap guards walls index) small)) unchanged

private theorem restrictRootWeight_scriptReplay (replay : RootScriptReplay rule) (bound : Nat) :
    RootScriptReplay (weightRestrictedRoots rule bound) := by
  intro _ _ _ _ source target representative move same
  obtain ⟨small, step⟩ := move
  obtain ⟨reached, actual, ends⟩ := replay step same
  exact ⟨reached, ⟨same.weight_eq ▸ small, actual⟩, ends⟩

private theorem ContextStep.scriptComputationWeight_le {first next : CutSource scope decls}
    (step : ContextStep (scriptComputationRules host) first next) : next.reductionWeight ≤ first.reductionWeight :=
  QuotientScriptStep.computationWeight_le
    (first := scriptClass first) (next := scriptClass next) ⟨first, next, step, rfl, rfl⟩

def CompatibleWeightNonincrease (rule : RootRelation) : Prop :=
  ∀ {localContext : Presheaf.{0}} {n : Nat} {localScope : Telescope localContext n}
    {localDecls : VariableDeclarations localScope} {first next : CutSource localScope localDecls},
    ContextStep rule first next → next.reductionWeight ≤ first.reductionWeight

private theorem ContextSteps.restrictComputationWeight (weight : CompatibleWeightNonincrease rule)
    {first next : CutSource scope decls} {bound : Nat}
    (path : ContextSteps rule first next) (small : first.reductionWeight < bound) :
    ContextSteps (weightRestrictedRoots rule bound) first next := by
  induction path with
  | refl => exact .refl _
  | more edge _ ih =>
    exact .more (edge.restrictRootWeight small) (ih (Nat.lt_of_le_of_lt (weight edge) small))

/-- Root/compatible peak witnesses at smaller sources suffice in
all smaller scopes, including dependent wall subterms. -/
def ScriptRootPeaksBelowFor (rule : RootRelation) (bound : Nat) : Prop :=
  ∀ {localContext : Presheaf.{0}} {n : Nat} {localScope : Telescope localContext n}
    {localDecls : VariableDeclarations localScope} {source first next : CutSource localScope localDecls},
    source.reductionWeight < bound →
    rule.moves source first → ContextStep rule source next → ScriptJoin rule first next

abbrev ScriptRootPeaksBelow (host : Host) (bound : Nat) : Prop :=
  ScriptRootPeaksBelowFor (scriptComputationRules host) bound

theorem scriptLocalPeaksBelowFor_of_smaller_roots {bound : Nat} (replay : RootScriptReplay rule)
    (weight : CompatibleWeightNonincrease rule) (roots : ScriptRootPeaksBelowFor rule bound) :
    ScriptLocalPeaksBelowFor (scope := scope) (decls := decls) rule bound := by
  let restricted := weightRestrictedRoots rule bound
  have restrictedPeaks : ScriptRootContextPeaks restricted := by
    intro _ _ _ _ source first next root other
    obtain ⟨small, rootMove⟩ := root
    have otherMove : ContextStep rule source next :=
      other.weakenRoots (firstRule := restricted) (fun edge => edge.2)
    obtain ⟨left, right, firstPath, nextPath, ends⟩ := roots small rootMove otherMove
    exact ⟨left, right, ContextSteps.restrictComputationWeight weight firstPath
        (Nat.lt_of_le_of_lt (weight (ContextStep.root rootMove)) small),
      ContextSteps.restrictComputationWeight weight nextPath (Nat.lt_of_le_of_lt (weight otherMove) small), ends⟩
  apply scriptLocalPeaksBelowFor_of_unrestricted
  · rintro _ _ ⟨_, _, moved, rfl, rfl⟩
    exact weight moved
  intro source first next small left right
  have restrict {target : ScriptClass scope decls} (step : QuotientScriptStep rule source target) :
      QuotientScriptStep restricted source target := by
    obtain ⟨written, found, moved, starts, ends⟩ := step
    have below : scriptClassWeight (scriptClass written) < bound := starts.symm ▸ small
    exact ⟨written, found, moved.restrictRootWeight below, starts, ends⟩
  obtain ⟨common, firstPath, nextPath⟩ := quotientScriptLocalPeaks_of_rootPeaks
    (restrictRootWeight_scriptReplay replay bound) restrictedPeaks (restrict left) (restrict right)
  have widen {a b : ScriptClass scope decls} (path : ReductionPath (QuotientScriptStep restricted) a b) :
      ReductionPath (QuotientScriptStep rule) a b := by
    apply path.lift id
    rintro _ _ ⟨old, new, moved, sourceEq, targetEq⟩
    exact .single ⟨old, new, moved.weakenRoots (firstRule := restricted) (fun edge => edge.2), sourceEq, targetEq⟩
  exact ⟨common, widen firstPath, widen nextPath⟩

theorem scriptLocalPeaksBelow_of_smaller_roots {bound : Nat} (roots : ScriptRootPeaksBelow host bound) :
    ScriptLocalPeaksBelow (scope := scope) (decls := decls) host bound :=
  scriptLocalPeaksBelowFor_of_smaller_roots (scriptComputationReplay host)
    (fun step => step.scriptComputationWeight_le) roots

def FullKanPrincipalPair (host : Host) (source first next : CutSource scope decls) : Prop :=
  match source with
  | .compose family cap guards walls =>
    PrincipalRoot host (.compose family cap guards walls) first ∧
      PrincipalRoot host (.compose family cap guards walls) next
  | _ => False

/-- These are the comparisons still needed in addition to the
full-wall Kan root/root case. They include administrative overlaps
and peaks between a root and a proper contextual step. -/
def OtherScriptRootPeaks (host : Host) : Prop :=
  ∀ {localContext : Presheaf.{0}} {n : Nat} {localScope : Telescope localContext n}
    {localDecls : VariableDeclarations localScope} {source first next : CutSource localScope localDecls},
    (scriptComputationRules host).moves source first →
    ContextStep (scriptComputationRules host) source next →
    ¬ FullKanPrincipalPair host source first next →
    ScriptJoin (scriptComputationRules host) first next

/-- The independent, written premise for a full-face Kan root pair.
Each required zigzag is in the actual scope of the selected wall and
is strictly lighter than the box it certifies. -/
def CheckedKanRootOverlaps (host : Host) : Prop :=
  ∀ {localContext : Presheaf.{0}} {n arity : Nat} {localScope : Telescope localContext n}
    {localDecls : VariableDeclarations localScope}
    {family : Expr .formation n (localScope.dimensionCount + 1)}
    {cap : CutSource localScope localDecls} {guards : Fin arity → WrittenFace localScope}
    {walls : ∀ i, WallSource (decls := localDecls) guards i} {first next : CutSource localScope localDecls},
    PrincipalRoot host (.compose family cap guards walls) first →
    PrincipalRoot host (.compose family cap guards walls) next →
    ∀ i j, (fullI : FullWall (guards i)) → (fullJ : FullWall (guards j)) →
      SourceConversionBelow (mixedSourceRules (canonicalSourceWithFusionBridge host))
        (.compose family cap guards walls : CutSource localScope localDecls).reductionWeight
        (walls i) ((fullWall_guards_eq fullJ fullI) ▸ walls j)

/-- Eliminate the principal full-wall Kan cases from the global
overlap obligation by induction on constructor weight. In the Kan
case the only local peak witnesses used concern strictly smaller
sources, so there is no assumption of confluence at the box. -/
theorem scriptRootPeaks_of_certifiedKan (host : Host) (annotationSound : RootSound annotationRules host)
    (otherPeaks : OtherScriptRootPeaks host) (overlaps : CheckedKanRootOverlaps host) :
    ScriptRootContextPeaks (scriptComputationRules host) := by
  classical
  have bounded (bound : Nat) : ScriptRootPeaksBelow host bound := by
    induction bound with
    | zero =>
      intro _ _ _ _ source first next impossible _ _
      exact (Nat.not_lt_zero _ impossible).elim
    | succ bound smaller =>
      intro _ _ _ _ source first next within rooted contextual
      by_cases lower : source.reductionWeight < bound
      · exact smaller lower rooted contextual
      · have weight : source.reductionWeight = bound := by omega
        by_cases kan : FullKanPrincipalPair host source first next
        · cases source with
          | compose family cap guards walls =>
            obtain ⟨left, right⟩ := kan
            apply kanFull_principal_scriptJoin_from_written_conversion annotationSound _ (overlaps left right) left right
            intro i
            rw [weight]
            exact scriptLocalPeaksBelow_of_smaller_roots smaller
          | _ => simp [FullKanPrincipalPair] at kan
        · exact otherPeaks rooted contextual kan
  intro _ _ _ _ source first next rooted contextual
  exact bounded (source.reductionWeight + 1) (Nat.lt_succ_self _) rooted contextual

/-- Conditional global confluence for the directed script quotient.
The remaining non-Kan root/compatible comparisons are hypotheses. -/
theorem scriptComputation_confluent_of_certifiedKan (host : Host) (annotationSound : RootSound annotationRules host)
    (otherPeaks : OtherScriptRootPeaks host) (overlaps : CheckedKanRootOverlaps host)
    {source first next : ScriptClass scope decls}
    (left : ReductionPath (QuotientScriptStep (scriptComputationRules host)) source first)
    (right : ReductionPath (QuotientScriptStep (scriptComputationRules host)) source next) :
    ReductionJoin (QuotientScriptStep (scriptComputationRules host)) first next :=
  ReductionPath.newman (scriptComputation_stronglyNormalizing host)
    (quotientScriptLocalPeaks_of_rootPeaks (scriptComputationReplay host)
      (scriptRootPeaks_of_certifiedKan host annotationSound otherPeaks overlaps)) left right

/-- Once the explicit residual overlap premises hold, the conversion
generated by the directed script steps is exactly common reduction. -/
theorem scriptComputation_conversion_iff_join (host : Host) (annotationSound : RootSound annotationRules host)
    (otherPeaks : OtherScriptRootPeaks host) (overlaps : CheckedKanRootOverlaps host)
    (first next : ScriptClass scope decls) :
    ReductionPath (fun a b => QuotientScriptStep (scriptComputationRules host) a b ∨
      QuotientScriptStep (scriptComputationRules host) b a) first next ↔
    ReductionJoin (QuotientScriptStep (scriptComputationRules host)) first next := by
  constructor
  · intro path
    induction path with
    | refl term => exact ⟨term, .refl _, .refl _⟩
    | more edge _ ih =>
      obtain ⟨common, fromMiddle, fromNext⟩ := ih
      rcases edge with forward | backward
      · exact ⟨common, .more forward fromMiddle, fromNext⟩
      · obtain ⟨joined, fromFirst, fromCommon⟩ := scriptComputation_confluent_of_certifiedKan host annotationSound
          otherPeaks overlaps (.single backward) fromMiddle
        exact ⟨joined, fromFirst, fromNext.trans fromCommon⟩
  · rintro ⟨common, forward, backward⟩
    have toCommon : ReductionPath (fun a b => QuotientScriptStep (scriptComputationRules host) a b ∨
        QuotientScriptStep (scriptComputationRules host) b a) first common :=
      forward.lift id (fun edge => .single (.inl edge))
    have reverse {start finish : ScriptClass scope decls}
        (path : ReductionPath (QuotientScriptStep (scriptComputationRules host)) start finish) :
        ReductionPath (fun a b => QuotientScriptStep (scriptComputationRules host) a b ∨
          QuotientScriptStep (scriptComputationRules host) b a) finish start := by
      induction path with
      | refl => exact .refl _
      | more edge _ ih => exact ih.trans (.single (.inr edge))
    exact toCommon.trans (reverse backward)

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

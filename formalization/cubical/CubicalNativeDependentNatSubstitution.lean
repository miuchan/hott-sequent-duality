import CubicalNativeNeutralNatSpines

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat

open FormationCompiler (Comparison Derivation)
open Lexical (substitutionComparisonThen)
open ScheduledRussellProducts (Small)

namespace Substitution

variable {old new : Presheaf.{0}} {n k : Nat} {source : Telescope old n} {target : Telescope new k}
  {motive : Small (natural old).family.total}

/-- Extend the actual context map by the ordinary Nat declaration,
keeping its numeral and moving its parameter. -/
def liftNat (change : Map new old) : Map (natural new).family.total (natural old).family.total :=
  ⟨fun member => ⟨change.apply member.1, member.2⟩, fun member sub =>
    Sigma.ext (change.natural member.1 sub) HEq.rfl⟩

def liftedCode {change : Map new old} (cut : MixedSubstitution.Code new source change) :
    MixedSubstitution.Code (natural new).family.total (.term source (natural old)) (liftNat change) :=
  .term (cut.precompose (natural new).family.projection) ⟨liftNat change, fun _ => rfl⟩

def movedMotive (form : Derivation _ motive) (change : Map new old) :=
  form.rebuild (liftNat change)

def stepCode (form : Derivation _ motive) {change : Map new old}
    (cut : MixedSubstitution.Code new source change) :
    MixedSubstitution.Code (movedMotive form change).value.family.total (stepScope source motive)
      (movedMotive form change).comparison.map.value :=
  .term ((liftedCode cut).precompose (movedMotive form change).value.family.projection)
    ⟨(movedMotive form change).comparison.map.value, (movedMotive form change).comparison.map.over⟩

private theorem zeroSquare (change : Map new old) :
    change.thenMap (zero (c := old)).member = (zero (c := new)).member.thenMap (liftNat change) :=
  Map.equal_of_apply_eq (fun _ => rfl)

private theorem stepSquare (form : Derivation _ motive) (change : Map new old) :
    (movedMotive form change).comparison.map.value.thenMap (stepIndex motive) =
      (stepIndex (movedMotive form change).value).thenMap (liftNat change) := by
  apply Map.equal_of_apply_eq
  intro d member
  exact (congrArg successorMap.apply ((movedMotive form change).comparison.map.over member)).trans rfl

section Selected

variable {X Y S T : Presheaf.{0}} {A : Small X} {A' : Small Y} {base : Map Y X}
  (moved : Comparison A' A base) (oldIndex : Map S X) (newIndex : Map T Y) (change : Map T S)
  (square : change.thenMap oldIndex = newIndex.thenMap base)

private def sourceToMotive : Comparison ((A.reindex oldIndex).reindex change) A (newIndex.thenMap base) :=
  square ▸ successiveProjection A oldIndex change

private theorem transportComparison_map {Z : Presheaf.{0}} {U : Small Z} {left right : Map Z X}
    (same : left = right) (compare : Comparison U A left) :
    (same ▸ compare : Comparison U A right).map.value = compare.map.value := by
  cases same
  rfl

private theorem sourceToMotive_map :
    (sourceToMotive oldIndex newIndex change square).map.value =
      (successiveProjection A oldIndex change).map.value :=
  transportComparison_map square _

/-- Compare the chosen result of two actual dependent selections by
Cartesian uniqueness. The comparison preserves both chosen Kan laws. -/
def selectedFrame :
    Comparison ((A.reindex oldIndex).reindex change) (A'.reindex newIndex) (Map.identityMap T) :=
  (substitutionComparisonThen moved (Comparison.canonical A' newIndex)).compareAlong
    (sourceToMotive oldIndex newIndex change square)

def selectedMember (original : Section (A.reindex oldIndex)) : Section (A'.reindex newIndex) :=
  DependentPiSigma.convert (selectedFrame moved oldIndex newIndex change square).identityIso (original.pull change)

theorem selectedMember_projects (original : Section (A.reindex oldIndex)) (site : T.At d) :
    moved.map.value.apply ((Methods.project (selectedMember moved oldIndex newIndex change square original)).apply site) =
      (Methods.project original).apply (change.apply site) := by
  let frame := selectedFrame moved oldIndex newIndex change square
  let targetMap := (substitutionComparisonThen moved (Comparison.canonical A' newIndex)).map.value
  let value := (original.pull change).member.apply site
  have same := Comparison.compareAlong_projects (change := Map.identityMap T)
    (substitutionComparisonThen moved (Comparison.canonical A' newIndex))
    (sourceToMotive oldIndex newIndex change square) value
  have left := (congrArg targetMap.apply (frame.identityIso_forward value)).trans same
  have right := congrArg (fun (map : Map ((A.reindex oldIndex).reindex change).family.total A.family.total) =>
    map.apply value) (sourceToMotive_map oldIndex newIndex change square)
  exact left.trans (right.trans (congrArg (A.family.reindexFamilyMap oldIndex).value.apply
    (Section.recover_value (Comparison.canonical (A.reindex oldIndex) change) (original.along change) site)))

end Selected

def zeroFrame (form : Derivation _ motive) (change : Map new old) :=
  selectedFrame (movedMotive form change).comparison (zero (c := old)).member (zero (c := new)).member change
    (zeroSquare change)

def stepFrame (form : Derivation _ motive) (change : Map new old) :=
  selectedFrame (movedMotive form change).comparison (stepIndex motive) (stepIndex (movedMotive form change).value)
    (movedMotive form change).comparison.map.value (stepSquare form change)

def movedMethods (form : Derivation _ motive) (change : Map new old) (methods : Methods motive) :
    Methods (movedMotive form change).value :=
  ⟨DependentPiSigma.convert (zeroFrame form change).identityIso (methods.atZero.pull change),
    DependentPiSigma.convert (stepFrame form change).identityIso
      (methods.atStep.pull (movedMotive form change).comparison.map.value)⟩

def moveZero (form : Derivation _ motive) {change : Map new old} (cut : MixedSubstitution.Code new source change)
    (methods : Methods motive) (checked : NativeJudgement true source methods.atZero) :
    NativeJudgement true target (movedMethods form change methods).atZero :=
  .convert (.pull (movedMotive form change).tree zero.member) (zeroFrame form change).identityIso
    (.substitute rfl cut checked)

def moveStep (form : Derivation _ motive) {change : Map new old} (cut : MixedSubstitution.Code new source change)
    (methods : Methods motive) (checked : NativeJudgement true (stepScope source motive) methods.atStep) :
    NativeJudgement true (stepScope target (movedMotive form change).value) (movedMethods form change methods).atStep :=
  .convert (.pull (movedMotive form change).tree (stepIndex (movedMotive form change).value))
    (stepFrame form change).identityIso (.substitute rfl (stepCode form cut) checked)

private def numeral (context : Presheaf.{0}) (value : Nat) : Section (natural context) :=
  ⟨⟨fun site => ⟨site, value⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private theorem recursor_zero (methods : Methods motive) (site : old.At d) :
    methods.recursor.member.apply ⟨site, (0 : Nat)⟩ = (Methods.project methods.atZero).apply site := by
  have recovered := Section.recover_value (Comparison.canonical motive (zero (c := old)).member)
    (methods.recursor.along zero.member) site
  change (Methods.project (methods.eliminate zero)).apply site = _ at recovered
  exact recovered.symm.trans (congrArg (fun member => (Methods.project member).apply site) methods.zero_beta)

private theorem recursor_successor (methods : Methods motive) (site : old.At d) (value : Nat) :
    methods.recursor.member.apply ⟨site, value + 1⟩ =
      (Methods.project methods.atStep).apply (methods.recursor.member.apply ⟨site, value⟩) := by
  let arg := numeral old value
  have recovered := Section.recover_value (Comparison.canonical motive (successor arg).member)
    (methods.recursor.along (successor arg).member) site
  change (Methods.project (methods.eliminate (successor arg))).apply site = _ at recovered
  exact recovered.symm.trans
    (congrArg (fun (map : Map old motive.family.total) => map.apply site) (methods.successor_beta_total arg))

/-- The dependent recursor is natural for the actual rebuilt motive
and for both methods obtained by checked mixed cuts. The induction
compares whole elements of the original displayed motive. -/
theorem recursor_natural (form : Derivation _ motive) (change : Map new old) (methods : Methods motive) :
    Section.Compares (movedMotive form change).comparison methods.recursor
      (movedMethods form change methods).recursor := by
  intro d point
  obtain ⟨site, value⟩ := point
  let comparison := (movedMotive form change).comparison
  let localMethods := movedMethods form change methods
  induction value with
  | zero =>
    exact (congrArg comparison.map.value.apply (recursor_zero localMethods site)).trans
      ((selectedMember_projects comparison zero.member zero.member change (zeroSquare change) methods.atZero site).trans
        (recursor_zero methods (change.apply site)).symm)
  | succ value previous =>
    let recursive := localMethods.recursor.member.apply ⟨site, value⟩
    exact (congrArg comparison.map.value.apply (recursor_successor localMethods site value)).trans
      ((selectedMember_projects comparison (stepIndex motive) (stepIndex (movedMotive form change).value)
        comparison.map.value (stepSquare form change) methods.atStep recursive).trans
      ((congrArg (Methods.project methods.atStep).apply previous).trans
        (recursor_successor methods (change.apply site) value).symm))

private theorem selectedSquare {change : Map new old} (cut : MixedSubstitution.Code new source change)
    (scrutinee : Scoped.Read source) :
    change.thenMap scrutinee.value.member =
      (scrutinee.pull target cut).value.member.thenMap (liftNat change) := by
  apply Map.equal_of_apply_eq
  intro d site
  apply Sigma.ext
  · exact (scrutinee.value.indexed (change.apply site)).trans
      (congrArg change.apply ((scrutinee.pull target cut).value.indexed site)).symm
  · exact heq_of_eq (Scoped.Read.pull_number target cut scrutinee site).symm

def resultFrame (form : Derivation _ motive) {change : Map new old} (cut : MixedSubstitution.Code new source change)
    (scrutinee : Scoped.Read source) :=
  selectedFrame (movedMotive form change).comparison scrutinee.value.member (scrutinee.pull target cut).value.member
    change (selectedSquare (target := target) cut scrutinee)

private theorem eliminate_natural (form : Derivation _ motive) {change : Map new old}
    (cut : MixedSubstitution.Code new source change) (methods : Methods motive) (scrutinee : Scoped.Read source) :
    DependentPiSigma.convert (resultFrame (target := target) form cut scrutinee).identityIso
      ((methods.eliminate scrutinee.value).pull change) =
        (movedMethods form change methods).eliminate (scrutinee.pull target cut).value := by
  let motiveMove := (movedMotive form change).comparison
  let localMethods := movedMethods form change methods
  let localArg := (scrutinee.pull target cut).value
  let left := selectedMember motiveMove scrutinee.value.member localArg.member change
    (selectedSquare (target := target) cut scrutinee) (methods.eliminate scrutinee.value)
  let right := localMethods.eliminate localArg
  change left = right
  apply section_eq_of_member
  apply Map.equal_of_apply_eq
  intro d site
  let compare := substitutionComparisonThen motiveMove (Comparison.canonical _ localArg.member)
  apply compare.lift.ext
  · exact (left.indexed site).trans (right.indexed site).symm
  · have oldRead : (Methods.project (methods.eliminate scrutinee.value)).apply (change.apply site) =
        methods.recursor.member.apply (scrutinee.value.member.apply (change.apply site)) :=
      Section.recover_value (Comparison.canonical motive scrutinee.value.member)
        (methods.recursor.along scrutinee.value.member) (change.apply site)
    have localRead : (Methods.project right).apply site = localMethods.recursor.member.apply (localArg.member.apply site) :=
      Section.recover_value (Comparison.canonical (movedMotive form change).value localArg.member)
        (localMethods.recursor.along localArg.member) site
    have argument := congrArg
      (fun (map : Map new (natural old).family.total) => map.apply site) (selectedSquare (target := target) cut scrutinee)
    have rightRead := (congrArg motiveMove.map.value.apply localRead).trans
      ((recursor_natural form change methods (localArg.member.apply site)).trans
        (congrArg methods.recursor.member.apply argument.symm))
    exact (selectedMember_projects motiveMove scrutinee.value.member localArg.member change
      (selectedSquare (target := target) cut scrutinee) (methods.eliminate scrutinee.value) site).trans
      (oldRead.trans rightRead.symm)

/-- Move the actual old elimination judgment, then restore the result
formation selected by the rechecked scrutinee and motive. -/
def cutElimination (form : Derivation _ motive) {change : Map new old} (cut : MixedSubstitution.Code new source change)
    (methods : Methods motive) (scrutinee : Scoped.Read source) : NativeCutProof target :=
  pack (.convert (.pull (movedMotive form change).tree (scrutinee.pull target cut).value.member)
    (resultFrame (target := target) form cut scrutinee).identityIso
    (.substitute rfl cut (eliminateProof form methods scrutinee.proof)))

/-- Alternatively rebuild the methods from their old judgments, move
the scrutinee, and emit the native dependent elimination at the new site. -/
def rebuildElimination (form : Derivation _ motive) {change : Map new old} (cut : MixedSubstitution.Code new source change)
    (methods : Methods motive) (scrutinee : Scoped.Read source) : NativeCutProof target :=
  pack (eliminateProof (movedMotive form change).tree (movedMethods form change methods)
    (scrutinee.pull target cut).proof)

/-- The two actual emitted native proofs infer the identical selected
formation and whole section. The usual β cut is used at each site. -/
theorem elimination_reads (form : Derivation _ motive) {change : Map new old}
    (cut : MixedSubstitution.Code new source change) (methods : Methods motive) (scrutinee : Scoped.Read source) :
    (cutElimination (target := target) form cut methods scrutinee).inferredMember =
      (rebuildElimination (target := target) form cut methods scrutinee).inferredMember := by
  let localArg := (scrutinee.pull target cut).value
  let localMethods := movedMethods form change methods
  have oldBeta := section_eq_of_member (pi_beta methods.recursor scrutinee.value)
  have newBeta := section_eq_of_member (pi_beta localMethods.recursor localArg)
  apply congrArg (fun term => InferredMember.mk _ term (.pull (movedMotive form change).tree localArg.member))
  exact (congrArg (fun member => DependentPiSigma.convert (resultFrame (target := target) form cut scrutinee).identityIso
    (member.pull change)) oldBeta).trans ((eliminate_natural (target := target) form cut methods scrutinee).trans newBeta.symm)

theorem elimination_replays (form : Derivation _ motive) {change : Map new old}
    (cut : MixedSubstitution.Code new source change) (methods : Methods motive) (scrutinee : Scoped.Read source) :
    NativeCutProof.SymmetricConversion NativeCutProof.NativeWithCutSpecialization
      (cutElimination (target := target) form cut methods scrutinee)
      (rebuildElimination (target := target) form cut methods scrutinee) :=
  NativeCutProof.symmetricCutSpecialization_iff_unital.mpr
    (congrArg InferredMember.unital (elimination_reads (target := target) form cut methods scrutinee))

private theorem readValue_ext (a b : Scoped.Read target) (same : ∀ {d} (site : new.At d), a.number site = b.number site) :
    a.value = b.value := by
  have observation := Scoped.Read.same_observation same
  rw [a.canonicalProof_reads, b.canonicalProof_reads] at observation
  exact eq_of_heq ((InferredMember.mk.injEq ..).mp observation).2.1

theorem scrutinee_zero {change : Map new old} (cut : MixedSubstitution.Code new source change) :
    ((Scoped.Read.zero source).pull target cut).value = (Scoped.Read.zero target).value := by
  apply readValue_ext
  intro d site
  exact Scoped.Read.pull_number target cut (Scoped.Read.zero source) site

theorem scrutinee_successor {change : Map new old} (cut : MixedSubstitution.Code new source change)
    (predecessor : Scoped.Read source) :
    (predecessor.successor.pull target cut).value = (predecessor.pull target cut).successor.value := by
  apply readValue_ext
  intro d site
  exact (Scoped.Read.pull_number target cut predecessor.successor site).trans
    (congrArg Nat.succ (Scoped.Read.pull_number target cut predecessor site).symm)

private theorem emit_arg_congr {context : Presheaf.{0}} {n : Nat} {scope : Telescope context n}
    {M : Small (natural context).family.total} (form : Derivation _ M) (methods : Methods M)
    (a b : Scoped.Read scope) (same : a.value = b.value) :
    (pack (eliminateProof form methods a.proof)).inferredMember = (pack (eliminateProof form methods b.proof)).inferredMember := by
  obtain ⟨left, leftProof⟩ := a
  obtain ⟨right, rightProof⟩ := b
  change left = right at same
  cases same
  rfl

/-- Arbitrary mixed substitution preserves the zero computation with
the original zero proof cut into the rebuilt motive. -/
theorem cut_zero_beta (form : Derivation _ motive) {change : Map new old} (cut : MixedSubstitution.Code new source change)
    (methods : Methods motive) (checked : NativeJudgement true source methods.atZero) :
    (cutElimination (target := target) form cut methods (Scoped.Read.zero source)).inferredMember =
      (zeroReduct (movedMotive form change).tree
        (moveZero (target := target) form cut methods checked)).inferredMember :=
  (elimination_reads (target := target) form cut methods (Scoped.Read.zero source)).trans
    ((emit_arg_congr (movedMotive form change).tree (movedMethods form change methods)
      ((Scoped.Read.zero source).pull target cut) (Scoped.Read.zero target) (scrutinee_zero cut)).trans
        (zeroBeta_exact (movedMotive form change).tree (movedMethods form change methods)
          (moveZero (target := target) form cut methods checked)))

/-- Arbitrary mixed substitution preserves the successor computation.
The reduct uses the rebuilt actual double-declaration step judgment. -/
theorem cut_successor_beta (form : Derivation _ motive) {change : Map new old}
    (cut : MixedSubstitution.Code new source change) (methods : Methods motive) (predecessor : Scoped.Read source)
    (checked : NativeJudgement true (stepScope source motive) methods.atStep) :
    (cutElimination (target := target) form cut methods predecessor.successor).inferredMember =
      (successorReduct (movedMotive form change).tree (movedMethods form change methods) (predecessor.pull target cut).value
        (moveStep (target := target) form cut methods checked)).inferredMember :=
  (elimination_reads (target := target) form cut methods predecessor.successor).trans
    ((emit_arg_congr (movedMotive form change).tree (movedMethods form change methods)
      (predecessor.successor.pull target cut) (predecessor.pull target cut).successor
      (scrutinee_successor cut predecessor)).trans
        (successorBeta_exact (movedMotive form change).tree (movedMethods form change methods)
          (moveStep (target := target) form cut methods checked)))

end Substitution
end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms.DependentNat

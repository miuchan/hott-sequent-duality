import CubicalNativePrincipalObligationLocations

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof.NatNormalization.PartialPrincipalSearch

open FormationCompiler (Derivation)
open NativeJudgement (CompatibleStep innermostCutRoots)
open RecursiveSystemTerms (pack)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionPath)

universe u

private theorem replaced_here {I : Type} [DecidableEq I] {Row : I → Type u}
    (rows : ∀ i, Row i) (i : I) (entry : Row i) : replacePremise rows i entry i = entry := by
  simp [replacePremise]

private theorem replaced_other {I : Type} [DecidableEq I] {Row : I → Type u}
    (rows : ∀ i, Row i) {i j : I} (entry : Row i) (different : j ≠ i) :
    replacePremise rows i entry j = rows j := by
  simp only [replacePremise, dite_eq_right different]

private theorem replace_commutes {I : Type} [DecidableEq I] {Row : I → Type u}
    (rows : ∀ i, Row i) {i j : I} (left : Row i) (right : Row j) (different : i ≠ j) :
    replacePremise (replacePremise rows i left) j right = replacePremise (replacePremise rows j right) i left := by
  funext index
  by_cases atLeft : index = i
  · subst index
    rw [replaced_other _ _ different, replaced_here, replaced_here]
  · by_cases atRight : index = j
    · subst index
      rw [replaced_here, replaced_other _ _ atLeft, replaced_here]
    · simp only [replaced_other _ _ atLeft, replaced_other _ _ atRight]

private theorem located_step {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A}
    {query : Query} {before : NativeJudgement true s a} (whereAt : Location query before)
    {replacement : NativeJudgement true whereAt.scope whereAt.member} (accepted : strategyRoots.moves whereAt.proof replacement) :
    CompatibleStep strategyRoots before (whereAt.frame.rebuild replacement) := by
  have carried := whereAt.frame.carry (CompatibleStep.root accepted)
  rw [whereAt.frame.original] at carried
  exact carried

/-- Two accepted replies to obligations in different native Kan walls commute as literal dependent tables. -/
theorem wall_answers_commute {c : Presheaf.{0}} {n width : Nat} {s : Telescope c n} {query : Query}
    (faces : Fin width → DependentKan.Exterior c) {ambient : DependentPaths.Ambient c} (form : Derivation _ ambient)
    {cap : Section (ambient.reindex (DependentPaths.endpointSite c false))} {sides : DependentKan.Sides faces ambient}
    (base : NativeJudgement true s cap)
    (walls : ∀ i, NativeJudgement true (.dimension (.face s (faces i).face)) (sides i))
    (fits : DependentKan.Valid faces cap sides) {i j : Fin width} (different : i ≠ j)
    (left : Location query (walls i)) (right : Location query (walls j))
    {l : NativeJudgement true left.scope left.member} {r : NativeJudgement true right.scope right.member}
    (answerL : strategyRoots.moves left.proof l) (answerR : strategyRoots.moves right.proof r) :
    let first := NativeJudgement.kan faces form base (replacePremise walls i (left.frame.rebuild l)) fits
    let second := NativeJudgement.kan faces form base (replacePremise walls j (right.frame.rebuild r)) fits
    let both := NativeJudgement.kan faces form base
      (replacePremise (replacePremise walls i (left.frame.rebuild l)) j (right.frame.rebuild r)) fits
    CompatibleStep strategyRoots first both ∧ CompatibleStep strategyRoots second both := by
  let wallsL := replacePremise walls i (left.frame.rebuild l)
  let wallsR := replacePremise walls j (right.frame.rebuild r)
  have acrossR : CompatibleStep strategyRoots (wallsL j) ((replacePremise wallsL j (right.frame.rebuild r)) j) := by
    have unchanged : wallsL j = walls j := replaced_other _ _ (Ne.symm different)
    rw [unchanged, replaced_here]
    exact located_step right answerR
  have acrossL : CompatibleStep strategyRoots (wallsR i) ((replacePremise wallsR i (left.frame.rebuild l)) i) := by
    have unchanged : wallsR i = walls i := replaced_other _ _ different
    rw [unchanged, replaced_here]
    exact located_step left answerL
  refine ⟨.kanWall faces form base fits j acrossR (fun k neq => (replaced_other _ _ neq).symm), ?_⟩
  rw [replace_commutes walls (left.frame.rebuild l) (right.frame.rebuild r) different]
  exact .kanWall faces form base fits i acrossL (fun k neq => (replaced_other _ _ neq).symm)

/-- Replies at the two independent written Path endpoints also commute without changing the native body. -/
theorem endpoint_answers_commute {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {query : Query}
    {family : DependentPaths.Ambient c} {bodyValue : Section family} {ends : DependentPaths.Endpoints family}
    (body : NativeJudgement true s.dimension bodyValue) (fits : DependentPaths.BoundaryMatches bodyValue ends)
    (atEnd : ∀ side, NativeJudgement true s (ends side))
    (left : Location query (atEnd false)) (right : Location query (atEnd true))
    {l : NativeJudgement true left.scope left.member} {r : NativeJudgement true right.scope right.member}
    (answerL : strategyRoots.moves left.proof l) (answerR : strategyRoots.moves right.proof r) :
    let first := NativeJudgement.pathAt (replacePremise atEnd false (left.frame.rebuild l)) body fits
    let second := NativeJudgement.pathAt (replacePremise atEnd true (right.frame.rebuild r)) body fits
    let both := NativeJudgement.pathAt
      (replacePremise (replacePremise atEnd false (left.frame.rebuild l)) true (right.frame.rebuild r)) body fits
    CompatibleStep strategyRoots first both ∧ CompatibleStep strategyRoots second both := by
  let endsL := replacePremise atEnd false (left.frame.rebuild l)
  let endsR := replacePremise atEnd true (right.frame.rebuild r)
  have acrossR : CompatibleStep strategyRoots (endsL true) ((replacePremise endsL true (right.frame.rebuild r)) true) := by
    have unchanged : endsL true = atEnd true := replaced_other _ _ (by decide : true ≠ false)
    rw [unchanged, replaced_here]
    exact located_step right answerR
  have acrossL : CompatibleStep strategyRoots (endsR false) ((replacePremise endsR false (left.frame.rebuild l)) false) := by
    have unchanged : endsR false = atEnd false := replaced_other _ _ (by decide : false ≠ true)
    rw [unchanged, replaced_here]
    exact located_step left answerL
  refine ⟨.pathEndpoint body fits true acrossR (fun k neq => (replaced_other _ _ neq).symm), ?_⟩
  rw [replace_commutes atEnd (left.frame.rebuild l) (right.frame.rebuild r) (by decide : false ≠ true)]
  exact .pathEndpoint body fits false acrossL (fun k neq => (replaced_other _ _ neq).symm)

/-- Keep the exact located head below an added actual mixed cut. The answer acts in the original head telescope. -/
def underCut {c new : Presheaf.{0}} {n k : Nat} {s : Telescope c n} (target : Telescope new k)
    {A : Small c} {a : Section A} {before : NativeJudgement true s a} {change : Map new c}
    (cut : MixedSubstitution.Code new s change) {query : Query} (whereAt : Location query before) :
    Location query (NativeJudgement.substitute (newScope := target) rfl cut before) where
  context := whereAt.context
  count := whereAt.count
  scope := whereAt.scope
  type := whereAt.type
  member := whereAt.member
  proof := whereAt.proof
  eligible := whereAt.eligible
  missing := whereAt.missing
  frame := ⟨fun p => .substitute rfl cut (whereAt.frame.rebuild p),
    congrArg (NativeJudgement.substitute rfl cut) whereAt.frame.original,
    fun step => .underCut cut (whereAt.frame.carry step)⟩

theorem answer_underCut {c new : Presheaf.{0}} {n k : Nat} {s : Telescope c n} (target : Telescope new k)
    {A : Small c} {a : Section A} {before : NativeJudgement true s a} {change : Map new c}
    (cut : MixedSubstitution.Code new s change) {query : Query} (whereAt : Location query before)
    {after : NativeJudgement true whereAt.scope whereAt.member} (answered : strategyRoots.moves whereAt.proof after) :
    Strategy ((pack before).underSubstitution target cut)
      ((pack (whereAt.frame.rebuild after)).underSubstitution target cut) :=
  (underCut target cut whereAt).apply answered

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof.NatNormalization.PartialPrincipalSearch

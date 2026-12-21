import CubicalNativePartialPrincipalNormalization

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof.NatNormalization.PartialPrincipalSearch

open NativeJudgement (CompatibleStep innermostCutRoots)
open RecursiveSystemTerms (pack)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionPath)

universe u

variable {c k : Presheaf.{0}} {n m : Nat} {s : Telescope c n} {t : Telescope k m}
  {A : Small c} {B : Small k} {a : Section A} {b : Section B}

/-- An actual native premise together with the context that rebuilds its original whole proof. -/
structure Frame (inside : NativeJudgement true t b) (outside : NativeJudgement true s a) where
  rebuild : NativeJudgement true t b → NativeJudgement true s a
  original : rebuild inside = outside
  carry : ∀ {roots : NativeJudgement.RootRelation} {first last : NativeJudgement true t b},
    CompatibleStep roots first last → CompatibleStep roots (rebuild first) (rebuild last)

structure Location (query : Query) (outside : NativeJudgement true s a) where
  context : Presheaf.{0}
  count : Nat
  scope : Telescope context count
  type : Small context
  member : Section type
  proof : NativeJudgement true scope member
  eligible : principalHead proof = true
  missing : query proof eligible = none
  frame : Frame proof outside

abbrev Marker :=
  ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A},
    NativeJudgement true s a → Prop

abbrev MarkQuery (mark : Marker) :=
  ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A},
    (proof : NativeJudgement true s a) → Option (PLift (mark proof))

def markedRoots (mark : Marker) : NativeJudgement.RootRelation where
  moves before after := mark before ∧ before = after

/-- A marker does not change the native proof. Its location retains the
    exact typed premise and records how to rebuild the original context. -/
structure Located (mark : Marker) (outside : NativeJudgement true s a) where
  context : Presheaf.{0}
  count : Nat
  scope : Telescope context count
  type : Small context
  member : Section type
  proof : NativeJudgement true scope member
  marked : mark proof
  frame : Frame proof outside

private def Located.lift {mark : Marker} {inside : NativeJudgement true t b}
    {outside : NativeJudgement true s a} (located : Located mark inside) (frame : Frame inside outside) :
    Located mark outside where
  context := located.context
  count := located.count
  scope := located.scope
  type := located.type
  member := located.member
  proof := located.proof
  marked := located.marked
  frame := ⟨fun updated => frame.rebuild (located.frame.rebuild updated),
    (congrArg frame.rebuild located.frame.original).trans frame.original,
    fun step => frame.carry (located.frame.carry step)⟩

private def atMarkedRoot {mark : Marker} (detect : MarkQuery mark) (proof : NativeJudgement true s a) :
    Option (Located mark proof) :=
  (detect proof).map fun found => ⟨c, n, s, A, a, proof, found.down, ⟨id, rfl, fun step => step⟩⟩

private def firstLocation : {width : Nat} → {Candidate : Fin width → Type u} →
    ((i : Fin width) → Option (Candidate i)) → Option (Sigma Candidate)
  | 0, _, _ => none
  | _ + 1, _, find => ((find 0).map fun item => ⟨0, item⟩).orElse fun _ =>
    (firstLocation fun i => find i.succ).map fun next => ⟨next.1.succ, next.2⟩

private theorem replace_here {I : Type} [DecidableEq I] {Field : I → Type u}
    (fields : (i : I) → Field i) (index : I) (entry : Field index) :
    replacePremise fields index entry index = entry := by
  unfold replacePremise
  rw [dite_eq_left rfl]

private theorem replace_original {I : Type} [DecidableEq I] {Field : I → Type u}
    (fields : (i : I) → Field i) (index : I) : replacePremise fields index (fields index) = fields := by
  funext i
  by_cases equal : i = index
  · subst i
    exact replace_here fields index (fields index)
  · simp only [replacePremise, dite_eq_right equal]

/-- Walk each actual native premise, including the endpoints and the ordered walls. -/
def locateMarked {mark : Marker} (detect : MarkQuery mark) :
    {c : Presheaf.{0}} → {n : Nat} → {s : Telescope c n} → {A : Small c} → {a : Section A} →
      (proof : NativeJudgement true s a) → Option (Located mark proof)
  | _, _, _, _, _, proof => (atMarkedRoot detect proof).orElse fun _ =>
    match proof with
    | .supplied _ _ | .variable _ _ => none
    | .substitute rfl substitution child => (locateMarked detect child).map fun hit =>
      hit.lift ⟨.substitute rfl substitution, rfl, .underCut substitution⟩
    | .lambda form body => (locateMarked detect body).map fun hit => hit.lift ⟨.lambda form, rfl, .lambda form⟩
    | .apply form fn arg =>
      ((locateMarked detect fn).map fun hit => hit.lift ⟨fun child => .apply form child arg, rfl, .applyFn form arg⟩).orElse fun _ =>
        (locateMarked detect arg).map fun hit => hit.lift ⟨.apply form fn, rfl, .applyArg form fn⟩
    | .pair form lhs rhs =>
      ((locateMarked detect lhs).map fun hit => hit.lift ⟨fun child => .pair form child rhs, rfl, .pairLeft form rhs⟩).orElse fun _ =>
        (locateMarked detect rhs).map fun hit => hit.lift ⟨.pair form lhs, rfl, .pairRight form lhs⟩
    | .first form child => (locateMarked detect child).map fun hit => hit.lift ⟨.first form, rfl, .first form⟩
    | .second form child => (locateMarked detect child).map fun hit => hit.lift ⟨.second form, rfl, .second form⟩
    | .convert form iso child => (locateMarked detect child).map fun hit => hit.lift ⟨.convert form iso, rfl, .convert form iso⟩
    | .path body => (locateMarked detect body).map fun hit => hit.lift ⟨.path, rfl, .path⟩
    | .pathAt ends body fit =>
      ((locateMarked detect body).map fun hit => hit.lift ⟨fun child => .pathAt ends child fit, rfl, .pathBody ends fit⟩).orElse fun _ =>
        (firstLocation (fun i : Fin 2 => locateMarked detect (ends (i.val != 0)))).map fun ⟨i, hit⟩ =>
          let side := i.val != 0
          hit.lift ⟨fun child => .pathAt (replacePremise ends side child) body fit,
            congrArg (fun boundaries => NativeJudgement.pathAt boundaries body fit) (replace_original ends side), fun step =>
              .pathEndpoint body fit side (by simpa only [replace_here] using step) (by
                intro j unchanged
                simp only [replacePremise, dite_eq_right unchanged])⟩
    | .pathApply form line child point => (locateMarked detect child).map fun hit =>
      hit.lift ⟨fun proof => .pathApply form line proof point, rfl, .pathApply form line point⟩
    | .kan (arity := width) faces form cap walls fit =>
      ((locateMarked detect cap).map fun hit => hit.lift ⟨fun child => .kan faces form child walls fit, rfl, .kanCap faces form walls fit⟩).orElse fun _ =>
        (firstLocation (fun i : Fin width => locateMarked detect (walls i))).map fun ⟨i, hit⟩ =>
          hit.lift ⟨fun child => .kan faces form cap (replacePremise walls i child) fit,
            congrArg (fun sides => NativeJudgement.kan faces form cap sides fit) (replace_original walls i), fun step =>
              .kanWall faces form cap fit i (by simpa only [replace_here] using step) (by
                intro j unchanged
                simp only [replacePremise, dite_eq_right unchanged])⟩
    | .glue formed base part fit =>
      ((locateMarked detect base).map fun hit => hit.lift ⟨fun child => .glue formed child part fit, rfl, .glueBase formed part fit⟩).orElse fun _ =>
        (locateMarked detect part).map fun hit => hit.lift ⟨fun child => .glue formed base child fit, rfl, .gluePart formed base fit⟩
    | .unglue formed child => (locateMarked detect child).map fun hit => hit.lift ⟨.unglue formed, rfl, .unglue formed⟩
    | .russell meaning codeProof value =>
      ((locateMarked detect codeProof).map fun hit => hit.lift ⟨fun child => .russell meaning child value, rfl, .russellCode meaning value⟩).orElse fun _ =>
        (locateMarked detect value).map fun hit => hit.lift ⟨.russell meaning codeProof, rfl, .russellValue meaning codeProof⟩
termination_by structural _ _ _ _ _ proof => proof

private theorem present_orElse {X : Type u} (first : Option X) (next : Unit → Option X) :
    (first.orElse next).isSome = (first.isSome || (next ()).isSome) := by
  cases first <;> rfl

private theorem firstLocation_complete {width : Nat} {Candidate : Fin width → Type u}
    (find : (i : Fin width) → Option (Candidate i)) (i : Fin width) (present : (find i).isSome = true) :
    (firstLocation find).isSome = true := by
  induction width with
  | zero => exact i.elim0
  | succ remaining ih =>
    cases i using Fin.cases
    · simp [firstLocation, present]
    · rename_i prior
      have found := ih (fun j : Fin remaining => find j.succ) prior present
      simp [firstLocation, found]

theorem locateMarked_complete {mark : Marker} (detect : MarkQuery mark)
    (complete : ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A}
      (proof : NativeJudgement true s a), mark proof → (detect proof).isSome = true)
    {before after : NativeJudgement true s a} (position : CompatibleStep (markedRoots mark) before after) :
    (locateMarked detect before).isSome = true := by
  induction position with
  | root edge =>
    rw [locateMarked.eq_def, present_orElse]
    simp only [atMarkedRoot, Option.isSome_map, complete _ edge.1, Bool.true_or]
  | underCut cut _ child => simp [locateMarked, child]
  | lambda form _ child => simp [locateMarked, child]
  | applyFn form arg _ child => simp [locateMarked, child]
  | applyArg form fn _ child => simp [locateMarked, child]
  | pairLeft form right _ child => simp [locateMarked, child]
  | pairRight form left _ child => simp [locateMarked, child]
  | first form _ child => simp [locateMarked, child]
  | second form _ child => simp [locateMarked, child]
  | convert form iso _ child => simp [locateMarked, child]
  | path _ child => simp [locateMarked, child]
  | pathBody ends fit _ child => simp [locateMarked, child]
  | @pathEndpoint c n s family member ends body fit original _ side _ _ child =>
    have found : (firstLocation (fun i : Fin 2 => locateMarked detect (original (i.val != 0)))).isSome = true := by
      cases side
      · exact firstLocation_complete (fun i : Fin 2 => locateMarked detect (original (i.val != 0))) 0 child
      · exact firstLocation_complete (fun i : Fin 2 => locateMarked detect (original (i.val != 0))) 1 child
    simp [locateMarked, found]
  | pathApply form line point _ child => simp [locateMarked, child]
  | kanCap faces form walls fit _ child => simp [locateMarked, child]
  | @kanWall c n s width faces ambient form cap sides base fit original _ row _ _ child =>
    have found := firstLocation_complete (fun i : Fin width => locateMarked detect (original i)) row child
    simp [locateMarked, found]
  | glueBase form part fit _ child => simp [locateMarked, child]
  | gluePart form base fit _ child => simp [locateMarked, child]
  | unglue form _ child => simp [locateMarked, child]
  | russellCode meaning value _ child => simp [locateMarked, child]
  | russellValue meaning name _ child => simp [locateMarked, child]

theorem Located.applyRoot {mark : Marker} {roots : NativeJudgement.RootRelation}
    {before : NativeJudgement true s a} (location : Located mark before)
    {after : NativeJudgement true location.scope location.member} (edge : roots.moves location.proof after) :
    CompatibleStep roots before (location.frame.rebuild after) := by
  have carried := location.frame.carry (CompatibleStep.root (roots := roots) edge)
  rw [location.frame.original] at carried
  exact carried

private abbrev unresolved (query : Query) : Marker :=
  fun proof => inspectHead query proof = none

private def detectUnresolved (query : Query) : MarkQuery (unresolved query) := fun proof =>
  match inspected : inspectHead query proof with
  | none => some ⟨inspected⟩
  | some _ => none

private def Location.ofLocated {query : Query} {before : NativeJudgement true s a}
    (located : Located (unresolved query) before) : Location query before := by
  have eligible : principalHead located.proof = true := by
    have missing := located.marked
    unfold unresolved inspectHead at missing
    split at missing
    · assumption
    · contradiction
  have missing := located.marked
  change inspectHead query located.proof = none at missing
  rw [inspectHead, dite_eq_left eligible] at missing
  exact ⟨located.context, located.count, located.scope, located.type, located.member, located.proof, eligible, missing,
    located.frame⟩

def locate (query : Query) :
    {c : Presheaf.{0}} → {n : Nat} → {s : Telescope c n} → {A : Small c} → {a : Section A} →
      (proof : NativeJudgement true s a) → Option (Location query proof) :=
  fun proof => (locateMarked (detectUnresolved query) proof).map Location.ofLocated

theorem locate_complete {query : Query} {before after : NativeJudgement true s a}
    (position : CompatibleStep (pendingRoots query) before after) : (locate query before).isSome = true := by
  rw [locate, Option.isSome_map]
  apply locateMarked_complete (detectUnresolved query) _ position
  intro _ _ _ _ _ proof missing
  change inspectHead query proof = none at missing
  unfold detectUnresolved
  split
  · rfl
  · rename_i answer found
    have impossible := missing.symm.trans found
    cases impossible

/-- Inserting an answer at the located head rebuilds a genuine strategy step in the original whole proof. -/
theorem Location.apply {query : Query} {before : NativeJudgement true s a} (whereAt : Location query before)
    {replacement : NativeJudgement true whereAt.scope whereAt.member} (step : strategyRoots.moves whereAt.proof replacement) :
    Strategy (pack before) (pack (whereAt.frame.rebuild replacement)) := by
  have situated := whereAt.frame.carry (CompatibleStep.root (roots := innermostCutRoots.union strategyRoots) (Or.inr step))
  rw [whereAt.frame.original] at situated
  exact contextualComputation_iff_compatible.mpr (.atProof situated)

def Run.obligation {query : Query} {first : NativeCutProof s} (result : Run query first) :
    Option (Location query result.last.proof) :=
  match result.stop with
  | .normal _ => none
  | .pending _ _ => locate query result.last.proof

theorem Run.obligation_pending {query : Query} {first : NativeCutProof s} (result : Run query first)
    {candidate : NativeJudgement true s result.last.member}
    (missing : CompatibleStep (pendingRoots query) result.last.proof candidate)
    (pending : result.stop = .pending candidate missing) :
    result.obligation.isSome = true := by
  unfold Run.obligation
  rw [pending]
  exact locate_complete missing

/-- Supply a typed positive answer at the exact outstanding principal occurrence and resume the same source trace. -/
def Run.reply {query : Query} {first : NativeCutProof s} (previous : Run query first)
    (location : Location query previous.last.proof)
    {replacement : NativeJudgement true location.scope location.member}
    (accepted : strategyRoots.moves location.proof replacement) : Run query first :=
  let next := pack (location.frame.rebuild replacement)
  have step : Strategy previous.last next := location.apply accepted
  let later := run query next
  ⟨later.last, previous.trace.trans (.more step later.trace), later.stop,
    later.reads.trans ((natBoundary_trace_reads (.single (strategy_includes step))).symm.trans previous.reads)⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.NativeCutProof.NatNormalization.PartialPrincipalSearch

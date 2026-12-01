import CubicalLexicalDirectNativeTrace

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.NativeJudgement

open FormationCompiler (Derivation)
open MixedSubstitution (Code)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionJoin ReductionPath)
open LexicalRussell.Direct.CutSource (wallWeight)

/-- Normalize a cut's operand before applying its actual mixed
substitution. Unrelated proof constructors are retained. -/
def normalizeCuts :
    {c : Presheaf.{0}} → {n : Nat} → {s : Telescope c n} → {A : Small c} → {a : Section A} →
    NativeJudgement mode s a → NativeJudgement false s a
  | _, _, _, _, _, .supplied form member => .supplied form member
  | _, _, _, _, _, .variable scope index => .variable scope index
  | _, _, _, _, _, .lambda form body => .lambda form body.normalizeCuts
  | _, _, _, _, _, .apply form fn arg => .apply form fn.normalizeCuts arg.normalizeCuts
  | _, _, _, _, _, .pair form left right => .pair form left.normalizeCuts right.normalizeCuts
  | _, _, _, _, _, .first form arg => .first form arg.normalizeCuts
  | _, _, _, _, _, .second form arg => .second form arg.normalizeCuts
  | _, _, scope, _, _, .substitute (change := change) _ _ child =>
    child.normalizeCuts.eliminateAlong scope change
  | _, _, _, _, _, .convert form iso child => .convert form iso child.normalizeCuts
  | _, _, _, _, _, .path body => .path body.normalizeCuts
  | _, _, _, _, _, .pathAt ends body fit => .pathAt (fun side => (ends side).normalizeCuts) body.normalizeCuts fit
  | _, _, _, _, _, .pathApply form line part position => .pathApply form line part.normalizeCuts position
  | _, _, _, _, _, .kan faces form cap walls fit => .kan faces form cap.normalizeCuts (fun i => (walls i).normalizeCuts) fit
  | _, _, _, _, _, .glue formed base part fit => .glue formed base.normalizeCuts part.normalizeCuts fit
  | _, _, _, _, _, .unglue formed part => .unglue formed part.normalizeCuts
  | _, _, _, _, _, .russell meaning code value => .russell meaning code.normalizeCuts value.normalizeCuts

section Normalize

variable {c : Presheaf.{0}} {s : Telescope c n} {A : Small c} {a : Section A}

theorem normalizeCuts_formation (proof : NativeJudgement mode s a) :
    proof.normalizeCuts.formation = proof.formation := by
  induction proof <;> simp_all only [normalizeCuts, formation, eliminateAlong_formation]

theorem normalizeCuts_tree (proof : NativeJudgement mode s a) :
    proof.normalizeCuts.tree = proof.tree := by
  induction proof <;> simp_all only [normalizeCuts, tree, eliminateAlong_tree]

private theorem normalizeCuts_allowCuts_aux (proof : NativeJudgement mode s a) :
    ∀ noCuts : mode = false, ((noCuts ▸ proof : NativeJudgement false s a).allowCuts).normalizeCuts =
      noCuts ▸ proof := by
  induction proof <;> intro noCuts <;> try subst mode
  all_goals try contradiction
  all_goals simp_all only [allowCuts, normalizeCuts]

theorem normalizeCuts_allowCuts (proof : NativeJudgement false s a) :
    proof.allowCuts.normalizeCuts = proof := normalizeCuts_allowCuts_aux proof rfl

end Normalize

/-- Contract an innermost explicit cut at any native proof position.
Every step leaves the actual type, section and telescope indices fixed. -/
inductive InnermostCut : {c : Presheaf.{0}} → {n : Nat} → {s : Telescope c n} →
    {A : Small c} → {a : Section A} → NativeJudgement true s a → NativeJudgement true s a → Prop where
  | contract {old new : Presheaf.{0}} {source : Telescope old m} {target : Telescope new n}
      {A : Small old} {a : Section A} {change : Map new old}
      (sub : Code new source change) (body : NativeJudgement false source a) :
      InnermostCut (s := target) (.substitute rfl sub body.allowCuts)
        (body.eliminateAlong target change).allowCuts
  | underCut {old new : Presheaf.{0}} {source : Telescope old m} {target : Telescope new n}
      {A : Small old} {a : Section A} {change : Map new old}
      (sub : Code new source change) {left right : NativeJudgement true source a} :
      InnermostCut left right →
      InnermostCut (s := target) (.substitute rfl sub left) (.substitute rfl sub right)
  | lambda {c : Presheaf.{0}} {s : Telescope c n} {D : Small c} {E : Small D.family.total}
      {body : Section E} (form : Derivation c D) {left right : NativeJudgement true (.term s D) body} :
      InnermostCut left right → InnermostCut (.lambda form left) (.lambda form right)
  | applyFn {c : Presheaf.{0}} {s : Telescope c n} {D : Small c} {E : Small D.family.total}
      {fn : Section (D.pi E)} {arg : Section D} (form : Derivation D.family.total E)
      (argument : NativeJudgement true s arg) {left right : NativeJudgement true s fn} :
      InnermostCut left right → InnermostCut (.apply form left argument) (.apply form right argument)
  | applyArg {c : Presheaf.{0}} {s : Telescope c n} {D : Small c} {E : Small D.family.total}
      {fn : Section (D.pi E)} {arg : Section D} (form : Derivation D.family.total E)
      (function : NativeJudgement true s fn) {left right : NativeJudgement true s arg} :
      InnermostCut left right → InnermostCut (.apply form function left) (.apply form function right)
  | pairLeft {c : Presheaf.{0}} {s : Telescope c n} {D : Small c} {E : Small D.family.total}
      {one : Section D} {two : Section (E.reindex one.member)} (form : Derivation D.family.total E)
      (tail : NativeJudgement true s two) {left right : NativeJudgement true s one} :
      InnermostCut left right → InnermostCut (.pair form left tail) (.pair form right tail)
  | pairRight {c : Presheaf.{0}} {s : Telescope c n} {D : Small c} {E : Small D.family.total}
      {one : Section D} {two : Section (E.reindex one.member)} (form : Derivation D.family.total E)
      (head : NativeJudgement true s one) {left right : NativeJudgement true s two} :
      InnermostCut left right → InnermostCut (.pair form head left) (.pair form head right)
  | first {c : Presheaf.{0}} {s : Telescope c n} {D : Small c} {E : Small D.family.total}
      {pair : Section (D.sigma E)} (form : Derivation c D) {left right : NativeJudgement true s pair} :
      InnermostCut left right → InnermostCut (.first form left) (.first form right)
  | second {c : Presheaf.{0}} {s : Telescope c n} {D : Small c} {E : Small D.family.total}
      {pair : Section (D.sigma E)} (form : Derivation D.family.total E) {left right : NativeJudgement true s pair} :
      InnermostCut left right → InnermostCut (.second form left) (.second form right)
  | convert {c : Presheaf.{0}} {s : Telescope c n} {D E : Small c} {a : Section D}
      (form : Derivation c E) (iso : FibrantIso D E) {left right : NativeJudgement true s a} :
      InnermostCut left right → InnermostCut (.convert form iso left) (.convert form iso right)
  | path {c : Presheaf.{0}} {s : Telescope c n} {family : DependentPaths.Ambient c} {a : Section family}
      {left right : NativeJudgement true s.dimension a} :
      InnermostCut left right → InnermostCut (.path left) (.path right)
  | pathBody {c : Presheaf.{0}} {s : Telescope c n} {family : DependentPaths.Ambient c} {a : Section family}
      {ends : DependentPaths.Endpoints family} (boundary : ∀ side, NativeJudgement true s (ends side))
      (fit : DependentPaths.BoundaryMatches a ends) {left right : NativeJudgement true s.dimension a} :
      InnermostCut left right → InnermostCut (.pathAt boundary left fit) (.pathAt boundary right fit)
  | pathEndpoint {c : Presheaf.{0}} {s : Telescope c n} {family : DependentPaths.Ambient c} {a : Section family}
      {ends : DependentPaths.Endpoints family} (body : NativeJudgement true s.dimension a)
      (fit : DependentPaths.BoundaryMatches a ends) {before after : ∀ side, NativeJudgement true s (ends side)}
      (side : Bool) (step : InnermostCut (before side) (after side))
      (others : ∀ j, j ≠ side → before j = after j) :
      InnermostCut (.pathAt before body fit) (.pathAt after body fit)
  | pathApply {c lineContext : Presheaf.{0}} {s : Telescope c n} {family : Small lineContext}
      (form : Derivation lineContext family) (line : PathLine c family.family.projection)
      {value : Section (line.fibrant family.kan)} (position : Map c DependentPaths.Interval)
      {left right : NativeJudgement true s value} :
      InnermostCut left right → InnermostCut (.pathApply form line left position) (.pathApply form line right position)
  | kanCap {c : Presheaf.{0}} {s : Telescope c n} {arity : Nat}
      (faces : Fin arity → DependentKan.Exterior c) {ambient : DependentPaths.Ambient c}
      (form : Derivation _ ambient) {cap : Section (ambient.reindex (DependentPaths.endpointSite c false))}
      {sides : DependentKan.Sides faces ambient}
      (walls : ∀ i, NativeJudgement true (.dimension (.face s (faces i).face)) (sides i))
      (fit : DependentKan.Valid faces cap sides) {left right : NativeJudgement true s cap} :
      InnermostCut left right → InnermostCut (.kan faces form left walls fit) (.kan faces form right walls fit)
  | kanWall {c : Presheaf.{0}} {s : Telescope c n} {arity : Nat}
      (faces : Fin arity → DependentKan.Exterior c) {ambient : DependentPaths.Ambient c}
      (form : Derivation _ ambient) {cap : Section (ambient.reindex (DependentPaths.endpointSite c false))}
      {sides : DependentKan.Sides faces ambient} (base : NativeJudgement true s cap)
      (fit : DependentKan.Valid faces cap sides)
      {before after : ∀ i, NativeJudgement true (.dimension (.face s (faces i).face)) (sides i)}
      (row : Fin arity) (step : InnermostCut (before row) (after row))
      (others : ∀ i, i ≠ row → before i = after i) :
      InnermostCut (.kan faces form base before fit) (.kan faces form base after fit)
  | glueBase {c : Presheaf.{0}} {s : Telescope c n} (formed : DependentGlue.Formation c)
      {base : Section formed.input.base} {part : Section formed.input.part}
      (side : NativeJudgement true (.face s formed.input.face) part)
      (fit : DependentGlue.Compatible formed.input base part) {left right : NativeJudgement true s base} :
      InnermostCut left right → InnermostCut (.glue formed left side fit) (.glue formed right side fit)
  | gluePart {c : Presheaf.{0}} {s : Telescope c n} (formed : DependentGlue.Formation c)
      {base : Section formed.input.base} {part : Section formed.input.part}
      (head : NativeJudgement true s base) (fit : DependentGlue.Compatible formed.input base part)
      {left right : NativeJudgement true (.face s formed.input.face) part} :
      InnermostCut left right → InnermostCut (.glue formed head left fit) (.glue formed head right fit)
  | unglue {c : Presheaf.{0}} {s : Telescope c n} (formed : DependentGlue.Formation c) {a : Section formed.type}
      {left right : NativeJudgement true s a} :
      InnermostCut left right → InnermostCut (.unglue formed left) (.unglue formed right)
  | russellCode {c : Presheaf.{0}} {s : Telescope c n} {carrier : Small c}
      (meaning : Map carrier.family.total russellUniverse.{0}) {code : Section carrier}
      {value : Section (DependentRussell.selected code meaning)} (body : NativeJudgement true s value)
      {left right : NativeJudgement true s code} :
      InnermostCut left right → InnermostCut (.russell meaning left body) (.russell meaning right body)
  | russellValue {c : Presheaf.{0}} {s : Telescope c n} {carrier : Small c}
      (meaning : Map carrier.family.total russellUniverse.{0}) {code : Section carrier}
      (head : NativeJudgement true s code) {value : Section (DependentRussell.selected code meaning)}
      {left right : NativeJudgement true s value} :
      InnermostCut left right → InnermostCut (.russell meaning head left) (.russell meaning head right)

variable {c : Presheaf.{0}} {s : Telescope c n} {A : Small c} {a : Section A}

private theorem wallWeight_removes_one {arity : Nat} {before after : Fin arity → Nat}
    (row : Fin arity) (single : after row + 1 = before row)
    (others : ∀ i, i ≠ row → before i = after i) :
    wallWeight after + 1 = wallWeight before := by
  induction arity with
  | zero => exact row.elim0
  | succ arity ih =>
    cases row using Fin.cases with
    | zero =>
      have rest : (fun i : Fin arity => before i.succ) = fun i => after i.succ :=
        funext (fun i => others i.succ (Fin.succ_ne_zero i))
      simp only [wallWeight, rest]
      omega
    | succ row =>
      have head := others 0 (Ne.symm (Fin.succ_ne_zero row))
      have rest := ih (before := fun i => before i.succ) (after := fun i => after i.succ) row single
        (fun i different => others i.succ (fun same => different (Fin.succ_inj.mp same)))
      simp only [wallWeight, head]
      omega

theorem InnermostCut.removes_one {first next : NativeJudgement true s a} (step : InnermostCut first next) :
    next.explicitCuts + 1 = first.explicitCuts := by
  induction step with
  | contract sub body => simp [explicitCuts, allowCuts_count]
  | pathEndpoint body fit side edge others ih =>
    cases side
    · have same := congrArg explicitCuts (others true (by decide))
      simp only [explicitCuts] at *
      omega
    · have same := congrArg explicitCuts (others false (by decide))
      simp only [explicitCuts] at *
      omega
  | kanWall faces form cap fit row edge others ih =>
    have erased := wallWeight_removes_one row ih (fun i different => congrArg explicitCuts (others i different))
    simp only [explicitCuts]
    omega
  | _ => simp only [explicitCuts] <;> omega

theorem InnermostCut.decreases {first next : NativeJudgement true s a} (step : InnermostCut first next) :
    next.explicitCuts < first.explicitCuts := by
  have exactCount := step.removes_one
  omega

theorem InnermostCut.stronglyNormalizing :
    WellFounded (fun next first : NativeJudgement true s a => InnermostCut first next) :=
  Subrelation.wf (fun move => move.decreases) (measure explicitCuts).wf

theorem InnermostCut.normalize_eq {first next : NativeJudgement true s a} (step : InnermostCut first next) :
    first.normalizeCuts = next.normalizeCuts := by
  induction step
  case contract sub body => simp only [normalizeCuts, normalizeCuts_allowCuts]
  case pathEndpoint body fit before after side edge others ih =>
    have same : (fun j => (before j).normalizeCuts) = fun j => (after j).normalizeCuts := by
      funext j
      by_cases focused : j = side
      · subst j
        exact ih
      · rw [others j focused]
    simp only [normalizeCuts, same]
  case kanWall faces ambient form capMember sides cap fit before after row edge others ih =>
    have same : (fun i => (before i).normalizeCuts) = fun i => (after i).normalizeCuts := by
      funext i
      by_cases focused : i = row
      · subst i
        exact ih
      · rw [others i focused]
    simp only [normalizeCuts, same]
  all_goals simp_all only [normalizeCuts]

private def replacePremise {index : Type u} [DecidableEq index] {Premise : index → Type v}
    (table : ∀ i, Premise i) (chosen : index) (value : Premise chosen) (i : index) : Premise i :=
  if focused : chosen = i then focused ▸ value else table i

private theorem replacePremise_self {index : Type u} [DecidableEq index] {Premise : index → Type v}
    (table : ∀ i, Premise i) (chosen : index) (value : Premise chosen) :
    replacePremise table chosen value chosen = value := by simp [replacePremise]

private theorem replacePremise_other {index : Type u} [DecidableEq index] {Premise : index → Type v}
    (table : ∀ i, Premise i) (chosen : index) (value : Premise chosen) {other : index}
    (unaffected : other ≠ chosen) :
    table other = replacePremise table chosen value other := by simp [replacePremise, Ne.symm unaffected]

/-- Every irreducible derivation is the literal cut-free normal
derivation, even inside the actual ordered table of Kan walls. -/
theorem InnermostCut.eq_normal_of_terminal (proof : NativeJudgement true s a)
    (terminal : ∀ next, ¬ InnermostCut proof next) :
    proof = proof.normalizeCuts.allowCuts := by
  induction proof with
  | supplied => rfl
  | «variable» => rfl
  | @substitute _ _ _ _ _ destination _ _ _ enabled sub child ih =>
    have closed := ih (fun _ move => terminal _ (.underCut sub move))
    have contracts := InnermostCut.contract (target := destination) sub child.normalizeCuts
    rw [← closed] at contracts
    exact (terminal _ contracts).elim
  | lambda form body ih =>
    simp only [normalizeCuts, allowCuts]
    rw [← ih (fun _ move => terminal _ (.lambda form move))]
  | apply form fn arg left right =>
    simp only [normalizeCuts, allowCuts]
    rw [← left (fun _ move => terminal _ (.applyFn form arg move)),
      ← right (fun _ move => terminal _ (.applyArg form fn move))]
  | pair form lhs rhs left right =>
    simp only [normalizeCuts, allowCuts]
    rw [← left (fun _ move => terminal _ (.pairLeft form rhs move)),
      ← right (fun _ move => terminal _ (.pairRight form lhs move))]
  | first form body ih =>
    simp only [normalizeCuts, allowCuts]
    rw [← ih (fun _ move => terminal _ (.first form move))]
  | second form body ih =>
    simp only [normalizeCuts, allowCuts]
    rw [← ih (fun _ move => terminal _ (.second form move))]
  | convert form iso body ih =>
    simp only [normalizeCuts, allowCuts]
    rw [← ih (fun _ move => terminal _ (.convert form iso move))]
  | path body ih =>
    simp only [normalizeCuts, allowCuts]
    rw [← ih (fun _ move => terminal _ (.path move))]
  | pathAt boundary body fit ends child =>
    have bodyFixed := child (fun _ move => terminal _ (.pathBody boundary fit move))
    have endsFixed : boundary = fun side => (boundary side).normalizeCuts.allowCuts := by
      funext side
      have noChange : ∀ next, ¬ InnermostCut (boundary side) next := by
        intro next move
        let changed := replacePremise boundary side next
        have selected : InnermostCut (boundary side) (changed side) := by
          simpa only [changed, replacePremise_self] using move
        exact terminal _ (.pathEndpoint body fit side selected (fun _ different => replacePremise_other boundary side next different))
      exact ends side noChange
    simp only [normalizeCuts, allowCuts]
    rw [← bodyFixed, ← endsFixed]
  | pathApply form line part position ih =>
    simp only [normalizeCuts, allowCuts]
    rw [← ih (fun _ move => terminal _ (.pathApply form line position move))]
  | kan faces form cap walls fit base children =>
    have capFixed := base (fun _ move => terminal _ (.kanCap faces form walls fit move))
    have wallsFixed : walls = fun i => (walls i).normalizeCuts.allowCuts := by
      funext row
      apply children
      intro next move
      let changed := replacePremise walls row next
      have selected : InnermostCut (walls row) (changed row) := by
        simpa only [changed, replacePremise_self] using move
      exact terminal _ (.kanWall faces form cap fit row selected (fun _ different => replacePremise_other walls row next different))
    simp only [normalizeCuts, allowCuts]
    rw [← capFixed, ← wallsFixed]
  | glue formed base side fit left right =>
    simp only [normalizeCuts, allowCuts]
    rw [← left (fun _ move => terminal _ (.glueBase formed side fit move)),
      ← right (fun _ move => terminal _ (.gluePart formed base fit move))]
  | unglue formed part ih =>
    simp only [normalizeCuts, allowCuts]
    rw [← ih (fun _ move => terminal _ (.unglue formed move))]
  | russell meaning code value codeIH valueIH =>
    simp only [normalizeCuts, allowCuts]
    rw [← codeIH (fun _ move => terminal _ (.russellCode meaning value move)),
      ← valueIH (fun _ move => terminal _ (.russellValue meaning code move))]

theorem InnermostCut.terminal_iff (proof : NativeJudgement true s a) :
    (∀ next, ¬ InnermostCut proof next) ↔ proof.explicitCuts = 0 := by
  constructor
  · intro done
    have fixed := eq_normal_of_terminal proof done
    exact (congrArg explicitCuts fixed).trans (allowCuts_count _)
  · intro empty next step
    have smaller := step.decreases
    rw [empty] at smaller
    omega

theorem InnermostCut.path_normalize_eq {first next : NativeJudgement true s a}
    (path : ReductionPath InnermostCut first next) : first.normalizeCuts = next.normalizeCuts := by
  induction path with
  | refl => rfl
  | more edge _ remains => exact edge.normalize_eq.trans remains

theorem InnermostCut.reaches_normal (proof : NativeJudgement true s a) :
    ReductionPath InnermostCut proof proof.normalizeCuts.allowCuts := by
  classical
  have reaches (start : NativeJudgement true s a) :
      ∃ reached, ReductionPath InnermostCut start reached ∧ ∀ next, ¬ InnermostCut reached next := by
    apply stronglyNormalizing.induction start
    intro current smaller
    by_cases step : ∃ next, InnermostCut current next
    · obtain ⟨next, move⟩ := step
      obtain ⟨reached, path, terminal⟩ := smaller next move
      exact ⟨reached, .more move path, terminal⟩
    · exact ⟨current, .refl _, fun next move => step ⟨next, move⟩⟩
  obtain ⟨reached, path, terminal⟩ := reaches proof
  have normal := eq_normal_of_terminal reached terminal
  have agrees := congrArg allowCuts (path_normalize_eq path)
  exact (agrees.trans normal.symm).symm ▸ path

/-- The two schedules reduce to the very same indexed derivation.
This includes forks with nested cuts and cuts in distinct Kan walls. -/
theorem InnermostCut.confluent {source first next : NativeJudgement true s a}
    (left : ReductionPath InnermostCut source first) (right : ReductionPath InnermostCut source next) :
    ReductionJoin InnermostCut first next := by
  have same := congrArg allowCuts ((path_normalize_eq left).symm.trans (path_normalize_eq right))
  exact ⟨first.normalizeCuts.allowCuts, reaches_normal first, same.symm ▸ reaches_normal next⟩

theorem InnermostCut.join_iff_normalize_eq {first next : NativeJudgement true s a} :
    ReductionJoin InnermostCut first next ↔ first.normalizeCuts = next.normalizeCuts := by
  constructor
  · rintro ⟨_, left, right⟩
    exact (path_normalize_eq left).trans (path_normalize_eq right).symm
  · intro same
    exact ⟨first.normalizeCuts.allowCuts, reaches_normal first,
      (congrArg allowCuts same).symm ▸ reaches_normal next⟩

theorem InnermostCut.formation_eq {first next : NativeJudgement true s a} (step : InnermostCut first next) :
    first.formation = next.formation :=
  (normalizeCuts_formation first).symm.trans
    ((congrArg formation step.normalize_eq).trans (normalizeCuts_formation next))

theorem InnermostCut.tree_eq {first next : NativeJudgement true s a} (step : InnermostCut first next) :
    first.tree = next.tree :=
  (normalizeCuts_tree first).symm.trans
    ((congrArg tree step.normalize_eq).trans (normalizeCuts_tree next))

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.NativeJudgement

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open SimpleFunctions (ReductionPath)
open NativeJudgement (InnermostCut)

/-- An accepted written source reaches its cut-free compiled
derivation through actual native contractions. Its formation and
rule tree are exactly those read by the original compiler. -/
theorem Derives.directed_native_cutReadback {host : Host} {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {input : CutSource scope decls} {reading : SurfaceReading scope}
    (accepted : Derives host input reading) :
    ∃ (trace : NativeTrace.OfReading reading input.explicitCuts) (normal : ParameterDecorated scope reading.member),
      ReductionPath InnermostCut trace.proof normal.read.allowCuts ∧
      (∀ candidate, ¬ InnermostCut normal.read.allowCuts candidate) ∧
      normal.inferredMember = reading.inferredMember ∧ normal.ruleTree = reading.term.ruleTree := by
  obtain ⟨trace⟩ := accepted.nativeTrace
  let native := trace.proof.normalizeCuts
  let normal := native.quoteDecorated
  refine ⟨trace, normal, ?_, ?_, ?_, ?_⟩
  · exact native.quoteDecorated_read.symm ▸ InnermostCut.reaches_normal trace.proof
  · exact (InnermostCut.terminal_iff normal.read.allowCuts).mpr (NativeJudgement.allowCuts_count _)
  · exact native.quoteDecorated_member.trans
      (congrArg (InferredMember.mk _ reading.member) (trace.proof.normalizeCuts_formation.trans trace.formation))
  · exact native.quoteDecorated_tree.trans (trace.proof.normalizeCuts_tree.trans trace.tree)

theorem compile_via_directed_native_cut_elimination
    {host : Host} {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {input : CutSource scope decls} {compiled : ParameterSurface scope}
    (accepted : compile host input = some compiled) :
    ∃ (reading : SurfaceReading scope) (trace : NativeTrace.OfReading reading input.explicitCuts)
      (normal : ParameterDecorated scope reading.member),
      eliminate host input = some reading ∧
      ReductionPath InnermostCut trace.proof normal.read.allowCuts ∧
      (∀ candidate, ¬ InnermostCut normal.read.allowCuts candidate) ∧
      normal.ruleTree = compiled.ruleTree ∧
      ∀ receiver, (ParameterSurface.decorated normal).infer receiver = compiled.infer receiver := by
  obtain ⟨reading, checked, rfl⟩ := Option.map_eq_some_iff.mp accepted
  obtain ⟨trace, normal, path, terminal, exactRead, tree⟩ :=
    (eliminate_reflects host input reading checked).directed_native_cutReadback
  exact ⟨reading, trace, normal, checked, path, terminal, tree, fun _ => congrArg some exactRead⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

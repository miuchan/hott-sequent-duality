import CubicalNativeCutConversionAdequacy

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.NativeJudgement

open FormationCompiler (Derivation)
open MixedSubstitution (Code)
open ScheduledRussellProducts (Small)

/-- A root equation on typed native proofs at one fixed result section.
The proof term, its formation data and its descendants remain visible. -/
structure RootRelation where
  moves : {c : Presheaf.{0}} → {n : Nat} → {s : Telescope c n} →
    {A : Small c} → {a : Section A} → NativeJudgement true s a → NativeJudgement true s a → Prop

/-- The compatible closure changes one actual proof premise at its
declared telescope. Path endpoints and ordered Kan walls keep every
other entry of their dependent premise tables. -/
inductive CompatibleStep (roots : RootRelation) :
    {c : Presheaf.{0}} → {n : Nat} → {s : Telescope c n} → {A : Small c} → {a : Section A} →
    NativeJudgement true s a → NativeJudgement true s a → Prop where
  | root {c : Presheaf.{0}} {s : Telescope c n} {A : Small c} {a : Section A}
      {first next : NativeJudgement true s a} :
      roots.moves first next → CompatibleStep roots first next
  | underCut {old new : Presheaf.{0}} {source : Telescope old m} {target : Telescope new n}
      {A : Small old} {a : Section A} {change : Map new old}
      (sub : Code new source change) {left right : NativeJudgement true source a} :
      CompatibleStep roots left right →
      CompatibleStep roots (s := target) (.substitute rfl sub left) (.substitute rfl sub right)
  | lambda {c : Presheaf.{0}} {s : Telescope c n} {D : Small c} {E : Small D.family.total}
      {body : Section E} (form : Derivation c D) {left right : NativeJudgement true (.term s D) body} :
      CompatibleStep roots left right → CompatibleStep roots (.lambda form left) (.lambda form right)
  | applyFn {c : Presheaf.{0}} {s : Telescope c n} {D : Small c} {E : Small D.family.total}
      {fn : Section (D.pi E)} {arg : Section D} (form : Derivation D.family.total E)
      (argument : NativeJudgement true s arg) {left right : NativeJudgement true s fn} :
      CompatibleStep roots left right → CompatibleStep roots (.apply form left argument) (.apply form right argument)
  | applyArg {c : Presheaf.{0}} {s : Telescope c n} {D : Small c} {E : Small D.family.total}
      {fn : Section (D.pi E)} {arg : Section D} (form : Derivation D.family.total E)
      (function : NativeJudgement true s fn) {left right : NativeJudgement true s arg} :
      CompatibleStep roots left right → CompatibleStep roots (.apply form function left) (.apply form function right)
  | pairLeft {c : Presheaf.{0}} {s : Telescope c n} {D : Small c} {E : Small D.family.total}
      {one : Section D} {two : Section (E.reindex one.member)} (form : Derivation D.family.total E)
      (tail : NativeJudgement true s two) {left right : NativeJudgement true s one} :
      CompatibleStep roots left right → CompatibleStep roots (.pair form left tail) (.pair form right tail)
  | pairRight {c : Presheaf.{0}} {s : Telescope c n} {D : Small c} {E : Small D.family.total}
      {one : Section D} {two : Section (E.reindex one.member)} (form : Derivation D.family.total E)
      (head : NativeJudgement true s one) {left right : NativeJudgement true s two} :
      CompatibleStep roots left right → CompatibleStep roots (.pair form head left) (.pair form head right)
  | first {c : Presheaf.{0}} {s : Telescope c n} {D : Small c} {E : Small D.family.total}
      {pair : Section (D.sigma E)} (form : Derivation c D) {left right : NativeJudgement true s pair} :
      CompatibleStep roots left right → CompatibleStep roots (.first form left) (.first form right)
  | second {c : Presheaf.{0}} {s : Telescope c n} {D : Small c} {E : Small D.family.total}
      {pair : Section (D.sigma E)} (form : Derivation D.family.total E) {left right : NativeJudgement true s pair} :
      CompatibleStep roots left right → CompatibleStep roots (.second form left) (.second form right)
  | convert {c : Presheaf.{0}} {s : Telescope c n} {D E : Small c} {a : Section D}
      (form : Derivation c E) (iso : FibrantIso D E) {left right : NativeJudgement true s a} :
      CompatibleStep roots left right → CompatibleStep roots (.convert form iso left) (.convert form iso right)
  | path {c : Presheaf.{0}} {s : Telescope c n} {family : DependentPaths.Ambient c} {a : Section family}
      {left right : NativeJudgement true s.dimension a} :
      CompatibleStep roots left right → CompatibleStep roots (.path left) (.path right)
  | pathBody {c : Presheaf.{0}} {s : Telescope c n} {family : DependentPaths.Ambient c} {a : Section family}
      {ends : DependentPaths.Endpoints family} (boundary : ∀ side, NativeJudgement true s (ends side))
      (fit : DependentPaths.BoundaryMatches a ends) {left right : NativeJudgement true s.dimension a} :
      CompatibleStep roots left right → CompatibleStep roots (.pathAt boundary left fit) (.pathAt boundary right fit)
  | pathEndpoint {c : Presheaf.{0}} {s : Telescope c n} {family : DependentPaths.Ambient c} {a : Section family}
      {ends : DependentPaths.Endpoints family} (body : NativeJudgement true s.dimension a)
      (fit : DependentPaths.BoundaryMatches a ends) {before after : ∀ side, NativeJudgement true s (ends side)}
      (side : Bool) (step : CompatibleStep roots (before side) (after side))
      (others : ∀ j, j ≠ side → before j = after j) :
      CompatibleStep roots (.pathAt before body fit) (.pathAt after body fit)
  | pathApply {c lineContext : Presheaf.{0}} {s : Telescope c n} {family : Small lineContext}
      (form : Derivation lineContext family) (line : PathLine c family.family.projection)
      {value : Section (line.fibrant family.kan)} (position : Map c DependentPaths.Interval)
      {left right : NativeJudgement true s value} :
      CompatibleStep roots left right → CompatibleStep roots (.pathApply form line left position) (.pathApply form line right position)
  | kanCap {c : Presheaf.{0}} {s : Telescope c n} {arity : Nat}
      (faces : Fin arity → DependentKan.Exterior c) {ambient : DependentPaths.Ambient c}
      (form : Derivation _ ambient) {cap : Section (ambient.reindex (DependentPaths.endpointSite c false))}
      {sides : DependentKan.Sides faces ambient}
      (walls : ∀ i, NativeJudgement true (.dimension (.face s (faces i).face)) (sides i))
      (fit : DependentKan.Valid faces cap sides) {left right : NativeJudgement true s cap} :
      CompatibleStep roots left right → CompatibleStep roots (.kan faces form left walls fit) (.kan faces form right walls fit)
  | kanWall {c : Presheaf.{0}} {s : Telescope c n} {arity : Nat}
      (faces : Fin arity → DependentKan.Exterior c) {ambient : DependentPaths.Ambient c}
      (form : Derivation _ ambient) {cap : Section (ambient.reindex (DependentPaths.endpointSite c false))}
      {sides : DependentKan.Sides faces ambient} (base : NativeJudgement true s cap)
      (fit : DependentKan.Valid faces cap sides)
      {before after : ∀ i, NativeJudgement true (.dimension (.face s (faces i).face)) (sides i)}
      (row : Fin arity) (step : CompatibleStep roots (before row) (after row))
      (others : ∀ i, i ≠ row → before i = after i) :
      CompatibleStep roots (.kan faces form base before fit) (.kan faces form base after fit)
  | glueBase {c : Presheaf.{0}} {s : Telescope c n} (formed : DependentGlue.Formation c)
      {base : Section formed.input.base} {part : Section formed.input.part}
      (side : NativeJudgement true (.face s formed.input.face) part)
      (fit : DependentGlue.Compatible formed.input base part) {left right : NativeJudgement true s base} :
      CompatibleStep roots left right → CompatibleStep roots (.glue formed left side fit) (.glue formed right side fit)
  | gluePart {c : Presheaf.{0}} {s : Telescope c n} (formed : DependentGlue.Formation c)
      {base : Section formed.input.base} {part : Section formed.input.part}
      (head : NativeJudgement true s base) (fit : DependentGlue.Compatible formed.input base part)
      {left right : NativeJudgement true (.face s formed.input.face) part} :
      CompatibleStep roots left right → CompatibleStep roots (.glue formed head left fit) (.glue formed head right fit)
  | unglue {c : Presheaf.{0}} {s : Telescope c n} (formed : DependentGlue.Formation c) {a : Section formed.type}
      {left right : NativeJudgement true s a} :
      CompatibleStep roots left right → CompatibleStep roots (.unglue formed left) (.unglue formed right)
  | russellCode {c : Presheaf.{0}} {s : Telescope c n} {carrier : Small c}
      (meaning : Map carrier.family.total russellUniverse.{0}) {code : Section carrier}
      {value : Section (DependentRussell.selected code meaning)} (body : NativeJudgement true s value)
      {left right : NativeJudgement true s code} :
      CompatibleStep roots left right → CompatibleStep roots (.russell meaning left body) (.russell meaning right body)
  | russellValue {c : Presheaf.{0}} {s : Telescope c n} {carrier : Small c}
      (meaning : Map carrier.family.total russellUniverse.{0}) {code : Section carrier}
      (head : NativeJudgement true s code) {value : Section (DependentRussell.selected code meaning)}
      {left right : NativeJudgement true s value} :
      CompatibleStep roots left right → CompatibleStep roots (.russell meaning head left) (.russell meaning head right)

variable {c : Presheaf.{0}} {s : Telescope c n} {A : Small c} {a : Section A}

def RootRelation.PreservesFormation (roots : RootRelation) : Prop :=
  ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A}
    {first next : NativeJudgement true s a}, roots.moves first next → first.formation = next.formation

def RootRelation.DecreasesTree (roots : RootRelation) : Prop :=
  ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A}
    {first next : NativeJudgement true s a}, roots.moves first next → sizeOf next.tree < sizeOf first.tree

theorem CompatibleStep.preserves_formation {roots : RootRelation} (sound : roots.PreservesFormation)
    {c : Presheaf.{0}} {s : Telescope c n} {A : Small c} {a : Section A}
    {first next : NativeJudgement true s a} (step : CompatibleStep roots first next) :
    first.formation = next.formation := by
  induction step
  case root edge => exact sound edge
  all_goals simp_all only [formation]

private theorem table_tree_size_lt {n : Nat} {before after : Fin n → RuleTree}
    (row : Fin n) (focused : sizeOf (after row) < sizeOf (before row))
    (others : ∀ i, i ≠ row → before i = after i) :
    sizeOf (List.ofFn after) < sizeOf (List.ofFn before) := by
  induction n with
  | zero => exact row.elim0
  | succ n ih =>
    cases row using Fin.cases with
    | zero =>
      have same : (fun i : Fin n => before i.succ) = fun i => after i.succ :=
        funext (fun i => others i.succ (Fin.succ_ne_zero i))
      simp only [List.ofFn_succ, List.cons.sizeOf_spec, same]
      omega
    | succ row =>
      have same := others 0 (Ne.symm (Fin.succ_ne_zero row))
      have decreases := ih row focused
        (fun i different => others i.succ (fun equal => different (Fin.succ_inj.mp equal)))
      simp only [List.ofFn_succ, List.cons.sizeOf_spec, same]
      omega

theorem CompatibleStep.decreases_tree {roots : RootRelation} (decreases : roots.DecreasesTree)
    {c : Presheaf.{0}} {s : Telescope c n} {A : Small c} {a : Section A}
    {first next : NativeJudgement true s a} (step : CompatibleStep roots first next) :
    sizeOf next.tree < sizeOf first.tree := by
  induction step
  case root edge => exact decreases edge
  case pathEndpoint body fit before after row step others ih =>
    cases row
    · have fixed := congrArg (fun proof => sizeOf (tree proof)) (others true (by decide))
      simp only [tree, RuleTree.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec]
      omega
    · have fixed := congrArg (fun proof => sizeOf (tree proof)) (others false (by decide))
      simp only [tree, RuleTree.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec]
      omega
  case kanWall faces ambient form cap sides base fit before after row step others ih =>
    have smaller := table_tree_size_lt (before := fun i => (before i).tree) (after := fun i => (after i).tree)
      row ih (fun i different => congrArg tree (others i different))
    simp only [tree, RuleTree.node.sizeOf_spec, List.cons.sizeOf_spec]
    omega
  all_goals simp only [tree, RuleTree.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec] <;> omega


def RootRelation.Subset (first next : RootRelation) : Prop :=
  ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {A : Small c} {a : Section A}
    {before after : NativeJudgement true s a}, first.moves before after → next.moves before after

def RootRelation.union (left right : RootRelation) : RootRelation :=
  ⟨fun first next => left.moves first next ∨ right.moves first next⟩

theorem RootRelation.union_preservesFormation {left right : RootRelation}
    (leftSound : left.PreservesFormation) (rightSound : right.PreservesFormation) :
    (left.union right).PreservesFormation :=
  fun moved => moved.elim leftSound rightSound

theorem RootRelation.union_decreasesTree {left right : RootRelation}
    (leftDecreases : left.DecreasesTree) (rightDecreases : right.DecreasesTree) :
    (left.union right).DecreasesTree :=
  fun moved => moved.elim leftDecreases rightDecreases

theorem CompatibleStep.weakenRoots {firstRules nextRules : RootRelation} (includes : firstRules.Subset nextRules)
    {c : Presheaf.{0}} {s : Telescope c n} {A : Small c} {a : Section A}
    {first next : NativeJudgement true s a} (step : CompatibleStep firstRules first next) :
    CompatibleStep nextRules first next := by
  induction step with
  | root edge => exact .root (includes edge)
  | underCut sub _ ih => exact .underCut sub ih
  | lambda form _ ih => exact .lambda form ih
  | applyFn form argument _ ih => exact .applyFn form argument ih
  | applyArg form function _ ih => exact .applyArg form function ih
  | pairLeft form tail _ ih => exact .pairLeft form tail ih
  | pairRight form head _ ih => exact .pairRight form head ih
  | first form _ ih => exact .first form ih
  | second form _ ih => exact .second form ih
  | convert form iso _ ih => exact .convert form iso ih
  | path _ ih => exact .path ih
  | pathBody boundary fit _ ih => exact .pathBody boundary fit ih
  | pathEndpoint body fit side _ others ih => exact .pathEndpoint body fit side ih others
  | pathApply form line position _ ih => exact .pathApply form line position ih
  | kanCap faces form walls fit _ ih => exact .kanCap faces form walls fit ih
  | kanWall faces form base fit row _ others ih => exact .kanWall faces form base fit row ih others
  | glueBase formed side fit _ ih => exact .glueBase formed side fit ih
  | gluePart formed head fit _ ih => exact .gluePart formed head fit ih
  | unglue formed _ ih => exact .unglue formed ih
  | russellCode meaning body _ ih => exact .russellCode meaning body ih
  | russellValue meaning head _ ih => exact .russellValue meaning head ih

theorem CompatibleStep.splitUnion {left right : RootRelation}
    {c : Presheaf.{0}} {s : Telescope c n} {A : Small c} {a : Section A}
    {first next : NativeJudgement true s a} (step : CompatibleStep (left.union right) first next) :
    CompatibleStep left first next ∨ CompatibleStep right first next := by
  induction step with
  | root edge => exact edge.imp CompatibleStep.root CompatibleStep.root
  | underCut sub _ ih => exact ih.imp (CompatibleStep.underCut sub) (CompatibleStep.underCut sub)
  | lambda form _ ih => exact ih.imp (CompatibleStep.lambda form) (CompatibleStep.lambda form)
  | applyFn form argument _ ih => exact ih.imp (CompatibleStep.applyFn form argument) (CompatibleStep.applyFn form argument)
  | applyArg form function _ ih => exact ih.imp (CompatibleStep.applyArg form function) (CompatibleStep.applyArg form function)
  | pairLeft form tail _ ih => exact ih.imp (CompatibleStep.pairLeft form tail) (CompatibleStep.pairLeft form tail)
  | pairRight form head _ ih => exact ih.imp (CompatibleStep.pairRight form head) (CompatibleStep.pairRight form head)
  | first form _ ih => exact ih.imp (CompatibleStep.first form) (CompatibleStep.first form)
  | second form _ ih => exact ih.imp (CompatibleStep.second form) (CompatibleStep.second form)
  | convert form iso _ ih => exact ih.imp (CompatibleStep.convert form iso) (CompatibleStep.convert form iso)
  | path _ ih => exact ih.imp (CompatibleStep.path) (CompatibleStep.path)
  | pathBody boundary fit _ ih => exact ih.imp (CompatibleStep.pathBody boundary fit) (CompatibleStep.pathBody boundary fit)
  | pathEndpoint body fit side _ others ih => exact ih.imp (fun child => .pathEndpoint body fit side child others) (fun child => .pathEndpoint body fit side child others)
  | pathApply form line position _ ih => exact ih.imp (CompatibleStep.pathApply form line position) (CompatibleStep.pathApply form line position)
  | kanCap faces form walls fit _ ih => exact ih.imp (CompatibleStep.kanCap faces form walls fit) (CompatibleStep.kanCap faces form walls fit)
  | kanWall faces form base fit row _ others ih => exact ih.imp (fun child => .kanWall faces form base fit row child others) (fun child => .kanWall faces form base fit row child others)
  | glueBase formed side fit _ ih => exact ih.imp (CompatibleStep.glueBase formed side fit) (CompatibleStep.glueBase formed side fit)
  | gluePart formed head fit _ ih => exact ih.imp (CompatibleStep.gluePart formed head fit) (CompatibleStep.gluePart formed head fit)
  | unglue formed _ ih => exact ih.imp (CompatibleStep.unglue formed) (CompatibleStep.unglue formed)
  | russellCode meaning body _ ih => exact ih.imp (CompatibleStep.russellCode meaning body) (CompatibleStep.russellCode meaning body)
  | russellValue meaning head _ ih => exact ih.imp (CompatibleStep.russellValue meaning head) (CompatibleStep.russellValue meaning head)

/-- The root cut spends one explicit substitution once its actual
operand is cut-free. The other cut contractions are compatible
instances of this root. -/
inductive InnermostCutRoot : {c : Presheaf.{0}} → {n : Nat} → {s : Telescope c n} →
    {A : Small c} → {a : Section A} → NativeJudgement true s a → NativeJudgement true s a → Prop where
  | contract {m n : Nat} {old new : Presheaf.{0}} {source : Telescope old m} {target : Telescope new n}
      {A : Small old} {a : Section A} {change : Map new old}
      (sub : Code new source change) (body : NativeJudgement false source a) :
      InnermostCutRoot (s := target) (.substitute rfl sub body.allowCuts)
        (body.eliminateAlong target change).allowCuts

def innermostCutRoots : RootRelation := ⟨InnermostCutRoot⟩

theorem InnermostCut.toCompatible {c : Presheaf.{0}} {s : Telescope c n} {A : Small c} {a : Section A}
    {first next : NativeJudgement true s a} (step : InnermostCut first next) :
    CompatibleStep innermostCutRoots first next := by
  induction step with
  | contract sub body => exact .root (InnermostCutRoot.contract sub body)
  | underCut sub _ ih => exact .underCut sub ih
  | lambda form _ ih => exact .lambda form ih
  | applyFn form argument _ ih => exact .applyFn form argument ih
  | applyArg form function _ ih => exact .applyArg form function ih
  | pairLeft form tail _ ih => exact .pairLeft form tail ih
  | pairRight form head _ ih => exact .pairRight form head ih
  | first form _ ih => exact .first form ih
  | second form _ ih => exact .second form ih
  | convert form iso _ ih => exact .convert form iso ih
  | path _ ih => exact .path ih
  | pathBody boundary fit _ ih => exact .pathBody boundary fit ih
  | pathEndpoint body fit side _ others ih => exact .pathEndpoint body fit side ih others
  | pathApply form line position _ ih => exact .pathApply form line position ih
  | kanCap faces form walls fit _ ih => exact .kanCap faces form walls fit ih
  | kanWall faces form base fit row _ others ih => exact .kanWall faces form base fit row ih others
  | glueBase formed side fit _ ih => exact .glueBase formed side fit ih
  | gluePart formed head fit _ ih => exact .gluePart formed head fit ih
  | unglue formed _ ih => exact .unglue formed ih
  | russellCode meaning body _ ih => exact .russellCode meaning body ih
  | russellValue meaning head _ ih => exact .russellValue meaning head ih

theorem CompatibleStep.toInnermostCut {c : Presheaf.{0}} {s : Telescope c n} {A : Small c} {a : Section A}
    {first next : NativeJudgement true s a} (step : CompatibleStep innermostCutRoots first next) :
    InnermostCut first next := by
  induction step with
  | root edge =>
    change InnermostCutRoot _ _ at edge
    cases edge with
    | contract sub body => exact .contract sub body
  | underCut sub _ ih => exact .underCut sub ih
  | lambda form _ ih => exact .lambda form ih
  | applyFn form argument _ ih => exact .applyFn form argument ih
  | applyArg form function _ ih => exact .applyArg form function ih
  | pairLeft form tail _ ih => exact .pairLeft form tail ih
  | pairRight form head _ ih => exact .pairRight form head ih
  | first form _ ih => exact .first form ih
  | second form _ ih => exact .second form ih
  | convert form iso _ ih => exact .convert form iso ih
  | path _ ih => exact .path ih
  | pathBody boundary fit _ ih => exact .pathBody boundary fit ih
  | pathEndpoint body fit side _ others ih => exact .pathEndpoint body fit side ih others
  | pathApply form line position _ ih => exact .pathApply form line position ih
  | kanCap faces form walls fit _ ih => exact .kanCap faces form walls fit ih
  | kanWall faces form base fit row _ others ih => exact .kanWall faces form base fit row ih others
  | glueBase formed side fit _ ih => exact .glueBase formed side fit ih
  | gluePart formed head fit _ ih => exact .gluePart formed head fit ih
  | unglue formed _ ih => exact .unglue formed ih
  | russellCode meaning body _ ih => exact .russellCode meaning body ih
  | russellValue meaning head _ ih => exact .russellValue meaning head ih

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.NativeJudgement

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open NativeJudgement (CompatibleStep RuleTree)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionPath)

variable {count : Nat} {context : Presheaf.{0}} {scope : Telescope context count}

namespace NativeCutProof

/-- Root moves on packed native proofs may express dependent result
types through different definitional presentations. Exact inferred
equality suffices to align them for typed contextual reduction. -/
structure PackedRoots where
  moves : {c : Presheaf.{0}} → {n : Nat} → {s : Telescope c n} →
    NativeCutProof s → NativeCutProof s → Prop

def PackedRoots.align (roots : PackedRoots) : NativeJudgement.RootRelation where
  moves first next := roots.moves ⟨_, _, first⟩ ⟨_, _, next⟩

/-- Lift a homogeneous root relation to the actual native proofs with
their result type and section retained. -/
inductive Compatible (roots : NativeJudgement.RootRelation) : NativeCutProof scope → NativeCutProof scope → Prop where
  | atProof {type : Small context} {member : Section type}
      {first next : NativeJudgement true scope member} :
      CompatibleStep roots first next → Compatible roots ⟨type, member, first⟩ ⟨type, member, next⟩

theorem PackedRoots.compatible (roots : PackedRoots) {first next : NativeCutProof scope}
    (step : roots.moves first next) (same : first.inferredMember = next.inferredMember) :
    Compatible roots.align first next := by
  cases first with
  | mk firstType firstMember firstProof =>
    cases next with
    | mk nextType nextMember nextProof =>
      obtain ⟨sameType, sameMember, _⟩ := InferredMember.mk.inj same
      change firstType = nextType at sameType
      subst nextType
      have sameSection : firstMember = nextMember := eq_of_heq sameMember
      subst nextMember
      exact .atProof (.root step)

theorem PackedRoots.align_preservesFormation (roots : PackedRoots)
    (sound : ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {first next : NativeCutProof s},
      roots.moves first next → first.inferredMember = next.inferredMember) :
    roots.align.PreservesFormation := by
  intro c n s type member first next root
  exact eq_of_heq (InferredMember.mk.inj (sound root)).2.2

theorem PackedRoots.align_decreasesTree (roots : PackedRoots)
    (decreases : ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {first next : NativeCutProof s},
      roots.moves first next → sizeOf next.proof.tree < sizeOf first.proof.tree) :
    roots.align.DecreasesTree :=
  fun root => decreases root

theorem Compatible.preserves_inferredMember {roots : NativeJudgement.RootRelation} (sound : roots.PreservesFormation)
    {first next : NativeCutProof scope} (step : Compatible roots first next) :
    first.inferredMember = next.inferredMember := by
  cases step with
  | atProof move => exact congrArg (InferredMember.mk _ _) (move.preserves_formation sound)

theorem Compatible.decreases_tree {roots : NativeJudgement.RootRelation} (decreases : roots.DecreasesTree)
    {first next : NativeCutProof scope} (step : Compatible roots first next) :
    sizeOf next.proof.tree < sizeOf first.proof.tree := by
  cases step with
  | atProof move => exact move.decreases_tree decreases

theorem Compatible.weakenRoots {roots larger : NativeJudgement.RootRelation} (includes : roots.Subset larger)
    {first next : NativeCutProof scope} (step : Compatible roots first next) : Compatible larger first next := by
  cases step with
  | atProof move => exact .atProof (move.weakenRoots includes)

private theorem Compatible.path_fibre {roots : NativeJudgement.RootRelation} {first next : NativeCutProof scope}
    (path : ReductionPath (Compatible roots) first next) :
    ∃ output : NativeJudgement true scope first.member,
      next = ⟨first.type, first.member, output⟩ ∧
      ReductionPath (CompatibleStep roots) first.proof output := by
  induction path with
  | refl => exact ⟨_, rfl, .refl _⟩
  | more edge _ ih =>
    cases edge with
    | atProof move =>
      obtain ⟨output, same, trail⟩ := ih
      exact ⟨output, same, .more move trail⟩

/-- Every packed path is in the original fibre, including its literal
proof terms at intermediate nodes. This detaches typed context lifting
from casts on the separate result type and section projections. -/
theorem Compatible.path_atProof_iff {roots : NativeJudgement.RootRelation} {type : Small context}
    {member : Section type} {first next : NativeJudgement true scope member} :
    ReductionPath (Compatible roots) ⟨type, member, first⟩ ⟨type, member, next⟩ ↔
      ReductionPath (CompatibleStep roots) first next := by
  constructor
  · intro path
    obtain ⟨output, same, trail⟩ := path_fibre path
    have sameProof : next = output := eq_of_heq (NativeCutProof.mk.inj same).2.2
    exact sameProof.symm ▸ trail
  · intro trail
    exact trail.lift (next := Compatible roots) (NativeCutProof.mk type member)
      (fun step => ReductionPath.single (Compatible.atProof step))

def computedPathPackedRoots : PackedRoots := ⟨ComputedPathBeta⟩

def computedPathRoots : NativeJudgement.RootRelation :=
  computedPathPackedRoots.align

/-- Full inferred equality aligns the two dependent indices of the
original computed Path step. The packed target still contains the
literal substituted proof and its checked dimension code. -/
theorem ComputedPathBeta.compatible {first next : NativeCutProof scope} (step : ComputedPathBeta first next) :
    Compatible computedPathRoots first next :=
  computedPathPackedRoots.compatible step step.preserves_inferredMember

theorem computedPathRoots_preservesFormation : computedPathRoots.PreservesFormation :=
  computedPathPackedRoots.align_preservesFormation ComputedPathBeta.preserves_inferredMember

theorem computedPathRoots_decreasesTree : computedPathRoots.DecreasesTree := by
  apply computedPathPackedRoots.align_decreasesTree
  intro c n s left right move
  change ComputedPathBeta left right at move
  cases move with
  | contract body position code =>
    change sizeOf body.allowCuts.tree <
      sizeOf (RuleTree.node .pathApply [RuleTree.node .path [body.allowCuts.tree]])
    simp only [RuleTree.node.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec]
    omega

def ContextualComputation (roots : NativeJudgement.RootRelation) (first next : NativeCutProof scope) : Prop :=
  Step first next ∨ Compatible roots first next

theorem contextualComputation_iff_compatible {roots : NativeJudgement.RootRelation}
    {first next : NativeCutProof scope} :
    ContextualComputation roots first next ↔ Compatible (NativeJudgement.innermostCutRoots.union roots) first next := by
  constructor
  · intro step
    rcases step with structural | compute
    · cases structural with
      | atProof move =>
        exact .atProof (move.toCompatible.weakenRoots (nextRules := NativeJudgement.innermostCutRoots.union roots)
          (fun edge => Or.inl edge))
    · exact compute.weakenRoots (larger := NativeJudgement.innermostCutRoots.union roots) (fun edge => Or.inr edge)
  · intro step
    cases step with
    | atProof move =>
      exact move.splitUnion.imp (fun structural => .atProof structural.toInnermostCut) Compatible.atProof

theorem contextualComputation_preserves_inferredMember {roots : NativeJudgement.RootRelation}
    (sound : roots.PreservesFormation) {first next : NativeCutProof scope} (step : ContextualComputation roots first next) :
    first.inferredMember = next.inferredMember :=
  step.elim (fun structural => PathComputation.preserves_inferredMember (.inl structural))
    (fun compute => compute.preserves_inferredMember sound)

theorem contextualComputation_path_atProof_iff {roots : NativeJudgement.RootRelation} {type : Small context}
    {member : Section type} {first next : NativeJudgement true scope member} :
    ReductionPath (ContextualComputation roots) ⟨type, member, first⟩ ⟨type, member, next⟩ ↔
      ReductionPath (CompatibleStep (NativeJudgement.innermostCutRoots.union roots)) first next := by
  constructor
  · intro path
    exact Compatible.path_atProof_iff.mp (path.lift id
      (fun edge => .single (contextualComputation_iff_compatible.mp edge)))
  · intro path
    exact (Compatible.path_atProof_iff.mpr path).lift id
      (fun edge => .single (contextualComputation_iff_compatible.mpr edge))

theorem contextualComputation_path_underPremise {roots : NativeJudgement.RootRelation} {type : Small context}
    {member : Section type} {first next : NativeJudgement true scope member}
    {outer : Presheaf.{0}} {outerScope : Telescope outer outerCount} {outerType : Small outer}
    {outerMember : Section outerType}
    (plug : NativeJudgement true scope member → NativeJudgement true outerScope outerMember)
    (position : ∀ {left right}, CompatibleStep (NativeJudgement.innermostCutRoots.union roots) left right →
      CompatibleStep (NativeJudgement.innermostCutRoots.union roots) (plug left) (plug right))
    (path : ReductionPath (ContextualComputation roots) ⟨type, member, first⟩ ⟨type, member, next⟩) :
    ReductionPath (ContextualComputation roots) ⟨outerType, outerMember, plug first⟩
      ⟨outerType, outerMember, plug next⟩ :=
  contextualComputation_path_atProof_iff.mpr
    ((contextualComputation_path_atProof_iff.mp path).lift plug (fun edge => .single (position edge)))

def replacePremise {Index : Type} [DecidableEq Index] {Premise : Index → Type u}
    (table : ∀ i, Premise i) (chosen : Index) (replacement : Premise chosen) (i : Index) : Premise i :=
  if same : i = chosen then same.symm ▸ replacement else table i

private theorem replacePremise_same {Index : Type} [DecidableEq Index] {Premise : Index → Type u}
    (table : ∀ i, Premise i) (chosen : Index) (replacement : Premise chosen) :
    replacePremise table chosen replacement chosen = replacement := by
  unfold replacePremise
  rw [dite_eq_left (Eq.refl chosen)]

/-- The entire mixed path replays in one declared Path boundary
entry. The body, the other endpoint and the original fit are retained. -/
theorem contextualComputation_path_pathEndpoint {roots : NativeJudgement.RootRelation}
    {ambient : DependentPaths.Ambient context} {value : Section ambient}
    {ends : DependentPaths.Endpoints ambient}
    (body : NativeJudgement true scope.dimension value) (fit : DependentPaths.BoundaryMatches value ends)
    (table : ∀ side, NativeJudgement true scope (ends side)) (side : Bool)
    {first next : NativeJudgement true scope (ends side)}
    (path : ReductionPath (ContextualComputation roots) ⟨_, _, first⟩ ⟨_, _, next⟩) :
    ReductionPath (ContextualComputation roots)
      ⟨_, _, NativeJudgement.pathAt (replacePremise table side first) body fit⟩
      ⟨_, _, NativeJudgement.pathAt (replacePremise table side next) body fit⟩ := by
  apply contextualComputation_path_underPremise (fun entry => NativeJudgement.pathAt (replacePremise table side entry) body fit) _ path
  intro left right step
  apply CompatibleStep.pathEndpoint body fit side
  · simpa only [replacePremise_same] using step
  · intro j unchanged
    simp only [replacePremise, dite_eq_right unchanged]

/-- The entire mixed path replays in one ordered Kan wall, in its
original face-restricted dimension scope. All other wall proofs and
the cap and incidence data are kept literally. -/
theorem contextualComputation_path_kanWall {roots : NativeJudgement.RootRelation}
    {ambient : DependentPaths.Ambient context} (faces : Fin arity → DependentKan.Exterior context)
    (formed : FormationCompiler.Derivation _ ambient)
    {cap : Section (ambient.reindex (DependentPaths.endpointSite context false))}
    {sides : DependentKan.Sides faces ambient} (base : NativeJudgement true scope cap)
    (fit : DependentKan.Valid faces cap sides)
    (table : ∀ i, NativeJudgement true (.dimension (.face scope (faces i).face)) (sides i)) (row : Fin arity)
    {first next : NativeJudgement true (.dimension (.face scope (faces row).face)) (sides row)}
    (path : ReductionPath (ContextualComputation roots) ⟨_, _, first⟩ ⟨_, _, next⟩) :
    ReductionPath (ContextualComputation roots)
      ⟨_, _, NativeJudgement.kan faces formed base (replacePremise table row first) fit⟩
      ⟨_, _, NativeJudgement.kan faces formed base (replacePremise table row next) fit⟩ := by
  apply contextualComputation_path_underPremise
    (fun entry => NativeJudgement.kan faces formed base (replacePremise table row entry) fit) _ path
  intro left right step
  apply CompatibleStep.kanWall faces formed base fit row
  · simpa only [replacePremise_same] using step
  · intro i unchanged
    simp only [replacePremise, dite_eq_right unchanged]

abbrev ContextualPathComputation := ContextualComputation (scope := scope) computedPathRoots

theorem PathComputation.contextual {first next : NativeCutProof scope} (step : PathComputation first next) :
    ContextualPathComputation first next :=
  step.elim Or.inl (fun computed => Or.inr computed.compatible)

theorem ContextualPathComputation.preserves_inferredMember {first next : NativeCutProof scope}
    (step : ContextualPathComputation first next) : first.inferredMember = next.inferredMember :=
  contextualComputation_preserves_inferredMember computedPathRoots_preservesFormation step

/-- The cut count descends on structural steps. The size of the
logical proof descends on computed Path β at every compatible
position, including below an endpoint or an ordered Kan wall. -/
theorem contextualComputation_stronglyNormalizing {roots : NativeJudgement.RootRelation}
    (decreases : roots.DecreasesTree) :
    WellFounded (fun next first : NativeCutProof scope => ContextualComputation roots first next) := by
  let rank := fun (proof : NativeCutProof scope) => (sizeOf proof.proof.tree, proof.proof.explicitCuts)
  refine Subrelation.wf ?_ (InvImage.wf rank (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf)
  intro next first step
  rcases step with structural | computed
  · cases structural with
    | atProof move =>
      change Prod.Lex (· < ·) (· < ·)
        (sizeOf (NativeJudgement.tree _), NativeJudgement.explicitCuts _)
        (sizeOf (NativeJudgement.tree _), NativeJudgement.explicitCuts _)
      rw [move.tree_eq]
      exact Prod.Lex.right _ move.decreases
  · exact Prod.Lex.left _ _ (computed.decreases_tree decreases)

theorem contextualPathComputation_stronglyNormalizing :
    WellFounded (fun next first : NativeCutProof scope => ContextualPathComputation first next) :=
  contextualComputation_stronglyNormalizing computedPathRoots_decreasesTree

end NativeCutProof

/-- The source Path β simulation also replays in the reduction closed
under all native proof premises. -/
theorem principalPath_replays_native_contextual {host : Host} {decls : VariableDeclarations scope}
    {body : CutSource scope.dimension decls.dimensionExtension} {bodyRead : SurfaceReading scope.dimension}
    (bodyAt : Derives host body bodyRead) (position : BoundSides.Dimension scope.dimensionCount) :
    let move := principalPath bodyAt position
    ∀ (before : ExactNativeTrace move.before (.pathApply (.pathAbstract body) position : CutSource scope decls).explicitCuts),
      ReductionPath NativeCutProof.ContextualPathComputation before.atProof (NativeCutProof.ofReading move.after) := by
  intro move before
  exact (principalPath_replays_native bodyAt position before).lift id
    (fun edge => ReductionPath.single edge.contextual)

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

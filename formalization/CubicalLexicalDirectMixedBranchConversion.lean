import CubicalLexicalDirectMixedPathConversion

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionPath ReductionJoin)
open SyntaxKey (Tree node exprTree)

variable {context : Presheaf.{0}} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {host : Host}

private def orderedKeys : {arity : Nat} → (Fin arity → Tree) → Tree
  | 0, _ => .atom 0
  | _ + 1, rows => .fork (rows 0) (orderedKeys (fun i => rows i.succ))

private theorem orderedKeys_inj {arity : Nat} {first next : Fin arity → Tree}
    (same : orderedKeys first = orderedKeys next) : first = next := by
  induction arity with
  | zero => exact funext fun i => i.elim0
  | succ n ih =>
    obtain ⟨front, remaining⟩ := Tree.fork.inj same
    exact funext (fun i => Fin.cases front (congrFun (ih remaining)) i)

/-- Interpret the fixed branching constructors and inherit the
computed-Path key at every other head. Native formations and guards
are retained by the shared frame rather than compared by this key. -/
def computedBranchKey : {context : Presheaf.{0}} → {count : Nat} →
    {scope : Telescope context count} → {decls : VariableDeclarations scope} → CutSource scope decls → Tree
  | _, _, _, _, .lambda _ body => node 5 [computedBranchKey body]
  | _, _, _, _, .pair _ _ left right => node 6 [computedBranchKey left, computedBranchKey right]
  | _, _, _, _, .glue _ base part => node 7 [computedBranchKey base, computedBranchKey part]
  | _, _, _, _, .compose family cap _ walls =>
    node 8 [exprTree (UniverseReduction.normalize family), computedBranchKey cap,
      orderedKeys (fun i => computedBranchKey (walls i))]
  | _, _, _, _, written => node 4 [written.computedPathAnnotationKey]

theorem ContextStep.computedBranchKey_eq {first next : CutSource scope decls}
    (step : ContextStep (computedPathAnnotationRules host) first next) :
    first.computedBranchKey = next.computedBranchKey := by
  have spine := step.computedPathAnnotationKey_eq
  induction step
  case root moved =>
    rcases moved with beta | annotation
    · cases beta
      exact congrArg (fun key => node 4 [key]) spine
    · cases annotation
      case compose =>
        simp only [computedBranchKey, UniverseReduction.Step.normalize_eq ‹UniverseReduction.Step _ _›]
      all_goals exact congrArg (fun key => node 4 [key]) spine
  case lambda _ child ih =>
    simp only [computedBranchKey, ih child.computedPathAnnotationKey_eq]
  case pairLeft _ _ _ child ih =>
    simp only [computedBranchKey, ih child.computedPathAnnotationKey_eq]
  case pairRight _ _ _ child ih =>
    simp only [computedBranchKey, ih child.computedPathAnnotationKey_eq]
  case glueBase _ _ child ih =>
    simp only [computedBranchKey, ih child.computedPathAnnotationKey_eq]
  case gluePart _ _ child ih =>
    simp only [computedBranchKey, ih child.computedPathAnnotationKey_eq]
  case composeCap _ _ _ child ih =>
    simp only [computedBranchKey, ih child.computedPathAnnotationKey_eq]
  case composeWall _ _ _ index child other ih =>
    simp [computedBranchKey]
    apply congrArg orderedKeys
    funext row
    by_cases selected : row = index
    · cases selected
      exact ih child.computedPathAnnotationKey_eq
    · rw [other row selected]
  all_goals first | exact congrArg (fun key => node 4 [key]) spine | simp_all only [computedBranchKey]

theorem SourceConversion.computedBranchKey_eq {first next : CutSource scope decls}
    (converted : SourceConversion (computedPathAnnotationRules host) first next) :
    first.computedBranchKey = next.computedBranchKey := by
  induction converted with
  | refl => rfl
  | more edge _ ih =>
    exact (edge.elim ContextStep.computedBranchKey_eq (fun backward => backward.computedBranchKey_eq.symm)).trans ih

/-- A shared frame fixes native heads, types, binders and all Kan
guards. Its holes contain independently varying computed-Path
spines. A Kan family is also a varying written annotation. -/
inductive ComputedBranchFrame : {context : Presheaf.{0}} → {count : Nat} →
    (scope : Telescope context count) → VariableDeclarations scope → Type 1
  | spine {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} : ComputedBranchFrame scope decls
  | lambda {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {domain : Small context} (head : Derivation context domain)
      (body : ComputedBranchFrame (.term scope domain) (decls.termExtension head)) : ComputedBranchFrame scope decls
  | pair {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} {domain : Small context} {family : Small domain.family.total}
      (head : Derivation context domain) (tail : Derivation _ family)
      (left right : ComputedBranchFrame scope decls) : ComputedBranchFrame scope decls
  | glue {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope} (formed : DependentGlue.Formation context)
      (base : ComputedBranchFrame scope decls)
      (part : ComputedBranchFrame (.face scope formed.input.face) (decls.faceExtension formed.input.face)) :
      ComputedBranchFrame scope decls
  | compose {context : Presheaf.{0}} {count arity : Nat} {scope : Telescope context count}
      {decls : VariableDeclarations scope}
      (guards : Fin arity → WrittenFace scope) (cap : ComputedBranchFrame scope decls)
      (walls : (i : Fin arity) → ComputedBranchFrame (.dimension (.face scope (guards i).interpret.face))
        (decls.faceExtension (guards i).interpret.face).dimensionExtension) : ComputedBranchFrame scope decls

namespace ComputedBranchFrame

def Fill : {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {decls : VariableDeclarations scope} → ComputedBranchFrame scope decls → Type 1
  | _, _, scope, decls, .spine => ComputedPathSpine scope decls
  | _, _, _, _, .lambda _ body => body.Fill
  | _, _, _, _, .pair _ _ lhs rhs => lhs.Fill × rhs.Fill
  | _, _, _, _, .glue _ base part => base.Fill × part.Fill
  | _, ordinaryCount, scope, _, .compose _ cap walls =>
    Expr .formation ordinaryCount (scope.dimensionCount + 1) × cap.Fill × (∀ i, (walls i).Fill)

def fill : {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {decls : VariableDeclarations scope} → (frame : ComputedBranchFrame scope decls) → frame.Fill → CutSource scope decls
  | _, _, _, _, .spine, term => term.toSource
  | _, _, _, _, .lambda head body, term => .lambda head (body.fill term)
  | _, _, _, _, .pair head tail lhs rhs, terms =>
    let inputs : lhs.Fill × rhs.Fill := terms
    .pair head tail (lhs.fill inputs.1) (rhs.fill inputs.2)
  | _, _, _, _, .glue formed base part, terms =>
    let inputs : base.Fill × part.Fill := terms
    .glue formed (base.fill inputs.1) (part.fill inputs.2)
  | _, ordinaryCount, scope, _, .compose guards cap walls, terms =>
    let inputs : Expr .formation ordinaryCount (scope.dimensionCount + 1) × cap.Fill × (∀ i, (walls i).Fill) := terms
    .compose inputs.1 (cap.fill inputs.2.1) guards (fun i => (walls i).fill (inputs.2.2 i))

def normal : {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {decls : VariableDeclarations scope} → (frame : ComputedBranchFrame scope decls) → frame.Fill → frame.Fill
  | _, _, _, _, .spine, term => term.normal
  | _, _, _, _, .lambda _ body, term => body.normal term
  | _, _, _, _, .pair _ _ lhs rhs, terms =>
    let inputs : lhs.Fill × rhs.Fill := terms
    Prod.mk (lhs.normal inputs.1) (rhs.normal inputs.2)
  | _, _, _, _, .glue _ base part, terms =>
    let inputs : base.Fill × part.Fill := terms
    Prod.mk (base.normal inputs.1) (part.normal inputs.2)
  | _, ordinaryCount, scope, _, .compose _ cap walls, terms =>
    let inputs : Expr .formation ordinaryCount (scope.dimensionCount + 1) × cap.Fill × (∀ i, (walls i).Fill) := terms
    Prod.mk (UniverseReduction.normalize inputs.1)
      (Prod.mk (cap.normal inputs.2.1) (fun i => (walls i).normal (inputs.2.2 i)))

private theorem spine_branch_key (term : ComputedPathSpine scope decls) :
    term.toSource.computedBranchKey = node 4 [term.normalKey] := by
  rw [← term.normalKey_source]
  cases term <;> rfl

theorem normal_eq_of_key (frame : ComputedBranchFrame scope decls) {first next : frame.Fill}
    (same : (frame.fill first).computedBranchKey = (frame.fill next).computedBranchKey) :
    frame.normal first = frame.normal next := by
  induction frame with
  | spine =>
    rename_i _ _ localScope localDecls
    change ComputedPathSpine localScope localDecls at first next
    have encoded := (spine_branch_key first).symm.trans (same.trans (spine_branch_key next))
    exact ComputedPathSpine.normal_eq_of_key (List.cons.inj (SyntaxKey.node_eq.mp encoded).2).1
  | lambda head body ih =>
    exact ih (List.cons.inj (SyntaxKey.node_eq.mp same).2).1
  | pair head tail lhs rhs leftIH rightIH =>
    rcases first with ⟨left, right⟩
    rcases next with ⟨nextLeft, nextRight⟩
    have keys := List.cons.inj (SyntaxKey.node_eq.mp same).2
    exact Prod.ext (leftIH keys.1) (rightIH (List.cons.inj keys.2).1)
  | glue formed base part baseIH partIH =>
    rcases first with ⟨whole, localPart⟩
    rcases next with ⟨nextWhole, nextPart⟩
    have keys := List.cons.inj (SyntaxKey.node_eq.mp same).2
    exact Prod.ext (baseIH keys.1) (partIH (List.cons.inj keys.2).1)
  | compose guards cap walls capIH wallIH =>
    rcases first with ⟨family, lower, sides⟩
    rcases next with ⟨nextFamily, nextLower, nextSides⟩
    have keys := List.cons.inj (SyntaxKey.node_eq.mp same).2
    have operands := List.cons.inj keys.2
    have rows := orderedKeys_inj (List.cons.inj operands.2).1
    exact Prod.ext ((SyntaxKey.exprTree_eq _ _).mp keys.1)
      (Prod.ext (capIH operands.1) (funext (fun i => wallIH i (congrFun rows i))))

open ComputedPathSpine (Steps Terminal)

private def Accepted (host : Host) (term : CutSource scope decls) : Prop :=
  ∃ reading, Derives host term reading

private theorem lambda_accepted {domain : Small context} {head : Derivation context domain}
    {body : CutSource (.term scope domain) (decls.termExtension head)}
    (accepted : Accepted host (.lambda head body)) : Accepted host body := by
  obtain ⟨_, accepted⟩ := accepted
  have observed := accepted.accepts
  rw [eliminate] at observed
  obtain ⟨reading, actual, _⟩ := Option.map_eq_some_iff.mp observed
  exact ⟨reading, eliminate_reflects host body reading actual⟩

private theorem pair_accepted {domain : Small context} {family : Small domain.family.total}
    {head : Derivation context domain} {tail : Derivation _ family} {left right : CutSource scope decls}
    (accepted : Accepted host (.pair head tail left right)) : Accepted host left ∧ Accepted host right := by
  obtain ⟨_, accepted⟩ := accepted
  have observed := accepted.accepts
  simp only [eliminate, Option.bind_eq_bind, Option.bind_eq_some_iff] at observed
  obtain ⟨leftRead, leftAt, _, _, rightRead, rightAt, _, _, _⟩ := observed
  exact ⟨⟨leftRead, eliminate_reflects host left leftRead leftAt⟩,
    ⟨rightRead, eliminate_reflects host right rightRead rightAt⟩⟩

private theorem glue_accepted {formed : DependentGlue.Formation context} {base : CutSource scope decls}
    {part : CutSource (.face scope formed.input.face) (decls.faceExtension formed.input.face)}
    (accepted : Accepted host (.glue formed base part)) : Accepted host base ∧ Accepted host part := by
  obtain ⟨_, accepted⟩ := accepted
  have observed := accepted.accepts
  simp only [eliminate, Option.bind_eq_bind, Option.bind_eq_some_iff] at observed
  obtain ⟨baseRead, baseAt, partRead, partAt, _⟩ := observed
  exact ⟨⟨baseRead, eliminate_reflects host base baseRead baseAt⟩,
    ⟨partRead, eliminate_reflects host part partRead partAt⟩⟩

private theorem kan_accepted {arity : Nat} {family : Expr .formation count (scope.dimensionCount + 1)}
    {cap : CutSource scope decls} {guards : Fin arity → WrittenFace scope}
    {walls : ∀ i, WallSource (decls := decls) guards i}
    (accepted : Accepted host (.compose family cap guards walls)) :
    Accepted host cap ∧ ∀ i, Accepted host (walls i) := by
  obtain ⟨reading, accepted⟩ := accepted
  have found := checkKanHead_result host family cap guards walls
  rw [accepted.accepts] at found
  obtain ⟨checked, _, _⟩ := Option.map_eq_some_iff.mp found
  exact ⟨⟨checked.lower, checked.capAt⟩, fun i => ⟨checked.sides i, checked.wallsAt i⟩⟩

/-- The normal candidate is checked once. Its actual operand
derivations license every beta contraction used in each branch. -/
theorem normal_reaches (frame : ComputedBranchFrame scope decls) (written : frame.Fill)
    (accepted : Accepted host (frame.fill (frame.normal written))) :
    Steps host (frame.fill written) (frame.fill (frame.normal written)) := by
  induction frame with
  | spine =>
    rename_i _ _ localScope localDecls
    change ComputedPathSpine localScope localDecls at written
    obtain ⟨_, atNormal⟩ := accepted
    exact written.normal_reaches atNormal
  | lambda head body ih =>
    exact (ih written (lambda_accepted accepted)).lift (CutSource.lambda head)
      (fun step => .single (.lambda head step))
  | pair head tail lhs rhs leftIH rightIH =>
    rcases written with ⟨left, right⟩
    have operands := pair_accepted accepted
    exact (leftIH left operands.1).lift (fun child => CutSource.pair head tail child (rhs.fill right))
      (fun step => .single (.pairLeft head tail (rhs.fill right) step)) |>.trans
        ((rightIH right operands.2).lift (CutSource.pair head tail (lhs.fill (lhs.normal left)))
          (fun step => .single (.pairRight head tail (lhs.fill (lhs.normal left)) step)))
  | glue formed base part baseIH partIH =>
    rcases written with ⟨whole, localPart⟩
    have operands := glue_accepted accepted
    exact (baseIH whole operands.1).lift (fun child => CutSource.glue formed child (part.fill localPart))
      (fun step => .single (.glueBase formed (part.fill localPart) step)) |>.trans
        ((partIH localPart operands.2).lift (CutSource.glue formed (base.fill (base.normal whole)))
          (fun step => .single (.gluePart formed (base.fill (base.normal whole)) step)))
  | compose guards cap walls capIH wallIH =>
    rcases written with ⟨family, lower, sides⟩
    have operands := kan_accepted accepted
    let wallTerms := fun i => (walls i).fill (sides i)
    let wallNormals := fun i => (walls i).fill ((walls i).normal (sides i))
    let capNormal := cap.fill (cap.normal lower)
    have familyPath : Steps host (.compose family (cap.fill lower) guards wallTerms)
        (.compose (UniverseReduction.normalize family) (cap.fill lower) guards wallTerms) :=
      (UniverseReduction.normalize_reaches family).lift
      (fun type => CutSource.compose type (cap.fill lower) guards wallTerms)
      (fun step => .single (ContextStep.root (Or.inr (.compose (cap.fill lower) guards wallTerms step))))
    have capPath := (capIH lower operands.1).lift
      (fun localCap => CutSource.compose (UniverseReduction.normalize family) localCap guards wallTerms)
      (fun step => .single (ContextStep.composeCap (UniverseReduction.normalize family) guards wallTerms step))
    have wallPaths : ∀ i, Steps host (wallTerms i) (wallNormals i) :=
      fun i => wallIH i (sides i) (operands.2 i)
    exact familyPath.trans (capPath.trans (ContextSteps.compose_walls guards wallTerms
      (UniverseReduction.normalize family) capNormal wallNormals wallPaths))

theorem normal_terminal (frame : ComputedBranchFrame scope decls) (written : frame.Fill) :
    Terminal host (frame.fill (frame.normal written)) := by
  induction frame with
  | spine =>
    rename_i _ _ localScope localDecls
    change ComputedPathSpine localScope localDecls at written
    exact written.normal_terminal
  | lambda head body ih =>
    intro next step
    cases step with
    | root choice =>
      rcases choice with beta | annotation
      · cases beta
      · cases annotation
    | lambda _ child => exact ih written _ child
  | pair head tail lhs rhs leftIH rightIH =>
    rcases written with ⟨left, right⟩
    intro next step
    cases step with
    | root choice =>
      rcases choice with beta | annotation
      · cases beta
      · cases annotation
    | pairLeft _ _ _ child => exact leftIH left _ child
    | pairRight _ _ _ child => exact rightIH right _ child
  | glue formed base part baseIH partIH =>
    rcases written with ⟨whole, localPart⟩
    intro next step
    cases step with
    | root choice =>
      rcases choice with beta | annotation
      · cases beta
      · cases annotation
    | glueBase _ _ child => exact baseIH whole _ child
    | gluePart _ _ child => exact partIH localPart _ child
  | compose guards cap walls capIH wallIH =>
    rcases written with ⟨family, lower, sides⟩
    intro next step
    cases step with
    | root choice =>
      rcases choice with beta | annotation
      · cases beta
      · cases annotation with
        | compose _ _ _ edge => exact (UniverseReduction.normalize_normal family) _ edge
    | composeCap _ _ _ child => exact capIH lower _ child
    | composeWall _ _ _ index child _ => exact wallIH index (sides index) _ child

/-- Only finite syntax is compared, in a frame whose opaque native
formations, guards and binder declarations are already shared. -/
def checkConversion (frame : ComputedBranchFrame scope decls) (first next : frame.Fill) : Bool :=
  decide ((frame.fill first).computedBranchKey.number = (frame.fill next).computedBranchKey.number)

theorem checkConversion_necessary (frame : ComputedBranchFrame scope decls) {first next : frame.Fill}
    (conversion : SourceConversion (computedPathAnnotationRules host) (frame.fill first) (frame.fill next)) :
    frame.checkConversion first next = true :=
  decide_eq_true (congrArg Tree.number conversion.computedBranchKey_eq)

theorem checkConversion_normal_eq (frame : ComputedBranchFrame scope decls) {first next : frame.Fill}
    (same : frame.checkConversion first next = true) :
    frame.normal first = frame.normal next :=
  frame.normal_eq_of_key (SyntaxKey.Tree.number_inj (of_decide_eq_true same))

theorem checkConversion_join (frame : ComputedBranchFrame scope decls) {first next : frame.Fill}
    (same : frame.checkConversion first next = true) (accepted : Accepted host (frame.fill (frame.normal first))) :
    ReductionJoin (ContextStep (computedPathAnnotationRules host)) (frame.fill first) (frame.fill next) := by
  have canonical := congrArg frame.fill (frame.checkConversion_normal_eq same)
  exact ⟨frame.fill (frame.normal first), frame.normal_reaches first accepted,
    canonical.symm ▸ frame.normal_reaches next (canonical ▸ accepted)⟩

/-- The test decides the conversion generated by the actual rule
relation, on inputs whose common normal representative checks.
Necessity allows intermediate terms outside the original frame. -/
theorem checkConversion_iff (frame : ComputedBranchFrame scope decls) {first next : frame.Fill}
    (accepted : Accepted host (frame.fill (frame.normal first))) :
    frame.checkConversion first next = true ↔
      SourceConversion (computedPathAnnotationRules host) (frame.fill first) (frame.fill next) := by
  refine ⟨fun equal => ?_, frame.checkConversion_necessary⟩
  obtain ⟨common, fromFirst, fromNext⟩ := frame.checkConversion_join equal accepted
  have firstPath : SourceConversion (computedPathAnnotationRules host) (frame.fill first) common :=
    fromFirst.lift id (fun step => .single (.inl step))
  have nextPath : SourceConversion (computedPathAnnotationRules host) (frame.fill next) common :=
    fromNext.lift id (fun step => .single (.inl step))
  exact firstPath.trans nextPath.reverse

def CheckedCommonResult (host : Host) (frame : ComputedBranchFrame scope decls) (first next : frame.Fill)
    (reading : SurfaceReading scope) : Prop :=
  ∃ result, Steps host (frame.fill first) result ∧ Steps host (frame.fill next) result ∧
    Terminal host result ∧ Derives host result reading

def checkTypedConversion (host : Host) (frame : ComputedBranchFrame scope decls) (first next : frame.Fill) :
    Option (SurfaceReading scope) :=
  if frame.checkConversion first next then eliminate host (frame.fill (frame.normal first)) else none

theorem checkTypedConversion_sound (host : Host) (frame : ComputedBranchFrame scope decls) (first next : frame.Fill)
    {reading : SurfaceReading scope} (checked : frame.checkTypedConversion host first next = some reading) :
    frame.CheckedCommonResult host first next reading := by
  by_cases same : frame.checkConversion first next = true
  · have observed : eliminate host (frame.fill (frame.normal first)) = some reading := by
      simpa only [checkTypedConversion, same, ite_true] using checked
    have canonical := congrArg frame.fill (frame.checkConversion_normal_eq same)
    have exactRead := eliminate_reflects host _ _ observed
    exact ⟨_, frame.normal_reaches first ⟨reading, exactRead⟩,
      canonical.symm ▸ frame.normal_reaches next (canonical ▸ ⟨reading, exactRead⟩),
      frame.normal_terminal first, exactRead⟩
  · simp [checkTypedConversion, same] at checked

def Represents (frame : ComputedBranchFrame scope decls) (source : CutSource scope decls) : Prop :=
  ∃ written : frame.Fill, source = frame.fill written

private theorem step_represents (frame : ComputedBranchFrame scope decls) (written : frame.Fill)
    {next : CutSource scope decls}
    (move : ContextStep (computedPathAnnotationRules host) (frame.fill written) next) :
    frame.Represents next := by
  induction frame with
  | spine =>
    rename_i _ _ localScope localDecls
    change ComputedPathSpine localScope localDecls at written
    exact (ComputedPathSpine.Steps.represented (.single move) ⟨written, rfl⟩)
  | lambda head body ih =>
    cases move with
    | root choice =>
      rcases choice with beta | annotation
      · cases beta
      · cases annotation
    | lambda _ child =>
      obtain ⟨bodyChanged, rfl⟩ := ih written child
      exact ⟨bodyChanged, rfl⟩
  | pair head tail lhs rhs leftIH rightIH =>
    rcases written with ⟨left, right⟩
    cases move with
    | root choice =>
      rcases choice with beta | annotation
      · cases beta
      · cases annotation
    | pairLeft _ _ _ child =>
      obtain ⟨nextLeft, rfl⟩ := leftIH left child
      exact ⟨(nextLeft, right), rfl⟩
    | pairRight _ _ _ child =>
      obtain ⟨nextRight, rfl⟩ := rightIH right child
      exact ⟨(left, nextRight), rfl⟩
  | glue formed base part baseIH partIH =>
    rcases written with ⟨whole, localPart⟩
    cases move with
    | root choice =>
      rcases choice with beta | annotation
      · cases beta
      · cases annotation
    | glueBase _ _ child =>
      obtain ⟨nextWhole, rfl⟩ := baseIH whole child
      exact ⟨(nextWhole, localPart), rfl⟩
    | gluePart _ _ child =>
      obtain ⟨nextPart, rfl⟩ := partIH localPart child
      exact ⟨(whole, nextPart), rfl⟩
  | compose guards cap walls capIH wallIH =>
    rcases written with ⟨family, lower, sides⟩
    cases move with
    | root choice =>
      rcases choice with beta | annotation
      · cases beta
      · cases annotation with
        | compose _ _ _ edge =>
          rename_i nextFamily
          exact ⟨(nextFamily, lower, sides), rfl⟩
    | composeCap _ _ _ child =>
      obtain ⟨nextCap, rfl⟩ := capIH lower child
      exact ⟨(family, nextCap, sides), rfl⟩
    | composeWall _ _ _ index child unchanged =>
      rename_i nextWalls
      obtain ⟨nextWall, wallExact⟩ := wallIH index (sides index) child
      let writtenWalls (i : Fin _) : (walls i).Fill :=
        if selected : i = index then selected.symm ▸ nextWall else sides i
      have table : nextWalls = fun i => (walls i).fill (writtenWalls i) := by
        funext i
        by_cases selected : i = index
        · subst i
          simpa only [writtenWalls, dite_eq_left rfl] using wallExact
        · rw [← unchanged i selected]
          simp only [writtenWalls, dite_eq_right selected]
      exact ⟨(family, lower, writtenWalls), congrArg (CutSource.compose family (cap.fill lower) guards) table⟩

theorem represents_after (frame : ComputedBranchFrame scope decls) {first next : CutSource scope decls}
    (steps : Steps host first next) (start : frame.Represents first) : frame.Represents next := by
  induction steps with
  | refl => exact start
  | more move _ ih =>
    obtain ⟨written, rfl⟩ := start
    exact ih (frame.step_represents written move)

private theorem spine_refl_normal {written : ComputedPathSpine scope decls}
    (terminal : Terminal host written.toSource) (accepted : Accepted host written.toSource) :
    written.toSource = written.normal.toSource := by
  obtain ⟨reading, accepted⟩ := accepted
  have checked := (ComputedPathSpine.checkTypedConversion_iff host written written).mpr
    ⟨written.toSource, .refl _, .refl _, terminal, accepted⟩
  have normalAt : Derives host written.normal.toSource reading := by
    apply eliminate_reflects host
    simpa only [ComputedPathSpine.checkTypedConversion, ComputedPathSpine.checkConversion,
      decide_true, ite_true] using checked
  exact ReductionPath.eq_of_normal terminal (written.normal_reaches normalAt)

private theorem eq_normal_of_terminal (frame : ComputedBranchFrame scope decls) (written : frame.Fill)
    (terminal : Terminal host (frame.fill written)) (accepted : Accepted host (frame.fill written)) :
    frame.fill written = frame.fill (frame.normal written) := by
  induction frame with
  | spine =>
    rename_i _ _ localScope localDecls
    change ComputedPathSpine localScope localDecls at written
    exact spine_refl_normal terminal accepted
  | lambda head body ih =>
    exact congrArg (CutSource.lambda head)
      (ih written (fun next step => terminal _ (.lambda head step)) (lambda_accepted accepted))
  | pair head tail lhs rhs leftIH rightIH =>
    rcases written with ⟨left, right⟩
    have operands := pair_accepted accepted
    have leftEq := leftIH left (fun next step => terminal _ (.pairLeft head tail (rhs.fill right) step)) operands.1
    have rightEq := rightIH right (fun next step => terminal _ (.pairRight head tail (lhs.fill left) step)) operands.2
    change CutSource.pair head tail (lhs.fill left) (rhs.fill right) =
      .pair head tail (lhs.fill (lhs.normal left)) (rhs.fill (rhs.normal right))
    exact congr (congrArg (CutSource.pair head tail) leftEq) rightEq
  | glue formed base part baseIH partIH =>
    rcases written with ⟨whole, localPart⟩
    have operands := glue_accepted accepted
    have baseEq := baseIH whole (fun next step => terminal _ (.glueBase formed (part.fill localPart) step)) operands.1
    have partEq := partIH localPart (fun next step => terminal _ (.gluePart formed (base.fill whole) step)) operands.2
    change CutSource.glue formed (base.fill whole) (part.fill localPart) =
      .glue formed (base.fill (base.normal whole)) (part.fill (part.normal localPart))
    exact congr (congrArg (CutSource.glue formed) baseEq) partEq
  | compose guards cap walls capIH wallIH =>
    rcases written with ⟨family, lower, sides⟩
    have operands := kan_accepted accepted
    let wallTerms := fun i => (walls i).fill (sides i)
    have familyReady : UniverseReduction.Normal family :=
      fun next step => terminal _ (.root (.inr (.compose (cap.fill lower) guards wallTerms step)))
    have capEq := capIH lower (fun next step => terminal _ (.composeCap family guards wallTerms step)) operands.1
    have rows : wallTerms = fun i => (walls i).fill ((walls i).normal (sides i)) :=
      funext fun i => wallIH i (sides i)
        (fun next step => terminal _ (ContextStep.composeAtWall family (cap.fill lower) guards wallTerms i step))
        (operands.2 i)
    change CutSource.compose family (cap.fill lower) guards wallTerms =
      .compose (UniverseReduction.normalize family) (cap.fill (cap.normal lower)) guards
        (fun i => (walls i).fill ((walls i).normal (sides i)))
    exact congr (congrFun (congr (congrArg CutSource.compose (UniverseReduction.normalize_fixed familyReady).symm)
      capEq) guards) rows

theorem checkTypedConversion_iff (host : Host) (frame : ComputedBranchFrame scope decls) (first next : frame.Fill)
    {reading : SurfaceReading scope} :
    frame.checkTypedConversion host first next = some reading ↔ frame.CheckedCommonResult host first next reading := by
  refine ⟨frame.checkTypedConversion_sound host first next, ?_⟩
  rintro ⟨common, firstPath, nextPath, terminal, accepted⟩
  obtain ⟨actual, rfl⟩ := frame.represents_after firstPath ⟨first, rfl⟩
  have firstConvert : SourceConversion (computedPathAnnotationRules host) (frame.fill first) (frame.fill actual) :=
    firstPath.lift id (fun step => .single (.inl step))
  have nextConvert : SourceConversion (computedPathAnnotationRules host) (frame.fill next) (frame.fill actual) :=
    nextPath.lift id (fun step => .single (.inl step))
  have same := frame.checkConversion_necessary (firstConvert.trans nextConvert.reverse)
  have commonNormal := frame.checkConversion_normal_eq (frame.checkConversion_necessary firstConvert)
  have literal := (congrArg frame.fill commonNormal).trans
    (frame.eq_normal_of_terminal actual terminal ⟨reading, accepted⟩).symm
  rw [checkTypedConversion, ite_eq_left same, literal]
  exact accepted.accepts

end ComputedBranchFrame

namespace MixedBranchExample

open BoundSides (Dimension)
open Lexical (SubstitutionContext)
open PresheafNat (terminal fibrantNat)
open PathConfluenceObstruction (registry eqIso)
open ComputedPathSpine (Steps)

private abbrev axis := Telescope.dimension (Telescope.empty terminal)
private def declsAtAxis := VariableDeclarations.default axis
private def negative : Dimension axis.dimensionCount := .literal ⟨0, by decide⟩ false
private def positive : Dimension axis.dimensionCount := .literal ⟨0, by decide⟩ true

private def terminalMap (context : Presheaf.{0}) : Map context terminal := ⟨fun _ => (), fun _ _ => rfl⟩
private def natAt (context : Presheaf.{0}) : Small context := fibrantNat.reindex (terminalMap context)

private theorem natAlong {before after : Presheaf.{0}} (change : Map after before) :
    natAt after = (natAt before).reindex change := by
  symm
  change (fibrantNat.reindex (terminalMap before)).reindex change = fibrantNat.reindex (terminalMap after)
  rw [fibrantNat.reindex_compose]
  exact congrArg fibrantNat.reindex (Map.equal_of_apply_eq fun _ => rfl)

private def numeral (scope : Telescope context count) (label : Nat) : SurfaceReading scope :=
  let member : Section (natAt context) := ⟨⟨fun site => ⟨site, label⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
  .ofDecorated (.given (.given (natAt context)) member)

private noncomputable def fixtureHost : Host where
  lexical := {
    conversions := registry
    typeName {context} {_} _ label := if label = 0 then some ⟨natAt context, .given (natAt context)⟩ else none
    termName scope label := some (numeral scope label)
    pathHead _ := none
    pathBoundary _ := none
    glueBoundary _ := none
    kanBoundary _ _ := none }
  name _ _ := none
  meaning _ _ _ := none
  extension {_} {_} _ {_} {_} _ _ := none

private def selected (reading : SurfaceReading scope) {type : Small context} (form : Derivation context type)
    (same : reading.type = type) : SurfaceAt scope form :=
  ⟨_, .convert form (eqIso same) reading.term, rfl⟩

private theorem select_query (reading : SurfaceReading scope) {type : Small context}
    (form : Derivation context type) (same : reading.type = type) :
    registry.query reading.formation form = some (eqIso same) := by
  classical
  change (if exactType : reading.type = type then some (eqIso exactType) else none) = _
  rw [dite_eq_left same]

private theorem select_exact (reading : SurfaceReading scope) {type : Small context}
    (form : Derivation context type) (same : reading.type = type) :
    reading.coerce registry form = some (selected reading form same) :=
  (reading.coerce_exact registry form _).mpr ⟨eqIso same, select_query reading form same, rfl⟩

private def plain (scope : Telescope context count) (decls : VariableDeclarations scope) (label : Nat) :
    ComputedPathSpine scope decls := .typeLeaf (.name 0) (.name label)

private def plainRead (scope : Telescope context count) (label : Nat) : SurfaceReading scope :=
  .ofDecorated (selected (numeral scope label) (.given (natAt context)) rfl).term

private theorem plainAccepted (scope : Telescope context count) (decls : VariableDeclarations scope)
    (label : Nat) : Derives fixtureHost (plain scope decls label).toSource (plainRead scope label) := by
  have annotation : Forms fixtureHost scope decls (.name (kind := .formation) 0)
      ⟨⟨natAt context, .given (natAt context)⟩, none⟩ := .typeName rfl
  have named : Lexical.Synthesizes fixtureHost.lexical scope decls (.name label) (numeral scope label) := .name rfl
  have checked : Lexical.Checks fixtureHost.lexical scope decls (.name label)
      ⟨⟨natAt context, .given (natAt context)⟩, none⟩
      (selected (numeral scope label) (.given (natAt context)) rfl) :=
    .convert named (select_query (numeral scope label) (.given (natAt context)) rfl)
  exact .ascribe annotation checked

private def head : Derivation (Russell.UATransport.intervalProduct terminal)
    (natAt (Russell.UATransport.intervalProduct terminal)) := .given _
private def tail : Derivation (natAt (Russell.UATransport.intervalProduct terminal)).family.total
    (natAt (natAt (Russell.UATransport.intervalProduct terminal)).family.total) := .given _

private def frame : ComputedBranchFrame axis declsAtAxis := .pair head tail .spine .spine

private def left : ComputedPathSpine axis.dimension declsAtAxis.dimensionExtension :=
  plain axis.dimension declsAtAxis.dimensionExtension 7
private def right : ComputedPathSpine axis declsAtAxis := plain axis declsAtAxis 8
private def expanded : ComputedPathSpine axis declsAtAxis := .typeLeaf (.decode (.quote (.name 0))) (.name 8)
private def start : frame.Fill := (ComputedPathSpine.applyPath negative left, expanded)
private def betaBranch : frame.Fill := (ComputedPathSpine.cutAt negative left, expanded)
private def annotationBranch : frame.Fill := (ComputedPathSpine.applyPath negative left, right)
private def common : frame.Fill := (ComputedPathSpine.cutAt negative left, right)
private def changedSign : frame.Fill := (ComputedPathSpine.cutAt positive left, right)

#guard frame.checkConversion betaBranch annotationBranch
#guard !(frame.checkConversion betaBranch changedSign)

private theorem commonAccepted : ∃ reading, Derives fixtureHost (frame.fill common) reading := by
  let ctx := SubstitutionContext.singleDimension declsAtAxis negative
  let cutRead := (plainRead axis.dimension 7).pull axis ctx.geometry.map
  let rightRead := plainRead axis 8
  have leftAt : Derives fixtureHost (.cut ctx left.toSource) cutRead :=
    .cut (plainAccepted axis.dimension declsAtAxis.dimensionExtension 7)
  have rightAt : Derives fixtureHost right.toSource rightRead := plainAccepted axis declsAtAxis 8
  have leftType : cutRead.type = (natAt (Russell.UATransport.intervalProduct terminal)) :=
    (natAlong ctx.geometry.map).symm
  let selectedLeft := selected cutRead head leftType
  let rightForm := Derivation.pull tail selectedLeft.member.member
  have rightType : rightRead.type = (natAt
      (natAt (Russell.UATransport.intervalProduct terminal)).family.total).reindex selectedLeft.member.member :=
    natAlong selectedLeft.member.member
  exact ⟨_, .pair leftAt (select_exact cutRead head leftType) rightAt (select_exact rightRead rightForm rightType)⟩

/-- The left computed Path contracts at the negative coordinate
independently of the other operand's actual quotation step. -/
theorem independent_pair_diamond :
    ContextStep (computedPathAnnotationRules fixtureHost) (frame.fill start) (frame.fill betaBranch) ∧
    ContextStep (computedPathAnnotationRules fixtureHost) (frame.fill start) (frame.fill annotationBranch) ∧
    ContextStep (computedPathAnnotationRules fixtureHost) (frame.fill betaBranch) (frame.fill common) ∧
    ContextStep (computedPathAnnotationRules fixtureHost) (frame.fill annotationBranch) (frame.fill common) := by
  have beta : ContextStep (computedPathAnnotationRules fixtureHost)
      (.pathApply (.pathAbstract left.toSource) negative)
      (.cut (SubstitutionContext.singleDimension declsAtAxis negative) left.toSource) :=
    .root (.inl (.beta (plainAccepted axis.dimension declsAtAxis.dimensionExtension 7) negative))
  have annotation : ContextStep (computedPathAnnotationRules fixtureHost) expanded.toSource right.toSource :=
    .root (.inr (.ascribe (.name 8) (.decodeQuote (.name 0))))
  exact ⟨.pairLeft head tail expanded.toSource beta,
    .pairRight head tail (.pathApply (.pathAbstract left.toSource) negative) annotation,
    .pairRight head tail (.cut (SubstitutionContext.singleDimension declsAtAxis negative) left.toSource) annotation,
    .pairLeft head tail right.toSource beta⟩

/-- The actual two branches compare at their checked common terminal
pair, retaining the second operand's selected dependent fibre. -/
theorem independent_pair_check :
    ∃ reading, frame.checkTypedConversion fixtureHost betaBranch annotationBranch = some reading ∧
      Derives fixtureHost (frame.fill common) reading := by
  obtain ⟨reading, accepted⟩ := commonAccepted
  obtain ⟨_, _, fromBeta, fromAnnotation⟩ := independent_pair_diamond
  refine ⟨reading, (frame.checkTypedConversion_iff fixtureHost betaBranch annotationBranch).mpr ?_, accepted⟩
  exact ⟨frame.fill common, .single fromBeta, .single fromAnnotation, frame.normal_terminal start, accepted⟩

end MixedBranchExample

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

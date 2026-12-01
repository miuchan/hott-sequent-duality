import CubicalSignatureIndependentRawMergeMorphisms

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction

open DeclarativeRaw (Assembly)
open DeclarativeRaw.Named (Names)
open Signature LedgerIteration ConstructorCharts ScheduledTarget
open FiniteAppendTower (Stage Step)

universe m

namespace CertifiedMergeHistory

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}

set_option hygiene false in
local notation "StageType" => Stage (VarLabel := VarLabel) (Token := Token) C sorts sortEq Assembly.classical

variable {earlier : StageType}

set_option hygiene false in
local notation "Fresh(" left "," right ")" => PointwiseCompiler.headers (BinaryRawMerge.jointHeaderReads left right)
set_option hygiene false in
local notation "Joint(" left "," right ")" =>
  (Table.appendChecked earlier.table (Table.append left.table right.table) sorts earlier.compiled.headers (Fresh(left, right))).signature

/-- Every join supplies the actual combined compiler's scope and guard
    evidence. The previously accepted branches determine its raw body. -/
structure JoinEvidence (left right : Step earlier) where
  policy : DeclarativeRaw.Named.Source.GuardPolicy (sig := Joint(left, right)) C
  overlaps : SharedPolicy.SharedSupport earlier.compiled.headers (Fresh(left, right)) Assembly.classical Assembly.classical_complete
    (earlier.policy earlier.compiled.headers)
  coverage : SharedPolicy.Coverage
  reads : (BinaryRawMerge.request left right policy overlaps coverage).NewReadings
  guards : (BinaryRawMerge.request left right policy overlaps coverage).Demands reads

namespace JoinEvidence

variable {left right : Step earlier} (joint : JoinEvidence left right)

noncomputable def out : Step earlier := BinaryRawMerge.accepted left right joint.reads joint.guards

/-- Every stored join rechecks its actual raw body under the scoped
    guard policy used in the merged compiler. -/
theorem compiler_exact :
    let request := BinaryRawMerge.request left right joint.policy joint.overlaps joint.coverage
    Independent.check request.written sortEq Assembly.classical request.joinedPolicy = some joint.out.next.compiled :=
  BinaryRawMerge.compiler_exact left right joint.reads joint.guards

variable {X Y : Diagram.{m,m,m} J}

noncomputable def leftRows (model : joint.out.next.Rows X) : left.next.Rows X :=
  BinaryRawMerge.leftRows left right joint.reads joint.guards model

noncomputable def rightRows (model : joint.out.next.Rows X) : right.next.Rows X :=
  BinaryRawMerge.rightRows left right joint.reads joint.guards model

noncomputable def gluedRows (one : left.next.Rows X) (two : right.next.Rows X) : joint.out.next.Rows X :=
  BinaryRawMerge.glueRows left right joint.reads joint.guards one two

theorem left_reduct (model : joint.out.next.Rows X) :
    left.reduct (joint.leftRows model) = joint.out.reduct model :=
  BinaryRawMerge.left_reduct left right joint.reads joint.guards model

theorem right_reduct (model : joint.out.next.Rows X) :
    right.reduct (joint.rightRows model) = joint.out.reduct model :=
  BinaryRawMerge.right_reduct left right joint.reads joint.guards model

theorem left_glued (one : left.next.Rows X) (two : right.next.Rows X) :
    joint.leftRows (joint.gluedRows one two) = one :=
  BinaryRawMerge.left_glue left right joint.reads joint.guards one two

theorem right_glued (one : left.next.Rows X) (two : right.next.Rows X) (same : left.reduct one = right.reduct two) :
    joint.rightRows (joint.gluedRows one two) = two :=
  BinaryRawMerge.right_glue left right joint.reads joint.guards one two same

theorem glued_restrict (model : joint.out.next.Rows X) :
    joint.gluedRows (joint.leftRows model) (joint.rightRows model) = model :=
  BinaryRawMerge.glue_restrict left right joint.reads joint.guards model

theorem full_iff (model : joint.out.next.Rows X) :
    joint.out.next.Full model ↔ left.next.Full (joint.leftRows model) ∧ right.next.Full (joint.rightRows model) :=
  BinaryRawMerge.actual_full_iff left right joint.reads joint.guards model

theorem strict_iff {source : joint.out.next.Rows X} {target : joint.out.next.Rows Y} {map : DiagramMap X Y} :
    Nonempty (DemandInterpretation.Map source target map) ↔
      Nonempty (DemandInterpretation.Map (joint.leftRows source) (joint.leftRows target) map) ∧
      Nonempty (DemandInterpretation.Map (joint.rightRows source) (joint.rightRows target) map) :=
  BinaryRawMerge.strict_on_branches_iff left right joint.reads joint.guards

end JoinEvidence

/-- An acceptance tree over a fixed common original stage. Its output
    is the actual compiled append at the root. -/
inductive Tree : Step earlier → Type (m+1) where
  | leaf (step : Step earlier) : Tree step
  | merge {left right : Step earlier} (one : Tree left) (two : Tree right) (joint : JoinEvidence left right) :
      Tree joint.out

namespace Tree

variable {step : Step earlier} {X Y : Diagram.{m,m,m} J}

def Leaves : {step : Step earlier} → Tree step → Type
  | _, .leaf _ => Unit
  | _, .merge one two _ => Leaves one ⊕ Leaves two

def leafStep : {step : Step earlier} → (tree : Tree step) → tree.Leaves → Step earlier
  | _, .leaf step => fun _ => step
  | _, .merge one two _ => fun pos => match pos with
    | Sum.inl pos => one.leafStep pos
    | Sum.inr pos => two.leafStep pos

noncomputable def restrictRows : {step : Step earlier} → (tree : Tree step) → (rows : step.next.Rows X) →
    (pos : tree.Leaves) → (tree.leafStep pos).next.Rows X
  | _, .leaf _ => fun rows _ => rows
  | _, .merge one two joint => fun rows pos => match pos with
    | Sum.inl pos => one.restrictRows (joint.leftRows rows) pos
    | Sum.inr pos => two.restrictRows (joint.rightRows rows) pos

theorem restrict_reduct (tree : Tree step) (rows : step.next.Rows X) (pos : tree.Leaves) :
    (tree.leafStep pos).reduct (tree.restrictRows rows pos) = step.reduct rows := by
  induction tree with
  | leaf _ => rfl
  | merge one two joint oneIH twoIH =>
    rcases pos with pos | pos
    · exact (oneIH (joint.leftRows rows) pos).trans (joint.left_reduct rows)
    · exact (twoIH (joint.rightRows rows) pos).trans (joint.right_reduct rows)

theorem full_iff (tree : Tree step) (rows : step.next.Rows X) :
    step.next.Full rows ↔ ∀ pos, (tree.leafStep pos).next.Full (tree.restrictRows rows pos) := by
  induction tree with
  | leaf _ =>
    exact ⟨fun full _ => full, fun full => full ()⟩
  | merge one two joint oneIH twoIH =>
    refine (joint.full_iff rows).trans ?_
    constructor
    · intro full pos
      rcases pos with pos | pos
      · exact (oneIH (joint.leftRows rows)).mp full.1 pos
      · exact (twoIH (joint.rightRows rows)).mp full.2 pos
    · intro full
      exact ⟨(oneIH _).mpr (fun pos => full (.inl pos)), (twoIH _).mpr (fun pos => full (.inr pos))⟩

/-- Row structures on the root are determined by restriction to all
    leaves, with repeated leaf occurrences kept at their actual routes. -/
theorem rows_ext (tree : Tree step) {first next : step.next.Rows X}
    (same : ∀ pos, tree.restrictRows first pos = tree.restrictRows next pos) : first = next := by
  induction tree with
  | leaf _ => exact same ()
  | merge one two joint oneIH twoIH =>
    have atLeft := oneIH (first := joint.leftRows first) (next := joint.leftRows next) (fun pos => same (.inl pos))
    have atRight := twoIH (first := joint.rightRows first) (next := joint.rightRows next) (fun pos => same (.inr pos))
    calc
      first = joint.gluedRows (joint.leftRows first) (joint.rightRows first) := (joint.glued_restrict first).symm
      _ = joint.gluedRows (joint.leftRows next) (joint.rightRows next) := by rw [atLeft, atRight]
      _ = next := joint.glued_restrict next

noncomputable def glueRows : {step : Step earlier} → (tree : Tree step) →
    (∀ pos, (tree.leafStep pos).next.Rows X) → step.next.Rows X
  | _, .leaf _, rows => rows ()
  | _, .merge one two joint, rows =>
    joint.gluedRows (one.glueRows (fun pos => rows (.inl pos))) (two.glueRows (fun pos => rows (.inr pos)))

theorem glued_rows (tree : Tree step) (old : earlier.Rows X)
    (rows : ∀ pos, (tree.leafStep pos).next.Rows X)
    (agrees : ∀ pos, (tree.leafStep pos).reduct (rows pos) = old) :
    (∀ pos, tree.restrictRows (tree.glueRows rows) pos = rows pos) ∧
      step.reduct (tree.glueRows rows) = old := by
  induction tree with
  | leaf _ =>
    exact ⟨fun | () => rfl, agrees ()⟩
  | merge one two joint oneIH twoIH =>
    let left := one.glueRows (fun pos => rows (.inl pos))
    let right := two.glueRows (fun pos => rows (.inr pos))
    obtain ⟨leftExact, leftOld⟩ := oneIH (fun pos => rows (.inl pos)) (fun pos => agrees (.inl pos))
    obtain ⟨rightExact, rightOld⟩ := twoIH (fun pos => rows (.inr pos)) (fun pos => agrees (.inr pos))
    have first := joint.left_glued left right
    have next := joint.right_glued left right (leftOld.trans rightOld.symm)
    constructor
    · intro pos
      rcases pos with pos | pos
      · exact (congrArg (fun current => one.restrictRows current pos) first).trans (leftExact pos)
      · exact (congrArg (fun current => two.restrictRows current pos) next).trans (rightExact pos)
    · exact (joint.left_reduct (joint.gluedRows left right)).symm.trans
        ((congrArg (fun child => Step.reduct _ child) first).trans leftOld)

/-- The same-carrier full model with these exact leaf rows exists
    precisely when each leaf is full over the same specified old rows. -/
theorem full_glue_iff (tree : Tree step) (old : earlier.Rows X)
    (rows : ∀ pos, (tree.leafStep pos).next.Rows X) :
    (∀ pos, (tree.leafStep pos).next.Full (rows pos) ∧ (tree.leafStep pos).reduct (rows pos) = old) ↔
      ∃ model : step.next.Rows X, step.next.Full model ∧ step.reduct model = old ∧
        (∀ pos, tree.restrictRows model pos = rows pos) ∧
        ∀ other, (∀ pos, tree.restrictRows other pos = rows pos) → other = model := by
  constructor
  · intro atLeaves
    let model := tree.glueRows rows
    obtain ⟨restrictions, reduct⟩ := tree.glued_rows old rows (fun pos => (atLeaves pos).2)
    have full : step.next.Full model := (tree.full_iff model).mpr
      (fun pos => (restrictions pos).symm ▸ (atLeaves pos).1)
    exact ⟨model, full, reduct, restrictions, fun other seen =>
      tree.rows_ext (fun pos => (seen pos).trans (restrictions pos).symm)⟩
  · rintro ⟨model, full, reduct, restrictions, _⟩ pos
    exact ⟨(restrictions pos) ▸ (tree.full_iff model).mp full pos,
      (congrArg (fun found => (tree.leafStep pos).reduct found) (restrictions pos)).symm.trans
        ((tree.restrict_reduct model pos).trans reduct)⟩

/-- The strictness of a fixed diagram map is detectable at all actual
    leaf restrictions of its source and target. -/
theorem strict_iff (tree : Tree step)
    {source : step.next.Rows X} {target : step.next.Rows Y} {map : DiagramMap X Y} :
    Nonempty (DemandInterpretation.Map source target map) ↔
      ∀ pos, Nonempty (DemandInterpretation.Map (tree.restrictRows source pos) (tree.restrictRows target pos) map) := by
  induction tree with
  | leaf _ => exact ⟨fun strict _ => strict, fun strict => strict ()⟩
  | merge one two joint oneIH twoIH =>
    refine joint.strict_iff.trans ?_
    constructor
    · intro strict pos
      rcases pos with pos | pos
      · exact oneIH.mp strict.1 pos
      · exact twoIH.mp strict.2 pos
    · intro strict
      exact ⟨oneIH.mpr (fun pos => strict (.inl pos)), twoIH.mpr (fun pos => strict (.inr pos))⟩

/-- The root's actual relative completion is initial when the strictness
    test is given entirely at the leaf models and the original seed. -/
theorem initial_over_leaves (tree : Tree step) (seed : earlier.Rows X) (old : earlier.Rows Y)
    (rows : ∀ pos, (tree.leafStep pos).next.Rows Y)
    (valid : ∀ pos, (tree.leafStep pos).next.Full (rows pos) ∧ (tree.leafStep pos).reduct (rows pos) = old)
    (base : DiagramMap X Y) (keepsSeed : DemandInterpretation.Map seed old base) :
    let completed := AcceptedModel.rows step.accepted seed
    ∃ map : DiagramMap (AcceptedModel.Free step.accepted seed) Y,
      (∀ pos, Nonempty (DemandInterpretation.Map (tree.restrictRows completed pos) (rows pos) map)) ∧
      composeMap (AcceptedModel.unit step.accepted seed) map = base ∧
      ∀ other, (∀ pos, Nonempty (DemandInterpretation.Map (tree.restrictRows completed pos) (rows pos) other)) →
        composeMap (AcceptedModel.unit step.accepted seed) other = base → other = map := by
  obtain ⟨model, full, reduct, restrictions, _⟩ := (tree.full_glue_iff old rows).mp valid
  obtain ⟨map, strict, agrees, unique⟩ := Relative.initial
    (whole := step.accepted.scope) (guards := step.accepted.guards)
    model full.1 full.2 base (reduct.symm ▸ keepsSeed)
  have atLeaves := (tree.strict_iff (map := map)).mp strict
  refine ⟨map, fun pos => (restrictions pos) ▸ atLeaves pos, agrees, ?_⟩
  intro other precise same
  obtain ⟨joined⟩ := (tree.strict_iff (map := other)).mpr (fun pos => (restrictions pos).symm ▸ precise pos)
  exact unique other joined same

end Tree

/-- A finite list in reverse registration order. At a join, both
    branch references point into the checked prefix and may be shared
    with other joins. The stored output is exactly the compiler result. -/
inductive Network : List (Step earlier) → Type (m+1) where
  | empty : Network []
  | leaf {prior : List (Step earlier)} (network : Network prior) (step : Step earlier) :
      Network (step :: prior)
  | merge {prior : List (Step earlier)} (network : Network prior) (left right : Fin prior.length)
      (joint : JoinEvidence (prior.get left) (prior.get right)) :
      Network (joint.out :: prior)

namespace Network

variable {X Y : Diagram.{m,m,m} J} {history : List (Step earlier)}

abbrev Rows (history : List (Step earlier)) (X : Diagram.{m,m,m} J) :=
  ∀ vertex : Fin history.length, (history.get vertex).next.Rows X

/-- A branch may be inspected by the actual finite routes that lead to
    this vertex, retaining all reused branch occurrences. -/
def routes : {history : List (Step earlier)} → Network history → (vertex : Fin history.length) →
    Tree (history.get vertex)
  | _, .empty => fun vertex => Fin.elim0 vertex
  | _, .leaf prior step => fun vertex =>
    Fin.cases (.leaf step) (fun i => prior.routes i) vertex
  | _, .merge prior left right joint => fun vertex =>
    Fin.cases (.merge (prior.routes left) (prior.routes right) joint) (fun i => prior.routes i) vertex

/-- Input rows are given exactly once at each registered leaf.
    Joins share the same actual assignments through their addresses. -/
def Inputs : {history : List (Step earlier)} → Network history → Diagram.{m,m,m} J → Type (m+1)
  | _, .empty, _ => PUnit
  | _, .leaf prior step, X => Inputs prior X × step.next.Rows X
  | _, .merge prior _ _ _, X => Inputs prior X

noncomputable def fill : {history : List (Step earlier)} → (network : Network history) → network.Inputs X → Rows history X
  | _, .empty => fun _ vertex => Fin.elim0 vertex
  | _, .leaf prior _ => fun given vertex =>
    Fin.cases given.2 (prior.fill given.1) vertex
  | _, .merge prior left right joint => fun given vertex =>
    let computed := prior.fill given
    Fin.cases (joint.gluedRows (computed left) (computed right)) computed vertex

def InputsOK : {history : List (Step earlier)} → (network : Network history) → earlier.Rows X → network.Inputs X → Prop
  | _, .empty => fun _ _ => True
  | _, .leaf prior step => fun old given =>
    prior.InputsOK old given.1 ∧ step.next.Full given.2 ∧ step.reduct given.2 = old
  | _, .merge prior _ _ _ => fun old given => prior.InputsOK old given

/-- A table realizes a history if it agrees with each assigned leaf and
    satisfies both exact restriction equations at every actual join. -/
def Matches : {history : List (Step earlier)} → (network : Network history) → network.Inputs X → Rows history X → Prop
  | _, .empty => fun _ _ => True
  | _, .leaf prior _ => fun given values =>
    prior.Matches given.1 (fun vertex => values vertex.succ) ∧ values 0 = given.2
  | _, .merge prior left right joint => fun given values =>
    prior.Matches given (fun vertex => values vertex.succ) ∧
      joint.leftRows (values 0) = values left.succ ∧ joint.rightRows (values 0) = values right.succ

theorem fill_exact (network : Network history) (old : earlier.Rows X) (given : network.Inputs X)
    (valid : network.InputsOK old given) :
    network.Matches given (network.fill given) ∧
      ∀ vertex, (history.get vertex).next.Full (network.fill given vertex) ∧
        (history.get vertex).reduct (network.fill given vertex) = old := by
  induction network with
  | empty =>
    exact ⟨True.intro, fun vertex => Fin.elim0 vertex⟩
  | leaf prior step ih =>
    obtain ⟨oldMatches, exact⟩ := ih given.1 valid.1
    exact ⟨⟨oldMatches, rfl⟩, fun vertex => Fin.cases valid.2 exact vertex⟩
  | merge prior left right joint ih =>
    obtain ⟨oldMatches, exact⟩ := ih given valid
    let one := prior.fill given left
    let two := prior.fill given right
    let glued := joint.gluedRows one two
    have atLeft := joint.left_glued one two
    have atRight := joint.right_glued one two ((exact left).2.trans (exact right).2.symm)
    have full : joint.out.next.Full glued := (joint.full_iff glued).mpr
      ⟨atLeft.symm ▸ (exact left).1, atRight.symm ▸ (exact right).1⟩
    have reduct : joint.out.reduct glued = old :=
      (joint.left_reduct glued).symm.trans ((congrArg (fun rows => Step.reduct _ rows) atLeft).trans (exact left).2)
    exact ⟨⟨oldMatches, atLeft, atRight⟩, fun vertex => Fin.cases ⟨full, reduct⟩ exact vertex⟩

theorem matches_unique (network : Network history) (given : network.Inputs X)
    (one two : Rows history X) (atOne : network.Matches given one) (atTwo : network.Matches given two) :
    one = two := by
  induction network with
  | empty =>
    funext vertex
    exact Fin.elim0 vertex
  | leaf prior step ih =>
    have previous := ih given.1 _ _ atOne.1 atTwo.1
    funext vertex
    exact Fin.cases (atOne.2.trans atTwo.2.symm) (congrFun previous) vertex
  | merge prior left right joint ih =>
    have previous := ih given _ _ atOne.1 atTwo.1
    have oneLeft : joint.leftRows (one 0) = joint.leftRows (two 0) :=
      atOne.2.1.trans ((congrFun previous left).trans atTwo.2.1.symm)
    have oneRight : joint.rightRows (one 0) = joint.rightRows (two 0) :=
      atOne.2.2.trans ((congrFun previous right).trans atTwo.2.2.symm)
    have sameGlue : joint.gluedRows (joint.leftRows (one 0)) (joint.rightRows (one 0)) =
        joint.gluedRows (joint.leftRows (two 0)) (joint.rightRows (two 0)) := by rw [oneLeft, oneRight]
    have actual : one 0 = two 0 :=
      (joint.glued_restrict (one 0)).symm.trans (sameGlue.trans (joint.glued_restrict (two 0)))
    funext vertex
    exact Fin.cases actual (congrFun previous) vertex

theorem reflects_inputs (network : Network history) (old : earlier.Rows X) (given : network.Inputs X)
    (values : Rows history X) (realizes : network.Matches given values)
    (valid : ∀ vertex, (history.get vertex).next.Full (values vertex) ∧ (history.get vertex).reduct (values vertex) = old) :
    network.InputsOK old given := by
  induction network with
  | empty => exact True.intro
  | leaf prior step ih =>
    exact ⟨ih given.1 (fun vertex => values vertex.succ) realizes.1 (fun vertex => valid vertex.succ),
      realizes.2 ▸ valid 0⟩
  | merge prior left right joint ih =>
    exact ih given (fun vertex => values vertex.succ) realizes.1 (fun vertex => valid vertex.succ)

/-- The DAG has exactly one full table on this carrier over the given
    common reduct whenever its supplied leaf assignments are full
    over that reduct. Every stored edge is a literal row restriction. -/
theorem full_tables_iff (network : Network history) (old : earlier.Rows X) (given : network.Inputs X) :
    network.InputsOK old given ↔
      ∃ values : Rows history X, network.Matches given values ∧
        (∀ vertex, (history.get vertex).next.Full (values vertex) ∧ (history.get vertex).reduct (values vertex) = old) ∧
        ∀ other, network.Matches given other → other = values := by
  constructor
  · intro valid
    obtain ⟨realizes, full⟩ := network.fill_exact old given valid
    exact ⟨network.fill given, realizes, full, fun other prior => network.matches_unique given other _ prior realizes⟩
  · rintro ⟨values, realizes, full, _⟩
    exact network.reflects_inputs old given values realizes full

theorem vertex_map_iff (network : Network history) (vertex : Fin history.length)
    {source : (history.get vertex).next.Rows X} {target : (history.get vertex).next.Rows Y} {map : DiagramMap X Y} :
    Nonempty (DemandInterpretation.Map source target map) ↔
      let tree := network.routes vertex
      ∀ pos, Nonempty (DemandInterpretation.Map (tree.restrictRows source pos) (tree.restrictRows target pos) map) :=
  (network.routes vertex).strict_iff

/-- One fixed diagram map preserves the supplied rows at each
    registered input vertex. Joins carry no new map inputs. -/
def InputStrict (map : DiagramMap X Y) :
    {history : List (Step earlier)} → (network : Network history) → network.Inputs X → network.Inputs Y → Prop
  | _, .empty => fun _ _ => True
  | _, .leaf prior _ => fun first next =>
    InputStrict map prior first.1 next.1 ∧ Nonempty (DemandInterpretation.Map first.2 next.2 map)
  | _, .merge prior _ _ _ => InputStrict map prior

/-- A fixed diagram map is strict at every vertex of the shared table
    precisely when it is strict on each of the assigned inputs. -/
theorem fill_map_iff (network : Network history) {oldX : earlier.Rows X} {oldY : earlier.Rows Y}
    (source : network.Inputs X) (target : network.Inputs Y) (map : DiagramMap X Y)
    (sourceOK : network.InputsOK oldX source) (targetOK : network.InputsOK oldY target) :
    network.InputStrict map source target ↔ ∀ vertex, Nonempty
      (DemandInterpretation.Map (network.fill source vertex) (network.fill target vertex) map) := by
  induction network with
  | empty =>
    exact ⟨fun _ vertex => Fin.elim0 vertex, fun _ => True.intro⟩
  | leaf prior step ih =>
    have previous := ih source.1 target.1 sourceOK.1 targetOK.1
    constructor
    · intro agrees vertex
      exact Fin.cases agrees.2 (previous.mp agrees.1) vertex
    · intro exact
      exact ⟨previous.mpr (fun vertex => exact vertex.succ), exact 0⟩
  | merge prior left right joint ih =>
    have previous := ih source target sourceOK targetOK
    let current := Network.merge prior left right joint
    have firstEdges := (current.fill_exact oldX source sourceOK).1
    have nextEdges := (current.fill_exact oldY target targetOK).1
    constructor
    · intro agrees vertex
      let oldMaps := previous.mp agrees
      have atRoot : Nonempty (DemandInterpretation.Map (current.fill source 0) (current.fill target 0) map) :=
        joint.strict_iff.mpr ⟨firstEdges.2.1.symm ▸ nextEdges.2.1.symm ▸ oldMaps left,
          firstEdges.2.2.symm ▸ nextEdges.2.2.symm ▸ oldMaps right⟩
      exact Fin.cases atRoot oldMaps vertex
    · intro exact
      exact previous.mpr (fun vertex => exact vertex.succ)

/-- The two incoming branches of a join, and the existing edges
    retained when another vertex is registered. -/
inductive Edge : {history : List (Step earlier)} → Network history → Fin history.length → Fin history.length → Type (m+1) where
  | left {prior : List (Step earlier)} (network : Network prior) (one two : Fin prior.length)
      (joint : JoinEvidence (prior.get one) (prior.get two)) :
      Edge (.merge network one two joint) 0 one.succ
  | right {prior : List (Step earlier)} (network : Network prior) (one two : Fin prior.length)
      (joint : JoinEvidence (prior.get one) (prior.get two)) :
      Edge (.merge network one two joint) 0 two.succ
  | pastLeaf {prior : List (Step earlier)} {network : Network prior} {src dest : Fin prior.length}
      (edge : Edge network src dest) (added : Step earlier) :
      Edge (.leaf network added) src.succ dest.succ
  | pastMerge {prior : List (Step earlier)} {network : Network prior} {src dest : Fin prior.length}
      (edge : Edge network src dest) (one two : Fin prior.length) (joint : JoinEvidence (prior.get one) (prior.get two)) :
      Edge (.merge network one two joint) src.succ dest.succ

namespace Edge

noncomputable def restrict :
    {history : List (Step earlier)} → {network : Network history} → {src dest : Fin history.length} →
    Edge network src dest → (history.get src).next.Rows X → (history.get dest).next.Rows X
  | _, _, _, _, .left _ _ _ joint => joint.leftRows
  | _, _, _, _, .right _ _ _ joint => joint.rightRows
  | _, _, _, _, .pastLeaf edge _ => edge.restrict
  | _, _, _, _, .pastMerge edge _ _ _ => edge.restrict

theorem restrict_exact {network : Network history} {src dest : Fin history.length}
    (edge : Edge network src dest) (given : network.Inputs X) (values : Rows history X)
    (realizes : network.Matches given values) : edge.restrict (values src) = values dest := by
  induction edge with
  | left _ _ _ _ => exact realizes.2.1
  | right _ _ _ _ => exact realizes.2.2
  | pastLeaf edge _ ih => exact ih given.1 (fun pos => values pos.succ) realizes.1
  | pastMerge edge _ _ _ ih => exact ih given (fun pos => values pos.succ) realizes.1

end Edge

/-- Follow a finite directed sequence of exact branch restrictions. -/
inductive Route (network : Network history) : Fin history.length → Fin history.length → Type (m+1) where
  | here (vertex : Fin history.length) : Route network vertex vertex
  | follow {src middle dest : Fin history.length} (edge : Edge network src middle) (tail : Route network middle dest) :
      Route network src dest

namespace Route

variable {network : Network history} {src dest : Fin history.length}

noncomputable def restrict : {src dest : Fin history.length} → Route network src dest →
    (history.get src).next.Rows X → (history.get dest).next.Rows X
  | _, _, .here _ => id
  | _, _, .follow edge tail => fun rows => tail.restrict (edge.restrict rows)

theorem restrict_exact (route : Route network src dest) (given : network.Inputs X)
    (values : Rows history X) (realizes : network.Matches given values) :
    route.restrict (values src) = values dest := by
  induction route with
  | here _ => rfl
  | follow edge tail ih =>
    exact (congrArg tail.restrict (edge.restrict_exact given values realizes)).trans ih

theorem same_destination (one two : Route network src dest) (given : network.Inputs X)
    (values : Rows history X) (realizes : network.Matches given values) :
    one.restrict (values src) = two.restrict (values src) :=
  (one.restrict_exact given values realizes).trans (two.restrict_exact given values realizes).symm

end Route

end Network

end CertifiedMergeHistory

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.AppendConstruction

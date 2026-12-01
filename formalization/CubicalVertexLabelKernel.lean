import CubicalRecursiveKanJudgements
import CubicalRecursiveCircleVertexJoins

namespace NatCubical.Glue.Sections.VertexLabelKernel

open BoundSides (CubeSub Dimension)
open DependentVectors.RecursiveCircle (BooleanVertex booleanVertices mem_booleanVertices booleanVertexSub)
open AnnotatedJudgementCheck (Language CodedMap RawBox Row terminalLanguage)
open RecursiveKanJudgements (Codes Kernel Term Sides)

abbrev Vertex := BooleanVertex
abbrev vertexSub (v : Vertex d) : CubeSub d 0 := booleanVertexSub v

def evaluate (v : Vertex d) : Dimension d → Bool
  | .bottom => false
  | .top => true
  | .literal name positive => if positive then v name else !v name
  | .meet x y => evaluate v x && evaluate v y
  | .join x y => evaluate v x || evaluate v y

theorem evaluate_neg (v : Vertex d) (value : Dimension d) :
    evaluate v value.neg = !(evaluate v value) := by
  induction value with
  | bottom => rfl
  | top => rfl
  | literal name sign => cases sign <;> simp [evaluate, Dimension.neg]
  | meet a b ha hb => simp [Dimension.neg, evaluate, ha, hb]
  | join a b ha hb => simp [Dimension.neg, evaluate, ha, hb]

def pre (sub : CubeSub d e) (v : Vertex e) : Vertex d :=
  fun name => evaluate v (sub name)

theorem evaluate_subst (value : Dimension d) (sub : CubeSub d e) (v : Vertex e) :
    evaluate v (value.subst sub) = evaluate (pre sub v) value := by
  induction value with
  | bottom => rfl
  | top => rfl
  | literal name sign =>
    cases sign <;> simp [Dimension.subst, Dimension.signed, evaluate, pre, evaluate_neg]
  | meet a b ha hb => simp [Dimension.subst, evaluate, ha, hb]
  | join a b ha hb => simp [Dimension.subst, evaluate, ha, hb]

/-- The two signed literals of each name become opposite at a vertex. -/
theorem evaluate_closed (value : Dimension d) (v : Vertex d) (truth : CCHMGeometry.Literal → Bool) :
    ((value.subst (vertexSub v)).erase).eval truth = evaluate v value := by
  induction value with
  | bottom => rfl
  | top => rfl
  | literal name sign =>
    cases sign <;> cases h : v name <;>
      simp [Dimension.subst, Dimension.signed, Dimension.neg, evaluate, booleanVertexSub, CubeSub.fromBasic, h,
        Dimension.erase, CCHMGeometry.Formula.eval]
  | meet a b ha hb => simp [Dimension.subst, Dimension.erase, evaluate, CCHMGeometry.Formula.eval, ha, hb]
  | join a b ha hb => simp [Dimension.subst, Dimension.erase, evaluate, CCHMGeometry.Formula.eval, ha, hb]

theorem pre_congruent {first next : CubeSub d e} (same : CubeEquivalent first next) (v : Vertex e) :
    pre first v = pre next v := by
  funext name
  have equality := (same.after (vertexSub v)) name (fun _ => false)
  exact (evaluate_closed (first name) v _).symm.trans
    (equality.trans (evaluate_closed (next name) v _))

theorem vertex_square (sub : CubeSub d e) (v : Vertex e) :
    CubeEquivalent (sub.thenDo (vertexSub v)) (vertexSub (pre sub v)) := by
  intro name truth
  change ((sub name).subst (vertexSub v)).erase.eval truth = (vertexSub (pre sub v) name).erase.eval truth
  rw [evaluate_closed]
  unfold pre
  generalize h : evaluate v (sub name) = flag
  cases flag <;> simp [vertexSub, booleanVertexSub, CubeSub.fromBasic, Dimension.erase, CCHMGeometry.Formula.eval, h]

private theorem wholeVertex (v : Vertex d) : pre (vertexSub v) Fin.elim0 = v := by
  funext name
  unfold pre
  cases h : v name <;> simp [booleanVertexSub, CubeSub.fromBasic, evaluate, h]

/-- Finite vertex labels with reindexing along actual signed cube maps. -/
abbrev display (a : Type) : Displayed terminalLanguage.family where
  fibre {d} _ := Vertex d → a
  restrict value sub v := value (pre sub v)
  identity value := HEq.rfl
  compose value first next := heq_of_eq (by
    funext v
    apply congrArg value
    funext name
    exact (evaluate_subst (first name) next v).symm)
  congruent := by
    intro d e parameter value first next same
    exact heq_of_eq (funext fun v => congrArg value (pre_congruent same v))

private noncomputable def select (a : Type) (box : Box (display a).projection d) (v : Vertex d) : a := by
  classical
  exact if active : box.extent.holds (vertexSub v) then
    ((box.side.endpoint true).value (vertexSub v) active).2 Fin.elim0
  else box.cap.2 v

/-- Over a vertex, choose the upper side if present and the cap otherwise.
The full side, signed composition and side overlaps are taken from the
actual semantic open box. -/
noncomputable def chosenKan (a : Type) : Kan Cofibrations.original (display a).projection where
  compose box _ := ⟨(), select a box⟩
  atUpper _ _ := Unit.ext _ _
  natural box _ sub := by
    apply Sigma.ext (Unit.ext _ _)
    apply heq_of_eq
    funext v
    classical
    change select a box (pre sub v) = select a (box.pull sub) v
    let x := vertexSub (pre sub v)
    let y := sub.thenDo (vertexSub v)
    have same : CubeEquivalent y x := vertex_square sub v
    by_cases active : box.extent.holds x
    · have there := (box.extent.congruent same).mpr active
      change (if h : box.extent.holds x then
          ((box.side.endpoint true).value x h).2 Fin.elim0 else box.cap.2 (pre sub v)) =
        (if h : box.extent.holds y then
          ((box.side.endpoint true).value y h).2 Fin.elim0 else box.cap.2 (pre sub v))
      rw [dite_eq_left active, dite_eq_left there]
      exact congrArg (fun value => value.2 Fin.elim0) ((box.side.endpoint true).congruent same there active).symm
    · have there := fun h => active ((box.extent.congruent same).mp h)
      change (if h : box.extent.holds x then
          ((box.side.endpoint true).value x h).2 Fin.elim0 else box.cap.2 (pre sub v)) =
        (if h : box.extent.holds y then
          ((box.side.endpoint true).value y h).2 Fin.elim0 else box.cap.2 (pre sub v))
      rw [dite_eq_right active, dite_eq_right there]
  full box _ whole := by
    apply Sigma.ext (Unit.ext _ _)
    apply heq_of_eq
    funext v
    classical
    let q := vertexSub v
    have active : box.extent.holds q := (cube_left_identity q) ▸ (box.extent.stable whole q)
    change select a box v = ((box.side.endpoint true).value CubeSub.identity whole).2 v
    unfold select
    rw [dite_eq_left active]
    have natural := (box.side.endpoint true).natural CubeSub.identity q whole
      (box.extent.stable whole q)
    have atPoint := congrArg (fun value => value.2 Fin.elim0) natural
    change ((box.side.endpoint true).value CubeSub.identity whole).2 (pre q Fin.elim0) =
      ((box.side.endpoint true).value q active).2 Fin.elim0 at atPoint
    rw [wholeVertex] at atPoint
    exact atPoint.symm

noncomputable def family (a : Type) : ScheduledRussellProducts.Small terminalLanguage.family :=
  ⟨display a, chosenKan a⟩


/-- Equality of vertex tables is exact in the finite labelled presheaf. -/
abbrev language (a : Type) [BEq a] [LawfulBEq a] : Language where
  family := (display a).total
  Code d := Vertex d → a
  denote table := ⟨(), table⟩
  rename table sub v := table (pre sub v)
  rename_denote _ _ := rfl
  equal {d} first next := (booleanVertices d).all fun v => first v == next v
  equal_iff {d} first next := by
    rw [List.all_eq_true]
    constructor
    · intro same
      exact congrArg (fun table : Vertex d → a => (⟨(), table⟩ : (display a).total.At d))
        (funext fun v => beq_iff_eq.mp (same v (mem_booleanVertices v)))
    · intro same v _
      exact beq_iff_eq.mpr (congrArg (fun table => table.2 v) same)
  derivation {d} table := .given (family := (display a).total) (⟨(), table⟩ : (display a).total.At d)

def projection (a : Type) [BEq a] [LawfulBEq a] : CodedMap (language a) terminalLanguage where
  map := (display a).projection
  encode _ := ()
  sound _ := rfl

abbrev codes (a : Type) [BEq a] [LawfulBEq a] : Codes terminalLanguage (family a) where
  Code := (language a).Code
  denote := (language a).denote
  rename := (language a).rename
  rename_denote := (language a).rename_denote
  equal := (language a).equal
  equal_iff first next := (language a).equal_iff first next
  encode := (projection a).encode
  sound := (projection a).sound

private def exposed (a : Type) [BEq a] [LawfulBEq a] {d : Nat}
    (v : Vertex d) (row : Row (codes a).language d) : Bool :=
  (GeneratedGuard.face row.guard).check (vertexSub v)

private theorem exposed_iff (a : Type) [BEq a] [LawfulBEq a] {d : Nat}
    (v : Vertex d) (row : Row (codes a).language d) :
    exposed a v row = true ↔ (Extent.formula row.guard).holds (vertexSub v) :=
  GeneratedGuard.check_iff _ _

private theorem upperVertex (v : Vertex d) :
    pre (vertexSub v).lift (pre (CubeSub.close true) Fin.elim0) = Fin.cases true v := by
  funext name
  refine Fin.cases rfl (fun old => ?_) name
  change evaluate _ ((vertexSub v old).subst CubeSub.weaken) = v old
  cases h : v old <;> simp [booleanVertexSub, CubeSub.fromBasic, h, Dimension.subst, evaluate]

/-- Reify the chosen composition by scanning the finite side table
at the current vertex. -/
def reify (a : Type) [BEq a] [LawfulBEq a]
    {d : Nat} (raw : RawBox (codes a).language terminalLanguage d) : Vertex d → a :=
  fun v => match raw.rows.find? (exposed a v) with
    | none => raw.cap v
    | some row => row.line (Fin.cases true v)

theorem reify_exact (a : Type) [BEq a] [LawfulBEq a]
    {d : Nat} (raw : RawBox (codes a).language terminalLanguage d)
    (valid : RawBox.Valid (codes a).projection raw) :
    let checked := raw.certify (codes a).projection ((raw.check_iff (codes a).projection).mpr valid)
    (codes a).denote (reify a raw) = (family a).kan.compose checked.box checked.allowed := by
  intro checked
  apply Sigma.ext (Unit.ext _ _)
  apply heq_of_eq
  funext v
  classical
  change reify a raw v = select a checked.box v
  unfold reify select
  cases found : raw.rows.find? (exposed a v) with
  | none =>
    have inactive : ¬checked.box.extent.holds (vertexSub v) := by
      intro active
      obtain ⟨row, listed, present⟩ := (checked.extent_exact (vertexSub v)).mp active
      exact (List.find?_eq_none.mp found row listed) ((exposed_iff a v row).mpr present)
    rw [dite_eq_right inactive]
    exact (congrArg (fun value => value.2 v) checked.cap_exact).symm
  | some row =>
    have listed := List.mem_of_find?_eq_some found
    have onRow := (exposed_iff a v row).mp (List.find?_some found)
    have active := (checked.extent_exact (vertexSub v)).mpr ⟨row, listed, onRow⟩
    rw [dite_eq_left active]
    have rowValue := checked.row_exact (vertexSub v) active row listed onRow
    change row.line (Fin.cases true v) =
      (checked.box.side.value (vertexSub v) active).2 (pre (CubeSub.close true) Fin.elim0)
    rw [rowValue]
    change row.line (Fin.cases true v) = row.line (pre (vertexSub v).lift (pre (CubeSub.close true) Fin.elim0))
    rw [upperVertex]

/-- Executable finite reification certified against the actual Kan operation. -/
def kernel (a : Type) [BEq a] [LawfulBEq a] : Kernel (codes a) where
  result raw _ := reify a raw
  result_exact := reify_exact a

mutual

/-- Running the finite reifier requires only the codes, without
constructing the proof-relevant scheduling graph. -/
def inferCode (a : Type) [BEq a] [LawfulBEq a] {d : Nat} :
    Term (codes a) d → Option (Vertex d → a)
  | .given table => some table
  | .compose base cap sides => do
    let capTable ← inferCode a cap
    let sideTables ← inferRows a sides
    let raw : RawBox (language a) terminalLanguage _ := ⟨base, capTable, sideTables⟩
    if raw.check (projection a) = true then some (reify a raw)
    else none

def inferRows (a : Type) [BEq a] [LawfulBEq a] {d : Nat} :
    Sides (codes a) d → Option (List (Row (language a) d))
  | .nil => some []
  | .cons face line rest => do
    let lineTable ← inferCode a line
    let restTables ← inferRows a rest
    return ⟨face, lineTable⟩ :: restTables

end

mutual

/-- The code-only evaluator agrees exactly with the projection of actual recursive inference. -/
theorem inferCode_exact (a : Type) [BEq a] [LawfulBEq a] {d : Nat} :
    (term : Term (codes a) d) →
    inferCode a term = (term.infer (kernel a)).map Codes.Field.code
  | .given _ => rfl
  | .compose base cap sides => by
    simp only [inferCode, Term.infer, inferCode_exact a cap, inferRows_exact a sides]
    cases foundCap : cap.infer (kernel a) with
    | none => rfl
    | some capField =>
      cases foundSides : sides.infer (kernel a) with
      | none => rfl
      | some sideFields =>
        let raw : RawBox (language a) terminalLanguage _ := ⟨base, capField.code, sideFields.rows⟩
        change (if raw.check (projection a) = true then some (reify a raw) else none) =
          (if accepted : raw.check (projection a) = true then
            some ((kernel a).finish base capField sideFields ((raw.check_iff (projection a)).mp accepted))
          else none).map Codes.Field.code
        by_cases accepted : raw.check (projection a) = true
        · rw [ite_eq_left accepted, dite_eq_left accepted]
          rfl
        · rw [ite_eq_right accepted, dite_eq_right accepted]
          rfl

theorem inferRows_exact (a : Type) [BEq a] [LawfulBEq a] {d : Nat} :
    (sides : Sides (codes a) d) →
    inferRows a sides = (sides.infer (kernel a)).map Codes.RowFields.rows
  | .nil => rfl
  | .cons face line rest => by
    simp only [inferRows, Sides.infer, inferCode_exact a line, inferRows_exact a rest]
    cases line.infer (kernel a) <;> cases rest.infer (kernel a) <;> rfl

end

namespace Example

private def inner (conflict : Bool) : Term (codes Bool) 2 :=
  .compose () (.given (fun _ => false))
    (.cons (.literal 0 true) (.given (fun v => conflict || v 0)) .nil)

private def nested (conflict : Bool) : Term (codes Bool) 1 :=
  .compose () (.given (fun _ => false))
    (.cons (.literal 0 true) (inner conflict) .nil)

private def reverse : CubeSub 1 1 := fun name => .literal name false

#guard (inferCode Bool (nested false)).isSome
#guard !(inferCode Bool (nested true)).isSome
#guard match inferCode Bool (nested false) with
  | some result => result (fun _ => true) && !result (fun _ => false)
  | none => false


private abbrev vertex (flag : Bool) : Vertex 1 := fun _ => flag
private def observe (term : Term (codes Bool) 1) (flag : Bool) : Option Bool :=
  (inferCode Bool term).map fun table => table (vertex flag)

private def reversed : Term (codes Bool) 1 :=
  .compose () (.given (fun _ => false))
    (.cons (.literal 0 false) (inner false) .nil)

theorem reversed_exact : reversed = (nested false).reindex reverse := rfl

#guard observe reversed false == some true
#guard observe reversed true == some false

private theorem observe_exact {term : Term (codes Bool) 1} {field : (codes Bool).Field 1}
    (accepted : term.infer (kernel Bool) = some field) (flag : Bool) :
    observe term flag = some (field.code (vertex flag)) := by
  simp only [observe, inferCode_exact Bool term, accepted, Option.map_some]

theorem nested_accepted : ∃ field, (nested false).infer (kernel Bool) = some field := by
  apply Option.isSome_iff_exists.mp
  have computational : (inferCode Bool (nested false)).isSome = true := rfl
  rw [inferCode_exact, Option.isSome_map] at computational
  exact computational

theorem reversed_accepted : ∃ field, ((nested false).reindex reverse).infer (kernel Bool) = some field := by
  obtain ⟨field, accepted⟩ := nested_accepted
  obtain ⟨pulled, found, _⟩ := Term.infer_reindex (kernel Bool) (nested false) reverse accepted
  exact ⟨pulled, found⟩

theorem nested_labels {field : (codes Bool).Field 1}
    (accepted : (nested false).infer (kernel Bool) = some field) :
    field.code (vertex false) = false ∧ field.code (vertex true) = true :=
  ⟨Option.some.inj ((observe_exact accepted false).symm.trans rfl),
    Option.some.inj ((observe_exact accepted true).symm.trans rfl)⟩

theorem reversed_labels {field : (codes Bool).Field 1}
    (accepted : ((nested false).reindex reverse).infer (kernel Bool) = some field) :
    field.code (vertex false) = true ∧ field.code (vertex true) = false :=
  ⟨Option.some.inj ((observe_exact accepted false).symm.trans rfl),
    Option.some.inj ((observe_exact accepted true).symm.trans rfl)⟩

theorem nested_terminal {field : (codes Bool).Field 1}
    (accepted : (nested false).infer (kernel Bool) = some field)
    {state : ReadyCuts.State field.derive.compile.program}
    (reaches : ReadyCuts.Reaches (ReadyCuts.initial field.derive.compile.program) state)
    (terminal : ReadyCuts.Terminal state) :
    let graph := field.derive.compile
    let result := (state.values graph.root).map (cast graph.resultType)
    (result.map (fun value => (value.val.2 (vertex false), value.val.2 (vertex true)))) = some (false, true) := by
  intro graph result
  have resolved := JudgementCompiler.Value.terminal field.derive reaches terminal
  change (result.map Subtype.val) = some ((codes Bool).denote field.code) at resolved
  let sample : (display Bool).total.At 1 → Bool × Bool :=
    fun value => (value.2 (vertex false), value.2 (vertex true))
  calc
    _ = (result.map Subtype.val).map sample := (Option.map_map sample Subtype.val result).symm
    _ = (some ((codes Bool).denote field.code)).map sample := congrArg (Option.map sample) resolved
    _ = some (false, true) := congrArg some (Prod.ext (nested_labels accepted).1 (nested_labels accepted).2)


end Example

end NatCubical.Glue.Sections.VertexLabelKernel

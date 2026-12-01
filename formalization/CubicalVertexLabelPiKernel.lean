import CubicalComposedKanInference
import CubicalVertexLabelPathKernel

namespace NatCubical.Glue.Sections.VertexLabelPiKernel

open BoundSides (CubeSub Dimension)
open VertexLabelKernel (Vertex pre display vertexSub chosenKan)
open VertexLabelSigmaKernel (tailDisplay tail encode decode)
open AnnotatedJudgementCheck (RawBox Row terminalLanguage)
open RecursiveKanJudgements (Codes Kernel)
open ScheduledRussellProducts (Small)

variable {a : Type} {b : a → Type}

abbrev FunctionTable (b : a → Type) (d : Nat) := Vertex d → (x : a) → b x

abbrev PiDisplay (b : a → Type) :=
  DependentProduct.displayed (display a).projection (tailDisplay b).projection

private theorem labelled_ext {x y : (display a).total.At d} (same : x.2 = y.2) : x = y :=
  Sigma.ext (Unit.ext _ _) (heq_of_eq same)

private theorem pre_compose (first : CubeSub d e) (next : CubeSub e f) (v : Vertex f) :
    pre first (pre next v) = pre (first.thenDo next) v :=
  funext fun i => (VertexLabelKernel.evaluate_subst (first i) next v).symm

private abbrev point (x : a) : (display a).total.At 0 := ⟨(), fun _ => x⟩
private abbrev zeroVertex : Vertex 0 := Fin.elim0

private theorem closed_vertex (v : Vertex d) : pre (vertexSub v) zeroVertex = v := by
  funext i
  change VertexLabelKernel.evaluate zeroVertex
    (if v i then Dimension.top else Dimension.bottom) = v i
  cases v i <;> rfl

private theorem restrict_point (arg : (display a).total.At d) (v : Vertex d) :
    (display a).total.restrict arg (vertexSub v) = point (arg.2 v) := by
  apply labelled_ext
  funext w
  have h : w = zeroVertex := funext fun i => i.elim0
  change arg.2 (pre (vertexSub v) w) = arg.2 v
  rw [h, closed_vertex]

private def tableAction (table : FunctionTable b d) (sub : CubeSub d e)
    (arg : (display a).total.At e) : (tailDisplay b).total.At e :=
  ⟨arg, fun v => table (pre sub v) (arg.2 v)⟩

/-- A table of dependent functions denotes an actual presheaf product
member, with one action for every signed incoming cube and argument. -/
def denote (table : FunctionTable b d) : (PiDisplay b).total.At d :=
  ⟨(), {
    apply sub arg _ := tableAction table sub arg
    atArgument _ _ _ := rfl
    natural sub arg _ next _ := by
      change (⟨(display a).total.restrict arg next,
          fun v => table (pre sub (pre next v)) (arg.2 (pre next v))⟩ : (tailDisplay b).total.At _) = _
      exact Sigma.ext rfl (heq_of_eq (funext fun v =>
        congrArg (fun w => table w (arg.2 (pre next v))) (pre_compose sub next v)))
    congruent same arg _ _ :=
      Sigma.ext rfl (heq_of_eq (funext fun v =>
        congrArg (fun w => table w (arg.2 v)) (VertexLabelKernel.pre_congruent same v))) }⟩

private abbrev applyAt (member : (PiDisplay b).total.At d) (sub : CubeSub d e)
    (arg : (display a).total.At e) : (tailDisplay b).total.At e :=
  member.2.apply sub arg (Unit.ext _ _)

private theorem applyAt_grade (member : (PiDisplay b).total.At d) (sub : CubeSub d e)
    (arg : (display a).total.At e) : (applyAt member sub arg).1 = arg :=
  member.2.atArgument _ _ _

/-- Read the semantic function at each closed vertex and each grade.
The argument equation supplies the transport of the dependent result. -/
def read (member : (PiDisplay b).total.At d) : FunctionTable b d :=
  fun v x =>
    let result := applyAt member (vertexSub v) (point x)
    let grade := congrArg (fun value => value.2 zeroVertex)
      (applyAt_grade member (vertexSub v) (point x))
    cast (congrArg b grade) (result.2 zeroVertex)

theorem read_denote (table : FunctionTable b d) : read (denote table) = table := by
  funext v x
  change table (pre (vertexSub v) zeroVertex) x = table v x
  rw [closed_vertex]

private theorem read_pair (member : (PiDisplay b).total.At d) (v : Vertex d) (x : a) :
    ((encode b).apply (applyAt member (vertexSub v) (point x))).2 zeroVertex =
      ⟨x, read member v x⟩ :=
  Sigma.ext (congrArg (fun value => value.2 zeroVertex)
    (applyAt_grade member (vertexSub v) (point x))) (cast_heq _ _).symm

private theorem applyAt_closed (member : (PiDisplay b).total.At d) (sub : CubeSub d e)
    (arg : (display a).total.At e) (v : Vertex e) :
    ((encode b).apply (applyAt member sub arg)).2 v =
      ⟨arg.2 v, read member (pre sub v) (arg.2 v)⟩ := by
  have natural := member.2.natural sub arg (Unit.ext _ _) (vertexSub v) (Unit.ext _ _)
  have lift := member.2.congruent (VertexLabelKernel.vertex_square sub v)
    ((display a).total.restrict arg (vertexSub v)) (Unit.ext _ _) (Unit.ext _ _)
  have reaches := natural.trans (lift.trans
    (member.2.apply_arg_eq _ (restrict_point arg v) (Unit.ext _ _) (Unit.ext _ _)))
  have here := congrArg (fun value => ((encode b).apply value).2 zeroVertex) reaches
  change ((encode b).apply (applyAt member sub arg)).2 (pre (vertexSub v) zeroVertex) = _ at here
  rw [closed_vertex] at here
  exact here.trans (read_pair member _ _)

private theorem applyAt_read (member : (PiDisplay b).total.At d) (sub : CubeSub d e)
    (arg : (display a).total.At e) : applyAt member sub arg = tableAction (read member) sub arg := by
  rw [← VertexLabelSigmaKernel.decode_encode b (applyAt member sub arg),
    ← VertexLabelSigmaKernel.decode_encode b (tableAction _ _ _)]
  apply congrArg (decode b).apply
  exact labelled_ext (funext (applyAt_closed member sub arg))

theorem denote_read (member : (PiDisplay b).total.At d) : denote (read member) = member := by
  have parameter : () = member.1 := Unit.ext _ _
  apply Sigma.ext parameter
  apply DependentProduct.Section.dependent_ext parameter
  intro e sub arg _ _
  exact (applyAt_read member sub arg).symm

private theorem denote_natural (table : FunctionTable b d) (sub : CubeSub d e) :
    denote (fun v => table (pre sub v)) = (PiDisplay b).total.restrict (denote table) sub := by
  apply Sigma.ext (Unit.ext _ _)
  apply heq_of_eq
  apply DependentProduct.Section.ext
  intro f next arg _
  exact Sigma.ext rfl (heq_of_eq (funext fun v =>
    congrArg (fun w => table w (arg.2 v)) (pre_compose sub next v)))

theorem read_restrict (member : (PiDisplay b).total.At d) (sub : CubeSub d e) :
    read ((PiDisplay b).total.restrict member sub) = fun v => read member (pre sub v) := by
  conv => lhs; rw [← denote_read member, ← denote_natural, read_denote]

theorem evaluate_denote (table : FunctionTable b d) (arg : (display a).total.At d) :
    DependentProduct.evaluate (denote table) arg (Unit.ext _ _) =
      (⟨arg, fun v => table v (arg.2 v)⟩ : (tailDisplay b).total.At d) := rfl

private theorem chosen_keeps_cap (box : Box (display a).projection d)
    (allowed : Cofibrations.original.allows box.extent)
    (quiet : ∀ v : Vertex d, ¬ box.extent.holds (vertexSub v)) :
    (chosenKan a).compose box allowed = box.cap := by
  apply labelled_ext
  funext v
  classical
  change (if h : box.extent.holds (vertexSub v) then
    ((box.side.endpoint true).value (vertexSub v) h).2 zeroVertex else box.cap.2 v) = box.cap.2 v
  exact dite_eq_right (quiet v)

private theorem backward_argument (parameter : terminalLanguage.family.At (d+1))
    (arg : (display a).total.At d) (atUpper : (display a).projection.apply arg =
      terminalLanguage.family.restrict parameter (CubeSub.close true)) :
    (display a).total.restrict ((chosenKan a).lineBackwardFill parameter arg atUpper)
      (CubeSub.close false) = arg := by
  refine ((chosenKan a).lineBackwardFill_lower parameter arg atUpper).trans ?_
  unfold Kan.lineBackward Kan.lineForward
  exact chosen_keeps_cap _ _ (fun _ active => Extent.empty_elim active)

private theorem tail_keeps_cap [DecidableEq a] (default : (x : a) → b x)
    (box : Box (tailDisplay b).projection d) (allowed : Cofibrations.original.allows box.extent)
    (quiet : ∀ v : Vertex d, ¬ box.extent.holds (vertexSub v)) (grade : box.cap.1 = box.upper) :
    (tail b default).kan.compose box allowed = box.cap := by
  let forget : FamilyMap (VertexLabelSigmaKernel.headMap b) (display (Sigma b)).projection
      (⟨fun _ => (), fun _ _ => rfl⟩ : Map (display a).total terminalLanguage.family) :=
    ⟨Map.identityMap _, fun _ => rfl⟩
  let erased := forget.mapBox (box.map (encode b) (fun _ => rfl))
  let picked := (chosenKan (Sigma b)).compose erased allowed
  have keep : picked = (encode b).apply box.cap := chosen_keeps_cap erased allowed quiet
  change (decode b).apply ⟨(), fun v => if (picked.2 v).1 = box.upper.2 v
    then picked.2 v else ⟨box.upper.2 v, default (box.upper.2 v)⟩⟩ = box.cap
  rw [keep, ← VertexLabelSigmaKernel.decode_encode b box.cap]
  apply congrArg (decode b).apply
  apply labelled_ext
  funext v
  exact ite_eq_left (congrArg (fun value => value.2 v) grade)

private theorem zero_sub (v : Vertex 0) : vertexSub v = CubeSub.identity :=
  funext fun i => i.elim0

section Kan

variable [DecidableEq a] (default : (x : a) → b x)

noncomputable abbrev piType : Small terminalLanguage.family :=
  (VertexLabelKernel.family a).pi (tail b default)

abbrev PiBox (d : Nat) := Box (PiDisplay b).projection d

private theorem pointwise_inactive (box : PiBox (b := b) 0)
    (allowed : Cofibrations.original.allows box.extent)
    (inactive : ¬ box.extent.holds CubeSub.identity) (arg : (display a).total.At 0) :
    DependentProduct.pointwise (chosenKan a) (tail b default).kan box allowed arg (Unit.ext _ _) =
      applyAt box.cap CubeSub.identity arg := by
  let fitted : (display a).projection.apply arg = box.upper := Unit.ext _ _
  let line := DependentProduct.argumentLine (chosenKan a) box arg fitted
  let values := DependentProduct.codomainBox (chosenKan a) box arg fitted
  have lower : (display a).total.restrict line (CubeSub.close false) = arg :=
    backward_argument box.parameter arg fitted
  have upper : (display a).total.restrict line (CubeSub.close true) = arg :=
    (chosenKan a).lineBackwardFill_upper box.parameter arg fitted
  have grade : values.cap.1 = values.upper :=
    (DependentProduct.evaluate_at box.cap _ _).trans (lower.trans upper.symm)
  have keep := tail_keeps_cap default values allowed
    (fun v active => inactive ((zero_sub v) ▸ active)) grade
  exact keep.trans (box.cap.2.apply_arg_eq CubeSub.identity lower (Unit.ext _ _) (Unit.ext _ _))

omit [DecidableEq a] in
private theorem read_eq_at {d : Nat} {first next : (PiDisplay b).total.At d} {v : Vertex d} {x : a}
    (same : applyAt first (vertexSub v) (point x) = applyAt next (vertexSub v) (point x)) :
    read first v x = read next v x := by
  have pairs := (read_pair first v x).symm.trans
    ((congrArg (fun val => ((encode b).apply val).2 zeroVertex) same).trans (read_pair next v x))
  exact eq_of_heq (Sigma.ext_iff.mp pairs).2

theorem read_composite_cap (box : PiBox (b := b) d)
    (allowed : Cofibrations.original.allows box.extent) (v : Vertex d) (x : a)
    (quiet : ¬ box.extent.holds (vertexSub v)) :
    read ((piType default).kan.compose box allowed) v x = read box.cap v x := by
  let q := vertexSub v
  have noSide : ¬ (box.pull q).extent.holds CubeSub.identity := by
    change ¬ box.extent.holds (q.thenDo CubeSub.identity)
    rwa [cube_right_identity]
  apply read_eq_at
  let localOk := Cofibrations.original.pull allowed q
  change DependentProduct.pointwise (chosenKan a) (tail b default).kan (box.pull q) localOk
    (point x) (Unit.ext _ _) = _
  rw [pointwise_inactive default (box.pull q) localOk noSide]
  change applyAt box.cap (q.thenDo CubeSub.identity) (point x) = _
  rw [cube_right_identity]

theorem read_composite_side (box : PiBox (b := b) d)
    (allowed : Cofibrations.original.allows box.extent) (v : Vertex d) (x : a)
    (active : box.extent.holds (vertexSub v)) :
    read ((piType default).kan.compose box allowed) v x =
      read ((box.side.endpoint true).value (vertexSub v) active) zeroVertex x := by
  let q := vertexSub v
  have full : (box.pull q).extent.holds CubeSub.identity := by
    change box.extent.holds (q.thenDo CubeSub.identity)
    rwa [cube_right_identity]
  have boundary := ((piType default).kan.natural box allowed q).trans
    ((piType default).kan.full (box.pull q) _ full)
  have side : (box.pull q).side.value CubeSub.identity full = box.side.value q active :=
    box.side.value_congr (cube_right_identity q) full active
  change (PiDisplay b).total.restrict ((piType default).kan.compose box allowed) q =
    (PiDisplay b).total.restrict ((box.pull q).side.value CubeSub.identity full) (CubeSub.close true) at boundary
  rw [side] at boundary
  have localRead := congrArg (fun point => read point zeroVertex x) boundary
  have restricted := congrArg (fun (table : FunctionTable b 0) => table zeroVertex x)
    (read_restrict ((piType default).kan.compose box allowed) q)
  change _ = read ((piType default).kan.compose box allowed) (pre (vertexSub v) zeroVertex) x at restricted
  rw [closed_vertex] at restricted
  exact restricted.symm.trans localRead

variable [BEq ((x : a) → b x)] [LawfulBEq ((x : a) → b x)]

abbrev piCodes : Codes terminalLanguage (piType default) where
  Code := FunctionTable b
  denote := denote
  rename table sub v := table (pre sub v)
  rename_denote := denote_natural
  equal := (VertexLabelKernel.language ((x : a) → b x)).equal
  equal_iff {d} first next := by
    rw [(VertexLabelKernel.language ((x : a) → b x)).equal_iff]
    constructor
    · intro same
      exact congrArg denote (congrArg (fun val : (display ((x : a) → b x)).total.At d => val.2) same)
    · intro same
      exact labelled_ext ((read_denote first).symm.trans ((congrArg read same).trans (read_denote next)))
  encode _ := ()
  sound _ := rfl

private def exposes (v : Vertex d) (row : Row (piCodes default).language d) : Bool :=
  (GeneratedGuard.face row.guard).check (vertexSub v)

private theorem upper_vertex (v : Vertex d) :
    pre (vertexSub v).lift (pre (CubeSub.close true) zeroVertex) = Fin.cases true v := by
  funext name
  refine Fin.cases rfl (fun old => ?_) name
  change VertexLabelKernel.evaluate _ ((vertexSub v old).subst CubeSub.weaken) = v old
  cases h : v old <;> simp [vertexSub, DependentVectors.RecursiveCircle.booleanVertexSub,
    CubeSub.fromBasic, h, Dimension.subst, VertexLabelKernel.evaluate]

def reify (raw : RawBox (piCodes default).language terminalLanguage d) : FunctionTable b d :=
  fun v => match raw.rows.find? (exposes default v) with
    | none => raw.cap v
    | some row => row.line (Fin.cases true v)

/-- The table reifier computes the existing CCHM product composite
at every vertex and grade, and full section readback gives literal equality. -/
noncomputable def piKernel : Kernel (piCodes default) where
  result raw _ := reify default raw
  result_exact raw valid := by
    intro checked
    let actual : (PiDisplay b).total.At _ := (piType default).kan.compose checked.box checked.allowed
    change denote (reify default raw) = actual
    refine (congrArg denote ?_).trans (denote_read actual)
    funext v x
    unfold reify
    cases found : raw.rows.find? (exposes default v) with
    | none =>
      have quiet : ¬ checked.box.extent.holds (vertexSub v) := by
        intro active
        obtain ⟨row, member, onRow⟩ := (checked.extent_exact (vertexSub v)).mp active
        exact (List.find?_eq_none.mp found row member) ((GeneratedGuard.check_iff _ _).mpr onRow)
      have capRead := congrArg (fun value => read value v x) checked.cap_exact
      calc
        raw.cap v x = read (denote raw.cap) v x := congrFun (congrFun (read_denote raw.cap).symm v) x
        _ = read checked.box.cap v x := capRead.symm
        _ = read actual v x := (read_composite_cap default checked.box checked.allowed v x quiet).symm
    | some row =>
      have member := List.mem_of_find?_eq_some found
      have visible : exposes default v row = true := List.find?_some (p := exposes default v) found
      have onRow : (Extent.formula row.guard).holds (vertexSub v) :=
        (GeneratedGuard.check_iff _ _).mp visible
      have active := (checked.extent_exact (vertexSub v)).mpr ⟨row, member, onRow⟩
      let sided : (PiDisplay b).total.At 0 := (checked.box.side.endpoint true).value (vertexSub v) active
      have rowValue : sided = (PiDisplay b).total.restrict
          ((PiDisplay b).total.restrict (denote row.line) (vertexSub v).lift) (CubeSub.close true) :=
        congrArg (fun value => (PiDisplay b).total.restrict value (CubeSub.close true))
          (checked.row_exact (vertexSub v) active row member onRow)
      have sideRead := congrArg (fun value => read value zeroVertex x) rowValue
      change read sided zeroVertex x = _ at sideRead
      rw [read_restrict, read_restrict] at sideRead
      change read sided zeroVertex x =
        read (denote row.line) (pre (vertexSub v).lift (pre (CubeSub.close true) zeroVertex)) x at sideRead
      rw [upper_vertex, read_denote] at sideRead
      exact sideRead.symm.trans (read_composite_side default checked.box checked.allowed v x active).symm

end Kan

/-- Finite grade enumeration implements the exact comparison needed by
the product codes, even though the codomain varies with the grade. -/
@[instance_reducible] def finiteFunctionBEq (grades : List a) (labels : (x : a) → BEq (b x)) :
    BEq ((x : a) → b x) :=
  ⟨fun first next => grades.all fun x => (labels x).beq (first x) (next x)⟩

theorem finiteFunctionLawful (grades : List a) (covers : ∀ x, x ∈ grades)
    (labels : (x : a) → BEq (b x)) (lawful : ∀ x, @LawfulBEq (b x) (labels x)) :
    @LawfulBEq ((x : a) → b x) (finiteFunctionBEq grades labels) := by
  letI : BEq ((x : a) → b x) := finiteFunctionBEq grades labels
  refine { rfl := ?_, eq_of_beq := ?_ }
  · intro table
    change (grades.all fun x => (labels x).beq (table x) (table x)) = true
    exact List.all_eq_true.mpr fun x _ => (lawful x).rfl
  · intro first next same
    change (grades.all fun x => (labels x).beq (first x) (next x)) = true at same
    exact funext fun x => (lawful x).eq_of_beq (List.all_eq_true.mp same x (covers x))

section Composition

open ComposedKanInference (Family PiPresentation Unary)

variable [DecidableEq a] [BEq a] [LawfulBEq a]
variable [BEq (Sigma b)] [LawfulBEq (Sigma b)]
variable (default : (x : a) → b x)

noncomputable abbrev domainFamily (a : Type) [BEq a] [LawfulBEq a] : Family where
  context := terminalLanguage
  type := VertexLabelKernel.family a
  formation := .given _
  codes := VertexLabelKernel.codes a
  kernel := VertexLabelKernel.kernel a

/-- A computed dependent result can supply its actual grade table as an
argument to a subsequent product. -/
noncomputable def gradeRule : Unary (VertexLabelPathKernel.tailFamily default) (domainFamily a) where
  value := (tailDisplay b).projection
  code table v := (table v).1
  sound _ := rfl

variable [BEq ((x : a) → b x)] [LawfulBEq ((x : a) → b x)]

/-- The existing checked compiler can execute this actual dependent
product, feed it a computed argument, and reuse the graded result. -/
noncomputable def presentation : PiPresentation (domainFamily a) where
  codomain := tail b default
  formation := .given _
  outputs := VertexLabelSigmaKernel.tailCodes b default
  outputKernel := VertexLabelSigmaKernel.tailKernel b default
  functions := piCodes default
  functionKernel := piKernel default
  application table argument _ v := ⟨argument v, table v (argument v)⟩
  application_sound table argument _ := evaluate_denote table ⟨(), argument⟩ |>.symm

end Composition

namespace Example

open ComposedKanInference (Term)
open VertexLabelPathKernel (pathFamily pairLine positionsFamily applyRule)

private abbrev Grade : Bool → Type
  | false => Fin 2
  | true => Fin 3

private instance (grade : Bool) : DecidableEq (Grade grade) := by
  cases grade <;> (unfold Grade; infer_instance)

private abbrev gradesBEq (grade : Bool) : BEq (Grade grade) := inferInstance

private theorem gradesLawful (grade : Bool) : @LawfulBEq (Grade grade) (gradesBEq grade) := by
  unfold gradesBEq
  infer_instance

private instance : BEq ((x : Bool) → Grade x) := finiteFunctionBEq [false, true] gradesBEq

private instance : LawfulBEq ((x : Bool) → Grade x) :=
  finiteFunctionLawful [false, true] (fun x => by cases x <;> simp) gradesBEq gradesLawful

private def fallback : (grade : Bool) → Grade grade
  | false => 0
  | true => 0

private def capFunction : (grade : Bool) → Grade grade
  | false => 1
  | true => 0

private def upperFunction : (grade : Bool) → Grade grade
  | false => 0
  | true => 2

private noncomputable abbrev product := presentation fallback
private abbrev endpointsLanguage := VertexLabelKernel.language (Sigma Grade × Sigma Grade)
private noncomputable abbrev paths := pathFamily endpointsLanguage (pairLine Grade) fallback

private def endpoints : Vertex d → Sigma Grade × Sigma Grade := fun _ => (⟨false, 0⟩, ⟨true, 2⟩)

private noncomputable def pathBox : Term paths 1 :=
  .compose endpoints (.given endpoints) (.cons .top (.given endpoints) .nil)

private noncomputable def argument : Term (domainFamily Bool) 1 :=
  .unary (gradeRule fallback) (.binary (applyRule endpointsLanguage (pairLine Grade) fallback)
    pathBox (.given fun v => !v 0))

private noncomputable def functionBox (lowerFunction : (grade : Bool) → Grade grade) :
    Term product.functionFamily 1 :=
  .compose () (.given fun _ => capFunction)
    (.cons (.literal 0 false) (.given fun v => if v 0 then upperFunction else lowerFunction) .nil)

private noncomputable def applied : Term product.resultFamily 1 :=
  .binary product.rule (functionBox capFunction) argument

/-- The active row fails at grade false, even though the computed
argument uses grade true on that face. The whole function is checked. -/
theorem incompatible_lower_rejected :
    (Term.binary product.rule (functionBox fallback) argument).inferCode = none := rfl

private def outerLine : Vertex 2 → Bool := fun v => v 0 || !v 1

/-- A computed dependent path supplies the argument grade of a product
application. The product's result then becomes a dependent composition cap. -/
noncomputable def nested : Term product.resultFamily 1 := .compose outerLine applied .nil

private noncomputable def applicationField : product.resultFamily.Field 1 := applied.infer.get (by rfl)
private noncomputable def resultField : product.resultFamily.Field 1 := nested.infer.get (by rfl)

private theorem vertex_one (v : Vertex 1) : v = fun _ => v 0 :=
  funext fun i => Fin.cases rfl (fun past => past.elim0) i

theorem application_labels (v : Vertex 1) : applicationField.code v =
    if v 0 then ⟨false, 1⟩ else ⟨true, 2⟩ := by
  conv => lhs; rw [vertex_one v]
  cases v 0 <;> rfl

private def expected : Vertex 1 → Sigma Grade := fun v => ⟨true, if v 0 then 0 else 2⟩

private theorem result_labels (v : Vertex 1) : resultField.code v = expected v := by
  conv => lhs; rw [vertex_one v]
  unfold expected
  cases v 0 <;> rfl

theorem nested_inferCode : nested.inferCode = some expected :=
  congrArg some (funext result_labels)

theorem nested_terminal
    {state : ReadyCuts.State resultField.derive.compile.program}
    (reached : ReadyCuts.Reaches (ReadyCuts.initial resultField.derive.compile.program) state)
    (terminal : ReadyCuts.Terminal state) :
    ((state.values resultField.derive.compile.root).map (cast resultField.derive.compile.resultType)).map
        Subtype.val = some (⟨⟨(), fun _ => true⟩, fun v => if v 0 then (0 : Fin 3) else 2⟩ :
          (tailDisplay Grade).total.At 1) := by
  rw [resultField.derive.terminal reached terminal]
  exact congrArg (fun table => some ((decode Grade).apply ⟨(), table⟩)) (funext result_labels)

end Example

end NatCubical.Glue.Sections.VertexLabelPiKernel

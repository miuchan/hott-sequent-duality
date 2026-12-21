import CubicalVertexLabelSigmaKernel
import CubicalComposedKanInference

namespace NatCubical.Glue.Sections.VertexLabelPathKernel

open BoundSides (CubeSub Dimension)
open VertexLabelKernel (Vertex pre display)
open VertexLabelSigmaKernel (tailDisplay tail encode decode)
open AnnotatedJudgementCheck (Language RawBox terminalLanguage)
open RecursiveKanJudgements (Codes Kernel)
open ScheduledRussellProducts (Small)

variable {a : Type} {b : a → Type}

private abbrev front (v : Vertex (d+1)) : Vertex d := fun i => v i.succ

private theorem vertex_split (v : Vertex (d+1)) : Fin.cases (v 0) (front v) = v := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

private theorem close_vertex (side : Bool) (v : Vertex d) :
    pre (CubeSub.close side) v = Fin.cases side v := by
  funext i
  refine Fin.cases ?_ (fun _ => rfl) i
  cases side <;> rfl

private theorem specialize_vertex (r : Dimension d) (v : Vertex d) :
    pre (FibreAxes.specialize r) v = Fin.cases (VertexLabelKernel.evaluate v r) v := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

private theorem display_ext {x y : (display a).total.At d} (same : x.2 = y.2) : x = y := by
  exact Sigma.ext (Unit.ext _ _) (heq_of_eq same)

private theorem tail_ext {x y : (tailDisplay b).total.At d} (base : x.1 = y.1)
    (atVertex : ∀ v, HEq (x.2 v) (y.2 v)) : x = y := by
  obtain ⟨x, xv⟩ := x
  obtain ⟨y, yv⟩ := y
  cases base
  exact Sigma.ext rfl (heq_of_eq (funext fun v => eq_of_heq (atVertex v)))

private theorem tail_eq_at {x y : (tailDisplay b).total.At d} (same : x = y) (v : Vertex d) :
    HEq (x.2 v) (y.2 v) := by
  cases same
  exact HEq.rfl

variable {base : Presheaf.{0}} (data : PathLine base (tailDisplay b).projection)

private theorem endpointGrade (p : base.At d) (v : Vertex (d+1)) :
    ((data.endpoint (v 0)).apply p).1.2 (front v) = (data.line p).2 v := by
  have atGrade := congrArg (fun grade : (display a).total.At d => grade.2 (front v))
    (data.endpoint_at (v 0) p)
  change _ = (data.line p).2 (pre (CubeSub.close (v 0)) (front v)) at atGrade
  rw [close_vertex, vertex_split] at atGrade
  exact atGrade

private def body (p : base.At d) : (tailDisplay b).total.At (d+1) :=
  ⟨data.line p, fun v => cast (congrArg b (endpointGrade data p v))
    (((data.endpoint (v 0)).apply p).2 (front v))⟩

private theorem body_at (p : base.At d) (v : Vertex (d+1)) :
    HEq ((body data p).2 v) (((data.endpoint (v 0)).apply p).2 (front v)) :=
  cast_heq _ _

/-- A graded vertex-labelled line is assembled from the actual dependent
endpoint sections in its two closed fibres. -/
def introduce (p : base.At d) : data.Member p where
  value := body data p
  atLine := rfl
  endpoint side := by
    apply tail_ext (data.endpoint_at side p).symm
    intro v
    change HEq ((body data p).2 (pre (CubeSub.close side) v)) (((data.endpoint side).apply p).2 v)
    rw [close_vertex]
    exact body_at data p (Fin.cases side v)

/-- All Boolean vertices of the bound line lie over a closed endpoint,
so the two endpoint sections determine the semantic path member. -/
theorem uniqueMember (p : base.At d) (member : data.Member p) :
    introduce data p = member := by
  apply eq_of_heq
  apply PathLine.Member.heq_value rfl
  apply tail_ext member.atLine.symm
  intro v
  have endEq := tail_eq_at (member.endpoint (v 0)) (front v)
  change HEq (member.value.2 (pre (CubeSub.close (v 0)) (front v)))
    (((data.endpoint (v 0)).apply p).2 (front v)) at endEq
  rw [close_vertex, vertex_split] at endEq
  exact (body_at data p v).trans endEq.symm

theorem total_eq {x y : data.displayed.total.At d} (points : x.1 = y.1) : x = y := by
  obtain ⟨x, xv⟩ := x
  obtain ⟨y, yv⟩ := y
  change x = y at points
  cases points
  exact Sigma.ext rfl (heq_of_eq ((uniqueMember data x xv).symm.trans (uniqueMember data x yv)))

private def selectTable (p : base.At d) (positions : Vertex d → Bool) : Vertex d → Sigma b :=
  fun v => ((encode b).apply ((data.endpoint (positions v)).apply p)).2 v

/-- Apply the path at a Boolean vertex table, taking the dependent
endpoint value and its grade together. -/
def evaluateTable (p : base.At d) (positions : Vertex d → Bool) : (tailDisplay b).total.At d :=
  (decode b).apply ⟨(), selectTable data p positions⟩

theorem evaluateTable_natural (p : base.At d) (positions : Vertex d → Bool) (sub : CubeSub d e) :
    (tailDisplay b).total.restrict (evaluateTable data p positions) sub =
      evaluateTable data (base.restrict p sub) (fun v => positions (pre sub v)) := by
  refine ((decode b).natural _ sub).trans (congrArg (decode b).apply (display_ext (funext fun v => ?_)))
  let side := positions (pre sub v)
  exact congrArg (fun (value : (tailDisplay b).total.At e) => ((encode b).apply value).2 v)
    ((data.endpoint side).natural p sub)

/-- At a signed CCHM dimension, table application agrees with actual
substitution into the untruncated dependent Path member. -/
theorem evaluateTable_signed (p : base.At d) (member : data.Member p) (r : Dimension d) :
    evaluateTable data p (fun v => VertexLabelKernel.evaluate v r) = member.evaluate r := by
  rw [← uniqueMember data p member]
  unfold evaluateTable
  rw [← VertexLabelSigmaKernel.decode_encode b ((introduce data p).evaluate r)]
  apply congrArg (decode b).apply
  apply display_ext
  funext v
  change ((encode b).apply ((data.endpoint (VertexLabelKernel.evaluate v r)).apply p)).2 v =
    ⟨(data.line p).2 (pre (FibreAxes.specialize r) v), (body data p).2 (pre (FibreAxes.specialize r) v)⟩
  rw [specialize_vertex]
  let atLine : Vertex (d+1) := Fin.cases (VertexLabelKernel.evaluate v r) v
  let item := (data.endpoint (atLine 0)).apply p
  change (⟨item.1.2 (front atLine), item.2 (front atLine)⟩ : Sigma b) =
    ⟨(data.line p).2 atLine, (body data p).2 atLine⟩
  exact Sigma.ext (endpointGrade data p atLine) (body_at data p atLine).symm

theorem evaluateTable_grade (p : base.At d) (r : Dimension d) :
    (evaluateTable data p (fun v => VertexLabelKernel.evaluate v r)).1 =
      (display a).total.restrict (data.line p) (FibreAxes.specialize r) :=
  (congrArg Sigma.fst (evaluateTable_signed data p (introduce data p) r)).trans
    ((introduce data p).evaluate_at r)

private theorem lift_front (sub : CubeSub d e) (v : Vertex (e+1)) :
    front (pre sub.lift v) = pre sub (front v) := by
  funext i
  change VertexLabelKernel.evaluate v ((sub i).subst CubeSub.weaken) = _
  rw [VertexLabelKernel.evaluate_subst]
  rfl

abbrev PairBase (b : a → Type) := (display (Sigma b × Sigma b)).total

private def pick (table : PairBase b |>.At d) (side : Bool) (v : Vertex d) : Sigma b :=
  if side then (table.2 v).2 else (table.2 v).1

private def pairEndpoint (b : a → Type) (side : Bool) : Map (PairBase b) (tailDisplay b).total :=
  ⟨fun p => (decode b).apply ⟨(), pick p side⟩, fun _ _ => rfl⟩

/-- Pairs of dependent endpoint tables carry a line of varying grades.
At each vertex the bound axis selects the grade of the indicated endpoint. -/
def pairLine (b : a → Type) : PathLine (PairBase b) (tailDisplay b).projection where
  line p := ⟨(), fun v => (pick p (v 0) (front v)).1⟩
  natural p sub := by
    apply display_ext
    funext v
    change (pick p (v 0) (front (pre sub.lift v))).1 = (pick p (v 0) (pre sub (front v))).1
    rw [lift_front]
  endpoint := pairEndpoint b
  endpoint_at side p := by
    apply display_ext
    funext v
    change (pick p side v).1 = (pick p (pre (CubeSub.close side) v 0)
      (front (pre (CubeSub.close side) v))).1
    rw [close_vertex]
    rfl

section Effective

variable (context : Language) (line : PathLine context.family (tailDisplay b).projection)
variable [DecidableEq a] (default : ∀ x, b x)

noncomputable abbrev pathType : Small context.family := line.fibrant (tail b default).kan

/-- The finite base code reifies the actual Path member. Its denotation
is the line assembled from the two dependent endpoint sections. -/
noncomputable abbrev pathCodes : Codes context (pathType context line default) where
  Code := context.Code
  denote code := ⟨context.denote code, introduce line (context.denote code)⟩
  rename := context.rename
  rename_denote code sub := total_eq line (context.rename_denote code sub)
  equal := context.equal
  equal_iff first next := by
    rw [context.equal_iff]
    constructor
    · intro same
      exact total_eq line (x := ⟨_, introduce line _⟩) (y := ⟨_, introduce line _⟩) same
    · exact congrArg Sigma.fst
  encode := id
  sound _ := rfl

/-- The upper parameter code reifies the actual selected PathP Kan
result because every member over that parameter is identical. -/
noncomputable def pathKernel : Kernel (pathCodes context line default) where
  result raw _ := context.rename raw.parameter (CubeSub.close true)
  result_exact raw valid := by
    intro box
    apply total_eq line
    change context.denote (context.rename raw.parameter (CubeSub.close true)) =
      ((line.kan (tail b default).kan).compose box.box _).1
    rw [context.rename_denote]
    exact (congrArg (fun p => context.family.restrict p (CubeSub.close true)) box.parameter_exact.symm).trans
      ((line.kan (tail b default).kan).atUpper box.box box.allowed).symm

open ComposedKanInference (Family Binary)

noncomputable abbrev pathFamily : Family where
  context := context
  type := pathType context line default
  formation := .path (.given (tail b default)) line
  codes := pathCodes context line default
  kernel := pathKernel context line default

noncomputable abbrev positionsFamily : Family where
  context := terminalLanguage
  type := VertexLabelKernel.family Bool
  formation := .given _
  codes := VertexLabelKernel.codes Bool
  kernel := VertexLabelKernel.kernel Bool

variable [BEq a] [LawfulBEq a] [BEq (Sigma b)] [LawfulBEq (Sigma b)]

noncomputable abbrev tailFamily : Family where
  context := VertexLabelKernel.language a
  type := tail b default
  formation := .given _
  codes := VertexLabelSigmaKernel.tailCodes b default
  kernel := VertexLabelSigmaKernel.tailKernel b default

/-- Both the Path and position operands can come from preceding
compilations. Application produces a checked code in the actual tail family. -/
noncomputable def applyRule : Binary (pathFamily context line default) positionsFamily (tailFamily default) where
  valid _ _ := True
  check _ _ := true
  check_iff _ _ := by simp
  evaluate member positions _ := evaluateTable line member.1 positions.2
  code member positions _ := selectTable line (context.denote member) positions
  sound _ _ _ := rfl
  valid_restrict _ _ := True.intro
  natural {d e first second} _ sub := evaluateTable_natural line first.1 second.2 sub

/-- The registered family-changing application is actual Path
application at every signed position. -/
theorem applyRule_signed (member : (pathFamily context line default).At d) (r : Dimension d) :
    (applyRule context line default).evaluate member ⟨(), fun v => VertexLabelKernel.evaluate v r⟩ True.intro =
      member.2.evaluate r :=
  evaluateTable_signed line member.1 member.2 r

end Effective

namespace Example

open ComposedKanInference (Term)

private abbrev Grade : Bool → Type
  | false => Fin 1
  | true => Fin 2

private instance (grade : Bool) : DecidableEq (Grade grade) := by
  cases grade <;> (unfold Grade; infer_instance)

private def defaultLabel : (grade : Bool) → Grade grade
  | false => 0
  | true => 0

private def label (grade : Bool) : Sigma Grade :=
  match grade with
  | false => ⟨false, 0⟩
  | true => ⟨true, 1⟩

private abbrev endpointLanguage := VertexLabelKernel.language (Sigma Grade × Sigma Grade)
private noncomputable abbrev paths := pathFamily endpointLanguage (pairLine Grade) defaultLabel
private noncomputable abbrev tailValues := tailFamily defaultLabel

private def endpoints : Vertex d → Sigma Grade × Sigma Grade := fun _ => (label false, label true)

private noncomputable def pathBox : Term paths 1 :=
  .compose endpoints (.given endpoints) (.cons .top (.given endpoints) .nil)

private noncomputable def positionBox : Term positionsFamily 1 :=
  .compose () (.given fun v => !v 0) (.cons .top (.given fun v => !v 1) .nil)

private noncomputable def applied : Term tailValues 1 :=
  .binary (applyRule endpointLanguage (pairLine Grade) defaultLabel) pathBox positionBox

private def exterior : Vertex 2 → Bool := fun v => v 0 || !v 1

/-- Two independently composed operands feed a dependent path application.
Its actual result supplies the cap of the final dependent composition. -/
noncomputable def nested : Term tailValues 1 := .compose exterior applied .nil

private noncomputable def appliedField : tailValues.Field 1 := applied.infer.get (by rfl)
private noncomputable def resultField : tailValues.Field 1 := nested.infer.get (by rfl)

theorem applied_labels (v : Vertex 1) : appliedField.code v = label (!v 0) := by
  cases h : v 0 <;>
    have same : v = fun _ => _ := funext (fun i => Fin.cases h (fun impossible => impossible.elim0) i) <;>
    rw [same] <;> rfl

private def expected : Vertex 1 → Sigma Grade := fun v => ⟨true, if v 0 then 0 else 1⟩

private theorem result_labels (v : Vertex 1) : resultField.code v = expected v := by
  cases h : v 0 <;>
    have same : v = fun _ => _ := funext (fun i => Fin.cases h (fun impossible => impossible.elim0) i) <;>
    rw [same] <;> rfl

theorem nested_inferCode : nested.inferCode = some expected := by
  exact congrArg some (funext result_labels)

/-- The terminal graph returns the actual upper-grade member. The
grade `true` is used at both vertices, with different dependent values. -/
theorem nested_terminal
    {state : ReadyCuts.State resultField.derive.compile.program}
    (reached : ReadyCuts.Reaches (ReadyCuts.initial resultField.derive.compile.program) state)
    (terminal : ReadyCuts.Terminal state) :
    ((state.values resultField.derive.compile.root).map (cast resultField.derive.compile.resultType)).map
        Subtype.val = some (⟨⟨(), fun _ => true⟩, fun v => if v 0 then (0 : Fin 2) else 1⟩ :
          (tailDisplay Grade).total.At 1) := by
  rw [resultField.derive.terminal reached terminal]
  exact congrArg (fun table => some ((decode Grade).apply ⟨(), table⟩)) (funext result_labels)

end Example

end NatCubical.Glue.Sections.VertexLabelPathKernel

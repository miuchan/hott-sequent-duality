import CubicalCheckedSigmaComposition
import CubicalOpenNativeFilling
import CubicalFaithfulQuotientSigma
import CubicalFaithfulNatElimination
import CubicalVertexLabelPiKernel

namespace NatCubical.Glue.Sections.OpenSigmaComposition

open BoundSides (CubeSub)
open AnnotatedJudgementCheck (RawBox Row)
open ComposedKanInference (Family Rows SigmaPresentation Term Unary)
open ComposedKanInference.NestedSystems (CheckedTerm Expr certify)
open ComposedKanInference.NestedSystems.OpenPrograms (Environment OpenExpr certify_code)
open OpenRussellComposition (Prepared)
open ReadyCuts (Process Rooted)

variable {domain : Family} {Γ : List Family} {d e f : Nat}

inductive Projection
  | first
  | second

namespace Projection

abbrev target (sum : SigmaPresentation domain) : Projection → Family
  | .first => domain
  | .second => sum.tailFamily

def rule (sum : SigmaPresentation domain) : (which : Projection) → Unary sum.sumFamily (which.target sum)
  | .first => sum.first
  | .second => sum.second

end Projection

namespace Boundary

variable (sum : SigmaPresentation domain)
  (fields : Prepared sum.sumFamily d) (base : domain.context.Code (d+1))

abbrev raw := fields.rawFor base
abbrev Valid := (raw sum fields base).Valid sum.sums.projection

def checked (ready : Valid sum fields base) :
    RawBox.Checked sum.sums.projection (raw sum fields base) :=
  OpenNativeFilling.certify fields base ready

/-- Interpret the checked sum as a genuine tower of two projections
over the same external parameter. -/
def nested :
    CheckedSigmaComposition.Interpretation sum.sums.projection domain.type.family.projection
      sum.tail.family.projection (Map.identityMap domain.context.family) :=
  CheckedSigmaComposition.nest domain.type.family sum.tail.family
    (FamilyMap.identityFamily sum.sumFamily.type.family.projection)

def firstLine (ready : Valid sum fields base) : domain.At (d+1) :=
  CheckedSigmaComposition.firstLine (nested sum) (checked sum fields base ready) domain.type.kan

def firstValue (ready : Valid sum fields base) : domain.At d :=
  CheckedSigmaComposition.selectedFirst (nested sum) (checked sum fields base ready) domain.type.kan

def secondValue (ready : Valid sum fields base) : sum.tailFamily.At d :=
  CheckedSigmaComposition.result (nested sum) (checked sum fields base ready) domain.type.kan sum.tail.kan

theorem second_at_first (ready : Valid sum fields base) :
    sum.tail.family.projection.apply (secondValue sum fields base ready) = firstValue sum fields base ready :=
  CheckedSigmaComposition.result_at (nested sum) (checked sum fields base ready) domain.type.kan sum.tail.kan

def firstGraph (ready : Valid sum fields base) : Rooted (domain.At d) :=
  (CheckedSigmaComposition.firstGraph (nested sum) (checked sum fields base ready) domain.type.kan).map
    fun filled => domain.restrict filled.line.val (CubeSub.close true)

/-- The second node's result type retains the selected first endpoint.
Its dependencies include the actual cap, wall and entire first filler. -/
def secondGraph (ready : Valid sum fields base) :
    Rooted {member : sum.tailFamily.At d //
      sum.tail.family.projection.apply member = firstValue sum fields base ready} :=
  CheckedSigmaComposition.compile (nested sum) (checked sum fields base ready) domain.type.kan sum.tail.kan

theorem firstGraph_exact (ready : Valid sum fields base) :
    (firstGraph sum fields base ready).canonical = firstValue sum fields base ready := by
  rw [firstGraph, Rooted.canonical_map]
  let filled := (CheckedSigmaComposition.firstGraph (nested sum) (checked sum fields base ready) domain.type.kan).canonical
  have same : filled.line.val = firstLine sum fields base ready :=
    filled.line.property.trans (domain.type.kan.cchmFilling.fill_equal
      (congrArg DependentSum.firstBox filled.boundary.property) _ _)
  exact congrArg (fun line => domain.restrict line (CubeSub.close true)) same

theorem secondGraph_exact (ready : Valid sum fields base) :
    (secondGraph sum fields base ready).canonical =
      ⟨secondValue sum fields base ready, second_at_first sum fields base ready⟩ :=
  CheckedSigmaComposition.compile_canonical (nested sum) (checked sum fields base ready) domain.type.kan sum.tail.kan

def graph (ready : Valid sum fields base) : (which : Projection) → Rooted ((which.target sum).At d)
  | .first => firstGraph sum fields base ready
  | .second => (secondGraph sum fields base ready).map Subtype.val

def value (ready : Valid sum fields base) : (which : Projection) → (which.target sum).At d
  | .first => firstValue sum fields base ready
  | .second => secondValue sum fields base ready

theorem graph_exact (ready : Valid sum fields base) (which : Projection) :
    (graph sum fields base ready which).canonical = value sum fields base ready which := by
  cases which
  · exact firstGraph_exact sum fields base ready
  · change ((secondGraph sum fields base ready).map Subtype.val).canonical = secondValue sum fields base ready
    rw [Rooted.canonical_map, secondGraph_exact]

theorem second_is_native_sigma (ready : Valid sum fields base) :
    secondValue sum fields base ready =
      sum.unpackValue.apply (sum.sumFamily.type.kan.compose
        (checked sum fields base ready).box (checked sum fields base ready).allowed) := by
  let box := checked sum fields base ready
  have result := CheckedSigmaComposition.result_is_displayedSigma box domain.type.family sum.tail.family
    (FamilyMap.identityFamily sum.sumFamily.type.family.projection) domain.type.kan sum.tail.kan
  have same := FamilyMap.mapBox_identity box.box
  exact result.trans (congrArg sum.unpackValue.apply
    (sum.sumFamily.type.kan.compose_equal same _ _))

/-- Both staged computations read the very same members computed by
the registered eliminations of a chosen sum composition. -/
theorem result_sound (ready : Valid sum fields base) (which : Projection) :
    (which.target sum).codes.denote ((which.rule sum).code (sum.sumKernel.result (raw sum fields base) ready)) =
      value sum fields base ready which := by
  let rawBox := raw sum fields base
  let plain := rawBox.certify sum.sums.projection ((rawBox.check_iff _).mpr ready)
  let built := checked sum fields base ready
  have same := (CheckedBoxComparison.compare_iff_box plain built).mp
    ((CheckedBoxComparison.compare_iff_box plain plain).mpr rfl)
  have composed := (sum.sumKernel.result_exact rawBox ready).trans
    (sum.sumFamily.type.kan.compose_equal same plain.allowed built.allowed)
  have second := (congrArg sum.unpackValue.apply composed).trans (second_is_native_sigma sum fields base ready).symm
  cases which
  · exact (sum.first.sound _).trans
      ((congrArg sum.tail.family.projection.apply second).trans (second_at_first sum fields base ready))
  · exact (sum.second.sound _).trans second

/-- Reify the staged graph so its result can be a cap, wall or cut
operand in another invocation of the common judgement. -/
def projectField (ready : Valid sum fields base) (which : Projection) : (which.target sum).Field d :=
  let code := (which.rule sum).code (sum.sumKernel.result (raw sum fields base) ready)
  let nodes := graph sum fields base ready which
  ⟨code, .ready (nodes.certified.map fun actual =>
    ⟨actual.val, actual.property.trans
      ((graph_exact sum fields base ready which).trans (result_sound sum fields base ready which).symm)⟩)⟩

theorem projectField_value (ready : Valid sum fields base) (which : Projection) :
    (which.target sum).codes.denote (projectField sum fields base ready which).code =
      (graph sum fields base ready which).canonical :=
  (result_sound sum fields base ready which).trans (graph_exact sum fields base ready which).symm

theorem projection_on_wall (ready : Valid sum fields base) (which : Projection)
    (row : Row sum.sums.language d) (listed : row ∈ (raw sum fields base).rows)
    (probe : CubeSub d e) (present : (Extent.formula row.guard).holds probe) :
    (which.target sum).restrict (value sum fields base ready which) probe =
      (which.rule sum).value.apply (sum.sumFamily.restrict
        (sum.sumFamily.restrict (sum.sums.denote row.line) probe.lift) (CubeSub.close true)) := by
  let side := sum.sumFamily.restrict
    (sum.sumFamily.restrict (sum.sums.denote row.line) probe.lift) (CubeSub.close true)
  let box := checked sum fields base ready
  have active := (box.extent_exact probe).mpr ⟨row, listed, present⟩
  have chosen := sum.sumFamily.type.kan.onSide box.box box.allowed probe active
  change sum.sumFamily.restrict (sum.sumFamily.type.kan.compose box.box box.allowed) probe =
    sum.sumFamily.restrict (box.box.side.value probe active) (CubeSub.close true) at chosen
  rw [box.row_exact probe active row listed present] at chosen
  have tailSide : sum.tailFamily.restrict (secondValue sum fields base ready) probe =
      sum.unpackValue.apply side :=
    (congrArg (fun member => sum.tailFamily.restrict member probe) (second_is_native_sigma sum fields base ready)).trans
      ((sum.unpackValue.natural _ probe).symm.trans (congrArg sum.unpackValue.apply chosen))
  cases which
  · exact (congrArg (fun member => domain.restrict member probe) (second_at_first sum fields base ready).symm).trans
      ((sum.tail.family.projection.natural _ probe).symm.trans (congrArg sum.tail.family.projection.apply tailSide))
  · exact tailSide

def read (which : Projection) : Option ((which.target sum).At d) :=
  if ready : (raw sum fields base).check sum.sums.projection = true then
    some (value sum fields base (((raw sum fields base).check_iff _).mp ready) which)
  else none

def readCode (which : Projection) : Option ((which.target sum).Code d) :=
  if ready : (raw sum fields base).check sum.sums.projection = true then
    some ((which.rule sum).code (sum.sumKernel.result (raw sum fields base) (((raw sum fields base).check_iff _).mp ready)))
  else none

theorem readCode_sound (which : Projection) :
    (readCode sum fields base which).map (which.target sum).codes.denote = read sum fields base which := by
  unfold readCode read
  split
  · exact congrArg some (result_sound sum fields base _ which)
  · rfl

theorem read_congr {first next : Prepared sum.sumFamily d} (same : first.Same next) (which : Projection) :
    read sum first base which = read sum next base which := by
  unfold read
  by_cases ready : (raw sum first base).check sum.sums.projection = true
  · let checkedFirst := checked sum first base (((raw sum first base).check_iff _).mp ready)
    let replacement := same.coverFor checkedFirst
    have accepted : (raw sum next base).check sum.sums.projection = true :=
      (replacement.check_eq _).symm.trans ready
    let checkedNext := checked sum next base (((raw sum next base).check_iff _).mp accepted)
    have boxes := replacement.box_eq checkedFirst checkedNext
    have second := (second_is_native_sigma sum first base _).trans
      ((congrArg sum.unpackValue.apply (sum.sumFamily.type.kan.compose_equal boxes _ _)).trans
        (second_is_native_sigma sum next base _).symm)
    rw [dite_eq_left ready, dite_eq_left accepted]
    apply congrArg some
    cases which
    · exact (second_at_first sum first base _).symm.trans
        ((congrArg sum.tail.family.projection.apply second).trans (second_at_first sum next base _))
    · exact second
  · have missing : ¬ (raw sum next base).check sum.sums.projection = true := by
      intro accepted
      let checkedNext := checked sum next base (((raw sum next base).check_iff _).mp accepted)
      exact ready ((same.symm.coverFor checkedNext).check_eq _ ▸ accepted)
    rw [dite_eq_right ready, dite_eq_right missing]

end Boundary

structure Source (sum : SigmaPresentation domain) (Γ : List Family) (d : Nat) where
  base : domain.context.Code (d+1)
  fields : OpenRussellComposition.Source Γ sum.sumFamily d

namespace Source

variable {sum : SigmaPresentation domain} (source : Source sum Γ d)

def composition : OpenExpr Γ sum.sumFamily d :=
  .compose source.base source.fields.cap source.fields.sides

def direct (which : Projection) : OpenExpr Γ (which.target sum) d :=
  .unary (which.rule sum) source.composition

def execute (which : Projection) (env : Environment Γ d) (sub : CubeSub d e) :
    Process.{0,0} (Option ((which.target sum).At e)) :=
  let base := domain.context.rename source.base sub.lift
  (source.fields.prepare env sub).checkedBind fun fields =>
    if ready : (Boundary.raw sum fields base).check sum.sums.projection = true then
      .visit (Boundary.graph sum fields base (((Boundary.raw sum fields base).check_iff _).mp ready) which)
        (fun actual => .done (some actual))
    else .done none

private theorem readRelated (base : domain.context.Code (e+1)) (which : Projection)
    {first next : Option (Prepared sum.sumFamily e)} (same : Option.Rel Prepared.Same first next) :
    first.bind (fun fields => Boundary.read sum fields base which) =
      next.bind (fun fields => Boundary.read sum fields base which) := by
  cases same with
  | none => rfl
  | some related => exact Boundary.read_congr sum base related which

theorem execute_lexical (which : Projection) (env : Environment Γ d) (sub : CubeSub d e) :
    (source.execute which env sub).run =
      (source.fields.lexical env sub).bind
        (fun fields => Boundary.read sum fields (domain.context.rename source.base sub.lift) which) := by
  rw [Process.run_exact, execute, Process.result_checkedBind]
  refine Eq.trans ?_ (readRelated _ which (source.fields.prepare_lexical env sub))
  cases prepared : (source.fields.prepare env sub).result with
  | none => rfl
  | some fields =>
    by_cases ready : (Boundary.raw sum fields (domain.context.rename source.base sub.lift)).check sum.sums.projection = true
    · simp only [Option.bind_some, Boundary.read, dite_eq_left ready, Process.result, Boundary.graph_exact]
    · simp only [Option.bind_some, Boundary.read, dite_eq_right ready, Process.result]

private theorem certify_code_exact {family : Family} (term : Term family e) :
    (certify term).map CheckedTerm.code = term.inferCode := by
  cases read : term.inferCode with
  | none =>
    unfold certify
    split
    · rfl
    · rename_i code accepted
      rw [read] at accepted
      cases accepted
  | some value => rw [certify_code read, Option.map_some]

theorem direct_infer (which : Projection) (env : Environment Γ d) (sub : CubeSub d e) :
    (source.direct which).inferAt env sub =
      (source.fields.lexical env sub).bind
        (fun fields => Boundary.readCode sum fields (domain.context.rename source.base sub.lift) which) := by
  rw [direct, OpenExpr.inferAt_unary]
  unfold composition OpenExpr.inferAt Expr.inferAt OpenRussellComposition.Source.lexical
  simp only [OpenExpr.instantiate, Expr.elaborate]
  cases capRead : (source.fields.cap.instantiate env).elaborate sub with
  | none => rfl
  | some checkedCap =>
    cases sidesRead : (source.fields.sides.instantiate env).elaborate sub with
    | none => rfl
    | some checkedSides =>
      have present := checkedCap.accepted
      rw [Term.inferCode_exact] at present
      obtain ⟨cap, foundCap, capCode⟩ := Option.map_eq_some_iff.mp present
      simp only [Option.bind_eq_bind, Option.bind_some, foundCap, certify_code_exact, Term.inferCode,
        checkedCap.accepted, Rows.inferCode_exact]
      cases foundSides : checkedSides.infer with
      | none => rfl
      | some sides =>
        simp only [Option.map_some, Option.bind_some]
        rw [← capCode]
        let base := domain.context.rename source.base sub.lift
        let fields : Prepared sum.sumFamily e := ⟨cap, sides⟩
        change (if ready : (Boundary.raw sum fields base).check sum.sums.projection = true then
            some (sum.sumKernel.result (Boundary.raw sum fields base) (((Boundary.raw sum fields base).check_iff _).mp ready))
          else none).map (which.rule sum).code = Boundary.readCode sum fields base which
        unfold Boundary.readCode
        split <;> rfl

theorem execute_direct (which : Projection) (env : Environment Γ d) (sub : CubeSub d e) :
    (source.execute which env sub).run = ((source.direct which).execution env sub).run := by
  rw [source.execute_lexical, Process.run_exact ((source.direct which).execution env sub),
    (source.direct which).execution_exact, source.direct_infer]
  cases source.fields.lexical env sub with
  | none => rfl
  | some fields => exact (Boundary.readCode_sound sum fields (domain.context.rename source.base sub.lift) which).symm

theorem execute_accepted (which : Projection) (env : Environment Γ d) (sub : CubeSub d e) :
    (source.execute which env sub).run.isSome = true ↔
      ∃ fields, source.fields.lexical env sub = some fields ∧
        Boundary.Valid sum fields (domain.context.rename source.base sub.lift) := by
  rw [source.execute_lexical]
  cases prepared : source.fields.lexical env sub with
  | none => simp
  | some fields =>
    simp only [Option.bind_some, Option.some.injEq, exists_eq_left']
    unfold Boundary.read
    split
    · rename_i ready
      exact ⟨fun _ => (RawBox.check_iff _ _).mp ready, fun _ => rfl⟩
    · rename_i missing
      constructor
      · intro impossible
        cases impossible
      · exact fun ready => False.elim (missing ((RawBox.check_iff _ _).mpr ready))

theorem execute_index (env : Environment Γ d) (sub : CubeSub d e) :
    ((source.execute .second env sub).run).map sum.tail.family.projection.apply =
      (source.execute .first env sub).run := by
  rw [execute_lexical, execute_lexical]
  cases prepared : source.fields.lexical env sub with
  | none => rfl
  | some fields =>
    simp only [Option.bind_some, Boundary.read]
    by_cases ready : (Boundary.raw sum fields (domain.context.rename source.base sub.lift)).check sum.sums.projection = true
    · simp only [dite_eq_left ready, Option.map_some]
      exact congrArg some (Boundary.second_at_first sum fields (domain.context.rename source.base sub.lift) _)
    · simp only [dite_eq_right ready, Option.map_none]

theorem execute_pull (which : Projection) (env : Environment Γ d) (sub : CubeSub d e) (probe : CubeSub e f)
    {result : (which.target sum).At e} (accepted : (source.execute which env sub).run = some result) :
    (source.execute which env (sub.thenDo probe)).run = some ((which.target sum).restrict result probe) := by
  rw [source.execute_direct, Process.run_exact ((source.direct which).execution _ _),
    (source.direct which).execution_exact] at accepted ⊢
  obtain ⟨code, found, same⟩ := Option.map_eq_some_iff.mp accepted
  obtain ⟨nextCode, read, restricted⟩ := (source.direct which).inferAt_stable env sub probe found
  rw [read, Option.map_some, restricted, same]

def reindex (sub : CubeSub d e) : Source sum Γ e :=
  ⟨domain.context.rename source.base sub.lift, source.fields.reindex sub⟩

theorem execute_reindex (which : Projection) (env : Environment Γ d) (sub : CubeSub d e) (probe : CubeSub e f) :
    ((source.reindex sub).execute which (env.reindex sub) probe).run =
      (source.execute which env (sub.thenDo probe)).run := by
  rw [execute_direct, execute_direct]
  exact (source.direct which).execution_reindex env sub probe

def quote : Source (FaithfulCodeQuotient.sigmaPresentation sum) (Γ.map FaithfulCodeQuotient.family) d :=
  ⟨FaithfulCodeQuotient.quote domain.context source.base, source.fields.quote⟩

theorem quote_direct_first :
    source.quote.direct .first = FaithfulCodeQuotient.quoteOpen (source.direct .first) := by
  unfold quote direct composition OpenRussellComposition.Source.quote
  simp only [FaithfulCodeQuotient.quoteOpen, Projection.rule, FaithfulCodeQuotient.sigma_first]
  rfl

theorem quote_direct_second :
    source.quote.direct .second = FaithfulCodeQuotient.quoteOpen (source.direct .second) := rfl

theorem execute_quote_first (env : Environment Γ d) (sub : CubeSub d e) :
    (source.quote.execute .first (FaithfulCodeQuotient.quoteEnvironment Γ env) sub).run =
      (source.execute .first env sub).run := by
  rw [execute_direct, execute_direct, Process.run_exact, Process.run_exact,
    OpenExpr.execution_exact, OpenExpr.execution_exact, source.quote_direct_first,
    FaithfulCodeQuotient.quote_open_infer]
  exact Option.map_map _ _ _

theorem execute_quote_second (env : Environment Γ d) (sub : CubeSub d e) :
    (source.quote.execute .second (FaithfulCodeQuotient.quoteEnvironment Γ env) sub).run =
      (source.execute .second env sub).run := by
  rw [execute_direct, execute_direct, Process.run_exact, Process.run_exact,
    OpenExpr.execution_exact, OpenExpr.execution_exact, source.quote_direct_second]
  change ((FaithfulCodeQuotient.quoteOpen (source.direct .second)).inferAt
    (FaithfulCodeQuotient.quoteEnvironment Γ env) sub).map
      (FaithfulCodeQuotient.family sum.tailFamily).codes.denote = _
  rw [FaithfulCodeQuotient.quote_open_infer]
  exact Option.map_map _ _ _

theorem execute_normal (which : Projection) (env : Environment Γ d) (sub : CubeSub d e) :
    let term := (FaithfulCodeQuotient.SourceQuotient.present (source.direct which)).normalizeWithFusion
    (term.inferAt env sub).map (FaithfulCodeQuotient.family (which.target sum)).codes.denote =
      (source.execute which env sub).run := by
  dsimp only
  rw [FaithfulCodeQuotient.SourceQuotient.normalizeWithFusion_inferAt,
    FaithfulCodeQuotient.SourceQuotient.inferAt_present, execute_direct, Process.run_exact, OpenExpr.execution_exact]
  exact Option.map_map _ _ _

end Source

namespace VertexExample

open VertexLabelKernel (Vertex)
open VertexLabelSigmaKernel (SumCode sumCodes sumKernel tail tailCodes tailKernel)
open VertexLabelPiKernel (domainFamily)

private abbrev Grade : Bool → Type
  | false => Fin 1
  | true => Fin 2

private instance (head : Bool) : DecidableEq (Grade head) := by
  cases head <;> (unfold Grade; infer_instance)

private def fallback : (head : Bool) → Grade head
  | false => 0
  | true => 0

private def label : Bool → Sigma Grade
  | false => ⟨false, 0⟩
  | true => ⟨true, 1⟩

private noncomputable def sum : SigmaPresentation (domainFamily Bool) where
  tail := tail Grade fallback
  formation := .given _
  outputs := tailCodes Grade fallback
  outputKernel := tailKernel Grade fallback
  sums := sumCodes Grade fallback
  sumKernel := sumKernel Grade fallback
  pack table := table
  pack_sound _ := rfl
  unpack table := table
  unpack_sound _ := rfl

private noncomputable def env : Environment [sum.sumFamily] 1 :=
  Environment.extend (Γ := []) (fun {_} name => nomatch name)
    (.ordinary (.given (fun _ => label false)) : Expr sum.sumFamily 1)

private noncomputable def source : Source sum [sum.sumFamily] 1 :=
  ⟨(), ⟨.cut (.var .here) (.var .here),
    .cons (.literal 0 true) (.closed (.ordinary (.given (fun v => label (v 0))))) .nil⟩⟩

private noncomputable def incompatible : Source sum [sum.sumFamily] 1 :=
  ⟨(), ⟨source.fields.cap,
    .cons (.literal 0 true) (.closed (.ordinary (.given (fun _ => label true)))) .nil⟩⟩

private def high : CubeSub 1 0 := fun _ => .top
private def low : CubeSub 1 0 := fun _ => .bottom
private def reverse : CubeSub 1 1 := fun name => .literal name false

theorem side_changes_grade :
    (source.execute .first env high).run = some ((domainFamily Bool).codes.denote (fun _ => true)) := by
  rw [source.execute_direct, Process.run_exact, OpenExpr.execution_exact]
  rfl

theorem dependent_payload :
    (source.execute .second env high).run = some (sum.outputs.denote (fun _ => label true)) := by
  rw [source.execute_direct, Process.run_exact, OpenExpr.execution_exact]
  rfl

theorem outside_guard :
    (source.execute .second env low).run = some (sum.outputs.denote (fun _ => label false)) := by
  rw [source.execute_direct, Process.run_exact, OpenExpr.execution_exact]
  rfl

theorem reversal :
    ((source.reindex reverse).execute .second (env.reindex reverse) high).run =
      some (sum.outputs.denote (fun _ => label false)) := by
  rw [source.execute_reindex, show reverse.thenDo high = low from rfl]
  exact outside_guard

theorem rejects_wrong_cap :
    (incompatible.execute .second env high).run = none := by
  rw [incompatible.execute_direct, Process.run_exact, OpenExpr.execution_exact]
  rfl

end VertexExample

end NatCubical.Glue.Sections.OpenSigmaComposition

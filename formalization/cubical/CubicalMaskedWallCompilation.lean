import CubicalComposedPrincipalCuts
import CubicalVertexLabelKernel

namespace NatCubical.Glue.Sections.ComposedKanInference.MaskedWalls

open BoundSides (CubeSub Dimension Profile profileDimension)
open AnnotatedJudgementCheck (RawBox Row)

variable {family : Family} {d : Nat}

structure Side (family : Family) (d : Nat) where
  guard : Dimension d
  line : Term family (d+1)

private def chartRow (line : Term family (d+1)) (chart : Profile d) :
    Option (Row family.codes.language d) :=
  ((line.reindex (GeneratedGuard.clampClause chart).lift).inferCode).map
    (fun code => ⟨profileDimension chart, code⟩)

private def chartRows (line : Term family (d+1)) :
    List (Profile d) → Option (List (Row family.codes.language d))
  | [] => some []
  | chart :: rest => do
    let row ← chartRow line chart
    let tail ← chartRows line rest
    return row :: tail

def Side.prepare (side : Side family d) : Option (List (Row family.codes.language d)) :=
  chartRows side.line (FaceCharts.canonical side.guard)

/-- A side is checked only after making its supporting chart full. In
particular an empty extent supplies no line and runs no check. -/
def prepare : List (Side family d) → Option (List (Row family.codes.language d))
  | [] => some []
  | side :: rest => do
    let localRows ← side.prepare
    let remaining ← prepare rest
    return localRows ++ remaining

def asRows : List (Row family.codes.language d) → Rows family d
  | [] => .nil
  | row :: rest => .cons row.guard (.given row.line) (asRows rest)

@[simp] theorem asRows_codes (rows : List (Row family.codes.language d)) :
    (asRows rows).inferCode = some rows := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    cases row
    simp [asRows, Rows.inferCode, Term.inferCode, ih]

private theorem chartRows_defined (line : Term family (d+1)) (charts : List (Profile d)) :
    (chartRows line charts).isSome = true ↔
    ∀ c ∈ charts, ((line.reindex (GeneratedGuard.clampClause c).lift).inferCode).isSome = true := by
  induction charts with
  | nil => simp [chartRows]
  | cons first rest ih =>
    cases read : (line.reindex (GeneratedGuard.clampClause first).lift).inferCode <;>
      cases later : chartRows line rest <;> simp [chartRows, chartRow, read, later, ← ih]

theorem prepare_defined (sides : List (Side family d)) :
    (prepare sides).isSome = true ↔
    ∀ s ∈ sides, ∀ c ∈ FaceCharts.canonical s.guard,
      ((s.line.reindex (GeneratedGuard.clampClause c).lift).inferCode).isSome = true := by
  induction sides with
  | nil => simp [prepare]
  | cons first rest ih =>
    have localDefined := chartRows_defined first.line (FaceCharts.canonical first.guard)
    change first.prepare.isSome = true ↔ _ at localDefined
    cases read : first.prepare <;> cases later : prepare rest <;>
      simp [prepare, read, later, ← localDefined, ← ih]

private theorem chartRows_mem {line : Term family (d+1)} {charts : List (Profile d)}
    {rows : List (Row family.codes.language d)} (found : chartRows line charts = some rows)
    (row : Row family.codes.language d) :
    row ∈ rows ↔ ∃ c ∈ charts, chartRow line c = some row := by
  induction charts generalizing rows with
  | nil =>
    cases Option.some.inj found
    simp
  | cons first rest ih =>
    cases head : chartRow line first with
    | none => simp [chartRows, head] at found
    | some entry =>
      cases tail : chartRows line rest with
      | none => simp [chartRows, head, tail] at found
      | some later =>
        have exactRows : entry :: later = rows := by simpa [chartRows, head, tail] using found
        subst rows
        simp [ih tail, head, eq_comm]

theorem prepared_member {sides : List (Side family d)} {rows : List (Row family.codes.language d)}
    (found : prepare sides = some rows) (row : Row family.codes.language d) :
    row ∈ rows ↔ ∃ s ∈ sides, ∃ c ∈ FaceCharts.canonical s.guard,
      (s.line.reindex (GeneratedGuard.clampClause c).lift).inferCode = some row.line ∧
      row.guard = profileDimension c := by
  have entry_exact (line : Term family (d+1)) (c : Profile d) :
      chartRow line c = some row ↔
        (line.reindex (GeneratedGuard.clampClause c).lift).inferCode = some row.line ∧
        row.guard = profileDimension c := by
    cases row with
    | mk guard value =>
      cases checked : (line.reindex (GeneratedGuard.clampClause c).lift).inferCode <;>
        simp [chartRow, checked, eq_comm, and_comm]
  induction sides generalizing rows with
  | nil =>
    cases Option.some.inj found
    simp
  | cons first rest ih =>
    cases head : first.prepare with
    | none => simp [prepare, head] at found
    | some entries =>
      cases tail : prepare rest with
      | none => simp [prepare, head, tail] at found
      | some later =>
        have exactRows : entries ++ later = rows := by simpa [prepare, head, tail] using found
        subst rows
        have selected := chartRows_mem (show chartRows first.line (FaceCharts.canonical first.guard) = some entries from head) row
        simp [selected, ih tail, entry_exact]

/-- Clamping changes the presentation of the wall but keeps its exact
extent on all generalized signed cubes. -/
theorem prepared_extent {sides : List (Side family d)} {rows : List (Row family.codes.language d)}
    (prepared : prepare sides = some rows) (sub : CubeSub d e) :
    (∃ row ∈ rows, (Extent.formula row.guard).holds sub) ↔
      ∃ s ∈ sides, (Extent.formula s.guard).holds sub := by
  constructor
  · rintro ⟨row, present, active⟩
    obtain ⟨s, listed, c, chart, _, same⟩ := (prepared_member prepared row).mp present
    exact ⟨s, listed, (FaceCharts.covers_iff s.guard sub).mpr ⟨c, chart, same ▸ active⟩⟩
  · rintro ⟨s, present, active⟩
    obtain ⟨c, chart, exposed⟩ := (FaceCharts.covers_iff s.guard sub).mp active
    have all := (prepare_defined sides).mp (by simp [prepared])
    cases read : (s.line.reindex (GeneratedGuard.clampClause c).lift).inferCode with
    | none =>
      have contrary := all s present c chart
      simp [read] at contrary
    | some value =>
      let row : Row family.codes.language d := ⟨profileDimension c, value⟩
      exact ⟨row, (prepared_member prepared row).mpr ⟨s, present, c, chart, read, rfl⟩, exposed⟩

structure Source (family : Family) (d : Nat) where
  base : family.context.Code (d+1)
  cap : Term family d
  sides : List (Side family d)

def Source.term (source : Source family d) : Option (Term family d) :=
  (prepare source.sides).map (fun list => .compose source.base source.cap (asRows list))

def Source.inferCode (source : Source family d) : Option (family.Code d) :=
  source.term.bind Term.inferCode

def Source.compile (source : Source family d) :
    Option (CheckedKanJudgement.AcceptedJudgement family.context.family family.type d) :=
  source.term.bind Term.compile

theorem Source.compile_accepted (source : Source family d) :
    source.compile.isSome = true ↔ source.inferCode.isSome = true := by
  unfold Source.compile Source.inferCode
  cases source.term with
  | none => simp
  | some term => exact term.compile_accepted

structure Accepted (source : Source family d) (result : family.Code d) where
  cap : family.Code d
  rows : List (Row family.codes.language d)
  capRead : source.cap.inferCode = some cap
  sidesRead : prepare source.sides = some rows
  valid : RawBox.Valid family.codes.projection ⟨source.base, cap, rows⟩
  output : family.kernel.result ⟨source.base, cap, rows⟩ valid = result

theorem Source.infer_exact (source : Source family d) (code : family.Code d) :
    source.inferCode = some code ↔ Nonempty (Accepted source code) := by
  unfold Source.inferCode Source.term
  cases prepared : prepare source.sides with
  | none =>
    constructor
    · simp
    · rintro ⟨witness⟩
      have impossible := witness.sidesRead
      rw [prepared] at impossible
      cases impossible
  | some rows =>
    cases read : source.cap.inferCode with
    | none =>
      constructor
      · simp [Term.inferCode, read]
      · rintro ⟨witness⟩
        have impossible := witness.capRead
        simp [read] at impossible
    | some cap =>
      let raw : RawBox family.codes.language family.context d := ⟨source.base, cap, rows⟩
      by_cases accepted : raw.check family.codes.projection = true
      · let valid := (raw.check_iff family.codes.projection).mp accepted
        constructor
        · intro found
          have out : family.kernel.result raw valid = code :=
            by simpa [Term.inferCode, read, raw, accepted, valid] using found
          exact ⟨⟨cap, rows, read, prepared, valid, out⟩⟩
        · rintro ⟨witness⟩
          obtain ⟨otherCap, otherRows, capRead, rowsRead, validOther, out⟩ := witness
          cases Option.some.inj (capRead.symm.trans read)
          cases Option.some.inj (rowsRead.symm.trans prepared)
          simpa [Term.inferCode, read, raw, accepted, valid] using out
      · constructor
        · simp [Term.inferCode, read, raw, accepted]
        · rintro ⟨witness⟩
          obtain ⟨otherCap, otherRows, capRead, rowsRead, valid, _⟩ := witness
          cases Option.some.inj (capRead.symm.trans read)
          cases Option.some.inj (rowsRead.symm.trans prepared)
          exact (accepted ((raw.check_iff family.codes.projection).mpr valid)).elim

namespace Accepted

variable {source : Source family d} {code : family.Code d}

def raw (cert : Accepted source code) : RawBox family.codes.language family.context d :=
  ⟨source.base, cert.cap, cert.rows⟩

def checked (cert : Accepted source code) : RawBox.Checked family.codes.projection cert.raw :=
  cert.raw.certify family.codes.projection ((cert.raw.check_iff family.codes.projection).mpr cert.valid)

theorem extent (cert : Accepted source code) (sub : CubeSub d e) :
    cert.checked.box.extent.holds sub ↔ ∃ s ∈ source.sides, (Extent.formula s.guard).holds sub :=
  (cert.checked.extent_exact sub).trans (prepared_extent cert.sidesRead sub)

/-- Every stored chart code is reachable from the corresponding raw
side on that chart by actual principal contractions. -/
theorem chart_discharges (cert : Accepted source code) {s : Side family d} (listed : s ∈ source.sides)
    {c : Profile d} (chart : c ∈ FaceCharts.canonical s.guard) :
    ∃ line : family.Code (d+1), (⟨profileDimension c, line⟩ : Row family.codes.language d) ∈ cert.rows ∧
      (s.line.reindex (GeneratedGuard.clampClause c).lift).CutSteps (.given line) := by
  have all := (prepare_defined source.sides).mp (by simp [cert.sidesRead]) s listed c chart
  cases read : (s.line.reindex (GeneratedGuard.clampClause c).lift).inferCode with
  | none => simp [read] at all
  | some line =>
    exact ⟨line, (prepared_member cert.sidesRead _).mpr ⟨s, listed, c, chart, read, rfl⟩,
      Term.cutNormal_reaches _ read⟩

/-- The checked wall supplies a whole side line from every prepared
chart forced by a generalized cube, with equality across overlaps. -/
theorem wall_on_chart (cert : Accepted source code) (sub : CubeSub d e)
    (active : cert.checked.box.extent.holds sub)
    {s : Side family d} (listed : s ∈ source.sides) {c : Profile d}
    (chart : c ∈ FaceCharts.canonical s.guard)
    (exposed : (Extent.formula (profileDimension c)).holds sub)
    {line : family.Code (d+1)}
    (read : (s.line.reindex (GeneratedGuard.clampClause c).lift).inferCode = some line) :
    cert.checked.box.side.value sub active = family.restrict (family.codes.denote line) sub.lift := by
  let row : Row family.codes.language d := ⟨profileDimension c, line⟩
  exact cert.checked.row_exact sub active row
    ((prepared_member cert.sidesRead row).mpr ⟨s, listed, c, chart, read, rfl⟩) exposed

theorem value (cert : Accepted source code) :
    family.codes.denote code = family.type.kan.compose cert.checked.box cert.checked.allowed :=
  (congrArg family.codes.denote cert.output).symm.trans (family.kernel.result_exact cert.raw cert.valid)

theorem directed (cert : Accepted source code) :
    let term : Term family d := .compose source.base source.cap (asRows cert.rows)
    source.term = some term ∧ term.CutSteps (.given code) := by
  simp only [Source.term, cert.sidesRead, Option.map_some, true_and]
  apply Term.cutNormal_reaches
  have accepted := (source.infer_exact code).mpr ⟨cert⟩
  simpa only [Source.inferCode, Source.term, cert.sidesRead, Option.map_some, Option.bind_some] using accepted

end Accepted

/-- Semantic conditions for a proposed actual original-face box. A
realization may use side terms that have no generic inference. -/
structure Realization (source : Source family d) (box : Box family.type.family.projection d) where
  cap : family.Code d
  capRead : source.cap.inferCode = some cap
  capExact : box.cap = family.codes.denote cap
  baseExact : box.parameter = family.context.denote source.base
  chartsReady : (prepare source.sides).isSome = true
  extent : ∀ {e} (sub : CubeSub d e), box.extent.holds sub ↔
    ∃ s ∈ source.sides, (Extent.formula s.guard).holds sub
  locally : ∀ {e} (sub : CubeSub d e) (active : box.extent.holds sub)
    {s : Side family d} (_ : s ∈ source.sides) {c : Profile d}
    (_ : c ∈ FaceCharts.canonical s.guard) (_ : (Extent.formula (profileDimension c)).holds sub)
    {code : family.Code (d+1)} (_ : (s.line.reindex (GeneratedGuard.clampClause c).lift).inferCode = some code),
    box.side.value sub active = family.restrict (family.codes.denote code) sub.lift

def Accepted.realizes (cert : Accepted source code) : Realization source cert.checked.box where
  cap := cert.cap
  capRead := cert.capRead
  capExact := cert.checked.cap_exact
  baseExact := cert.checked.parameter_exact
  chartsReady := by simp [cert.sidesRead]
  extent := cert.extent
  locally := by
    intro e sub active side listed chart present exposed localCode read
    exact cert.wall_on_chart sub active listed present exposed read

namespace Realization

variable {source : Source family d} {box : Box family.type.family.projection d}

private theorem allowsRow (real : Realization source box)
    {rows : List (Row family.codes.language d)} (ready : prepare source.sides = some rows)
    (sub : CubeSub d e) (row : Row family.codes.language d) (listed : row ∈ rows)
    (active : (Extent.formula row.guard).holds sub) : box.extent.holds sub :=
  (real.extent sub).mpr ((prepared_extent ready sub).mp ⟨row, listed, active⟩)

private theorem actualRow (real : Realization source box)
    {rows : List (Row family.codes.language d)} (ready : prepare source.sides = some rows)
    (sub : CubeSub d e) (here : box.extent.holds sub) (row : Row family.codes.language d)
    (member : row ∈ rows) (active : (Extent.formula row.guard).holds sub) :
    box.side.value sub here = family.restrict (family.codes.denote row.line) sub.lift := by
  obtain ⟨sourceSide, included, c, chart, read, same⟩ := (prepared_member ready row).mp member
  exact real.locally sub here included chart (same ▸ active) read

private theorem valid (real : Realization source box)
    {rows : List (Row family.codes.language d)} (ready : prepare source.sides = some rows) :
    RawBox.Valid family.codes.projection ⟨source.base, real.cap, rows⟩ := by
  constructor
  · have law := box.capAt
    rw [real.capExact, real.baseExact] at law
    exact law
  · intro row listed e sub holds
    have onBox := real.allowsRow ready sub row listed holds
    have law := box.lower sub onBox
    change family.restrict (box.side.value sub onBox) (CubeSub.close false) = family.restrict box.cap sub at law
    rw [real.actualRow ready sub onBox row listed holds, real.capExact] at law
    exact law
  · intro row listed e sub holds
    have onBox := real.allowsRow ready sub row listed holds
    have law := box.sideAt sub onBox
    rw [real.actualRow ready sub onBox row listed holds, real.baseExact] at law
    exact law
  · apply List.pairwise_of_forall_sublist
    intro left right paired e sub leftHere rightHere
    have leftListed : left ∈ rows := paired.subset (by simp)
    have rightListed : right ∈ rows := paired.subset (by simp)
    have here := real.allowsRow ready sub left leftListed leftHere
    exact (real.actualRow ready sub here left leftListed leftHere).symm.trans
      (real.actualRow ready sub here right rightListed rightHere)


theorem compile_exact (real : Realization source box) :
    ∃ code, ∃ cert : Accepted source code, source.inferCode = some code ∧ cert.checked.box = box := by
  cases prepared : prepare source.sides with
  | none =>
    have impossible := real.chartsReady
    simp [prepared] at impossible
  | some rows =>
    let compatible := real.valid prepared
    let code := family.kernel.result ⟨source.base, real.cap, rows⟩ compatible
    let cert : Accepted source code := ⟨real.cap, rows, real.capRead, prepared, compatible, rfl⟩
    refine ⟨code, cert, (source.infer_exact code).mpr ⟨cert⟩, ?_⟩
    apply Box.ext_components
    · exact cert.checked.parameter_exact.trans real.baseExact.symm
    · exact Extent.ext_holds fun sub => (cert.extent sub).trans (real.extent sub).symm
    · exact cert.checked.cap_exact.trans real.capExact.symm
    · intro e sub here there
      obtain ⟨row, listed, active⟩ := (cert.checked.extent_exact sub).mp here
      exact (cert.checked.row_exact sub here row listed active).trans
        (real.actualRow prepared sub there row listed active).symm

theorem compile_value (real : Realization source box)
    (allowed : Cofibrations.original.allows box.extent) {code : family.Code d}
    (accepted : source.inferCode = some code) :
    family.codes.denote code = family.type.kan.compose box allowed := by
  obtain ⟨computed, cert, inferred, same⟩ := real.compile_exact
  cases Option.some.inj (accepted.symm.trans inferred)
  exact cert.value.trans (family.type.kan.compose_equal same _ _)

theorem recheck_pull (real : Realization source box)
    (allowed : Cofibrations.original.allows box.extent) (sub : CubeSub d e)
    {pulled : Source family e} (presentation : Realization pulled (box.pull sub))
    {first : family.Code d} {next : family.Code e}
    (initial : source.inferCode = some first) (checked : pulled.inferCode = some next) :
    family.codes.denote next = family.restrict (family.codes.denote first) sub := by
  have pullAllowed := Cofibrations.original.pull allowed sub
  rw [presentation.compile_value pullAllowed checked, real.compile_value allowed initial]
  exact (family.type.kan.natural box allowed sub).symm

end Realization


namespace Example

noncomputable section

open AnnotatedJudgementCheck (terminalLanguage)
open VertexLabelKernel (Vertex)

private abbrev labels : Family :=
  ⟨terminalLanguage, VertexLabelKernel.family Bool, .given (VertexLabelKernel.family Bool),
    VertexLabelKernel.codes Bool, VertexLabelKernel.kernel Bool⟩

private def i : Dimension 2 := .literal 0 true
private def j : Dimension 2 := .literal 1 true

/-- At the lower face of the inner box the side has a defect exactly
at the vertex excluded by the outer mask. The actual upper table is
nonconstant, and the two chart presentations share a nonempty overlap. -/
private def sideCode (v : Vertex 4) : Bool :=
  if v 0 then v 1 && v 2 && v 3 else !v 2 && !v 3

private def line : Term labels 3 :=
  .compose () (.given (fun _ => false)) (.cons .top (.given sideCode) .nil)

private def source : Source labels 2 :=
  ⟨(), .given (fun _ => false), [⟨.join i j, line⟩]⟩

private def ordinary : Term labels 2 :=
  .compose () (.given (fun _ => false)) (.cons (.join i j) line .nil)

private def normalized : Option (labels.Code 2) := source.inferCode

theorem rejected_without_mask :
    line.inferCode.isNone = true ∧ ordinary.inferCode.isNone = true :=
  ⟨rfl, rfl⟩

theorem two_prepared_charts : (prepare source.sides).map List.length = some 2 :=
  rfl

private def overlapping : Source labels 2 :=
  { source with sides := [⟨i, line⟩, ⟨j, .given (fun _ => false)⟩] }

theorem incompatible_overlap :
    (prepare overlapping.sides).isSome = true ∧ overlapping.inferCode.isNone = true :=
  ⟨rfl, rfl⟩

theorem no_check_on_empty_extent :
    (prepare [(⟨.meet i i.neg, line⟩ : Side labels 2)]).map List.length = some 0 :=
  rfl

theorem chart_values :
    normalized.map (fun code => code (fun _ => false)) = some false ∧
    normalized.map (fun code => code (fun k => k.val == 0)) = some false ∧
    normalized.map (fun code => code (fun k => k.val == 1)) = some false ∧
    normalized.map (fun code => code (fun _ => true)) = some true :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem prepared_cut : ∃ term, ∃ code : labels.Code 2,
    source.term = some term ∧ term.CutSteps (.given code) ∧
    source.inferCode = some code := by
  cases found : source.inferCode with
  | none => have impossible := congrArg (Option.map (fun code => code (fun _ => true))) found
            rw [show source.inferCode = normalized from rfl, chart_values.2.2.2] at impossible
            cases impossible
  | some code =>
    obtain ⟨cert⟩ := (source.infer_exact code).mp found
    obtain ⟨built, reduction⟩ := cert.directed
    exact ⟨_, code, built, reduction, rfl⟩

end

end Example
end NatCubical.Glue.Sections.ComposedKanInference.MaskedWalls

import CubicalFreeChosenCircleFormation
import CubicalNativeCircleFilling
import CubicalFreeChosenCircleFamily
import CubicalFaithfulNatElimination

namespace NatCubical.Glue.Sections.FreeCircleEffectiveElimination

open BoundSides (CubeSub profileDimension)
open NatCubical.DependentVectors (CircleAtom)
open NatCubical.DependentVectors.RecursiveCircle (Expr systemTyped_atom)
open FreeChosenCircle (Syntax Rows Checked Valid ValidRows quote space)
open FreeChosenCircleReification (CutFree CutFreeRows)
open FreeChosenCircleFormation (comparison)
open FreeCircleAnnotatedBoundary (baseLanguage)
open AnnotatedJudgementCheck (RawBox Row)
open NativeCircleFilling.WrittenBox (Represents)
open RecursiveKanJudgements (Codes Kernel)
open ScheduledRussellProducts (Small)

abbrev circleLanguage := comparison.language
abbrev Written (d : Nat) := RawBox circleLanguage baseLanguage d

/-- A checked representation of the actual chosen filler for a written
homogeneous box. It takes the original finite presentation as input. -/
structure Filler where
  code : {d : Nat} → (box : Written d) → RawBox.Valid comparison.over box → Checked (d+1)
  exact_fill : ∀ {d} (box : Written d) (valid : RawBox.Valid comparison.over box),
    let checked := box.certify comparison.over ((box.check_iff comparison.over).mpr valid)
    quote (code box valid).property = FreeChosenCircle.kan.cchmFilling.fill checked.box checked.allowed

abbrev checked (raw : Written d) (valid : RawBox.Valid comparison.over raw) :=
  raw.certify comparison.over ((raw.check_iff comparison.over).mpr valid)

def nativeFiller : Filler where
  code raw valid :=
    FreeChosenCircleFamily.freeResult (NativeCircleFilling.WrittenBox.fillingRaw raw)
      (NativeCircleFilling.WrittenBox.fillingRepresents raw (checked raw valid)).valid
  exact_fill raw valid := by
    let source := checked raw valid
    let fit := NativeCircleFilling.WrittenBox.fillingRepresents raw source
    exact (FreeChosenCircleFamily.freeResult_exact (NativeCircleFilling.WrittenBox.fillingRaw raw) fit.valid).trans
      (FreeChosenCircle.kan.compose_equal (fit.exact _) _ _)

/-- A reified motive on the actual free Circle. Only the two constructor
methods are supplied as codes. The other codes are derived using Kan. -/
structure Presentation where
  type : Small circleLanguage.family
  formation : FormationCompiler.Derivation circleLanguage.family type
  codes : Codes circleLanguage type
  kernel : Kernel codes
  methods : FreeChosenCircle.Methods type.family.projection
  pointCode : codes.Code 0
  loopCode : codes.Code 1
  point_exact : codes.denote pointCode = methods.base
  loop_exact : codes.denote loopCode = methods.loop

namespace Presentation

variable (motive : Presentation)

abbrev family : ComposedKanInference.Family :=
  ⟨circleLanguage, motive.type, motive.formation, motive.codes, motive.kernel⟩

noncomputable def sectionMap : Map space motive.type.family.total :=
  FreeChosenCircle.eliminate motive.methods motive.type.kan

structure Result (value : FreeChosenCircle.Cube d) where
  val : motive.codes.Code d
  property : motive.codes.denote val = motive.sectionMap.apply value
  derive : JudgementCompiler.Value motive.type.family.total (motive.codes.denote val)

theorem result_at (result : motive.Result value) :
    motive.type.family.projection.apply (motive.codes.denote result.val) = value :=
  (congrArg motive.type.family.projection.apply result.property).trans
    (FreeChosenCircle.eliminate_at motive.methods motive.type.kan value)

private theorem atom_eq (atom : CircleAtom d) :
    FreeChosenCircleAtoms.atom atom =
      match atom with
      | .base => space.restrict FreeChosenCircle.point Fin.elim0
      | .loop dim => space.restrict FreeChosenCircle.loop (fun _ => dim) := by
  cases atom with
  | base =>
    exact (FreeChosenCircle.embed_substitute (.atom .base) (systemTyped_atom _) Fin.elim0).symm
  | loop argument =>
    exact (FreeChosenCircle.embed_substitute (.atom (.loop (.literal (0 : Fin 1) true)))
      (systemTyped_atom _) (fun _ : Fin 1 => argument)).symm

def atom (atom : CircleAtom d) : motive.Result (FreeChosenCircleAtoms.atom atom) := by
  cases atom with
  | base =>
    let sub : CubeSub 0 d := Fin.elim0
    let field := motive.codes.rename motive.pointCode sub
    refine ⟨field, ?_, motive.codes.language.derivation field⟩
    exact (motive.codes.rename_denote _ sub).trans
      ((congrArg (fun value => motive.type.family.total.restrict value sub)
        (motive.point_exact.trans (FreeChosenCircle.eliminate_point motive.methods motive.type.kan).symm)).trans
        ((motive.sectionMap.natural FreeChosenCircle.point sub).trans
          (congrArg motive.sectionMap.apply (atom_eq (.base : CircleAtom d)).symm)))
  | loop argument =>
    let sub : CubeSub 1 d := fun _ => argument
    let field := motive.codes.rename motive.loopCode sub
    refine ⟨field, ?_, motive.codes.language.derivation field⟩
    exact (motive.codes.rename_denote _ sub).trans
      ((congrArg (fun value => motive.type.family.total.restrict value sub)
        (motive.loop_exact.trans (FreeChosenCircle.eliminate_loop motive.methods motive.type.kan).symm)).trans
        ((motive.sectionMap.natural FreeChosenCircle.loop sub).trans
          (congrArg motive.sectionMap.apply (atom_eq (.loop argument)).symm)))

inductive RowResults (motive : Presentation) (d : Nat) : List (Row circleLanguage d) → Type 1
  | nil : RowResults motive d []
  | cons (source : Row circleLanguage d) (result : motive.Result (circleLanguage.denote source.line))
      {rest : List (Row circleLanguage d)} : RowResults motive d rest → RowResults motive d (source :: rest)

namespace RowResults

def output : {rows : List (Row circleLanguage d)} → motive.RowResults d rows → List (Row motive.codes.language d)
  | [], .nil => []
  | _, .cons source result rest => ⟨source.guard, result.val⟩ :: output rest

def derivations : {rows : List (Row circleLanguage d)} → (marked : motive.RowResults d rows) →
    (index : Fin marked.output.length) →
    JudgementCompiler.Value motive.type.family.total (motive.codes.denote (marked.output.get index).line)
  | [], .nil, index => index.elim0
  | _, .cons _ result rest, index => Fin.cases result.derive (derivations rest) index

theorem source_of_mem {rows : List (Row circleLanguage d)} (marked : motive.RowResults d rows)
    (row : Row motive.codes.language d) (present : row ∈ marked.output) :
    ∃ source ∈ rows, source.guard = row.guard ∧
      motive.codes.denote row.line = motive.sectionMap.apply (circleLanguage.denote source.line) := by
  induction marked with
  | nil => cases present
  | cons first read rest ih =>
    rcases List.mem_cons.mp present with rfl | accepted
    · exact ⟨first, List.mem_cons_self, rfl, read.property⟩
    · obtain ⟨found, listed, guard, exactRead⟩ := ih accepted
      exact ⟨found, List.mem_cons_of_mem _ listed, guard, exactRead⟩

theorem output_of_mem {rows : List (Row circleLanguage d)} (marked : motive.RowResults d rows)
    (row : Row circleLanguage d) (present : row ∈ rows) :
    ∃ target ∈ marked.output, row.guard = target.guard := by
  induction marked with
  | nil => cases present
  | cons first read rest ih =>
    rcases List.mem_cons.mp present with same | accepted
    · subst row
      exact ⟨⟨first.guard, read.val⟩, List.mem_cons_self, rfl⟩
    · obtain ⟨found, listed, guard⟩ := ih accepted
      exact ⟨found, List.mem_cons_of_mem _ listed, guard⟩

end RowResults

private noncomputable def sectionBoundary (box : Box comparison.over.map d) :
    ScheduledCircleMotive.LiftedBoundary (over := motive.type.family.projection) box where
  cap := motive.sectionMap.apply box.cap
  capAt := FreeChosenCircle.eliminate_at motive.methods motive.type.kan box.cap
  side := box.side.map motive.sectionMap
  sideAt sub active := FreeChosenCircle.eliminate_at motive.methods motive.type.kan (box.side.value sub active)
  lower sub active := (motive.sectionMap.natural (box.side.value sub active) (CubeSub.close false)).trans
    ((congrArg motive.sectionMap.apply (box.lower sub active)).trans
      (motive.sectionMap.natural box.cap sub).symm)

private theorem section_composes (box : Box comparison.over.map d)
    (allowed : Cofibrations.original.allows box.extent) :
    motive.sectionMap.apply (FreeChosenCircle.kan.compose box allowed) =
      motive.type.kan.compose (ScheduledCircleMotive.motiveBox FreeChosenCircle.kan allowed
        (motive.sectionBoundary box)) allowed := by
  refine (FreeChosenCircle.eliminate_hcomp motive.methods motive.type.kan box allowed).trans ?_
  apply motive.type.kan.compose_equal
  · apply Box.ext_components
    · exact FreeChosenCircle.eliminate_hcomp_line motive.methods motive.type.kan box allowed
    · rfl
    · rfl
    · intros
      rfl

private def liftedBox (filler : Filler) (raw : Written d) (valid : RawBox.Valid comparison.over raw)
    (cap : motive.Result (circleLanguage.denote raw.cap)) (rows : motive.RowResults d raw.rows) :
    RawBox motive.codes.language circleLanguage d :=
  ⟨filler.code raw valid, cap.val, rows.output⟩

private theorem represents (filler : Filler) (raw : Written d) (valid : RawBox.Valid comparison.over raw)
    (cap : motive.Result (circleLanguage.denote raw.cap)) (rows : motive.RowResults d raw.rows) :
    Represents (over := motive.codes.projection) (motive.liftedBox filler raw valid cap rows)
      (ScheduledCircleMotive.motiveBox FreeChosenCircle.kan (checked raw valid).allowed
        (motive.sectionBoundary (checked raw valid).box)) := by
  let source := checked raw valid
  refine ⟨filler.exact_fill raw valid, cap.property.trans (congrArg motive.sectionMap.apply source.cap_exact.symm),
    ?_, ?_⟩
  · intro e sub
    refine (source.extent_exact sub).trans ⟨?_, ?_⟩
    · rintro ⟨row, item, active⟩
      obtain ⟨target, found, same⟩ := RowResults.output_of_mem motive rows row item
      exact ⟨target, found, same ▸ active⟩
    · rintro ⟨target, found, active⟩
      obtain ⟨row, item, same, _⟩ := RowResults.source_of_mem motive rows target found
      exact ⟨row, item, same.symm ▸ active⟩
  · intro target present e sub active onSide
    obtain ⟨row, item, same, value⟩ := RowResults.source_of_mem motive rows target present
    have sourceOn : (Extent.formula row.guard).holds sub := same.symm ▸ active
    change motive.type.family.total.restrict (motive.codes.denote target.line) sub.lift =
      motive.sectionMap.apply (source.box.side.value sub onSide)
    rw [value, motive.sectionMap.natural, source.row_exact sub onSide row item sourceOn]
    rfl

/-- The same chosen circle filler used by dependent elimination indexes
the reified target computation, with actual recursively computed rows. -/
def compose (filler : Filler) (raw : Written d) (valid : RawBox.Valid comparison.over raw)
    (cap : motive.Result (circleLanguage.denote raw.cap)) (rows : motive.RowResults d raw.rows) :
    motive.Result (FreeChosenCircle.kan.compose (checked raw valid).box (checked raw valid).allowed) := by
  let input := motive.liftedBox filler raw valid cap rows
  let fit := motive.represents filler raw valid cap rows
  let field := motive.kernel.finish input.parameter ⟨cap.val, cap.derive⟩ ⟨rows.output, rows.derivations⟩ fit.valid
  refine ⟨field.code, (motive.kernel.result_exact input fit.valid).trans ?_, field.derive⟩
  exact (motive.type.kan.compose_equal (fit.exact _) _ _).trans
    (motive.section_composes (checked raw valid).box (checked raw valid).allowed).symm

open FreeCircleInterpretation (Compatible node)
open ScheduledCircleSystems (WholeRow systemExtent_iff systemExtent_allowed gluedWall_onRow)

private abbrev Fits (cap : Syntax d) (rows : Rows d) :=
  ∀ alg : FreeChosenCircle.Algebra,
    Compatible (over := Map.identityMap alg.space) ⟨cap.read alg, cap.read alg, rfl⟩ (rows.read alg)

private theorem validCap {cap : Syntax d} {rows : Rows d} (typed : Valid (.hcomp cap rows)) : Valid cap := by
  cases typed
  assumption

private theorem validRows {cap : Syntax d} {rows : Rows d} (typed : Valid (.hcomp cap rows)) : ValidRows rows := by
  cases typed
  assumption

private theorem fits {cap : Syntax d} {rows : Rows d} (typed : Valid (.hcomp cap rows)) : Fits cap rows := by
  cases typed
  assumption

private theorem cutFreeCap {cap : Syntax d} {rows : Rows d} (shape : CutFree (.hcomp cap rows)) : CutFree cap := by
  cases shape
  assumption

private theorem cutFreeRows {cap : Syntax d} {rows : Rows d} (shape : CutFree (.hcomp cap rows)) : CutFreeRows rows := by
  cases shape
  assumption

private theorem rowHead {guard : BoundSides.Profile d} {line : Syntax (d+1)} {rest : Rows d}
    (typed : ValidRows (.cons guard line rest)) : Valid line := by cases typed; assumption

private theorem rowTail {guard : BoundSides.Profile d} {line : Syntax (d+1)} {rest : Rows d}
    (typed : ValidRows (.cons guard line rest)) : ValidRows rest := by cases typed; assumption

private theorem rowShape {guard : BoundSides.Profile d} {line : Syntax (d+1)} {rest : Rows d}
    (shape : CutFreeRows (.cons guard line rest)) : CutFree line := by cases shape; assumption

private theorem restShape {guard : BoundSides.Profile d} {line : Syntax (d+1)} {rest : Rows d}
    (shape : CutFreeRows (.cons guard line rest)) : CutFreeRows rest := by cases shape; assumption

private theorem writtenComposition {cap : Syntax d} {rows : Rows d} (lower : Valid cap) (sides : ValidRows rows)
    (laws : Fits cap rows) :
    let raw := comparison.rawBox ⟨cap, lower⟩ rows sides
    let valid := (raw.check_iff comparison.over).mp ((comparison.boundary_iff lower sides).mpr laws)
    FreeChosenCircle.kan.compose (checked raw valid).box (checked raw valid).allowed =
      quote (.hcomp lower sides laws) := by
  intro raw valid
  let written := node (FreeChosenCircle.quotientRows_compatible lower sides laws)
  let rowValue := fun (row : Row circleLanguage d) => (⟨row.guard, circleLanguage.denote row.line⟩ : WholeRow space d)
  have values : raw.rows.map rowValue = FreeChosenCircle.quotientRows rows sides :=
    comparison.table_values rows sides
  have represented : Represents (over := comparison.over) raw written.baseBox := by
    refine ⟨rfl, rfl, ?_, ?_⟩
    · intro e sub
      refine (systemExtent_iff _ sub).trans ⟨?_, ?_⟩
      · rintro ⟨field, present, active⟩
        rw [← values] at present
        obtain ⟨row, listed, rfl⟩ := List.mem_map.mp present
        exact ⟨row, listed, active⟩
      · rintro ⟨row, listed, active⟩
        exact ⟨rowValue row, values ▸ List.mem_map_of_mem listed, active⟩
    · intro row present e sub active onSide
      exact (gluedWall_onRow (row := rowValue row) written.overlap (values ▸ List.mem_map_of_mem present)
        sub active onSide).symm
  exact (FreeChosenCircle.kan.compose_equal (represented.exact (checked raw valid)) _ _).trans
    (FreeChosenCircle.written_hcomp lower sides laws).symm

mutual

/-- Compile a normalized source recursively. Both the cap and each
whole side supply an actual result, over the original source code. -/
def compile (filler : Filler) : (term : Syntax d) → (typed : Valid term) → CutFree term →
    motive.Result (quote typed)
  | .seed (.atom atom) _, _, _ => motive.atom atom
  | .seed (.hcomp _ _) _, _, shape => False.elim (by cases shape)
  | .pull _ _, _, shape => False.elim (by cases shape)
  | .hcomp cap rows, typed, shape =>
    let lower := validCap typed
    let sides := validRows typed
    let raw := comparison.rawBox ⟨cap, lower⟩ rows sides
    let valid := (raw.check_iff comparison.over).mp ((comparison.boundary_iff lower sides).mpr (fits typed))
    let out := motive.compose filler raw valid
      (compile filler cap lower (cutFreeCap shape)) (compileRows filler rows sides (cutFreeRows shape))
    ⟨out.val, out.property.trans (congrArg motive.sectionMap.apply (writtenComposition lower sides (fits typed))),
      out.derive⟩
termination_by structural term => term

def compileRows (filler : Filler) : (rows : Rows d) → (typed : ValidRows rows) → CutFreeRows rows →
    motive.RowResults d (comparison.table rows typed)
  | .nil, _, _ => .nil
  | .cons guard line rest, typed, shape =>
    .cons ⟨profileDimension guard, ⟨line, rowHead typed⟩⟩
      (compile filler line (rowHead typed) (rowShape shape))
      (compileRows filler rest (rowTail typed) (restShape shape))
termination_by structural rows => rows

end

/-- Executable dependent elimination for every checked expression and
signed probe, via its normalized source with no explicit restrictions. -/
def atProbe (filler : Filler) (term : Checked d) (sub : CubeSub d e) :
    motive.Result (space.restrict (quote term.property) sub) :=
  let normalized := FreeChosenCircleReification.normalizeAt term sub
  let result := motive.compile filler normalized.val normalized.property
    (FreeChosenCircleReification.normalizeAt_cutFree term sub)
  ⟨result.val, result.property.trans
    (congrArg motive.sectionMap.apply (FreeChosenCircleReification.normalizeAt_exact term sub)), result.derive⟩

theorem atProbe_natural (filler : Filler) (term : Checked d) (sub : CubeSub d e) (next : CubeSub e f) :
    motive.type.family.total.restrict (motive.codes.denote (motive.atProbe filler term sub).val) next =
      motive.codes.denote (motive.atProbe filler term (sub.thenDo next)).val := by
  let left := motive.atProbe filler term sub
  let right := motive.atProbe filler term (sub.thenDo next)
  exact (congrArg (fun value => motive.type.family.total.restrict value next) left.property).trans
    ((motive.sectionMap.natural _ next).trans
      ((congrArg motive.sectionMap.apply (space.compose (quote term.property) sub next)).trans right.property.symm))

theorem atProbe_graph (filler : Filler) (term : Checked d) (sub : CubeSub d e) :
    (motive.atProbe filler term sub).derive.compile.canonical.val =
      motive.sectionMap.apply (space.restrict (quote term.property) sub) :=
  (motive.atProbe filler term sub).derive.compile.canonical.property.trans
    (motive.atProbe filler term sub).property

/-- The unary rule evaluates any accepted open scrutinee. Reification
of its output uses only the two supplied methods and the registered
kernel for the resulting dependent motive. -/
noncomputable def rule : ComposedKanInference.Unary FreeChosenCircleFamily.family motive.family where
  value := FreeChosenCircleFamily.unpack.thenMap motive.sectionMap
  code term := (motive.atProbe nativeFiller term CubeSub.identity).val
  sound term := (motive.atProbe nativeFiller term CubeSub.identity).property.trans
    (congrArg motive.sectionMap.apply (space.identity (quote term.property)))

open ComposedKanInference.NestedSystems.OpenPrograms (OpenExpr Environment)

noncomputable def eliminateOpen (term : OpenExpr Γ FreeChosenCircleFamily.family d) : OpenExpr Γ motive.family d :=
  .unary motive.rule term

theorem eliminateOpen_infer (term : OpenExpr Γ FreeChosenCircleFamily.family d)
    (env : Environment Γ d) (sub : CubeSub d e) :
    (motive.eliminateOpen term).inferAt env sub = (term.inferAt env sub).map motive.rule.code :=
  OpenExpr.inferAt_unary motive.rule term env sub

theorem eliminateOpen_at (term : OpenExpr Γ FreeChosenCircleFamily.family d)
    (env : Environment Γ d) (sub : CubeSub d e) :
    ((motive.eliminateOpen term).inferAt env sub).map
      (fun result => motive.type.family.projection.apply (motive.codes.denote result)) =
    (term.inferAt env sub).map (fun code => quote code.property) := by
  rw [motive.eliminateOpen_infer]
  cases underlying : term.inferAt env sub with
  | none => rfl
  | some code =>
    change some (motive.type.family.projection.apply (motive.codes.denote (motive.rule.code code))) =
      some (quote code.property)
    exact congrArg some ((motive.result_at (motive.atProbe nativeFiller code CubeSub.identity)).trans
      (space.identity (quote code.property)))

theorem eliminateOpen_execution (term : OpenExpr Γ FreeChosenCircleFamily.family d)
    (env : Environment Γ d) (sub : CubeSub d e) :
    ((motive.eliminateOpen term).execution env sub).run =
    (term.inferAt env sub).map (fun code => motive.sectionMap.apply (quote code.property)) := by
  rw [ReadyCuts.Process.run_exact, OpenExpr.execution_exact, motive.eliminateOpen_infer]
  rw [Option.map_map]
  apply congrArg (fun read => (term.inferAt env sub).map read)
  funext code
  exact motive.rule.sound code

theorem eliminateOpen_quote (term : OpenExpr Γ FreeChosenCircleFamily.family d)
    (env : Environment Γ d) (sub : CubeSub d e) :
    (FaithfulCodeQuotient.quoteOpen (motive.eliminateOpen term)).inferAt
      (FaithfulCodeQuotient.quoteEnvironment Γ env) sub =
    ((term.inferAt env sub).map motive.rule.code).map (FaithfulCodeQuotient.quote motive.codes.language) := by
  rw [FaithfulCodeQuotient.quote_open_infer, motive.eliminateOpen_infer]

theorem eliminateOpen_normal (term : OpenExpr Γ FreeChosenCircleFamily.family d)
    (env : Environment Γ d) (sub : CubeSub d e) {code : Checked e}
    (accepted : term.inferAt env sub = some code) :
    (motive.eliminateOpen term).normalAt env sub = some (.given (motive.rule.code code)) ∧
      ∃ checked, ((motive.eliminateOpen term).instantiate env).elaborate sub = some checked ∧
        checked.program.CutSteps (.given (motive.rule.code code)) := by
  apply OpenExpr.normalAt_exact
  rw [motive.eliminateOpen_infer, accepted, Option.map_some]

end Presentation

end NatCubical.Glue.Sections.FreeCircleEffectiveElimination

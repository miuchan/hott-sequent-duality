import CubicalOpenDependentResult
import CubicalMovingFaceGlueInference
import CubicalCanonicalFaceFactorization

namespace NatCubical.Glue.Sections.OpenNamedComposition

open BoundSides (CubeSub Profile profileDimension)
open GeneratedGuard (clampClause)
open AnnotatedJudgementCheck (RawBox Row)
open ComposedKanInference (Family)
open ComposedKanInference.NestedSystems (CheckedTerm)
open ComposedKanInference.NestedSystems.OpenPrograms (OpenExpr Environment canonicalSchedule related_members)
open ComposedKanInference.NestedSystems.OpenPrograms.CutReadback (graph)
open NamedKernelPullback (cubeLanguage denotesSite denotesSource)
open OpenDependentResult (Motive)
open ReadyCuts (Process Rooted)
open JudgementCompiler (ValueAt)

variable {domain : Family} (motive : Motive domain)

/-- The finite boundary written in the total family. The base line is
given separately, by the ordinary source computation. -/
structure Input (d : Nat) where
  cap : motive.family.Code d
  rows : List (Row motive.codes.language d)

namespace Input

variable {motive}

def raw (input : Input motive d) (parameter : domain.Code (d+1)) :
    RawBox motive.codes.language domain.codes.language d :=
  ⟨parameter, input.cap, input.rows⟩

def reindex (input : Input motive d) (sub : CubeSub d e) : Input motive e :=
  ⟨motive.codes.rename input.cap sub, input.rows.map fun row => row.reindex sub⟩

/-- The finite boundary conditions only constrain a side where its
written guard is forced. -/
structure Valid (input : Input motive d) (parameter : domain.Code (d+1)) : Prop where
  boundary : RawBox.Valid motive.codes.projection (input.raw parameter)

def check (input : Input motive d) (parameter : domain.Code (d+1)) : Bool :=
  (input.raw parameter).check motive.codes.projection

theorem check_iff (input : Input motive d) (parameter : domain.Code (d+1)) :
    input.check parameter = true ↔ input.Valid parameter :=
  (RawBox.check_iff motive.codes.projection (input.raw parameter)).trans
    ⟨fun boundary => ⟨boundary⟩, fun passed => passed.boundary⟩

theorem Valid.reindex {input : Input motive d} {parameter : domain.Code (d+1)}
    (valid : input.Valid parameter) (sub : CubeSub d e) :
    (input.reindex sub).Valid (domain.codes.rename parameter sub.lift) :=
  ⟨valid.boundary.reindex sub⟩

theorem Valid.changeParameter {input : Input motive d} {parameter replacement : domain.Code (d+1)}
    (valid : input.Valid parameter) (same : domain.codes.denote replacement = domain.codes.denote parameter) :
    input.Valid replacement where
  boundary := by
    constructor
    · exact valid.boundary.capAt.trans
        (congrArg (fun line => domain.restrict line (CubeSub.close false)) same.symm)
    · exact valid.boundary.lower
    · intro row listed f probe active
      exact (valid.boundary.overLine row listed probe active).trans
        (congrArg (fun line => domain.restrict line probe.lift) same.symm)
    · exact valid.boundary.agrees

end Input

section Named

variable {motive} {parameter : domain.Code (d+1)} (stored : Motive.Stored parameter)
variable (input : Input motive d) (valid : input.Valid parameter)

private abbrev lowerSite : (cubeLanguage (d+1)).Code d := CubeSub.close false

/-- A chart specifies one of the canonical pieces of a written side.
Its clamp is an endomorphism of the exterior dimension context. -/
structure Chart (input : Input motive d) where
  row : Row motive.codes.language d
  listed : row ∈ input.rows
  profile : Profile d
  inCover : profile ∈ FaceCharts.canonical row.guard

def charts (input : Input motive d) : List (Chart input) :=
  input.rows.attach.flatMap fun row =>
    (FaceCharts.canonical row.val.guard).attach.map fun piece =>
      ⟨row.val, row.property, piece.val, piece.property⟩

theorem Chart.enumerated {input : Input motive d} (piece : Chart input) : piece ∈ charts input := by
  refine List.mem_flatMap.mpr ⟨⟨piece.row, piece.listed⟩, List.mem_attach _ _, ?_⟩
  exact List.mem_map.mpr ⟨⟨piece.profile, piece.inCover⟩, List.mem_attach _ _, by cases piece; rfl⟩

theorem Chart.onRow {input : Input motive d} (piece : Chart input) (sub : CubeSub d e)
    (active : (Extent.formula (profileDimension piece.profile)).holds sub) :
    (Extent.formula piece.row.guard).holds sub :=
  (FaceCharts.covers_iff piece.row.guard sub).mpr ⟨piece.profile, piece.inCover, active⟩

def liftedRow (piece : Chart input) : Row (motive.selected stored).codes.language d :=
  let clamp := clampClause piece.profile
  ⟨profileDimension piece.profile, ⟨clamp.lift, motive.codes.rename piece.row.line clamp.lift, by
    change motive.type.family.projection.apply (motive.codes.denote (motive.codes.rename piece.row.line clamp.lift)) =
      domain.restrict stored.val clamp.lift
    rw [motive.codes.rename_denote]
    exact (valid.boundary.overLine piece.row piece.listed clamp (FaceCharts.canonical_active piece.inCover)).trans
      (congrArg (fun line => domain.restrict line clamp.lift) stored.property.symm)⟩⟩

/-- The native parameter is generic in the family named by the actual
computed line. Each written side is expanded into its signed charts. -/
def namedRaw : RawBox (motive.selected stored).codes.language (cubeLanguage (d+1)) d where
  parameter := CubeSub.identity
  cap := ⟨lowerSite, input.cap, valid.boundary.capAt.trans
    (congrArg (fun line => domain.restrict line lowerSite) stored.property.symm)⟩
  rows := (charts input).map (liftedRow stored input valid)

private theorem named_ext {e : Nat} {first next : (motive.selected stored).At e}
    (base : (motive.selected stored).type.family.projection.apply first =
      (motive.selected stored).type.family.projection.apply next)
    (over : (motive.type.family.reindexFamilyMap (nameMap stored.val)).value.apply first =
      (motive.type.family.reindexFamilyMap (nameMap stored.val)).value.apply next) : first = next :=
  (motive.type.family.reindexLift (nameMap stored.val)).ext base over

theorem liftedRow_site (piece : Chart input) (sub : CubeSub d e)
    (active : (Extent.formula (profileDimension piece.profile)).holds sub) :
    (motive.selected stored).type.family.projection.apply
        ((motive.selected stored).restrict
          ((motive.selected stored).codes.denote (liftedRow stored input valid piece).line) sub.lift) =
      Quot.mk CubeEquivalent sub.lift := by
  erw [← (motive.selected stored).type.family.projection.natural,
    denotesSite (Motive.named stored) motive.codes]
  change Quot.mk CubeEquivalent ((clampClause piece.profile).lift.thenDo sub.lift) = Quot.mk CubeEquivalent sub.lift
  rw [CubeSub.lift_compose]
  exact Quot.sound (FaceCharts.chart_absorbs active).lift

theorem liftedRow_value (piece : Chart input) (sub : CubeSub d e)
    (active : (Extent.formula (profileDimension piece.profile)).holds sub) :
    (motive.type.family.reindexFamilyMap (nameMap stored.val)).value.apply
        ((motive.selected stored).restrict
          ((motive.selected stored).codes.denote (liftedRow stored input valid piece).line) sub.lift) =
      motive.family.restrict (motive.codes.denote piece.row.line) sub.lift := by
  erw [← (motive.type.family.reindexFamilyMap (nameMap stored.val)).value.natural,
    denotesSource (Motive.named stored) motive.codes]
  change motive.type.family.total.restrict (motive.codes.denote (motive.codes.rename piece.row.line
    (clampClause piece.profile).lift)) sub.lift = _
  rw [motive.codes.rename_denote, motive.type.family.total.compose, CubeSub.lift_compose]
  exact motive.type.family.total.congruent (motive.codes.denote piece.row.line) (FaceCharts.chart_absorbs active).lift

abbrev checkedRaw (input : Input motive d) {p : domain.Code (d+1)} (valid : input.Valid p) :=
  (input.raw p).certify motive.codes.projection (((input.raw p).check_iff _).mpr valid.boundary)

theorem namedValid : RawBox.Valid (motive.selected stored).codes.projection (namedRaw stored input valid) := by
  constructor
  · rfl
  · intro row listed e probe active
    obtain ⟨piece, _, rfl⟩ := List.mem_map.mp listed
    apply named_ext stored
    · erw [← (motive.selected stored).type.family.projection.natural,
        liftedRow_site stored input valid piece probe active, ← (motive.selected stored).type.family.projection.natural,
        denotesSite (Motive.named stored) motive.codes]
      exact congrArg (Quot.mk CubeEquivalent) (CubeSub.lift_close probe false)
    · erw [← (motive.type.family.reindexFamilyMap (nameMap stored.val)).value.natural,
        liftedRow_value stored input valid piece probe active,
        ← (motive.type.family.reindexFamilyMap (nameMap stored.val)).value.natural,
        denotesSource (Motive.named stored) motive.codes]
      exact valid.boundary.lower piece.row piece.listed probe (piece.onRow probe active)
  · intro row listed e probe active
    obtain ⟨piece, _, rfl⟩ := List.mem_map.mp listed
    exact liftedRow_site stored input valid piece probe active
  · change ((charts input).map (liftedRow stored input valid)).Pairwise _
    rw [List.pairwise_map]
    apply List.pairwise_of_forall
    intro first next e probe onFirst onNext
    apply named_ext stored
    · exact (liftedRow_site stored input valid first probe onFirst).trans
        (liftedRow_site stored input valid next probe onNext).symm
    · erw [liftedRow_value stored input valid first probe onFirst,
        liftedRow_value stored input valid next probe onNext]
      let original := checkedRaw input valid
      have present := (original.extent_exact probe).mpr ⟨first.row, first.listed, first.onRow probe onFirst⟩
      exact (original.row_exact probe present first.row first.listed (first.onRow probe onFirst)).symm.trans
        (original.row_exact probe present next.row next.listed (next.onRow probe onNext))

abbrev namedChecked :=
  (namedRaw stored input valid).certify (motive.selected stored).codes.projection
    (((namedRaw stored input valid).check_iff _).mpr (namedValid stored input valid))

def selectedCode : (motive.selected stored).Code d :=
  (motive.selected stored).kernel.result (namedRaw stored input valid) (namedValid stored input valid)

def compile : Rooted (Motive.Stored (selectedCode stored input valid)) :=
  let named := namedChecked stored input valid
  let exactValue := (motive.selected stored).kernel.result_exact (namedRaw stored input valid)
    (namedValid stored input valid)
  (exactValue.symm ▸ named.compose (motive.selected stored).type.kan : JudgementCompiler.Value
    (motive.selected stored).type.family.total ((motive.selected stored).codes.denote
      (selectedCode stored input valid))).compile

def chosen : (motive.selected stored).At d :=
  (motive.selected stored).type.kan.compose (namedChecked stored input valid).box
    (namedChecked stored input valid).allowed

theorem compile_read : (compile stored input valid).canonical.val = chosen stored input valid :=
  (compile stored input valid).canonical.property.trans
    ((motive.selected stored).kernel.result_exact (namedRaw stored input valid) (namedValid stored input valid))

theorem compile_upper (member : ValueAt ((motive.selected stored).codes.denote
    (selectedCode stored input valid))) :
    (motive.selected stored).type.family.projection.apply member.val =
      Quot.mk CubeEquivalent (CubeSub.close true : CubeSub (d+1) d) := by
  have same := member.property.trans
    ((motive.selected stored).kernel.result_exact (namedRaw stored input valid) (namedValid stored input valid))
  let checked := namedChecked stored input valid
  exact (congrArg (motive.selected stored).type.family.projection.apply same).trans
    (((motive.selected stored).type.kan.atUpper checked.box checked.allowed).trans
      (congrArg (fun line => (representable (d+1)).restrict line (CubeSub.close true)) checked.parameter_exact))

def principal (input : Input motive d) {p : domain.Code (d+1)} (valid : input.Valid p) : motive.family.At d :=
  motive.type.kan.compose (checkedRaw input valid).box (checkedRaw input valid).allowed

private theorem checked_sameParameter {raw next : RawBox motive.codes.language domain.codes.language d}
    (old : RawBox.Checked motive.codes.projection raw) (new : RawBox.Checked motive.codes.projection next)
    (parameterSame : domain.codes.denote raw.parameter = domain.codes.denote next.parameter)
    (capSame : raw.cap = next.cap) (rowsSame : raw.rows = next.rows) : old.box = new.box := by
  apply Box.ext_components
  · exact old.parameter_exact.trans (parameterSame.trans new.parameter_exact.symm)
  · apply Extent.ext_holds
    intro e sub
    rw [old.extent_exact, new.extent_exact, rowsSame]
  · exact old.cap_exact.trans
      ((congrArg (motive.codes.denote (d := d)) capSame).trans new.cap_exact.symm)
  · intro e sub was now
    obtain ⟨row, listed, active⟩ := (old.extent_exact sub).mp was
    exact (old.row_exact sub was row listed active).trans
      (new.row_exact sub now row (rowsSame ▸ listed) active).symm

/-- The chart system gives exactly the checked original box after
projection, including the entire side on every forcing cube. -/
theorem projected_box :
    (motive.type.family.reindexFamilyMap (nameMap stored.val)).mapBox (namedChecked stored input valid).box =
      (checkedRaw input valid).box := by
  let named := namedChecked stored input valid
  let original := checkedRaw input valid
  let along := motive.type.family.reindexFamilyMap (nameMap stored.val)
  apply Box.ext_components
  · exact (congrArg (nameMap stored.val).apply named.parameter_exact).trans
      ((nameMap_generic stored.val).trans (stored.property.trans original.parameter_exact.symm))
  · apply Extent.ext_holds
    intro e sub
    change named.box.extent.holds sub ↔ _
    rw [named.extent_exact, original.extent_exact]
    constructor
    · rintro ⟨row, listed, active⟩
      obtain ⟨piece, _, rfl⟩ := List.mem_map.mp listed
      exact ⟨piece.row, piece.listed, piece.onRow sub active⟩
    · rintro ⟨row, listed, active⟩
      obtain ⟨profile, inCover, onChart⟩ := (FaceCharts.covers_iff row.guard sub).mp active
      let piece : Chart input := ⟨row, listed, profile, inCover⟩
      exact ⟨liftedRow stored input valid piece, List.mem_map.mpr ⟨piece, piece.enumerated, rfl⟩, onChart⟩
  · exact (congrArg along.value.apply named.cap_exact).trans
      ((denotesSource (Motive.named stored) motive.codes (namedRaw stored input valid).cap).trans
        original.cap_exact.symm)
  · intro e sub active there
    obtain ⟨row, listed, forces⟩ := (named.extent_exact sub).mp active
    obtain ⟨piece, _, rfl⟩ := List.mem_map.mp listed
    exact (congrArg along.value.apply (named.row_exact sub active _ listed forces)).trans
      ((liftedRow_value stored input valid piece sub forces).trans
        (original.row_exact sub there piece.row piece.listed (piece.onRow sub forces)).symm)

/-- The chosen composition in the named family projects to the
chosen composition on the original guard-local boundary. -/
theorem project_chosen :
    (motive.type.family.reindexFamilyMap (nameMap stored.val)).value.apply (chosen stored input valid) =
      principal input valid := by
  let named := namedChecked stored input valid
  exact (motive.type.reindex_preserves (nameMap stored.val) named.box named.allowed).trans
    (motive.type.kan.compose_equal (projected_box stored input valid) _ _)

theorem principal_reindex {e : Nat} (sub : CubeSub d e) {next : domain.Code (e+1)}
    (same : domain.codes.denote next = domain.restrict (domain.codes.denote parameter) sub.lift) :
    principal (input.reindex sub)
        ((valid.reindex sub).changeParameter (same.trans (domain.codes.rename_denote parameter sub.lift).symm)) =
      motive.family.restrict (principal input valid) sub := by
  let base := checkedRaw input valid
  let restriction := checkedRaw (input.reindex sub) (valid.reindex sub)
  let rebuilt := checkedRaw (input.reindex sub)
    ((valid.reindex sub).changeParameter (same.trans (domain.codes.rename_denote parameter sub.lift).symm))
  have recoded := checked_sameParameter rebuilt restriction
    (same.trans (domain.codes.rename_denote parameter sub.lift).symm) rfl rfl
  exact (motive.type.kan.compose_equal (recoded.trans (base.reindex_box sub restriction)) _ _).trans
    (motive.type.kan.natural base.box base.allowed sub).symm

end Named

variable {motive}

/-- The returned member lives in the actual family named by the
computed line, and retains the selected kernel's written code. -/
structure Output (motive : Motive domain) (d : Nat) where
  lineCode : domain.Code (d+1)
  line : Motive.Stored lineCode
  code : (motive.selected line).Code d
  member : ValueAt ((motive.selected line).codes.denote code)
  atUpper : (motive.selected line).type.family.projection.apply member.val =
    Quot.mk CubeEquivalent (CubeSub.close true : CubeSub (d+1) d)

namespace Output

def project (output : Output motive d) : motive.family.At d :=
  (motive.type.family.reindexFamilyMap (nameMap output.line.val)).value.apply output.member.val

def read (output : Output motive d) : domain.At (d+1) × motive.family.At d :=
  (output.line.val, output.project)

theorem project_atUpper (output : Output motive d) :
    motive.type.family.projection.apply output.project = domain.restrict output.line.val (CubeSub.close true) :=
  ((motive.type.family.reindexFamilyMap (nameMap output.line.val)).over output.member.val).trans
    (congrArg (nameMap output.line.val).apply output.atUpper)

def upperStored (output : Output motive d) :
    Motive.Stored (domain.codes.rename output.lineCode (CubeSub.close true)) :=
  ⟨domain.restrict output.line.val (CubeSub.close true),
    (congrArg (fun line => domain.restrict line (CubeSub.close true)) output.line.property).trans
      (domain.codes.rename_denote output.lineCode (CubeSub.close true)).symm⟩

def upperType (output : Output motive d) : RussellCode.{0} d :=
  motive.type.classify.apply output.upperStored.val

private theorem code_projects (output : Output motive d) :
    motive.codes.denote output.code.source = output.project :=
  (denotesSource (Motive.named output.line) motive.codes output.code).symm.trans
    (congrArg (motive.type.family.reindexFamilyMap (nameMap output.line.val)).value.apply output.member.property.symm)

/-- The selected endpoint type also has an executable presentation,
so another checked rule can consume the result there. -/
def upperCode (output : Output motive d) : (motive.selected output.upperStored).Code d :=
  ⟨CubeSub.identity, output.code.source,
    (congrArg motive.type.family.projection.apply output.code_projects).trans
      (output.project_atUpper.trans (nameMap_generic output.upperStored.val).symm)⟩

def upperMember (output : Output motive d) : output.upperType.family.total.At d :=
  (motive.selected output.upperStored).codes.denote output.upperCode

theorem upper_read (output : Output motive d) :
    (motive.type.family.reindexFamilyMap (nameMap output.upperStored.val)).value.apply output.upperMember =
      output.project :=
  (denotesSource (Motive.named output.upperStored) motive.codes output.upperCode).trans output.code_projects

end Output

/-- A finite native box whose parameter line is an ordinary open
program. Its already written boundary stays in the total family. -/
structure Source (motive : Motive domain) (Γ : List Family) (d : Nat) where
  parameter : OpenExpr Γ domain (d+1)
  boundary : Input motive d

private def resumeBox {code : domain.Code (e+1)} (stored : Motive.Stored code)
    (input : Input motive e) : Process.{0,0} (Option (Output motive e)) :=
  if passed : input.check code = true then
    let valid := (input.check_iff code).mp passed
    .visit (compile stored input valid) fun member =>
      .done (some ⟨code, stored, selectedCode stored input valid, member, compile_upper stored input valid member⟩)
  else .done none

def Source.execute (source : Source motive Γ d) (env : Environment Γ (d+1))
    (sub : CubeSub d e) : Process.{0,0} (Option (Output motive e)) :=
  (source.parameter.process sub.lift (env.reindex sub.lift)).checkedBind fun checked =>
    .visit (graph checked) fun stored => resumeBox stored (source.boundary.reindex sub)

private def inspect (input : Input motive e) (parameter : domain.Code (e+1)) :
    Option (domain.At (e+1) × motive.family.At e) :=
  if accepted : input.check parameter = true then
    some (domain.codes.denote parameter, principal input ((input.check_iff parameter).mp accepted))
  else none

private theorem inspect_congr (input : Input motive e) {first next : domain.Code (e+1)}
    (same : domain.codes.denote first = domain.codes.denote next) :
    inspect input first = inspect input next := by
  unfold inspect
  by_cases ok : input.check first = true
  · have valid := (input.check_iff first).mp ok
    have accepted := (input.check_iff next).mpr (valid.changeParameter same.symm)
    rw [dite_eq_left ok, dite_eq_left accepted, same]
    let old := checkedRaw input valid
    let new := checkedRaw input (valid.changeParameter same.symm)
    have meaning := motive.type.kan.compose_equal (checked_sameParameter old new same rfl rfl) old.allowed new.allowed
    rw [show principal input ((input.check_iff first).mp ok) =
      principal input ((input.check_iff next).mp accepted) from meaning]
  · have missing : input.check next ≠ true := fun accepted =>
      ok ((input.check_iff first).mpr (((input.check_iff next).mp accepted).changeParameter same))
    rw [dite_eq_right ok, dite_eq_right missing]

private theorem continue_read {code : domain.Code (e+1)} (stored : Motive.Stored code)
    (input : Input motive e) :
    (resumeBox stored input).result.map Output.read = inspect input code := by
  by_cases found : input.check code = true
  · rw [resumeBox, inspect, dite_eq_left found, dite_eq_left found]
    let valid := (input.check_iff code).mp found
    change some (stored.val, _) = some (domain.codes.denote code, principal input valid)
    congr 1
    exact Prod.ext stored.property ((congrArg _ (compile_read stored input valid)).trans
      (project_chosen stored input valid))
  · rw [resumeBox, inspect, dite_eq_right found, dite_eq_right found]
    rfl

def Source.lexical (source : Source motive Γ d) (env : Environment Γ (d+1)) (sub : CubeSub d e) :
    Option (domain.At (e+1) × motive.family.At e) :=
  (source.parameter.inferAt env sub.lift).bind (inspect (source.boundary.reindex sub))

private theorem Source.parameter_read (source : Source motive Γ d) (env : Environment Γ (d+1))
    (sub : CubeSub d e) :
    ((source.parameter.process sub.lift (env.reindex sub.lift)).result.map
        (fun value => domain.codes.denote value.code)) =
      (source.parameter.inferAt env sub.lift).map domain.codes.denote := by
  rw [source.parameter.process_exact]
  simpa only [OpenExpr.inferAt, ComposedKanInference.NestedSystems.Expr.inferAt, Option.map_map,
    Function.comp_def] using related_members
      (source.parameter.evaluate_exact canonicalSchedule sub.lift (env.along_reindex sub.lift))

/-- Readback agrees with substituting the ordinary parameter program
before checking the boundary and applying the chosen composition. -/
theorem Source.beta (source : Source motive Γ d) (env : Environment Γ (d+1)) (sub : CubeSub d e) :
    (source.execute env sub).run.map Output.read = source.lexical env sub := by
  have reads := source.parameter_read env sub
  rw [Process.run_exact, Source.execute, Process.result_checkedBind, Source.lexical]
  cases compiled : (source.parameter.process sub.lift (env.reindex sub.lift)).result with
  | none =>
    rw [compiled] at reads
    cases original : source.parameter.inferAt env sub.lift
    · rfl
    · rw [original] at reads
      contradiction
  | some checked =>
    rw [compiled] at reads
    cases original : source.parameter.inferAt env sub.lift with
    | none => rw [original] at reads; contradiction
    | some code =>
      rw [original] at reads
      change (resumeBox (graph checked).canonical (source.boundary.reindex sub)).result.map Output.read =
        inspect (source.boundary.reindex sub) code
      rw [continue_read]
      exact inspect_congr _ (Option.some.inj reads)

def Source.reindex (source : Source motive Γ d) (sub : CubeSub d e) : Source motive Γ e :=
  ⟨source.parameter.reindex sub.lift, source.boundary.reindex sub⟩

/-- An accepted open composition can be recompiled at any signed
probe. Both the actual projected member and the entire Russell code
of the computed upper fibre restrict along that probe. -/
theorem Source.recheck (source : Source motive Γ d) (env : Environment Γ (d+1))
    (sub : CubeSub d e) (probe : CubeSub e f) {old : Output motive e}
    (found : (source.execute env sub).run = some old) :
    ∃ next : Output motive f,
      ((source.reindex sub).execute (env.reindex sub.lift) probe).run = some next ∧
      next.line.val = domain.restrict old.line.val probe.lift ∧
      next.project = motive.family.restrict old.project probe ∧
      next.upperType = old.upperType.reindex (cubeMap probe) := by
  have reading := source.beta env sub
  rw [found] at reading
  unfold Source.lexical at reading
  obtain ⟨code, opened, inspected⟩ := Option.bind_eq_some_iff.mp reading.symm
  let boundary := source.boundary.reindex sub
  have original := inspected
  change inspect boundary code = some old.read at original
  by_cases accepted : boundary.check code = true
  · let valid := (boundary.check_iff code).mp accepted
    rw [inspect, dite_eq_left accepted] at original
    have lineRead : domain.codes.denote code = old.line.val := congrArg Prod.fst (Option.some.inj original)
    have valueRead : principal boundary valid = old.project := congrArg Prod.snd (Option.some.inj original)
    obtain ⟨direct, acceptedDirect, directMeaning⟩ :=
      source.parameter.inferAt_stable env sub.lift probe.lift opened
    have staged := source.parameter.inferAt_after_reindex env sub.lift probe.lift
    rw [acceptedDirect] at staged
    obtain ⟨written, openedAgain, stagedMeaning⟩ := Option.map_eq_some_iff.mp staged
    have same := stagedMeaning.trans directMeaning
    let validAgain := (valid.reindex probe).changeParameter
      (same.trans (domain.codes.rename_denote code probe.lift).symm)
    have acceptsAgain := ((boundary.reindex probe).check_iff written).mpr validAgain
    have exactAgain := principal_reindex boundary valid probe same
    have lexicalAgain : (source.reindex sub).lexical (env.reindex sub.lift) probe =
        some (domain.restrict old.line.val probe.lift, motive.family.restrict old.project probe) := by
      change ((source.parameter.reindex sub.lift).inferAt (env.reindex sub.lift) probe.lift).bind
        (inspect (boundary.reindex probe)) = _
      rw [openedAgain]
      change inspect (boundary.reindex probe) written = _
      rw [inspect, dite_eq_left acceptsAgain]
      exact congrArg some (Prod.ext (same.trans (congrArg (fun line => domain.restrict line probe.lift) lineRead))
        (exactAgain.trans (congrArg (fun value => motive.family.restrict value probe) valueRead)))
    obtain ⟨next, done, read⟩ := Option.map_eq_some_iff.mp
      (((source.reindex sub).beta (env.reindex sub.lift) probe).trans lexicalAgain)
    have named : next.line.val = domain.restrict old.line.val probe.lift := congrArg Prod.fst read
    have result := congrArg Prod.snd read
    refine ⟨next, done, named, result, ?_⟩
    unfold Output.upperType
    exact (congrArg (fun line => motive.type.classify.apply (domain.restrict line (CubeSub.close true))) named).trans
      ((congrArg motive.type.classify.apply (Box.end_restrict old.line.val probe true).symm).trans
        ((motive.type.classify.natural _ probe).symm))
  · rw [inspect, dite_eq_right accepted] at original
    contradiction

/-- A graph-free code result still gives a selection of the same named
kernel, with code-dependent result type. -/
abbrev CheckedCode (d : Nat) :=
  (line : domain.Code (d+1)) × (motive.selected (⟨domain.codes.denote line, rfl⟩ : Motive.Stored line)).Code d

def Source.inferCode (source : Source motive Γ d) (env : Environment Γ (d+1)) (sub : CubeSub d e) :
    Option (CheckedCode (motive := motive) e) := do
  let code ← source.parameter.inferAt env sub.lift
  let written := source.boundary.reindex sub
  if passed : written.check code = true then
    return ⟨code, selectedCode ⟨domain.codes.denote code, rfl⟩ written ((written.check_iff code).mp passed)⟩
  else none

def CheckedCode.read (result : CheckedCode (motive := motive) d) :
    domain.At (d+1) × motive.family.At d :=
  let line := domain.codes.denote result.1
  let stored : Motive.Stored result.1 := ⟨line, rfl⟩
  (line, (motive.type.family.reindexFamilyMap (nameMap line)).value.apply
    ((motive.selected stored).codes.denote result.2))

theorem Source.inferCode_exact (source : Source motive Γ d) (env : Environment Γ (d+1)) (sub : CubeSub d e) :
    (source.inferCode env sub).map CheckedCode.read = (source.execute env sub).run.map Output.read := by
  rw [source.beta]
  unfold Source.inferCode Source.lexical
  cases source.parameter.inferAt env sub.lift with
  | none => rfl
  | some code =>
    change Option.map CheckedCode.read (if _ : (source.boundary.reindex sub).check code = true then _ else _) = _
    by_cases accepted : (source.boundary.reindex sub).check code = true
    · rw [dite_eq_left accepted]
      change some (CheckedCode.read _) = inspect (source.boundary.reindex sub) code
      rw [inspect, dite_eq_left accepted]
      let stored : Motive.Stored code := ⟨domain.codes.denote code, rfl⟩
      let input := source.boundary.reindex sub
      let valid := (input.check_iff code).mp accepted
      apply congrArg some
      refine Prod.ext ?_ ?_
      · rfl
      have exactValue := (motive.selected stored).kernel.result_exact (namedRaw stored input valid)
        (namedValid stored input valid)
      exact (congrArg (motive.type.family.reindexFamilyMap (nameMap stored.val)).value.apply exactValue).trans
        (project_chosen stored input valid)
    · rw [dite_eq_right accepted]
      change none = inspect (source.boundary.reindex sub) code
      rw [inspect, dite_eq_right accepted]

namespace MovingGlue

open BoundSides (Dimension)
open MovingFaceGlueInference (glueFamily glueCodes glueType TableCode)
open ComposedKanInference.NestedSystems (Expr)
open VertexLabelKernel (Vertex)

private noncomputable abbrev display :=
  NamedKernelPullback.pullFamily glueFamily glueCodes.projection

noncomputable abbrev selectedMotive : Motive glueFamily :=
  ⟨display.type, display.formation, display.codes, display.kernel⟩

private def extent : Dimension 1 := .literal 0 true

private def moving : Dimension 2 :=
  .meet (.literal 0 true)
    ((.join (.literal 0 true) (.literal 0 false) : Dimension 1).subst CubeSub.weaken)

private def argumentLine : TableCode 2 := (moving, fun v => v 0)

private def boundaryMember : TableCode 2 := (moving, fun v => v 0 && v 1)

private def inputCap : TableCode 1 := (.meet .bottom (.join (.literal 0 true) (.literal 0 false)), fun _ => false)

private noncomputable def input : Input selectedMotive 1 :=
  ⟨⟨inputCap, inputCap, rfl⟩, [⟨extent, ⟨boundaryMember, boundaryMember, rfl⟩⟩]⟩

private noncomputable def parameter : OpenExpr [glueFamily] glueFamily 2 :=
  .cut (.var .here) (.var .here)

private def empty : Environment [] 2 := fun {_} name => nomatch name

noncomputable def environment : Environment [glueFamily] 2 :=
  Environment.extend empty (Expr.ordinary (.given argumentLine))

noncomputable def source : Source selectedMotive [glueFamily] 1 :=
  ⟨parameter, input⟩

private noncomputable def inferred := source.inferCode environment CubeSub.identity

private theorem computed : inferred.isSome = true := rfl

/-- The checked side projects to the moving base only on its guard.
At the other exterior vertex its upper Glue grade is different. -/
theorem side_has_no_global_incidence :
    glueCodes.denote boundaryMember ≠ glueCodes.denote argumentLine := by
  have distinct : glueCodes.equal boundaryMember argumentLine = false := rfl
  intro same
  exact Bool.noConfusion (distinct.symm.trans ((glueCodes.equal_iff _ _).mpr same))

noncomputable def written := inferred.get computed

private def left : Vertex 1 := fun _ => false
private def right : Vertex 1 := fun _ => true

/-- An ordinary cut reads the moving input line. In the native
selected Glue composition, the side overrides the cap only on the
written exterior face. -/
theorem mixed_labels :
    written.1.2 (fun i => i.val == 0) = true ∧
    written.2.source.source.2 left = false ∧ written.2.source.source.2 right = true :=
  ⟨rfl, rfl, rfl⟩

theorem graph_matches_code :
    (source.execute environment CubeSub.identity).run.map Output.read = some written.read := by
  rw [← source.inferCode_exact]
  exact congrArg (Option.map CheckedCode.read) (Option.some_get computed).symm

private def reversal : CubeSub 1 1 := fun i => .literal i false

private noncomputable def reversed := source.inferCode environment reversal

private theorem reversed_accepts : reversed.isSome = true := rfl

theorem reversed_labels :
    (reversed.get reversed_accepts).2.source.source.2 left = true ∧
      (reversed.get reversed_accepts).2.source.source.2 right = false :=
  ⟨rfl, rfl⟩

theorem signed_matches :
    ∃ old : Output selectedMotive 1, ∃ next : Output selectedMotive 1,
      (source.execute environment CubeSub.identity).run = some old ∧
      ((source.reindex CubeSub.identity).execute
        (environment.reindex (CubeSub.identity : CubeSub 1 1).lift) reversal).run = some next ∧
      next.project = selectedMotive.family.restrict old.project reversal ∧
      next.upperType = old.upperType.reindex (cubeMap reversal) := by
  obtain ⟨old, ran, _⟩ := Option.map_eq_some_iff.mp graph_matches_code
  obtain ⟨next, checked, _, actual, typed⟩ :=
    source.recheck environment CubeSub.identity reversal ran
  exact ⟨old, next, ran, checked, actual, typed⟩

end MovingGlue

end NatCubical.Glue.Sections.OpenNamedComposition

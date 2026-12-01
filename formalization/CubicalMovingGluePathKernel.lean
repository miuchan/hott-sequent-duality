import CubicalMixedTemplatePatching

namespace NatCubical.Glue.Sections.MovingGluePathKernel

open BoundSides (CubeSub Dimension)
open VertexLabelKernel (Vertex pre)
open AnnotatedJudgementCheck (Language CodedMap RawBox)
open RecursiveKanJudgements (Codes Kernel)
open ComposedKanInference (Family Unary Term)
open ScheduledRussellProducts (Small)
open MovingFaceGlueInference (stage glueType glueFamily glueCodes base data inverse interval)

variable {ctx : Language} (line : PathLine ctx.family glueType.family.projection)

private abbrev drop (v : Vertex (d+1)) : Vertex d := fun i => v i.succ

private theorem vertex_close (side : Bool) (v : Vertex d) :
    pre (CubeSub.close side) v = Fin.cases side v := by
  funext i
  refine Fin.cases ?_ (fun _ => rfl) i
  cases side <;> rfl

private theorem vertex_first (v : Vertex (d+1)) : Fin.cases (v 0) (drop v) = v := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

private theorem vertex_apply (r : Dimension d) (v : Vertex d) :
    pre (FibreAxes.specialize r) v = Fin.cases (VertexLabelKernel.evaluate v r) v := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

private noncomputable abbrev labels (value : glueFamily.At d) : Vertex d → Bool :=
  (data.unglue.apply value).2

private noncomputable def atVertex (parameter : ctx.family.At d) (v : Vertex (d+1)) : Bool :=
  labels ((line.endpoint (v 0)).apply parameter) (drop v)

private noncomputable def body (parameter : ctx.family.At d) : glueFamily.At (d+1) :=
  (ProperFaceGlueKernel.pack inverse).apply ⟨line.line parameter, atVertex line parameter⟩

private theorem glue_eq {first next : glueFamily.At d} (site : first.1 = next.1)
    (table : labels first = labels next) : first = next := by
  apply ProperFaceGlueKernel.unglue_injective inverse
  have upper : (data.unglue.apply first).1 = (data.unglue.apply next).1 :=
    first.2.base_at.trans (site.trans next.2.base_at.symm)
  exact Sigma.ext upper (heq_of_eq table)

/-- The two actual endpoint values determine the labels on all
vertices of the bound line. Pack the result over the actual moving
ambient parameter, retaining its partial Glue components. -/
noncomputable def introduce (parameter : ctx.family.At d) : line.Member parameter where
  value := body line parameter
  atLine := rfl
  endpoint side := by
    apply glue_eq (line.endpoint_at side parameter).symm
    funext v
    change atVertex line parameter (pre (CubeSub.close side) v) = _
    rw [vertex_close]
    rfl

theorem uniqueMember (parameter : ctx.family.At d) (member : line.Member parameter) :
    introduce line parameter = member := by
  apply eq_of_heq
  apply PathLine.Member.heq_value rfl
  apply glue_eq member.atLine.symm
  funext v
  have found := congrArg (fun point : glueFamily.At d => labels point (drop v)) (member.endpoint (v 0))
  change labels member.value (pre (CubeSub.close (v 0)) (drop v)) = _ at found
  rw [vertex_close, vertex_first] at found
  exact found.symm

private theorem total_eq {first next : line.displayed.total.At d} (site : first.1 = next.1) :
    first = next := by
  obtain ⟨first, left⟩ := first
  obtain ⟨next, right⟩ := next
  change first = next at site
  cases site
  exact Sigma.ext rfl (heq_of_eq ((uniqueMember line first left).symm.trans (uniqueMember line first right)))

noncomputable abbrev pathType : Small ctx.family := line.fibrant glueType.kan

noncomputable abbrev pathCodes : Codes ctx (pathType line) where
  Code := ctx.Code
  denote code := ⟨ctx.denote code, introduce line (ctx.denote code)⟩
  rename := ctx.rename
  rename_denote code sub := total_eq line (ctx.rename_denote code sub)
  equal := ctx.equal
  equal_iff first next := by
    rw [ctx.equal_iff]
    constructor
    · intro same
      exact total_eq line (first := ⟨_, introduce line _⟩) (next := ⟨_, introduce line _⟩) same
    · exact congrArg Sigma.fst
  encode := id
  sound _ := rfl

/-- The parameter of a chosen CCHM PathP composite reifies the entire
semantic path even when the ambient Glue inner face changes. -/
noncomputable def pathKernel : Kernel (pathCodes line) where
  result raw _ := ctx.rename raw.parameter (CubeSub.close true)
  result_exact raw valid := by
    intro checked
    apply total_eq line
    change ctx.denote (ctx.rename raw.parameter (CubeSub.close true)) =
      ((line.kan glueType.kan).compose checked.box checked.allowed).1
    rw [ctx.rename_denote]
    exact (congrArg (fun parameter => ctx.family.restrict parameter (CubeSub.close true))
      checked.parameter_exact.symm).trans ((line.kan glueType.kan).atUpper checked.box checked.allowed).symm

noncomputable abbrev pathFamily : Family :=
  ⟨ctx, pathType line, .path (.given glueType) line, pathCodes line, pathKernel line⟩

private theorem specialize_congruent {first next : CubeSub 1 d} (same : CubeEquivalent first next) :
    CubeEquivalent (FibreAxes.specialize (first 0)) (FibreAxes.specialize (next 0)) := by
  intro i valuation
  exact Fin.cases (same 0 valuation) (fun _ => rfl) i

/-- A signed name is read from the path parameter. Evaluation respects
its actual free De Morgan equivalence, independently of vertex truth. -/
noncomputable def evaluateAt (position : Map ctx.family stage) (value : line.displayed.total.At d) : glueFamily.At d :=
  Quot.lift (fun named : CubeSub 1 d => value.2.evaluate (named 0))
    (fun _ _ same => glueType.family.total.congruent _ (specialize_congruent same)) (position.apply value.1)

noncomputable def evaluateMap (position : Map ctx.family stage) :
    Map line.displayed.total glueType.family.total where
  apply := evaluateAt line position
  natural value sub := by
    unfold evaluateAt
    change glueType.family.total.restrict (Quot.lift _ _ (position.apply value.1)) sub =
      Quot.lift _ _ (position.apply (ctx.family.restrict value.1 sub))
    rw [← position.natural value.1 sub]
    generalize position.apply value.1 = named
    induction named using Quot.ind with
    | mk current => exact value.2.evaluate_natural (current 0) sub

/-- Reify both the ambient parameter line and the two endpoint values.
Their semantic equations ensure that application reads the actual path. -/
structure Presentation where
  span : {d : Nat} → ctx.Code d → Dimension (d+1)
  span_exact : ∀ {d : Nat} (parameter : ctx.Code d), interval.denote (span parameter) = line.line (ctx.denote parameter)
  ends : {d : Nat} → Bool → ctx.Code d → MovingFaceGlueInference.TableCode d
  ends_exact : ∀ {d : Nat} (side : Bool) (parameter : ctx.Code d),
    glueCodes.denote (ends side parameter) = (line.endpoint side).apply (ctx.denote parameter)

variable (presentation : Presentation line)

def applicationCode (position : CodedMap ctx interval) (parameter : ctx.Code d) :
    MovingFaceGlueInference.TableCode d :=
  let r := position.encode parameter
  ((presentation.span parameter).subst (FibreAxes.specialize r),
    fun v => (presentation.ends (VertexLabelKernel.evaluate v r) parameter).2 v)

private theorem apply_exact (position : CodedMap ctx interval) (parameter : ctx.Code d) :
    glueCodes.denote (applicationCode line presentation position parameter) =
      evaluateAt line position.map ((pathCodes line).denote parameter) := by
  let r := position.encode parameter
  have onPosition := position.sound parameter
  change _ = evaluateAt line position.map ⟨ctx.denote parameter, introduce line (ctx.denote parameter)⟩
  unfold evaluateAt
  change _ = Quot.lift _ _ (position.map.apply (ctx.denote parameter))
  rw [← onPosition]
  change glueCodes.denote (applicationCode line presentation position parameter) =
    (introduce line (ctx.denote parameter)).evaluate r
  apply glue_eq
  · exact (interval.rename_denote (presentation.span parameter) (FibreAxes.specialize r)).trans
      ((congrArg (fun old => stage.restrict old (FibreAxes.specialize r)) (presentation.span_exact parameter)).trans
        ((introduce line (ctx.denote parameter)).evaluate_at r).symm)
  · funext v
    change (presentation.ends (VertexLabelKernel.evaluate v r) parameter).2 v =
      atVertex line (ctx.denote parameter) (pre (FibreAxes.specialize r) v)
    rw [vertex_apply]
    exact congrArg (fun point => labels point v) (presentation.ends_exact _ parameter)

/-- Keep the entire signed expression in the target fibre code.
Only the vertex label entries use Boolean evaluation. -/
noncomputable def application (position : CodedMap ctx interval) : Unary (pathFamily line) glueFamily where
  value := evaluateMap line position.map
  code := applicationCode line presentation position
  sound := apply_exact line presentation position


namespace Example

private def endpointCode (side : Bool) : MovingFaceGlueInference.TableCode d :=
  (if side then .top else .bottom, fun _ => side)

private noncomputable def endpointMap (side : Bool) : Map interval.family glueType.family.total where
  apply _ := glueCodes.denote (endpointCode side)
  natural _ sub := by
    cases side <;> exact (glueCodes.rename_denote (endpointCode _) sub).symm

private noncomputable def moving : PathLine interval.family glueType.family.projection where
  line _ := interval.denote (.literal 0 true)
  natural _ _ := rfl
  endpoint := endpointMap
  endpoint_at side _ := by cases side <;> rfl

private def presented : Presentation moving where
  span _ := .literal 0 true
  span_exact _ := rfl
  ends side _ := endpointCode side
  ends_exact _ _ := rfl

private def position : CodedMap interval interval := ⟨Map.identityMap _, id, fun _ => rfl⟩

private def signed : Dimension 1 := .join (.literal 0 true) (.literal 0 false)

private def lineParameter : Dimension 2 := signed.subst CubeSub.weaken

private noncomputable def pathSource : Term (pathFamily moving) 1 :=
  .compose lineParameter (.given signed) .nil

private noncomputable def usePath : Unary (pathFamily moving) glueFamily :=
  application moving presented position

private noncomputable def applied : Term glueFamily 1 := .unary usePath pathSource

/-- Read through the moving path, then reuse its actual upper-indexed
Glue member as the cap of a new composition. -/
noncomputable def nested : Term glueFamily 1 := .compose lineParameter applied .nil

private noncomputable def field : glueFamily.Field 1 := nested.infer.get (by rfl)

private def expected : MovingFaceGlueInference.TableCode 1 := (signed, fun _ => true)

private theorem true_vertices (v : Vertex 1) : VertexLabelKernel.evaluate v signed = true := by
  cases h : v 0 <;> simp [signed, VertexLabelKernel.evaluate, h]

theorem code_exact : nested.inferCode = some expected := by
  have site : field.code.1 = expected.1 := rfl
  have table : field.code.2 = expected.2 := funext true_vertices
  exact congrArg some (Prod.ext site table)

/-- The signed join is true at every Boolean vertex but is not the
top dimension in the free De Morgan cube category. -/
theorem signed_not_top : interval.denote signed ≠ interval.denote (.top : Dimension 1) := by
  intro same
  have checked := (interval.equal_iff _ _).mpr same
  exact Bool.noConfusion checked

theorem top_cap_rejected : (Term.compose (family := glueFamily) .top applied .nil).inferCode = none := rfl

private def pureTerm (ambient : Dimension 2) : Option (MovingFaceGlueInference.TableCode 1) :=
  let position := lineParameter.subst (CubeSub.close true)
  let value := (.literal 0 true : Dimension 2).subst (FibreAxes.specialize position)
  if interval.equal signed (lineParameter.subst (CubeSub.close false)) &&
      interval.equal value (ambient.subst (CubeSub.close false)) then
    some (ambient.subst (CubeSub.close true), fun v => VertexLabelKernel.evaluate v position)
  else none

#guard (pureTerm lineParameter).map (fun output =>
  (output.2 (fun _ => false), output.2 (fun _ => true))) == some (true, true)
#guard (pureTerm .top).isNone

theorem executable_exact : pureTerm lineParameter = nested.inferCode := by
  rw [code_exact]
  exact congrArg some (Prod.ext rfl (funext true_vertices))


private def universeRow : AnnotatedJudgementCheck.Row interval 2 :=
  ⟨.literal 0 true, .meet (.literal 0 true) (.literal 2 true)⟩

private def universeBox : RawBox interval AnnotatedJudgementCheck.terminalLanguage 2 :=
  ⟨(), .bottom, [universeRow]⟩

private def universeChecked : RawBox.Checked (RussellChartKernel.terminalMap interval) universeBox :=
  universeBox.certify (RussellChartKernel.terminalMap interval) (by rfl)

private def chart : CubeSub 2 1 := Fin.cases .top (fun _ => .literal 0 true)

private abbrev Stored := RussellChartKernel.Stored glueFamily universeChecked
private abbrev ambient (stored : Stored) := stored.decoded.reindex (cubeMap chart)

private theorem ambient_exact (stored : Stored) : ambient stored = glueType := by
  have visible : (Extent.formula universeRow.guard).holds chart := (Extent.formula_holds _ _).mpr rfl
  refine (RussellChartKernel.chart_exact glueFamily universeChecked universeRow chart (List.Mem.head _) visible stored).trans ?_
  change glueType.classify.apply (interval.denote (RussellChartKernel.writtenUpper glueFamily universeRow chart)) = glueType
  have variableCode : interval.denote (.literal 0 true : Dimension 1) = genericCube 1 := by
    apply Quot.sound
    intro i valuation
    exact Fin.cases rfl (fun impossible => impossible.elim0) i
  have named : interval.denote (RussellChartKernel.writtenUpper glueFamily universeRow chart) =
      interval.denote (.literal 0 true : Dimension 1) :=
    (interval.equal_iff _ _).mp (by rfl)
  exact (congrArg glueType.classify.apply (named.trans variableCode)).trans glueType.classify_generic

private noncomputable def lineAt (type : Small stage) (same : type = glueType) :
    PathLine interval.family type.family.projection :=
  cast (congrArg (fun family : Small stage => PathLine interval.family family.family.projection) same.symm) moving

private theorem pathAt_exact (type : Small stage) (same : type = glueType) :
    (lineAt type same).fibrant type.kan = pathType moving := by
  subst type
  rfl

private noncomputable def familyAt (type : Small stage) (same : type = glueType) : Family where
  context := interval
  type := (lineAt type same).fibrant type.kan
  formation := .path (.given type) (lineAt type same)
  codes := cast (congrArg (Codes interval) (pathAt_exact type same).symm) (pathCodes moving)
  kernel := by subst type; exact pathKernel moving

private theorem familyAt_eq (type : Small stage) (same : type = glueType) :
    familyAt type same = pathFamily moving := by
  subst type
  rfl

private noncomputable def retarget (actual : Family) (same : actual = pathFamily moving) : Term glueFamily 1 :=
  let rule := cast (congrArg (fun source => Unary source glueFamily) same.symm) usePath
  let source := cast (congrArg (fun family => Term family 1) same.symm) pathSource
  .compose lineParameter (.unary rule source) .nil

private theorem retarget_exact (actual : Family) (same : actual = pathFamily moving) :
    retarget actual same = nested := by
  subst actual
  rfl

private noncomputable def job (stored : Stored) : Term glueFamily 1 :=
  retarget (familyAt (ambient stored) (ambient_exact stored)) (familyAt_eq (ambient stored) (ambient_exact stored))

private noncomputable def continuation (stored : Stored) : ReadyCuts.Rooted (ULift.{1,0} (Option (glueFamily.At 1))) :=
  match (job stored).infer with
  | none => .atom ⟨none⟩
  | some value => value.derive.compile.lift.{1,0}.map fun read => ⟨some read.down.val⟩

private noncomputable def executed :=
  ReadyCuts.DynamicCut.run (RussellChartKernel.graph glueFamily universeChecked) continuation

/-- Read the actual selected Russell code, form PathP in its moving
ambient type, then execute signed application and the downstream box. -/
theorem universe_selected_terminal :
    executed.value.2.down = some (glueCodes.denote expected) := by
  rw [executed.value_exact]
  let stored := (RussellChartKernel.graph glueFamily universeChecked).canonical
  have actual : job stored = nested := retarget_exact _ _
  change (continuation stored).canonical.down = _
  unfold continuation
  rw [actual]
  have found : nested.infer = some field := rfl
  rw [found, ReadyCuts.Rooted.canonical_map, ReadyCuts.Rooted.canonical_lift]
  have written : field.code = expected := Prod.ext rfl (funext true_vertices)
  exact congrArg some (field.derive.compile.canonical.property.trans (congrArg glueCodes.denote written))

end Example

end NatCubical.Glue.Sections.MovingGluePathKernel

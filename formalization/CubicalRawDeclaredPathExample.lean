import CubicalRawPiSigmaElaboration
import CubicalVertexLabelSigmaKernel

namespace NatCubical.Glue.Sections.ReflectedTelescope.DeclaredPathExample

open BoundSides (CubeSub Dimension)
open PresheafNat (terminal)
open Russell.UATransport (intervalProduct)
open FormationCompiler (Derivation)
open DependentPaths (Ambient Interval Endpoints endpointSite computedEndpoints)
open DependentPiSigma (Conversions Typed TypedAt Raw Elaborates Section WrittenPathAbstraction)
open VertexLabelKernel (Vertex display vertexSub pre)

private abbrev Grade (side : Bool) := Fin (if side then 2 else 1)

private def payload (marked : Bool) (side : Bool) : Grade side :=
  match side with
  | false => 0
  | true => if marked then 1 else 0

private def grades {d : Nat} (point : Interval.At d) : Vertex d → Bool :=
  Quot.lift (fun (name : CubeSub 1 d) vertex => VertexLabelKernel.evaluate vertex (name 0))
    (fun _ _ agrees => funext fun vertex =>
      congrArg (fun (label : Vertex 1) => label 0) (VertexLabelKernel.pre_congruent agrees vertex)) point

private def gradeMap : Map (intervalProduct terminal) (display Bool).total where
  apply point := ⟨(), grades point.2⟩
  natural point change := by
    obtain ⟨_, point⟩ := point
    induction point using Quot.ind with
    | mk name =>
      exact Sigma.ext rfl (heq_of_eq (funext fun vertex =>
        (VertexLabelKernel.evaluate_subst (name 0) change vertex).symm))

private noncomputable abbrev labelled := VertexLabelSigmaKernel.tail Grade (payload false)

private noncomputable abbrev ambient : Ambient terminal := labelled.reindex gradeMap

private noncomputable def labelledSection (marked : Bool) : Section labelled where
  member := ⟨fun point => ⟨point, fun vertex => payload marked (point.2 vertex)⟩, fun _ _ => rfl⟩
  indexed _ := rfl

private noncomputable def body (marked : Bool) : Section ambient :=
  (labelledSection marked).pull gradeMap

private noncomputable abbrev endpointType (side : Bool) := ambient.reindex (endpointSite terminal side)

private def valueAt {d : Nat} (side : Bool) (vertex : Vertex d)
    (value : (endpointType side).family.total.At d) : Nat :=
  (value.2 vertex).val

private def readEndpoint (side : Bool) (value : Section (endpointType side)) : Nat :=
  valueAt side Fin.elim0 (value.member.apply (d := 0) ())

private theorem vertexSub_exact (vertex : Vertex d) : pre (vertexSub vertex) Fin.elim0 = vertex := by
  funext i
  cases h : vertex i <;>
    simp [pre, vertexSub, DependentVectors.RecursiveCircle.booleanVertexSub, CubeSub.fromBasic,
      VertexLabelKernel.evaluate, h]

private theorem read_all {d : Nat} (side : Bool) (member : Section (endpointType side))
    (point : terminal.At d) (vertex : Vertex d) :
    valueAt side vertex (member.member.apply point) = readEndpoint side member := by
  let projected := (member.member.thenMap (ambient.family.reindexFamilyMap (endpointSite terminal side)).value)
    |>.thenMap (labelled.family.reindexFamilyMap gradeMap).value
  have natural := congrArg (fun item : labelled.family.total.At 0 => (item.2 Fin.elim0).val)
    (projected.natural point (vertexSub vertex))
  change valueAt side (pre (vertexSub vertex) Fin.elim0) (member.member.apply point) = _ at natural
  rw [vertexSub_exact] at natural
  exact natural

private theorem read_exact (side : Bool) (first next : Section (endpointType side)) :
    readEndpoint side first = readEndpoint side next ↔ first.member = next.member := by
  constructor
  · intro same
    apply Map.equal_of_apply_eq
    intro d point
    have base := Unit.ext (first.member.apply point).1 (next.member.apply point).1
    apply Sigma.ext base
    cases base
    apply heq_of_eq
    funext vertex
    apply Fin.ext
    exact (read_all side first point vertex).trans (same.trans (read_all side next point vertex).symm)
  · intro same
    exact congrArg (fun member : Map terminal (endpointType side).family.total =>
      valueAt side Fin.elim0 (member.apply (d := 0) ())) same

private noncomputable def checkEnds (bodyTerm : Section ambient) (ends : Endpoints ambient) : Bool :=
  (readEndpoint false (computedEndpoints bodyTerm false) == readEndpoint false (ends false)) &&
    (readEndpoint true (computedEndpoints bodyTerm true) == readEndpoint true (ends true))

private noncomputable def checkedBoundary : DependentPaths.BoundaryCheck ambient where
  test := checkEnds
  exact bodyTerm ends := by
    simp only [checkEnds, Bool.and_eq_true, beq_iff_eq, read_exact, DependentPaths.BoundaryMatches,
      Bool.forall_bool]

/-- The fibres on the two ends really differ. At the generic
zero-dimensional point they contain one and two elements respectively. -/
theorem endpointFibre (side : Bool) :
    ∃ (read : (endpointType side).family.fibre (d := 0) () → Grade side)
      (write : Grade side → (endpointType side).family.fibre (d := 0) ()),
      (∀ value, write (read value) = value) ∧ (∀ item, read (write item) = item) := by
  cases side <;>
    exact ⟨fun value => value Fin.elim0, fun item _ => item,
      fun value => funext fun vertex => by
        have same : Fin.elim0 = vertex := funext fun i => i.elim0
        cases same
        rfl,
      fun _ => rfl⟩

private noncomputable def declared (marked : Bool) : Endpoints ambient
  | false => computedEndpoints (body false) false
  | true => computedEndpoints (body marked) true

theorem reflected_acceptance : checkedBoundary.test (body false) (declared false) = true := rfl

theorem reflected_rejection : checkedBoundary.test (body false) (declared true) = false := rfl

private abbrev scope := Telescope.empty terminal

private noncomputable def written : WrittenPathAbstraction terminal :=
  ⟨ambient, .given ambient, checkedBoundary⟩

private noncomputable def lower (marked : Bool) : Raw scope :=
  .given (written.endpointFormation false) (declared marked false)

private noncomputable def upper (marked : Bool) : Raw scope :=
  .given (written.endpointFormation true) (declared marked true)

private noncomputable def rawBody : Raw (.dimension scope) :=
  .given written.formation (body false)

private noncomputable def rawPath (marked : Bool) : Raw scope :=
  .pathAbstractAt written (lower marked) (upper marked) rawBody

/-- The regression uses only identity conversions at its written
types. It does not assume a decision procedure for all source types. -/
private noncomputable def exactTypes : Conversions where
  query {_ before after} _ _ := by
    classical
    exact if same : before = after then some (same ▸ FibrantIso.identity before) else none

private noncomputable def supplied {context : Presheaf.{0}} {scope : Telescope context count}
    {type : ScheduledRussellProducts.Small context}
    (form : Derivation context type) (member : Section type) : TypedAt scope type :=
  ⟨_, .convert form (FibrantIso.identity type) (.supplied form member)⟩

private theorem supplied_reads {context : Presheaf.{0}} {scope : Telescope context count}
    {type : ScheduledRussellProducts.Small context}
    (form : Derivation context type) (member : Section type) :
    (Typed.given form member : Typed scope).coerceTo exactTypes form = some (supplied form member) := by
  classical
  change (if same : type = type then some (same ▸ FibrantIso.identity type) else none).map _ = _
  rw [dite_eq_left rfl]
  rfl

theorem raw_acceptance : ∃ out, (rawPath false).infer exactTypes = some out := by
  let left := supplied (scope := scope) (written.endpointFormation false) (declared false false)
  let right := supplied (scope := scope) (written.endpointFormation true) (declared false true)
  let checkedBody := supplied (scope := .dimension scope) written.formation (body false)
  let output := Typed.pathAbstractAt written left right checkedBody reflected_acceptance
  refine ⟨output, (Raw.infer_iff _ _ _).mpr ?_⟩
  exact .pathAbstractAt written
    (.given (written.endpointFormation false) (declared false false))
    (.given (written.endpointFormation true) (declared false true))
    (.given written.formation (body false))
    (supplied_reads _ _) (supplied_reads _ _) (supplied_reads _ _) reflected_acceptance

theorem raw_rejection : (rawPath true).infer exactTypes = none := by
  apply (Raw.infer_none_iff _ _).mpr
  intro out elaborated
  cases elaborated with
  | pathAbstractAt _ left right inside leftFits rightFits bodyFits boundary =>
    cases left
    cases right
    cases inside
    cases Option.some.inj ((supplied_reads (written.endpointFormation false) (declared true false)).symm.trans leftFits)
    cases Option.some.inj ((supplied_reads (written.endpointFormation true) (declared true true)).symm.trans rightFits)
    cases Option.some.inj ((supplied_reads written.formation (body false)).symm.trans bodyFits)
    exact Bool.noConfusion (reflected_rejection.symm.trans boundary)

end NatCubical.Glue.Sections.ReflectedTelescope.DeclaredPathExample

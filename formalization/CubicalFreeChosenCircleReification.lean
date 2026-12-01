import CubicalFreeChosenCircleNormalization

namespace NatCubical.Glue.Sections.FreeChosenCircleReification

open BoundSides (CubeSub Dimension Profile profileDimension)
open NatCubical.DependentVectors.RecursiveCircle (systemTyped_atom)
open FreeCircleInterpretation (forget Compatible node)
open FreeChosenCircle (Syntax Rows Valid ValidRows Checked Cube quote quotientRows)
open FreeChosenCircleNormalCode (Code SideCodes chartLines)
open FreeChosenCircleNormalization (normalAt normalAt_exact)
open ScheduledCircleMotive (Outcome)
open ScheduledCircleSystems (WholeRow systemExtent systemExtent_iff systemExtent_allowed gluedWall_onRow)
open GeneratedGuard (clampClause)

private abbrev NativeBox (d : Nat) := Box (forget.{0,0} FreeChosenCircle.space) d

mutual
/-- Reify finite normal codes using just Circle atoms and written
homogeneous composition. -/
def emit : Code d → Syntax d
  | .atom written => .seed (.atom written) (systemTyped_atom written)
  | .box charts cap sides => .hcomp (emit cap) (emitSides sides charts)

def emitSides : SideCodes d → List (Profile d) → Rows d
  | .nil, _ => .nil
  | .cons _ _, [] => .nil
  | .cons line tail, chart :: charts => .cons chart (emit line) (emitSides tail charts)
end

private def nativeLine (box : NativeBox d) (guard : Dimension d) (named : Extent.formula guard = box.extent)
    (chart : {p // p ∈ FaceCharts.canonical guard}) : Cube (d+1) :=
  box.side.value (clampClause chart.val) (FreeChosenCircle.activeOfChart box named chart.property)

private def nativeRows (box : NativeBox d) (guard : Dimension d) (named : Extent.formula guard = box.extent) :
    List (WholeRow FreeChosenCircle.space d) :=
  (FaceCharts.canonical guard).attach.map fun chart => ⟨profileDimension chart.val, nativeLine box guard named chart⟩

private theorem rowAt (box : NativeBox d) (guard : Dimension d)
    (named : Extent.formula guard = box.extent) {row : WholeRow FreeChosenCircle.space d}
    (listed : row ∈ nativeRows box guard named) (sub : CubeSub d e) (active : row.face.holds sub) :
    ∃ whole : box.extent.holds sub, FreeChosenCircle.substitute row.line sub.lift = box.side.value sub whole := by
  obtain ⟨chart, _, rfl⟩ := List.mem_map.mp listed
  have chartActive : (Extent.formula (profileDimension chart.val)).holds sub := active
  have onSource := FreeChosenCircle.activeOfChart box named chart.property
  have inComposite := box.extent.stable onSource sub
  have absorbed := FaceCharts.chart_absorbs chartActive
  let whole := (box.extent.congruent absorbed).mp inComposite
  exact ⟨whole, (box.side.natural (clampClause chart.val) sub onSource inComposite).trans
    (box.side.congruent absorbed inComposite whole)⟩

private theorem rowsExtent (box : NativeBox d) (guard : Dimension d)
    (named : Extent.formula guard = box.extent) :
    systemExtent (nativeRows box guard named) = box.extent := by
  apply Extent.ext_holds
  intro e sub
  rw [systemExtent_iff]
  constructor
  · rintro ⟨row, listed, active⟩
    obtain ⟨whole, _⟩ := rowAt box guard named listed sub active
    exact whole
  · intro whole
    have active : (Extent.formula guard).holds sub := named.symm ▸ whole
    obtain ⟨chart, listed, visible⟩ := (FaceCharts.covers_iff guard sub).mp active
    let entry : {p // p ∈ FaceCharts.canonical guard} := ⟨chart, listed⟩
    refine ⟨⟨profileDimension chart, nativeLine box guard named entry⟩, ?_, visible⟩
    exact List.mem_map.mpr ⟨entry, List.mem_attach _ _, rfl⟩

private def outcome (space : Presheaf.{0}) (value : space.At d) :
    Outcome (Map.identityMap space) d :=
  ⟨value, value, rfl⟩

private theorem nativeCompatibility (box : NativeBox d) (guard : Dimension d)
    (named : Extent.formula guard = box.extent) :
    Compatible (outcome FreeChosenCircle.space box.cap) (nativeRows box guard named) := by
  constructor
  · intro first firstIn next nextIn e sub before after
    obtain ⟨_, firstReads⟩ := rowAt box guard named firstIn sub before
    obtain ⟨_, nextReads⟩ := rowAt box guard named nextIn sub after
    exact firstReads.trans nextReads.symm
  · intro row listed e sub onRow
    obtain ⟨whole, reads⟩ := rowAt box guard named listed sub onRow
    exact (congrArg (fun (line : Cube (e+1)) => FreeChosenCircle.substitute line (CubeSub.close false))
      reads).trans (box.lower sub whole)

private theorem node_eq (box : NativeBox d) (guard : Dimension d) (named : Extent.formula guard = box.extent) :
    (node (nativeCompatibility box guard named)).baseBox = box := by
  apply Box.ext_components
  · rfl
  · exact rowsExtent box guard named
  · rfl
  · intro e sub before after
    obtain ⟨row, listed, active⟩ := (systemExtent_iff _ sub).mp before
    obtain ⟨_, reads⟩ := rowAt box guard named listed sub active
    exact (gluedWall_onRow (nativeCompatibility box guard named).overlap listed sub active before).trans reads

private theorem emittedBox {cap : Syntax d} {rows : Rows d} (lower : Valid cap) (sides : ValidRows rows)
    (box : NativeBox d) (guard : Dimension d) (named : Extent.formula guard = box.extent)
    (capReads : quote lower = box.cap) (rowsRead : quotientRows rows sides = nativeRows box guard named) :
    ∃ typed : Valid (.hcomp cap rows), quote typed = FreeChosenCircle.compose box ⟨guard, named⟩ := by
  have fit : Compatible (outcome FreeChosenCircle.space (quote lower)) (quotientRows rows sides) := by
    rw [capReads, rowsRead]
    exact nativeCompatibility box guard named
  have laws (alg : FreeChosenCircle.Algebra) :
      Compatible (outcome alg.space (cap.read alg)) (rows.read alg) := by
    have mapped := FreeChosenCircle.map_compatible (FreeChosenCircle.interpretation alg) fit
    rw [FreeChosenCircle.observeRows alg rows sides] at mapped
    exact mapped
  refine ⟨.hcomp lower sides laws, (FreeChosenCircle.written_hcomp lower sides laws).trans ?_⟩
  apply FreeChosenCircle.kan.compose_equal
  have equalNode {first next : Cube d} {firstRows nextRows : List (WholeRow FreeChosenCircle.space d)}
      (capEqual : first = next) (rowsEqual : firstRows = nextRows)
      (firstFit : Compatible (outcome FreeChosenCircle.space first) firstRows)
      (nextFit : Compatible (outcome FreeChosenCircle.space next) nextRows) :
      (node firstFit).baseBox = (node nextFit).baseBox := by
    cases capEqual
    cases rowsEqual
    rfl
  exact (equalNode capReads rowsRead _ _).trans (node_eq box guard named)

private abbrev EmitExact (code : Code d) : Prop :=
  ∀ {value : Cube d}, code.Reads value → ∃ typed : Valid (emit code), quote typed = value

private abbrev EmitSidesExact (codes : SideCodes d) : Prop :=
  ∀ {α : Type} {values : List (Cube (d+1))}, codes.Reads values →
    ∀ (items : List α) (chart : α → Profile d) (line : α → Cube (d+1)), items.map line = values →
      ∃ typed : ValidRows (emitSides codes (items.map chart)),
        quotientRows _ typed = items.map fun item => ⟨profileDimension (chart item), line item⟩

/-- Any realized normal code emits checked native syntax for exactly the
member read by the code. This includes every semantically checked wall. -/
theorem emit_exact {code : Code d} {value : Cube d} (reads : code.Reads value) :
    ∃ typed : Valid (emit code), quote typed = value := by
  suffices emitAll : EmitExact code from emitAll reads
  refine @Code.rec (fun _ code => EmitExact code) (fun _ sides => EmitSidesExact sides) ?_ ?_ ?_ ?_ d code
  · intro n written value reads
    cases reads
    exact ⟨.seed (.atom written) (systemTyped_atom written), rfl⟩
  · intro n charts cap sides capIH sideIH value reads
    cases reads with
    | box box guard named _off readCap readWall =>
      obtain ⟨lower, capReads⟩ := capIH readCap
      let items := (FaceCharts.canonical guard).attach
      have sides := sideIH readWall items Subtype.val (nativeLine box guard named) rfl
      have charts : items.map (fun item => item.val) = FaceCharts.canonical guard := by
        dsimp [items]
        simp
      rw [charts] at sides
      obtain ⟨checkedSides, rowsRead⟩ := sides
      exact emittedBox lower checkedSides box guard named capReads rowsRead
  · intro n α values reads items chart line written
    cases reads
    cases items with
    | nil => exact ⟨.nil, rfl⟩
    | cons head rest => contradiction
  · intro n lineCode tailCode capIH tailIH α values reads items chart line written
    cases reads with
    | cons first next =>
      cases items with
      | nil => contradiction
      | cons head rest =>
        obtain ⟨lineEqual, tailEqual⟩ := List.cons.inj written
        obtain ⟨front, valueExact⟩ := capIH first
        obtain ⟨tail, tailExact⟩ := tailIH next rest chart line tailEqual
        refine ⟨.cons front tail, ?_⟩
        change _ :: _ = _ :: _
        have headEqual := congrArg (fun member : Cube (n+1) =>
          (⟨profileDimension (chart head), member⟩ : WholeRow FreeChosenCircle.space n))
          (valueExact.trans lineEqual.symm)
        erw [tailExact]
        exact congrArg (fun entry => entry :: rest.map
          (fun item => (⟨profileDimension (chart item), line item⟩ : WholeRow FreeChosenCircle.space n))) headEqual

mutual
/-- Normal output has only atoms and recursive native boxes. -/
inductive CutFree : {d : Nat} → Syntax d → Prop
  | atom (written : NatCubical.DependentVectors.CircleAtom d) :
      CutFree (.seed (.atom written) (systemTyped_atom written))
  | comp {cap : Syntax d} {rows : Rows d} : CutFree cap → CutFreeRows rows → CutFree (.hcomp cap rows)

inductive CutFreeRows : {d : Nat} → Rows d → Prop
  | nil : CutFreeRows (.nil : Rows d)
  | cons {chart : Profile d} {line : Syntax (d+1)} {tail : Rows d} :
      CutFree line → CutFreeRows tail → CutFreeRows (.cons chart line tail)
end

mutual
theorem emit_cutFree (code : Code d) : CutFree (emit code) :=
  match code with
  | .atom written => .atom written
  | .box charts cap sides => .comp (emit_cutFree cap) (emitSides_cutFree sides charts)
termination_by structural code

theorem emitSides_cutFree (sides : SideCodes d) (charts : List (Profile d)) :
    CutFreeRows (emitSides sides charts) :=
  match sides, charts with
  | .nil, _ => .nil
  | .cons _ _, [] => .nil
  | .cons line rest, _ :: charts => .cons (emit_cutFree line) (emitSides_cutFree rest charts)
termination_by structural sides
end

/-- Compute a checked cut-free representative at a signed cube map. -/
def normalizeAt (term : Checked d) (sub : CubeSub d e) : Checked e :=
  ⟨emit (normalAt term.val term.property sub),
    by obtain ⟨typed, _⟩ := emit_exact (normalAt_exact term.val term.property sub); exact typed⟩

theorem normalizeAt_exact (term : Checked d) (sub : CubeSub d e) :
    quote (normalizeAt term sub).property = FreeChosenCircle.substitute (quote term.property) sub := by
  obtain ⟨_, exactRead⟩ := emit_exact (normalAt_exact term.val term.property sub)
  exact exactRead

theorem normalizeAt_cutFree (term : Checked d) (sub : CubeSub d e) :
    CutFree (normalizeAt term sub).val :=
  emit_cutFree (normalAt term.val term.property sub)

end NatCubical.Glue.Sections.FreeChosenCircleReification

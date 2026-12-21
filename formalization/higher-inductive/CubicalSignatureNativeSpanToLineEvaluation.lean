import CubicalSignatureNativeSignedSpanGlueRoundTrip

namespace NatCubical.Glue.Sections.SignatureNativeSpanToLineEvaluation

open SignatureIdentityCompiler (Context)
open SignatureNativeCodeLinePullbacks (Cylinder reindexArrow reindexArrow_apply_project reindexArrow_then)
open SignatureNativeCodeLineClockSpan (intervalDrop)
open SignatureNativeCodeLineTransportSpans (clock)
open SignatureNativeFixedCodeLineTransport (EndpointSpan SpanMove Line Move spans category transportSpan transportMove)
open SignatureNativeUniverseRoofs (Model Arrow)
open SignatureNativeMarkedSpanSections (sections section_leg crossing)
open SignatureNativeMarkedSpanGlueRealization (realize compareApex compareApex_trajectory)
open SignatureNativeLineVariableClockEvaluation (evaluate evaluate_signed readApex clock_evaluate)
open SignatureNativePathInputRule (evaluateCube evaluateCube_map evaluateCube_natural evaluateCube_endpoint newestClock)
open SignatureNativeSignedSpanGlueData (forward_base forward_value)
open SignatureNativeSignedSpanGlueTrajectory (trajectory_unglue)
open SignatureNativeSignedSpanGlueFibreExtension (extension)
open SignatureNativeSignedSpanGlueLine (newLineToRaw newLineToRaw_over include_reads rawSigned)
open RelativeMapHomotopy (endPosition)

universe u

noncomputable section

variable {A : Context.{u}} {ends : Bool → Model A}

private abbrev drop := intervalDrop A

section Naturality

variable {X Y : Line ends} (move : Move ends X Y)

/-- Reading an entire trajectory at its named clock commutes with every
    strict line refinement, including on a variable generalized clock. -/
theorem evaluation_natural :
    (reindexArrow drop (transportMove ends move).value).thenFamily (evaluate Y) =
      (evaluate X).thenFamily move.whole := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  let shift := reindexArrow drop (transportMove ends move).value
  let read := ((readApex Y).value.apply (shift.value.apply point))
  let before := (readApex X).value.apply point
  let old := SignatureNativeLinePathSpans.trajectory (clock A) X.whole
  let new := SignatureNativeLinePathSpans.trajectory (clock A) Y.whole
  have whole : new.apply read = move.whole.value.apply (old.apply before) :=
    (congrArg new.apply (reindexArrow_apply_project drop (transportMove ends move).value point)).trans
      (SignatureNativeLinePathSpans.map_trajectory (clock A) move.whole before)
  have time : (shift.value.apply point).1.2 = point.1.2 := congrArg Prod.snd (shift.over point)
  change evaluateCube Y.whole.family.total (new.apply read) (shift.value.apply point).1.2 =
    move.whole.value.apply (evaluateCube X.whole.family.total (old.apply before) point.1.2)
  rw [whole, time]
  exact (evaluateCube_map move.whole.value (old.apply before) point.1.2).symm

end Naturality

variable {S : EndpointSpan ends} {Y : Line ends} (f : SpanMove ends S (transportSpan ends Y))

private abbrev targetTrajectory := SignatureNativeLinePathSpans.trajectory (clock A) Y.whole

/-- Sample the named target trajectory of an actual generalized apex cube. -/
def sample {d : Nat} (point : S.apex.family.total.At d) (time : (representable 1).At d) : Y.whole.family.total.At d :=
  evaluateCube Y.whole.family.total (targetTrajectory.apply (f.value.value.apply point)) time

theorem sample_over {d : Nat} (point : S.apex.family.total.At d) (time : (representable 1).At d) :
    Y.whole.family.projection.apply (sample f point time) = (point.1, time) :=
  (evaluateCube_map Y.whole.family.projection _ time).trans
    ((clock_evaluate (f.value.value.apply point).1 time).trans (Prod.ext (f.value.over point) rfl))

theorem sample_natural {d e : Nat} (point : S.apex.family.total.At d) (time : (representable 1).At d)
    (sub : BoundSides.CubeSub d e) :
    Y.whole.family.total.restrict (sample f point time) sub =
      sample f (S.apex.family.total.restrict point sub) ((representable 1).restrict time sub) :=
  (evaluateCube_natural Y.whole.family.total _ time sub).trans
    (congrArg (fun named => evaluateCube Y.whole.family.total named ((representable 1).restrict time sub))
      ((targetTrajectory.natural (f.value.value.apply point) sub).trans
        (congrArg targetTrajectory.apply (f.value.value.natural point sub))))

theorem sample_signed (side : Bool) {d : Nat} (point : S.apex.family.total.At d) :
    sample f point (endPosition side) = (Y.include side).value.apply ((S.leg side).value.apply point) :=
  (evaluateCube_endpoint Y.whole.family.total _ side).trans
    ((SignatureNativeFixedCodeLineTransport.include_trajectory ends Y side (f.value.value.apply point)).symm.trans
      (congrArg (Y.include side).value.apply (congrArg (fun map => map.value.apply point) (f.commutes side))))

/-- Sampling is functorial in the receiving line, with the clock and
    all earlier coordinates retained exactly. -/
theorem sample_target {Z : Line ends} (move : Move ends Y Z) {d : Nat} (point : S.apex.family.total.At d)
    (time : (representable 1).At d) :
    sample ((spans ends).thenDo f (transportMove ends move)) point time = move.whole.value.apply (sample f point time) :=
  (congrArg (fun line => evaluateCube Z.whole.family.total line time)
    (SignatureNativeLinePathSpans.map_trajectory (clock A) move.whole (f.value.value.apply point))).trans
      (evaluateCube_map move.whole.value (targetTrajectory.apply (f.value.value.apply point)) time).symm

private abbrev data (S : EndpointSpan ends) := SignatureNativeSignedSpanGlueData.data ends S (sections S)
private abbrev fibre (S : EndpointSpan ends) := extension S (sections S) (section_leg S)
private abbrev chart (S : EndpointSpan ends) := newLineToRaw S (sections S) (fibre S)
private abbrev shift := reindexArrow drop f.value

private def rawRead : FamilyMap (data S).contextMap Y.whole.family.projection (Map.identityMap _) :=
  let move := (shift f).thenFamily (evaluate Y)
  ⟨(data S).unglue.thenMap move.value, fun point => (move.over point.2.base).trans point.2.base_at⟩

private theorem rawRead_sample {d : Nat} (point : (data S).glued.At d) :
    (rawRead f).value.apply point =
      sample f ((S.apex.family.reindexFamilyMap drop).value.apply ((data S).unglue.apply point)) point.1.2 := by
  let base := (data S).unglue.apply point
  have reads := reindexArrow_apply_project drop f.value base
  have time : ((shift f).value.apply base).1.2 = point.1.2 :=
    congrArg Prod.snd (((shift f).over base).trans point.2.base_at)
  change evaluateCube Y.whole.family.total (targetTrajectory.apply ((readApex Y).value.apply ((shift f).value.apply base)))
    ((shift f).value.apply base).1.2 = _
  rw [reads, time]
  rfl

private theorem rawRead_signed (side : Bool) {d : Nat} (point : (ends side).family.total.At d) :
    (rawRead f).value.apply ((rawSigned S (sections S) side).value.apply point) = (Y.include side).value.apply point := by
  let tagged := (rawSigned S (sections S) side).value.apply point
  let base := (data S).unglue.apply tagged
  let moved := (shift f).value.apply base
  have signed : moved.1.2 = endPosition side :=
    (congrArg Prod.snd ((shift f).over base)).trans (congrArg Prod.snd (forward_base ends S (sections S) ⟨side, point⟩))
  have reads : (readApex Y).value.apply moved = f.value.value.apply ((sections S side).value.apply point) :=
    (reindexArrow_apply_project drop f.value base).trans
      (congrArg f.value.value.apply (forward_value ends S (sections S) ⟨side, point⟩))
  have commute := congrArg (fun arrow => arrow.value.apply ((sections S side).value.apply point)) (f.commutes side)
  have split := congrArg (fun arrow : Arrow (ends side) (ends side) => arrow.value.apply point) (section_leg S side)
  exact (evaluate_signed Y side moved signed).trans
    (congrArg (Y.include side).value.apply
      ((congrArg ((transportSpan ends Y).leg side).value.apply reads).trans (commute.trans split)))

/-- A strict span map into the transport of a line realizes a signed
    map into the line itself, using the entire target lift on every cube. -/
def toLine : Move ends (realize S) Y where
  whole := ⟨(chart S).forward.thenMap (rawRead f).value, fun point =>
    ((rawRead f).over ((chart S).forward.apply point)).trans
      (congrArg (fun map => map.apply point) (newLineToRaw_over S (sections S) (fibre S)))⟩
  signed side := Map.equal_of_apply_eq fun point =>
    (congrArg (rawRead f).value.apply (include_reads S (sections S) (fibre S) side point)).trans
      (rawRead_signed f side point)

/-- Read the underlying apex cube of the realized line, over the
    unchanged earlier part of its cylinder parameter. -/
def apexPoint (S : EndpointSpan ends) : Map (realize S).whole.family.total S.apex.family.total :=
  (chart S).forward.thenMap ((data S).unglue.thenMap (S.apex.family.reindexFamilyMap drop).value)

theorem apexPoint_over (S : EndpointSpan ends) {d : Nat} (point : (realize S).whole.family.total.At d) :
    ((apexPoint S).apply point).1 = point.1.1 :=
  ((S.apex.family.reindexFamilyMap drop).over ((data S).unglue.apply ((chart S).forward.apply point))).trans
    (congrArg Prod.fst (((chart S).forward.apply point).2.base_at.trans
      (congrArg (fun map => map.apply point) (newLineToRaw_over S (sections S) (fibre S)))))

theorem apexPoint_signed (S : EndpointSpan ends) (side : Bool) {d : Nat} (point : (ends side).family.total.At d) :
    (apexPoint S).apply (((realize S).include side).value.apply point) = (sections S side).value.apply point :=
  (congrArg ((data S).unglue.thenMap (S.apex.family.reindexFamilyMap drop).value).apply
    (include_reads S (sections S) (fibre S) side point)).trans (forward_value ends S (sections S) ⟨side, point⟩)

theorem toLine_apply {d : Nat} (point : (realize S).whole.family.total.At d) :
    (toLine f).whole.value.apply point = sample f ((apexPoint S).apply point) point.1.2 :=
  (rawRead_sample f ((chart S).forward.apply point)).trans
    (congrArg (sample f ((apexPoint S).apply point))
      (congrArg Prod.snd (congrArg (fun map => map.apply point) (newLineToRaw_over S (sections S) (fibre S)))))

/-- This realization is strictly natural in the receiving line. -/
theorem toLine_natural {Z : Line ends} (move : Move ends Y Z) :
    toLine ((spans ends).thenDo f (transportMove ends move)) = (category ends).thenDo (toLine f) move := by
  apply Move.ext ends
  apply FamilyMap.equal_of_value_eq
  intro d point
  let base := (data S).unglue.apply ((chart S).forward.apply point)
  have whole := reindexArrow_then drop f.value (transportMove ends move).value
  change ((reindexArrow drop (f.value.thenFamily (transportMove ends move).value)).thenFamily (evaluate Z)).value.apply base =
    move.whole.value.apply (((shift f).thenFamily (evaluate Y)).value.apply base)
  rw [whole]
  exact congrArg (fun arrow => arrow.value.apply ((shift f).value.apply base)) (evaluation_natural move)

/-- On the identity of a transport span this construction is the
    original strict signed round-trip comparison. -/
theorem toLine_identity (Y : Line ends) : toLine ((spans ends).id (transportSpan ends Y)) =
    SignatureNativeSignedSpanGlueRoundTrip.comparison Y := by
  apply Move.ext ends
  apply FamilyMap.equal_of_value_eq
  intro d point
  let span := transportSpan ends Y
  let arrow := (spans ends).id span
  let base := (data span).unglue.apply ((chart span).forward.apply point)
  have unchanged : (shift arrow).value.apply base = base := by
    apply (span.apex.family.reindexLift drop).ext
    · exact (shift arrow).over base
    · exact reindexArrow_apply_project drop arrow.value base
  exact congrArg (evaluate Y).value.apply unchanged

/-- Transporting the realized map acts on the original apex by sampling
    its selected Glue crossing at the full generic clock. -/
theorem transport_toLine_trajectory {d : Nat} (point : S.apex.family.total.At d) :
    targetTrajectory.apply ((transportMove ends (toLine f)).value.value.apply ((compareApex S).value.apply point)) =
      sample f ((crossing S).line point) (newestClock d) := by
  let rawPath := (SignatureNativeSignedSpanGlueTrajectory.trajectory S).apply point
  have chart_reads : (chart S).forward.apply
      ((SignatureNativeLinePathSpans.trajectory (clock A) (realize S).whole).apply ((compareApex S).value.apply point)) = rawPath :=
    (congrArg (chart S).forward.apply (compareApex_trajectory S point)).trans ((chart S).forward_backward rawPath)
  refine (SignatureNativeLinePathSpans.map_trajectory (clock A) (toLine f).whole ((compareApex S).value.apply point)).trans ?_
  exact (congrArg (rawRead f).value.apply chart_reads).trans ((rawRead_sample f rawPath).trans
    (congrArg (fun apex => sample f apex (newestClock d)) (trajectory_unglue S point)))

end
end NatCubical.Glue.Sections.SignatureNativeSpanToLineEvaluation

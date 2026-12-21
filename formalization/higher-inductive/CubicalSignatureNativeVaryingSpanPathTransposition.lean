import CubicalSignatureNativeVaryingTransportRoutes
import CubicalSignatureNativeVaryingSignedPathFunctor
import CubicalSignatureNativeMarkedSpanCrossingDeformation

namespace NatCubical.Glue.Sections.SignatureNativeVaryingSpanPathTransposition

open BoundSides (CubeSub)
open SquareAxes (dropBoth closeJ)
open RelativeMapHomotopy (CoherenceSquare endPosition)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativeVaryingReedySpans (JointSpan transport)
open SignatureNativeVaryingSpanFixedComparison (readSpan)
open SignatureNativeVaryingSpanLineSampling
  (sample sample_over sample_natural sample_signed sample_target centerRoute realizedLine toLine)
open SignatureNativeSpanToLineEvaluation (apexPoint)
open SignatureNativeMarkedSpanGlueRealization (compareApex compareApex_trajectory)
open SignatureNativeSignedSpanGlueTrajectory (trajectory_unglue)
open SignatureNativeSignedSpanGlueLine (newLineToRaw)
open SignatureNativeSignedSpanGlueFibreExtension (extension)
open SignatureNativeMarkedSpanSections (sections section_leg)
open SignatureNativePathInputRule (newestClock evaluateCube_generic)
open SignatureNativeMarkedSpanCrossingDeformation
  (crossingSquare halfSquare crossingSquare_signed halfSquare_signed
    crossingSquare_lower crossingSquare_upper halfSquare_lower halfSquare_upper)
open SignatureNativeVaryingTransportRoutes (Way Trajectory route route_reads)
open SignatureNativeVaryingSignedPathNaming (object full graphSign readPath readPath_signed)
open SignatureNativeCodeLinePullbacks (Cylinder)
open SignatureNativeCodeLineTransportSpans (clock)
open SignatureNativeCodeLineFixedFibre (read)
open SignatureNativeVaryingCodeLineSpans (totalMap_trajectory)
open SignatureNativeVaryingSignedPathFunctor (triplesMap pack_triplesMap map_reads)
open SignatureNativeLinePathSpans (trajectory)
open SignatureNativeSignedPathFunctor (identity)
open SignatureNativeUniverseMappingPaths (literal pack unpack pack_unpack unpack_pack graph graph_first first last trajectory_last)
open SignatureNativeSignedRestriction (AtSigns)
open SignatureNativeSignedMappingPathFactor (nameCube read_nameCube nameCube_over read_injective)
open SignatureNativePrefixCodeLineKanRealignment (signFace)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths endpoint)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}
  {X : JointSpan ends} {Y : Model ends} (f : P.models.Hom X.span.middle.old Y.old)

private abbrev incoming {d : Nat} (point : X.span.middle.total.At d) :=
  (clock (S.space Y.old)).line ((S.change f).apply point.1)

private abbrev value (side : Bool) {d : Nat} (point : X.span.middle.total.At d) :=
  ((ends side).change f).value.apply ((X.span.leg side).value.value.apply point)

private abbrev k (Y : Model ends) := (identity (read ends Y)).whole

/-- A sampled two-clock cube puts the line clock first and the relative
    homotopy clock last. Its signed line faces are prescribed independently
    of the homotopy clock. -/
structure Square where
  cube : ∀ {d : Nat}, X.span.middle.total.At d → Y.native.total.At ((d+1)+1)
  base : ∀ {d} (point : X.span.middle.total.At d),
    (cube point).1 = (Cylinder (S.space Y.old)).restrict (incoming f point) CubeSub.weaken
  natural : ∀ {d e} (point : X.span.middle.total.At d) (sub : CubeSub d e),
    Y.native.total.restrict (cube point) sub.lift.lift = cube (X.span.middle.total.restrict point sub)
  signed : ∀ side {d} (point : X.span.middle.total.At d),
    Y.native.total.restrict (cube point) (CubeSub.close side).lift =
      Y.native.total.restrict ((Y.includeEnd side).value.apply (value f side point)) CubeSub.weaken

section Sampling

variable {f} (move : Way X Y)

private abbrev rawSpan (X : JointSpan ends) := readSpan ends X.span
private abbrev sourceProjection (X : JointSpan ends) := (rawSpan X).apex.family.projection

private abbrev lineClock (d : Nat) : (representable 1).At ((d+1)+1) :=
  (representable 1).restrict (newestClock d) CubeSub.weaken

/-- Evaluate the actual chosen coherence square of the source span at
    its line clock and the original receiving trajectory. -/
def sampled (source : CoherenceSquare (sourceProjection X) (sourceProjection X))
    (keeps : ∀ side {d} (point : X.span.middle.total.At d),
      (X.span.leg side).value.value.apply (X.span.middle.total.restrict (source.square point) (closeJ d side)) =
        ((ends side).family X.span.middle.old).family.total.restrict ((X.span.leg side).value.value.apply point) CubeSub.weaken) :
    Square move.middle.old where
  cube {d} point := sample move (source.square point) (lineClock d)
  base {d} point := by
    have baseReads : (S.change move.middle.old).apply (source.square point).1 =
        ((Cylinder (S.space Y.old)).restrict (incoming move.middle.old point) CubeSub.weaken).1 := by
      change _ = (S.space Y.old).restrict
        ((S.space Y.old).restrict ((S.change move.middle.old).apply point.1) CubeSub.weaken) CubeSub.weaken
      exact (congrArg (S.change move.middle.old).apply (source.over point)).trans
        (((S.change move.middle.old).natural point.1 (dropBoth d)).symm.trans
          ((S.space Y.old).compose ((S.change move.middle.old).apply point.1) CubeSub.weaken CubeSub.weaken).symm)
    exact (sample_over move _ _).trans (Prod.ext baseReads rfl)
  natural point sub := (sample_natural move _ _ sub.lift.lift).trans
    (congrArg (fun point => sample move point (lineClock _)) (source.natural point sub))
  signed side {d} point := by
    have lineEnd : (representable 1).restrict (lineClock d) (CubeSub.close side).lift = endPosition side := by
      cases side <;> rfl
    change Y.native.total.restrict (sample move (source.square point) (lineClock d)) (closeJ d side) = _
    refine (sample_natural move (source.square point) (lineClock d) (closeJ d side)).trans ?_
    refine (congrArg (sample move (X.span.middle.total.restrict (source.square point) (closeJ d side))) lineEnd).trans ?_
    refine (sample_signed move side _).trans ?_
    exact (congrArg (fun output => (Y.includeEnd side).value.apply
        (((ends side).change move.middle.old).value.apply output)) (keeps side point)).trans
      ((congrArg (Y.includeEnd side).value.apply (((ends side).change move.middle.old).value.natural
        ((X.span.leg side).value.value.apply point) CubeSub.weaken)).symm.trans
          (((Y.includeEnd side).value.natural _ CubeSub.weaken).symm))

/-- The actual Glue concatenation square and its half contraction both
    provide protected two-clock samples for any varying receiving route. -/
def crossing : Square move.middle.old :=
  sampled move (crossingSquare (rawSpan X)) (crossingSquare_signed (rawSpan X))

def half : Square move.middle.old :=
  sampled move (halfSquare (rawSpan X)) (halfSquare_signed (rawSpan X))

end Sampling

variable {f} (square : Square f)

private abbrev cap {d : Nat} (point : X.span.middle.total.At d) :=
  Y.native.total.restrict (square.cube point) (CubeSub.close false)

private theorem cap_base {d : Nat} (point : X.span.middle.total.At d) : (cap square point).1 = incoming f point :=
  (congrArg ((Cylinder (S.space Y.old)).restrict · (CubeSub.close false)) (square.base point)).trans
    (restrict_weaken_close (Cylinder (S.space Y.old)) _ false)

private def packed {d : Nat} (point : X.span.middle.total.At d) : (literal (k Y)).At (d+1) :=
  ⟨(cap square point, square.cube point), Subtype.ext (Prod.ext rfl
    ((square.base point).trans (congrArg ((Cylinder (S.space Y.old)).restrict · CubeSub.weaken) (cap_base square point).symm)))⟩

/-- Read the sampled two-clock cube as a literal whole trajectory of
    relative path triples over the unchanged receiving cylinder. -/
def triples : Map X.span.middle.total (paths (full Y).family.total) where
  apply point := (unpack (k Y)).apply (packed square point)
  natural point sub := ((unpack (k Y)).natural (packed square point) sub.lift).trans
    (congrArg (unpack (k Y)).apply
      (Subtype.ext (Prod.ext ((Box.end_restrict (square.cube point) sub.lift false).trans
        (congrArg (Y.native.total.restrict · (CubeSub.close false)) (square.natural point sub)))
        (square.natural point sub))))

private theorem triples_reads {d : Nat} (point : X.span.middle.total.At d) :
    (pack (k Y)).apply ((triples square).apply point) = packed square point :=
  pack_unpack _ _

private theorem triples_base {d : Nat} (point : X.span.middle.total.At d) :
    ((triples square).apply point).1 = incoming f point :=
  cap_base square point

private theorem graph_constant {d : Nat} (point : Y.native.total.At d) :
    ((pack (k Y)).apply ((graph (k Y)).value.apply point)).val.2 = Y.native.total.restrict point CubeSub.weaken := by
  change ((SmallDisplayedPaths.Member.decode (family := Y.native.family)
    (line := SignatureNativeUniverseMappingPaths.line (k Y)) _).encode).value = _
  exact congrArg PathLine.Member.value (SmallDisplayedPaths.Member.encode_decode _)

theorem triples_signed (side : Bool) {d : Nat} (point : X.span.middle.total.At d) :
    (full Y).family.total.restrict ((triples square).apply point) (CubeSub.close side) =
      (graphSign Y side).value.apply (value f side point) := by
  let original := (Y.includeEnd side).value.apply (value f side point)
  let result := (triples square).apply point
  let packedMap := pack (k Y)
  have signedRead : ((read ends Y).include side).value = (Y.includeEnd side).value :=
    (SignatureNativeCodeLineFixedFibre.installedInclude ends Y.old (read ends Y) side).symm
  have graphRead : (graphSign Y side).value.apply (value f side point) = (graph (k Y)).value.apply original :=
    congrArg (graph (k Y)).value.apply (congrArg (fun map => map.apply (value f side point)) signedRead)
  rw [graphRead]
  apply (fun {a b} (same : packedMap.apply a = packedMap.apply b) =>
    (unpack_pack _ a).symm.trans ((congrArg (unpack (k Y)).apply same).trans (unpack_pack _ b)))
  refine ((packedMap.natural result (CubeSub.close side)).symm.trans
    (congrArg ((literal (k Y)).restrict · (CubeSub.close side)) (triples_reads square point))).trans ?_
  apply Subtype.ext
  apply Prod.ext
  · exact (Box.end_restrict (square.cube point) (CubeSub.close side) false).trans
      ((congrArg (Y.native.total.restrict · (CubeSub.close false)) (square.signed side point)).trans
        ((restrict_weaken_close Y.native.total original false).trans
          (congrArg (fun map => map.value.apply original) (graph_first (k Y))).symm))
  · exact (square.signed side point).trans (graph_constant original).symm

private def clockProjection (A : Context.{u}) : Map (Cylinder A) (representable 1) := ⟨Prod.snd, fun _ _ => rfl⟩

private theorem sign_factor {A : Context.{u}} {d e : Nat} (parameter : A.At d) (sub : CubeSub (d+1) e) (side : Bool)
    (active : (signFace A side).Holds ((Cylinder A).restrict ((clock A).line parameter) sub)) :
    CubeEquivalent ((CubeSub.close side).thenDo (exteriorMap sub)) sub := by
  let value := (Cylinder A).restrict ((clock A).line parameter) sub
  have clockName : (clockProjection A).apply value = Quot.mk _ (fun _ : Fin 1 => sub 0) := rfl
  have exactSign := (CofibrantParameterFace.ofExtent_holds_name (Extent.newest 0 side)
    (Extent.newest_allowed 0 side) (clockProjection A) value (fun _ : Fin 1 => sub 0) clockName).mp active
  exact Extent.factor_newest side sub ((Extent.newest_holds side sub).mpr ((Extent.newest_holds side _).mp exactSign))

private theorem allSigned {d : Nat} (point : X.span.middle.total.At d) :
    AtSigns (graphSign Y) ((triples square).apply point) := by
  intro e sub side active
  let result := (triples square).apply point
  let rest := exteriorMap sub
  let target := value f side point
  let F := (full Y).family.total
  have exposed : (signFace (S.space Y.old) side).Holds
      ((Cylinder (S.space Y.old)).restrict (incoming f point) sub) :=
    (triples_base square point) ▸ active
  refine ⟨((ends side).family Y.old).family.total.restrict target rest, ?_⟩
  exact (((graphSign Y side).value.natural target rest).symm.trans
    (congrArg (F.restrict · rest) (triples_signed square side point).symm)).trans
      ((F.compose result (CubeSub.close side) rest).trans
        (F.congruent result (sign_factor ((S.change f).apply point.1) sub side exposed)))

/-- The actual small signed path line names the complete sampled square.
    Arbitrary restrictions to the signed faces follow from the two
    literal face equations and the factorization of signed probes. -/
def transposeTrajectory : Trajectory (Y := object Y) f where
  whole :=
    ⟨fun point => nameCube (identity (read ends Y)) ((triples square).apply point) (allSigned square point),
      fun point sub => read_injective (identity (read ends Y))
        ((((readPath Y).value.natural _ sub.lift).symm.trans
          (congrArg ((full Y).family.total.restrict · sub.lift)
            (read_nameCube (identity (read ends Y)) _ (allSigned square point)))).trans
              (((triples square).natural point sub).trans (read_nameCube (identity (read ends Y)) _ _).symm))⟩
  over point := (nameCube_over (identity (read ends Y)) _ (allSigned square point)).trans (triples_base square point)
  signed side {_} point := by
    apply read_injective (identity (read ends Y))
    let named := nameCube (identity (read ends Y)) ((triples square).apply point) (allSigned square point)
    exact ((readPath Y).value.natural named (CubeSub.close side)).symm.trans
      ((congrArg ((full Y).family.total.restrict · (CubeSub.close side))
        (read_nameCube (identity (read ends Y)) _ (allSigned square point))).trans
          ((triples_signed square side point).trans (readPath_signed Y side (value f side point)).symm))

/-- A two-clock cube natural in every source probe is an actual strict
    route into the transport of the receiving signed path line. -/
def transpose : Way X (object Y) := route (transposeTrajectory square)

private abbrev targetEvaluation (Y : Model ends) (side : Bool) :=
  if side then (SignatureNativeVaryingSignedPathFunctor.upper ends).component Y
  else (SignatureNativeVaryingSignedPathFunctor.lower ends).component Y

def evaluated (side : Bool) : Way X Y :=
  (SignatureNativeVaryingReedySpans.category ends).thenDo (transpose square)
    ((transport ends).map (targetEvaluation Y side))

/-- Both literal signed path evaluations read the corresponding face
    of the actual sampled cube in every exterior degree. -/
theorem evaluated_reads (side : Bool) {d : Nat} (point : X.span.middle.total.At d) :
    (trajectory (clock (S.space Y.old)) Y.native.family).apply ((evaluated square side).middle.value.value.apply point) =
      Y.native.total.restrict (square.cube point) (CubeSub.close side) := by
  let start := (transpose square).middle.value.value.apply point
  refine (totalMap_trajectory (targetEvaluation Y side) start).trans ?_
  refine (congrArg (targetEvaluation Y side).native.value.value.apply (route_reads (transposeTrajectory square) point)).trans ?_
  let named := (transposeTrajectory square).whole.apply point
  have reads : (readPath Y).value.apply named = (triples square).apply point :=
    read_nameCube (identity (read ends Y)) _ (allSigned square point)
  cases side with
  | false =>
    exact (congrArg (first (k Y)).value.apply reads).trans
      (congrArg (fun data => data.val.1) (triples_reads square point))
  | true =>
    exact (congrArg (last (k Y)).value.apply reads).trans
      (((congrArg (fun map => map.value.apply ((triples square).apply point)) (trajectory_last (k Y))).symm).trans
        (congrArg (fun data : (literal (k Y)).At (d+1) => Y.native.total.restrict data.val.2 (CubeSub.close true))
          (triples_reads square point)))

private theorem way_ext {first later : Way X Y} (old : first.middle.old = later.middle.old)
    (cube : ∀ {d} (point : X.span.middle.total.At d),
      (trajectory (clock (S.space Y.old)) Y.native.family).apply (first.middle.value.value.apply point) =
        (trajectory (clock (S.space Y.old)) Y.native.family).apply (later.middle.value.value.apply point)) :
    first = later :=
  SignatureNativeVaryingSignedSpanCategory.Move.ext ends
    (SignatureNativePrefixUniverseModels.Arrow.ext old (Map.equal_of_apply_eq fun point =>
      SignatureNativeLinePathSpans.ext (clock (S.space Y.old)) Y.native.family
        ((first.middle.value.over point).trans
          ((congrArg (fun move => (S.change move).apply point.1) old).trans (later.middle.value.over point).symm))
        (cube point)))

private theorem sampled_end (move : Way X Y)
    (source : CoherenceSquare (sourceProjection X) (sourceProjection X))
    (keeps : ∀ side {d} (point : X.span.middle.total.At d),
      (X.span.leg side).value.value.apply (X.span.middle.total.restrict (source.square point) (closeJ d side)) =
        ((ends side).family X.span.middle.old).family.total.restrict ((X.span.leg side).value.value.apply point) CubeSub.weaken)
    (side : Bool) {d : Nat} (point : X.span.middle.total.At d) :
    Y.native.total.restrict ((sampled move source keeps).cube point) (CubeSub.close side) =
      sample move ((source.atEnd side).line point) (newestClock d) := by
  have time : (representable 1).restrict (lineClock d) (CubeSub.close side) = newestClock d := by
    cases side <;> rfl
  exact (sample_natural move (source.square point) (lineClock d) (CubeSub.close side)).trans
    (congrArg (sample move ((source.atEnd side).line point)) time)

private theorem constant_sample (move : Way X Y) {d : Nat} (point : X.span.middle.total.At d) :
    sample move (X.span.middle.total.restrict point CubeSub.weaken) (newestClock d) =
      (trajectory (clock (S.space Y.old)) Y.native.family).apply (move.middle.value.value.apply point) := by
  let target := trajectory (clock (S.space Y.old)) Y.native.family
  have whole := (congrArg target.apply (move.middle.value.value.natural point CubeSub.weaken)).symm.trans
    (target.natural (move.middle.value.value.apply point) CubeSub.weaken).symm
  exact (congrArg (fun line => SignatureNativePathInputRule.evaluateCube Y.native.total line (newestClock d)) whole).trans
    (evaluateCube_generic Y.native.total _)

/-- The two actual chosen squares share their half-contraction face. -/
theorem crossing_half (move : Way X Y) :
    evaluated (crossing move) false = evaluated (half move) false :=
  way_ext rfl fun point =>
    (evaluated_reads (crossing move) false point).trans
      ((sampled_end move _ _ false point).trans
        ((congrArg (fun homotopy => sample move (homotopy.line point) (newestClock _))
          ((crossingSquare_lower (rawSpan X)).trans (halfSquare_lower (rawSpan X)).symm)).trans
            (((evaluated_reads (half move) false point).trans (sampled_end move _ _ false point)).symm)))

/-- Its constant face reads back the original varying span map. -/
theorem half_original (move : Way X Y) :
    evaluated (half move) true = move :=
  way_ext (P.models.then_id _) fun point =>
    (evaluated_reads (half move) true point).trans
      ((sampled_end move _ _ true point).trans
        ((congrArg (fun homotopy => sample move (homotopy.line point) (newestClock _))
          (halfSquare_upper (rawSpan X))).trans (constant_sample move point)))

private abbrev atCenter (move : Way X Y) : Way X Y :=
  (SignatureNativeVaryingReedySpans.category ends).thenDo (centerRoute X)
    ((transport ends).map (toLine move))

private theorem center_sample (move : Way X Y) {d : Nat} (point : X.span.middle.total.At d) :
    (trajectory (clock (S.space Y.old)) Y.native.family).apply ((atCenter move).middle.value.value.apply point) =
      sample move ((SignatureNativeMarkedSpanSections.crossing (rawSpan X)).line point) (newestClock d) := by
  let span := rawSpan X
  let chart := newLineToRaw span (sections span) (extension span (sections span) (section_leg span))
  let lift := (centerRoute X).middle.value.value.apply point
  let source := trajectory (clock (S.space X.span.middle.old)) (realizedLine X).native.family
  let rawPath := (SignatureNativeSignedSpanGlueTrajectory.trajectory span).apply point
  have choice : chart.forward.apply (source.apply lift) = rawPath :=
    (congrArg chart.forward.apply (compareApex_trajectory span point)).trans (chart.forward_backward rawPath)
  have apex : (apexPoint span).apply (source.apply lift) =
      (SignatureNativeMarkedSpanSections.crossing span).line point :=
    (congrArg (((SignatureNativeSignedSpanGlueData.data _ span (sections span)).unglue.thenMap
      (span.apex.family.reindexFamilyMap (SignatureNativeCodeLineClockSpan.intervalDrop (S.space X.span.middle.old))).value)).apply choice).trans
      (trajectory_unglue span point)
  have time : (source.apply lift).1.2 = newestClock d := rfl
  exact (totalMap_trajectory (toLine move) lift).trans
    ((congrArg (fun output => sample move output (source.apply lift).1.2) apex).trans
      (congrArg (sample move ((SignatureNativeMarkedSpanSections.crossing span).line point)) time))

/-- The crossing face reads back the original centre route followed
    by transport of the chosen signed map into the receiving line. -/
theorem crossing_center (move : Way X Y) :
    evaluated (crossing move) true = atCenter move :=
  way_ext ((P.models.then_id _).trans (P.models.id_then _).symm) fun point =>
    (evaluated_reads (crossing move) true point).trans
      ((sampled_end move _ _ true point).trans
        ((congrArg (fun homotopy => sample move (homotopy.line point) (newestClock _))
          (crossingSquare_upper (rawSpan X))).trans (center_sample move point).symm))

private abbrev post {Z : Model ends} (move : Way X Y) (next : Arrow Y Z) : Way X Z :=
  (SignatureNativeVaryingReedySpans.category ends).thenDo move ((transport ends).map next)

private theorem triples_target {Z : Model ends} (move : Way X Y) (next : Arrow Y Z)
    (before : Square move.middle.old) (after : Square (post move next).middle.old)
    (same : ∀ {d} (point : X.span.middle.total.At d), after.cube point = next.native.value.value.apply (before.cube point))
    {d : Nat} (point : X.span.middle.total.At d) :
    (triples after).apply point = (triplesMap next).value.apply ((triples before).apply point) := by
  let first := (triples after).apply point
  let last := (triplesMap next).value.apply ((triples before).apply point)
  have charts : (pack (k Z)).apply first = (pack (k Z)).apply last := by
    refine (triples_reads after point).trans ?_
    refine Eq.trans ?_ (pack_triplesMap next ((triples before).apply point)).symm
    apply Subtype.ext
    apply Prod.ext
    · change Z.native.total.restrict (after.cube point) (CubeSub.close false) =
        next.native.value.value.apply ((pack (k Y)).apply ((triples before).apply point)).val.1
      exact (congrArg (Z.native.total.restrict · (CubeSub.close false)) (same point)).trans
        ((next.native.value.value.natural (before.cube point) (CubeSub.close false)).trans
          (congrArg (fun data => next.native.value.value.apply data.val.1) (triples_reads before point)).symm)
    · change after.cube point = next.native.value.value.apply ((pack (k Y)).apply ((triples before).apply point)).val.2
      exact (same point).trans
        (congrArg (fun data => next.native.value.value.apply data.val.2) (triples_reads before point)).symm
  exact (unpack_pack (k Z) first).symm.trans
    ((congrArg (unpack (k Z)).apply charts).trans (unpack_pack (k Z) last))

/-- Transposition is natural before any localization. The proof compares
    original packed triples after applying the receiving line arrow to
    the entire two-clock cube. -/
theorem transpose_target {Z : Model ends} (move : Way X Y) (next : Arrow Y Z)
    (before : Square move.middle.old) (after : Square (post move next).middle.old)
    (same : ∀ {d} (point : X.span.middle.total.At d), after.cube point = next.native.value.value.apply (before.cube point)) :
    transpose after = post (transpose before) (SignatureNativeVaryingSignedPathFunctor.map next) := by
  refine way_ext rfl ?_
  intro d point
  let refinePath := SignatureNativeVaryingSignedPathFunctor.map next
  let input := (transpose before).middle.value.value.apply point
  refine (route_reads (transposeTrajectory after) point).trans ?_
  refine Eq.trans ?_ (totalMap_trajectory refinePath input).symm
  refine Eq.trans ?_ (congrArg refinePath.native.value.value.apply (route_reads (transposeTrajectory before) point)).symm
  apply read_injective (identity (read ends Z))
  exact (read_nameCube (identity (read ends Z)) _ (allSigned after point)).trans
    ((triples_target move next before after same point).trans
      ((congrArg (triplesMap next).value.apply (read_nameCube (identity (read ends Y)) _
        (allSigned before point))).symm.trans (map_reads next ((transposeTrajectory before).whole.apply point)).symm))

/-- The chosen Glue crossing and half-contraction transpositions are
    strictly natural in every original receiving-line arrow. -/
theorem crossing_target {Z : Model ends} (move : Way X Y) (next : Arrow Y Z) :
    transpose (crossing (post move next)) =
      post (transpose (crossing move)) (SignatureNativeVaryingSignedPathFunctor.map next) :=
  transpose_target move next (crossing move) (crossing (post move next)) fun {d} point =>
    sample_target move next ((crossingSquare (rawSpan X)).square point) (lineClock d)

theorem half_target {Z : Model ends} (move : Way X Y) (next : Arrow Y Z) :
    transpose (half (post move next)) =
      post (transpose (half move)) (SignatureNativeVaryingSignedPathFunctor.map next) :=
  transpose_target move next (half move) (half (post move next)) fun {d} point =>
    sample_target move next ((halfSquare (rawSpan X)).square point) (lineClock d)

end
end NatCubical.Glue.Sections.SignatureNativeVaryingSpanPathTransposition

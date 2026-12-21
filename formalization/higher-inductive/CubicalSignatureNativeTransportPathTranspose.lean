import CubicalSignatureNativeSignedPathFunctor
import CubicalSignatureNativeTransportJointKan

namespace NatCubical.Glue.Sections.SignatureNativeTransportPathTranspose

open BoundSides (CubeSub)
open SquareAxes (swapFresh swap_lift_lift swap_close swap_close_lift)
open SignatureIdentityCompiler (Context)
open SignatureNativeCodeLinePullbacks (Cylinder)
open SignatureNativeCodeLineTransportSpans (clock)
open SignatureNativeFixedCodeLineTransport (EndpointSpan SpanMove Line Move category transportSpan transportMove include_trajectory)
open SignatureNativeLinePathSpans (trajectory nameMap nameMap_trajectory)
open SignatureNativeUniverseRoofs (Model Arrow)
open SignatureNativeEndpointSpanReedyReplacement (joint joint_coordinate endpointProjection endpointPair)
open SignatureNativeUniverseMappingPaths (triples literal unpack pack pack_unpack unpack_pack first last graph graph_first)
open SignatureNativeSignedRestriction (AtSigns)
open SignatureNativeSignedMappingPathFactor (signed nameCube read_nameCube nameCube_over read read_injective read_first read_last)
open SignatureNativeSignedPathFunctor (identity pathLine lower upper map_reads mapTriples)
open SignatureNativePrefixCodeLineKanRealignment (signFace signFace_iff)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths (paths)

universe u

noncomputable section

variable {A : Context.{u}} {ends : Bool → Model A} {S : EndpointSpan ends} {Y : Line ends}

private abbrev T := transportSpan ends Y
private abbrev X := S.apex.family.total
private abbrev U := Y.whole.family.total
private abbrev over := Y.whole.family.projection
private abbrev path := trajectory (clock A) Y.whole
private abbrev idLine := (category ends).id Y
private abbrev idWhole := (idLine (Y := Y)).whole

variable (motion : RelativeMapHomotopy (joint S).value (joint (T (ends := ends) (Y := Y))).value)

private theorem motion_over {d : Nat} (point : (X (S := S)).At d) :
    (motion.line point).1 = A.restrict point.1 CubeSub.weaken :=
  ((joint (T (ends := ends) (Y := Y))).over (motion.line point)).symm.trans
    ((congrArg (endpointPair ends).family.projection.apply (motion.lineAt point)).trans
      (((endpointPair ends).family.projection.natural ((joint S).value.apply point) CubeSub.weaken).symm.trans
        (congrArg (A.restrict · CubeSub.weaken) ((joint S).over point))))

private theorem motion_signed {d : Nat} (point : (X (S := S)).At d) (side : Bool) :
    ((T (ends := ends) (Y := Y)).leg side).value.apply (motion.line point) =
      (ends side).family.total.restrict ((S.leg side).value.apply point) CubeSub.weaken := by
  calc
    _ = (endpointProjection (ends := ends) side).value.apply ((joint (T (ends := ends) (Y := Y))).value.apply (motion.line point)) :=
      (congrArg (fun map : Arrow _ (ends side) => map.value.apply (motion.line point)) (joint_coordinate _ side)).symm
    _ = (endpointProjection (ends := ends) side).value.apply ((endpointPair ends).family.total.restrict ((joint S).value.apply point) CubeSub.weaken) :=
      congrArg (endpointProjection (ends := ends) side).value.apply (motion.lineAt point)
    _ = (ends side).family.total.restrict ((endpointProjection (ends := ends) side).value.apply ((joint S).value.apply point)) CubeSub.weaken :=
      ((endpointProjection (ends := ends) side).value.natural ((joint S).value.apply point) CubeSub.weaken).symm
    _ = _ := congrArg ((ends side).family.total.restrict · CubeSub.weaken)
      (congrArg (fun map : Arrow S.apex (ends side) => map.value.apply point) (joint_coordinate S side))

private def full {d : Nat} (point : (X (S := S)).At d) : (U (Y := Y)).At ((d+1)+1) :=
  (U (Y := Y)).restrict (path.apply (motion.line point)) (swapFresh d)

private theorem full_natural {d e : Nat} (point : (X (S := S)).At d) (sub : CubeSub d e) :
    (U (Y := Y)).restrict (full motion point) sub.lift.lift = full motion ((X (S := S)).restrict point sub) := by
  unfold full
  rw (config := {transparency := .default}) [(U (Y := Y)).compose, swap_lift_lift, ← (U (Y := Y)).compose]
  exact congrArg ((U (Y := Y)).restrict · (swapFresh e))
    (((path (Y := Y)).natural (motion.line point) sub.lift).trans (congrArg path.apply (motion.natural point sub)))

private theorem weaken_swap (d : Nat) : (CubeSub.weaken : CubeSub d (d+1)).lift.thenDo (swapFresh d) = CubeSub.weaken := by
  funext axis
  exact Fin.cases rfl (fun _ => rfl) axis

private theorem full_over {d : Nat} (point : (X (S := S)).At d) :
    (full motion point).1 = (Cylinder A).restrict ((clock A).line point.1) CubeSub.weaken := by
  change (over (Y := Y)).apply ((U (Y := Y)).restrict (path.apply (motion.line point)) (swapFresh d)) = _
  refine ((over (Y := Y)).natural _ _).symm.trans ?_
  change (Cylinder A).restrict ((clock A).line (motion.line point).1) (swapFresh d) = _
  rw [motion_over motion point, ← (clock A).natural, (Cylinder A).compose, weaken_swap]

private abbrev cap {d : Nat} (point : (X (S := S)).At d) := (U (Y := Y)).restrict (full motion point) (CubeSub.close false)

private theorem cap_base {d : Nat} (point : (X (S := S)).At d) :
    (cap motion point).1 = (clock A).line point.1 :=
  (congrArg ((Cylinder A).restrict · (CubeSub.close false)) (full_over motion point)).trans
    (restrict_weaken_close (Cylinder A) _ false)

private def payload {d : Nat} (point : (X (S := S)).At d) : (literal (idWhole (Y := Y))).At (d+1) :=
  ⟨(cap motion point, full motion point), Subtype.ext (Prod.ext rfl
    ((full_over motion point).trans (congrArg ((Cylinder A).restrict · CubeSub.weaken) (cap_base motion point).symm)))⟩

/-- Swapping the parameter and homotopy axes gives whole trajectories
    of actual small mapping-path triples before the sign restriction. -/
def raw : Map (X (S := S)) (paths (triples (idWhole (Y := Y))).family.total) where
  apply point := (unpack (idWhole (Y := Y))).apply (payload motion point)
  natural point sub := ((unpack (idWhole (Y := Y))).natural (payload motion point) sub.lift).trans
    (congrArg (unpack (idWhole (Y := Y))).apply
      (Subtype.ext (Prod.ext ((Box.end_restrict (full motion point) sub.lift false).trans
        (congrArg ((U (Y := Y)).restrict · (CubeSub.close false)) (full_natural motion point sub)))
        (full_natural motion point sub))))

theorem raw_reads {d : Nat} (point : (X (S := S)).At d) :
    (pack (idWhole (Y := Y))).apply ((raw motion).apply point) = payload motion point :=
  pack_unpack _ _

theorem raw_over {d : Nat} (point : (X (S := S)).At d) : ((raw motion).apply point).1 = (clock A).line point.1 :=
  cap_base motion point

private theorem full_signed {d : Nat} (point : (X (S := S)).At d) (side : Bool) :
    (U (Y := Y)).restrict (full motion point) (CubeSub.close side).lift =
      (U (Y := Y)).restrict ((Y.include side).value.apply ((S.leg side).value.apply point)) CubeSub.weaken := by
  unfold full
  rw (config := {transparency := .default}) [(U (Y := Y)).compose, swap_close_lift]
  exact (include_trajectory ends Y side (motion.line point)).symm.trans
    ((congrArg (Y.include side).value.apply (motion_signed motion point side)).trans
      ((Y.include side).value.natural ((S.leg side).value.apply point) CubeSub.weaken).symm)

private theorem graph_path {B : Context.{u}} {V : Model B} (move : Arrow V V) {d : Nat}
    (point : V.family.total.At d) :
    ((pack move).apply ((graph move).value.apply point)).val.2 = V.family.total.restrict (move.value.apply point) CubeSub.weaken := by
  change ((SmallDisplayedPaths.Member.decode (family := V) (line := SignatureNativeUniverseMappingPaths.line move) _).encode).value = _
  exact congrArg PathLine.Member.value (SmallDisplayedPaths.Member.encode_decode _)

/-- A vertical homotopy has literally the prescribed constant triple
    when its transposed trajectory is restricted to either signed face. -/
theorem raw_signed {d : Nat} (point : (X (S := S)).At d) (side : Bool) :
    (triples (idWhole (Y := Y))).family.total.restrict ((raw motion).apply point) (CubeSub.close side) =
      (signed (idLine (Y := Y)) side).value.apply ((S.leg side).value.apply point) := by
  let named := ((S.leg side).value.apply point)
  let original := (Y.include side).value.apply named
  let result := (raw motion).apply point
  let packed := pack (idWhole (Y := Y))
  change _ = (graph (idWhole (Y := Y))).value.apply original
  apply (fun {a b} (same : packed.apply a = packed.apply b) =>
    (unpack_pack _ a).symm.trans ((congrArg (unpack (idWhole (Y := Y))).apply same).trans (unpack_pack _ b)))
  refine ((packed.natural result (CubeSub.close side)).symm.trans
    (congrArg ((literal (idWhole (Y := Y))).restrict · (CubeSub.close side)) (raw_reads motion point))).trans ?_
  apply Subtype.ext
  apply Prod.ext
  · calc
      _ = (U (Y := Y)).restrict ((U (Y := Y)).restrict (full motion point) (CubeSub.close side).lift) (CubeSub.close false) :=
        Box.end_restrict (full motion point) (CubeSub.close side) false
      _ = original := (congrArg ((U (Y := Y)).restrict · (CubeSub.close false)) (full_signed motion point side)).trans
        (restrict_weaken_close (U (Y := Y)) original false)
      _ = _ := (congrArg (fun map : Arrow _ Y.whole => map.value.apply original) (graph_first (idWhole (Y := Y)))).symm
  · exact (full_signed motion point side).trans (graph_path (idWhole (Y := Y)) original).symm

private def clockProjection : Map (Cylinder A) (representable 1) := ⟨Prod.snd, fun _ _ => rfl⟩

private theorem sign_factor {d e : Nat} (parameter : A.At d) (sub : CubeSub (d+1) e) (side : Bool)
    (active : (signFace A side).Holds ((Cylinder A).restrict ((clock A).line parameter) sub)) :
    CubeEquivalent ((CubeSub.close side).thenDo (exteriorMap sub)) sub := by
  let value := (Cylinder A).restrict ((clock A).line parameter) sub
  have clockName : (clockProjection (A := A)).apply value = Quot.mk _ (fun _ : Fin 1 => sub 0) := rfl
  have exactSign := (CofibrantParameterFace.ofExtent_holds_name (Extent.newest 0 side)
    (Extent.newest_allowed 0 side) (clockProjection (A := A)) value (fun _ : Fin 1 => sub 0) clockName).mp active
  exact Extent.factor_newest side sub ((Extent.newest_holds side sub).mpr ((Extent.newest_holds side _).mp exactSign))

theorem raw_atSigns {d : Nat} (point : (X (S := S)).At d) :
    AtSigns (signed (idLine (Y := Y))) ((raw motion).apply point) := by
  intro e sub side active
  let value := (raw motion).apply point
  let extent := exteriorMap sub
  let given := (S.leg side).value.apply point
  let U := (triples (idWhole (Y := Y))).family.total
  have exposed : (signFace A side).Holds ((Cylinder A).restrict ((clock A).line point.1) sub) := by
    rw [← raw_over motion point]
    exact active
  refine ⟨(ends side).family.total.restrict given extent, ?_⟩
  exact (((signed (idLine (Y := Y)) side).value.natural given extent).symm.trans
    (congrArg (U.restrict · extent) (raw_signed motion point side).symm)).trans
      ((U.compose value (CubeSub.close side) extent).trans (U.congruent value (sign_factor point.1 sub side exposed)))

private def signedPath : Map (X (S := S)) (paths (pathLine Y).whole.family.total) where
  apply point := nameCube (idLine (Y := Y)) ((raw motion).apply point) (raw_atSigns motion point)
  natural point sub := read_injective (idLine (Y := Y))
    (((read (idLine (Y := Y))).value.natural _ sub.lift).symm.trans
      ((congrArg ((triples (idWhole (Y := Y))).family.total.restrict · sub.lift)
        (read_nameCube (idLine (Y := Y)) ((raw motion).apply point) (raw_atSigns motion point))).trans
          (((raw motion).natural point sub).trans (read_nameCube (idLine (Y := Y)) _ _).symm)))

private theorem signedPath_over {d : Nat} (point : (X (S := S)).At d) :
    ((signedPath motion).apply point).1 = (clock A).line point.1 :=
  (nameCube_over (idLine (Y := Y)) ((raw motion).apply point) (raw_atSigns motion point)).trans (raw_over motion point)

private theorem signedPath_reads {d : Nat} (point : (X (S := S)).At d) :
    (read (idLine (Y := Y))).value.apply ((signedPath motion).apply point) = (raw motion).apply point :=
  read_nameCube (idLine (Y := Y)) ((raw motion).apply point) (raw_atSigns motion point)

private theorem signedPath_end {d : Nat} (point : (X (S := S)).At d) (side : Bool) :
    (pathLine Y).whole.family.total.restrict ((signedPath motion).apply point) (CubeSub.close side) =
      ((pathLine Y).include side).value.apply ((S.leg side).value.apply point) :=
  read_injective (idLine (Y := Y))
    ((((read (idLine (Y := Y))).value.natural _ _).symm.trans
      (congrArg ((triples (idWhole (Y := Y))).family.total.restrict · (CubeSub.close side)) (signedPath_reads motion point))).trans
        ((raw_signed motion point side).trans
          (SignatureNativeSignedMappingPathFactor.read_signed (idLine (Y := Y)) side ((S.leg side).value.apply point)).symm))

private abbrev named := SignatureNativeLinePathSpans.nameMap (clock A) (pathLine Y).whole S.apex.family.projection
  (signedPath motion) (signedPath_over motion)

/-- A vertical span homotopy is an actual strict refinement to the
    transport of the signed path line. Its two leg outputs stay fixed. -/
def transpose : SpanMove ends S (transportSpan ends (pathLine Y)) where
  value := ⟨(named motion).value, fun _ => rfl⟩
  commutes side := FamilyMap.equal_of_value_eq fun point => by
    apply (pathLine Y).include_injective side
    exact (include_trajectory ends (pathLine Y) side ((named motion).value.apply point)).trans
      ((congrArg ((pathLine Y).whole.family.total.restrict · (CubeSub.close side))
        (SignatureNativeLinePathSpans.nameMap_trajectory (clock A) (pathLine Y).whole S.apex.family.projection
          (signedPath motion) (signedPath_over motion) point)).trans (signedPath_end motion point side))

private theorem transpose_trajectory {d : Nat} (point : (X (S := S)).At d) :
    (trajectory (clock A) (pathLine Y).whole).apply ((transpose motion).value.value.apply point) =
      (signedPath motion).apply point :=
  SignatureNativeLinePathSpans.nameMap_trajectory (clock A) (pathLine Y).whole S.apex.family.projection
    (signedPath motion) (signedPath_over motion) point

private theorem full_end {d : Nat} (point : (X (S := S)).At d) (side : Bool) :
    (U (Y := Y)).restrict (full motion point) (CubeSub.close side) =
      path.apply ((motion.atEnd side).value.apply point) := by
  unfold full
  rw (config := {transparency := .default}) [(U (Y := Y)).compose, swap_close]
  exact (path (Y := Y)).natural (motion.line point) (CubeSub.close side)

def endMove (side : Bool) : Move ends (pathLine Y) Y :=
  if side then upper Y else lower Y

private theorem read_endMove (side : Bool) : (read (idLine (Y := Y))).thenFamily
    (if side then last (idWhole (Y := Y)) else first (idWhole (Y := Y))) = (endMove (Y := Y) side).whole := by
  cases side
  · exact read_first (idLine (Y := Y))
  · exact read_last (idLine (Y := Y))

private theorem raw_end {d : Nat} (point : (X (S := S)).At d) (side : Bool) :
    (if side then last (idWhole (Y := Y)) else first (idWhole (Y := Y))).value.apply ((raw motion).apply point) =
      path.apply ((motion.atEnd side).value.apply point) := by
  cases side with
  | false => exact full_end motion point false
  | true =>
    have reads := congrArg (fun data : (literal (idWhole (Y := Y))).At (d+1) =>
      (U (Y := Y)).restrict data.val.2 (CubeSub.close true)) (raw_reads motion point)
    exact ((congrArg (fun map => map.value.apply ((raw motion).apply point))
      (SignatureNativeUniverseMappingPaths.trajectory_last (idWhole (Y := Y)))).symm.trans reads).trans (full_end motion point true)

/-- Both strict evaluations of the lifted span recover the two given
    endpoint maps of the vertical homotopy literally. -/
theorem transpose_end (side : Bool) :
    ((SignatureNativeFixedCodeLineTransport.spans ends).thenDo (transpose motion)
      (transportMove ends (endMove (Y := Y) side))).value.value = (motion.atEnd side).value := by
  apply Map.equal_of_apply_eq
  intro d point
  apply SignatureNativeLinePathSpans.ext (clock A) Y.whole
  · have base := congrArg (endpointPair ends).family.projection.apply ((motion.atEnd side).over point)
    exact ((joint (T (ends := ends) (Y := Y))).over _).symm.trans
      (base.trans ((joint S).over point)) |>.symm
  refine (SignatureNativeLinePathSpans.map_trajectory (clock A) (endMove (Y := Y) side).whole
    ((transpose motion).value.value.apply point)).trans ?_
  rw [transpose_trajectory, ← read_endMove]
  exact (congrArg (if side then last (idWhole (Y := Y)) else first (idWhole (Y := Y))).value.apply
    (signedPath_reads motion point)).trans (raw_end motion point side)

section Natural

variable {Z : Line ends} (move : Move ends Y Z)
  (next : RelativeMapHomotopy (joint S).value (joint (T (ends := ends) (Y := Z))).value)
  (along : ∀ {d} (point : (X (S := S)).At d),
    (transportMove ends move).value.value.apply (motion.line point) = next.line point)

include along in
private theorem full_target {d : Nat} (point : (X (S := S)).At d) :
    move.whole.value.apply (full motion point) = full next point :=
  (move.whole.value.natural (path.apply (motion.line point)) (swapFresh d)).symm.trans
    (congrArg ((U (Y := Z)).restrict · (swapFresh d))
      ((SignatureNativeLinePathSpans.map_trajectory (clock A) move.whole (motion.line point)).symm.trans
        (congrArg (fun apex : (T (ends := ends) (Y := Z)).apex.family.total.At (d+1) =>
          (path (Y := Z)).apply apex) (along point))))

include along in
private theorem raw_target {d : Nat} (point : (X (S := S)).At d) :
    (mapTriples move).value.apply ((raw motion).apply point) = (raw next).apply point := by
  let lhs := (mapTriples move).value.apply ((raw motion).apply point)
  let rhs := (raw next).apply point
  have packed : (pack (idWhole (Y := Z))).apply lhs = (pack (idWhole (Y := Z))).apply rhs := by
    refine (pack_unpack (idWhole (Y := Z)) _).trans ?_
    refine (Subtype.ext (Prod.ext ?_ ?_)).trans (raw_reads next point).symm
    · have reads := congrArg (fun named : (literal (idWhole (Y := Y))).At (d+1) => move.whole.value.apply named.val.1)
        (raw_reads motion point)
      exact reads.trans ((move.whole.value.natural (full motion point) (CubeSub.close false)).symm.trans
        (congrArg ((U (Y := Z)).restrict · (CubeSub.close false)) (full_target motion move next along point)))
    · exact (congrArg (fun named : (literal (idWhole (Y := Y))).At (d+1) => move.whole.value.apply named.val.2)
        (raw_reads motion point)).trans (full_target motion move next along point)
  exact (unpack_pack _ lhs).symm.trans ((congrArg (unpack (idWhole (Y := Z))).apply packed).trans (unpack_pack _ rhs))

include along in
private theorem signedPath_target {d : Nat} (point : (X (S := S)).At d) :
    (SignatureNativeSignedPathFunctor.map move).whole.value.apply ((signedPath motion).apply point) =
      (signedPath next).apply point := by
  apply read_injective (idLine (Y := Z))
  exact (congrArg (fun map : Arrow _ (triples (idWhole (Y := Z))) => map.value.apply ((signedPath motion).apply point))
    (map_reads move)).trans ((congrArg (mapTriples move).value.apply (signedPath_reads motion point)).trans
      ((raw_target motion move next along point).trans (signedPath_reads next point).symm))

include along in
/-- Transposition is strictly natural when postcomposition preserves the
    entire cubical homotopy, before either new clock is evaluated. -/
theorem transpose_target :
    (SignatureNativeFixedCodeLineTransport.spans ends).thenDo (transpose motion)
      (transportMove ends (SignatureNativeSignedPathFunctor.map move)) = transpose next := by
  apply SpanMove.ext ends
  apply FamilyMap.equal_of_value_eq
  intro d point
  apply SignatureNativeLinePathSpans.ext (clock A) (pathLine Z).whole
  · rfl
  exact (SignatureNativeLinePathSpans.map_trajectory (clock A) (SignatureNativeSignedPathFunctor.map move).whole
    ((transpose motion).value.value.apply point)).trans
      ((congrArg (SignatureNativeSignedPathFunctor.map move).whole.value.apply (transpose_trajectory motion point)).trans
        ((signedPath_target motion move next along point).trans (transpose_trajectory next point).symm))

end Natural

end
end NatCubical.Glue.Sections.SignatureNativeTransportPathTranspose

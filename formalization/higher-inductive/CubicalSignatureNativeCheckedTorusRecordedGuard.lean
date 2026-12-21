import CubicalSignatureNativeCheckedTorusFifthStrict
import CubicalSignatureNativeTorusRecordedModels
import CubicalSignatureNativeTorusCheckedHornNames

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusRecordedGuard

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureSurface (MemberAt)
open SignatureNativeTorusCompositeSource (PrefixRead Reflexive)
open SignatureNativeTorusCheckedFillers (data)
open SignatureNativeTorusActualMotive (emitted_value)
open SignatureNativeCheckedTorusFifthStrict (CheckedBoundary)
open SignatureNativeCheckedTorusFreeModel (wedgeCube_first circleCube_vertex)
open SignatureNativeTorusCheckedHornNames (selected selected_reads selected_over wedgeMap fillerMap)
open SignatureNativeTorusHornAttachment (FilledWedge namedWedge Names)
open SignatureNativeTorusCommonAttachments (faceMap faceMap_k faceMap_j globular)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeRawTorusProduct (Wedge ClockSquare Boundary boundaryInclusion geometricSquare geometricSquare_k geometricSquare_j
  liftedCubeMap sharedPoint loopGenerator squareGenerator kFace jFace signed_onFace)
open SignatureNativePathInputRule (Clock clockGuard)
open SignatureNativeClockEndpoints (clockGuard_iff)
open SignatureNativePrefixRelativeMapSpaces (Product tensor snd)
open SignatureNativeTorusSquareCubeChart (nameBlock nameBlock_mk nameBlock_restrict name_kEnd name_jEnd liftExterior_two name_projects)
open SignatureNativeVariableBaseAttachmentLifting (evaluate)
open SignatureNativePointedChoiceFilling (maps)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u

noncomputable section

open SignatureNativeTorusHornAttachment in
private theorem generator_k (side : Bool) :
    ClockSquare.{u}.restrict squareGenerator (CubeSub.close side) = (kFace side).apply loopGenerator := by
  let chart := geometricSquare.{u}
  have left : chart.forward.apply (ClockSquare.restrict squareGenerator (CubeSub.close side)) =
      ⟨Quot.mk _ (CubeSub.close side)⟩ :=
    (chart.forward.natural squareGenerator (CubeSub.close side)).symm.trans
      ((congrArg (fun value => (SignatureNativeTorusSquareCubeChart.ClockSquare.{u+1}).restrict value (CubeSub.close side))
        (chart.forward_backward ⟨genericCube 2⟩)).trans
        (congrArg ULift.up ((Russell.generic_restrict (CubeSub.close side)).trans (congrArg (Quot.mk _) (cube_right_identity _)))))
  have right : chart.forward.apply ((kFace side).apply loopGenerator) = ⟨Quot.mk _ (CubeSub.close side)⟩ :=
    (congrArg (fun map => map.apply loopGenerator) (geometricSquare_k side)).trans
      (congrArg ULift.up (congrArg (Quot.mk _) (cube_right_identity _)))
  exact (chart.backward_forward _).symm.trans ((congrArg chart.backward.apply (left.trans right.symm)).trans (chart.backward_forward _))

def edgeK (side : Bool) : Map Clock.{u} Boundary.{u} where
  apply tick := ⟨(kFace side).apply tick, .inr (signed_onFace.{u} side)⟩
  natural tick sub := Subtype.ext ((kFace side).natural tick sub)

private def edgeJ (side : Bool) : Map Clock.{u} Boundary.{u} where
  apply tick := ⟨(jFace side).apply tick, .inl (signed_onFace.{u} side)⟩
  natural tick sub := Subtype.ext ((jFace side).natural tick sub)

private theorem face_k (side : Bool) {d : Nat} (tick : CubeSub 1 d) :
    (faceMap globular.{u}).apply ((edgeK side).apply ⟨Quot.mk _ tick⟩) =
      (SignatureNativeTorusHornAttachment.filler side).apply ((kFace true).apply ⟨Quot.mk _ tick⟩) := by
  refine (faceMap_k globular side tick).trans ?_
  have result : globular.{u}.k side =
      (SignatureNativeTorusHornAttachment.filler side).apply ((kFace true).apply loopGenerator) := by
    cases side
    · exact ((SignatureNativeTorusHornAttachment.filler false).natural squareGenerator (CubeSub.close true)).trans
        (congrArg (SignatureNativeTorusHornAttachment.filler false).apply (generator_k true))
    · exact ((SignatureNativeTorusHornAttachment.filler true).natural squareGenerator (CubeSub.close true)).trans
        (congrArg (SignatureNativeTorusHornAttachment.filler true).apply (generator_k true))
  rw [result, (SignatureNativeTorusHornAttachment.filler side).natural, (kFace true).natural]
  exact congrArg (fun val => (SignatureNativeTorusHornAttachment.filler side).apply ((kFace true).apply val))
    (congrArg ULift.up ((Russell.generic_restrict tick).trans (congrArg (Quot.mk _) (cube_right_identity _))))

private theorem face_j (side : Bool) {d : Nat} (tick : CubeSub 1 d) :
    (faceMap globular.{u}).apply ((edgeJ side).apply ⟨Quot.mk _ tick⟩) =
      namedWedge.{u}.apply (sharedPoint.{u}.apply PUnit.unit) := by
  refine (faceMap_j globular side tick).trans ?_
  change FilledWedge.{u}.restrict (FilledWedge.restrict (SignatureNativeTorusHornAttachment.point.apply PUnit.unit) CubeSub.weaken)
    tick = _
  rw [FilledWedge.compose]
  exact (SignatureNativeTorusHornAttachment.point.natural PUnit.unit (CubeSub.weaken.thenDo tick)).trans rfl

variable (S : CheckedBoundary.{u})

private abbrev parameter := S.scope.total

/-- The name in the local, rechecked family of both entire
    checker-selected horn fillers. -/
abbrev horns := selected S.reader

theorem horn_next (side : Bool) {d : Nat} (tick : Clock.{u}.At d) (p : (parameter S).At d) :
    (horns S).apply ((faceMap globular.{u}).apply ((edgeK side).apply tick), p) =
      (nameBlock S.E (n := 1) (d := d) ((S.loop side).apply p)).apply (tick, genericCube d) := by
  have root (clock : Clock.{u}.At d) :=
    congrArg (fun record : Names (parameter S) S.E => (record.onFiller side).apply ((kFace true).apply clock, p))
      (selected_reads S.reader)
  have seed : (horns S).apply ((faceMap globular.{u}).apply ((edgeK side).apply tick), p) =
      (fillerMap S.reader side).apply ((kFace true).apply tick, p) := by
    rcases tick with ⟨tick⟩
    induction tick using Quot.ind with
    | mk tick =>
      exact (congrArg (fun val => (horns S).apply (val, p)) (face_k side tick)).trans (root ⟨Quot.mk _ tick⟩)
  let filler := (SignatureNativeTorusCheckedFillers.filler S.reader side p).value
  refine seed.trans ?_
  refine (congrArg (fun map => (SignatureNativeTorusSquareCubeChart.name S.E filler).apply (map.apply tick, genericCube d))
    (geometricSquare_k true)).trans ?_
  refine (congrArg (fun map => map.apply (tick, genericCube d)) (name_kEnd S.E filler true)).trans ?_
  exact congrArg (fun value => (nameBlock S.E (n := 1) (d := d) value).apply (tick, genericCube d))
    (emitted_value S.reader side S.converts (S.checked side).call (S.output side) (S.checked side).returned p).symm

private theorem horn_fixed (side : Bool) {d : Nat} (tick : Clock.{u}.At d) (p : (parameter S).At d) :
    (horns S).apply ((faceMap globular.{u}).apply ((edgeJ side).apply tick), p) = S.point.apply p := by
  have root :=
    congrArg (fun record : Names (parameter S) S.E => record.onWedge.apply (sharedPoint.{u}.apply PUnit.unit, p))
      (selected_reads S.reader)
  have seed : (horns S).apply ((faceMap globular.{u}).apply ((edgeJ side).apply tick), p) =
      (wedgeMap S.reader).apply (sharedPoint.{u}.apply PUnit.unit, p) := by
    rcases tick with ⟨tick⟩
    induction tick using Quot.ind with
    | mk tick =>
      exact (congrArg (fun val => (horns S).apply (val, p)) (face_j side tick)).trans root
  exact seed.trans
    ((congrArg (fun map => map.apply (SignatureNativeRawTorusProduct.vertex.apply PUnit.unit, genericCube d))
      (wedgeCube_first S.reader p)).trans
      ((congrArg (fun map => map.apply (PUnit.unit, genericCube d)) (circleCube_vertex S.reader false p)).trans
        (nameMap_generic (S.point.apply p))))

open SignatureNativeTorusSquareCubeChart (name)
open SignatureNativePrefixCellAttachment (seed cell)
open SignatureNativePrefixCellAttachmentCubes (descendProduct descendProduct_seed descendProduct_cell product_ext)

private abbrev squareAt (member : MemberAt S.code.name) {d : Nat} (p : (parameter S).At d) :=
  S.decoded (member.term.name.apply p)

private def squareNames (member : MemberAt S.code.name) :
    Map (parameter S) (maps SignatureNativeTorusSquareCubeChart.ClockSquare.{u+1} S.E) where
  apply p := name S.E (squareAt S member p).value
  natural p sub :=
    (nameBlock_restrict S.E (n := 2) (squareAt S member p).value sub).trans
      (congrArg (nameBlock S.E (n := 2))
        ((congrArg (S.E.restrict (squareAt S member p).value) (liftExterior_two sub)).trans
          ((S.value_natural (member.term.name.apply p) sub).trans
            (congrArg (fun value => S.value value) (member.term.name.natural p sub)))))

variable (member : MemberAt S.code.name)

/-- Interpret the complete fifth proof as a literal map on the
    original, untransposed square times the evaluated parameters. -/
def onCell : Map (Product ClockSquare.{u} (parameter S)) S.E :=
  (tensor geometricSquare.forward (Map.identityMap _)).thenMap (evaluate (squareNames S member))

private theorem cell_k (side : Bool) {d : Nat} (tick : Clock.{u}.At d) (p : (parameter S).At d) :
    (onCell S member).apply ((kFace side).apply tick, p) =
      (nameBlock S.E (n := 1) (d := d) ((S.loop side).apply p)).apply (tick, genericCube d) := by
  let square := squareAt S member p
  have base := member.atParameter p
  have signed : S.E.restrict square.value (CubeSub.close side) = (S.loop side).apply p := by
    cases side
    · exact square.lower.trans (congrArg (S.loop false).apply base)
    · exact square.upper.trans (congrArg (S.loop true).apply base)
  exact (congrArg (fun map => (name S.E square.value).apply (map.apply tick, genericCube d)) (geometricSquare_k side)).trans
    ((congrArg (fun map => map.apply (tick, genericCube d)) (name_kEnd S.E square.value side)).trans
      (congrArg (fun value => (nameBlock S.E (n := 1) (d := d) value).apply (tick, genericCube d)) signed))

private theorem constant_clock {d : Nat} (value : S.E.At d) (tick : Clock.{u}.At d) :
    (nameBlock S.E (n := 1) (d := d) (S.E.restrict value CubeSub.weaken)).apply (tick, genericCube d) = value := by
  rcases tick with ⟨tick⟩
  induction tick using Quot.ind with
  | mk tick =>
    exact (nameBlock_mk S.E (n := 1) (d := d) (S.E.restrict value CubeSub.weaken) tick CubeSub.identity).trans
      (((S.E).compose value CubeSub.weaken _).trans
        ((congrArg ((S.E).restrict value) (SignatureNativeUniverseCotensors.clocks_join tick CubeSub.identity)).trans
          ((S.E).identity value)))

private theorem cell_j (side : Bool) {d : Nat} (tick : Clock.{u}.At d) (p : (parameter S).At d) :
    (onCell S member).apply ((jFace side).apply tick, p) = S.point.apply p := by
  let square := squareAt S member p
  have signed : S.E.restrict square.value (SquareAxes.closeJ d side) =
      S.E.restrict (S.point.apply p) CubeSub.weaken :=
    (square.side side).trans (congrArg (fun param => S.E.restrict (S.point.apply param) CubeSub.weaken) (member.atParameter p))
  exact (congrArg (fun map => (name S.E square.value).apply (map.apply tick, genericCube d)) (geometricSquare_j side)).trans
    ((congrArg (fun map => map.apply (tick, genericCube d)) (name_jEnd S.E square.value side)).trans
      ((congrArg (fun value => (nameBlock S.E (n := 1) (d := d) value).apply (tick, genericCube d)) signed).trans
        (constant_clock S (S.point.apply p) tick)))

/-- All four actual face values of the named proof agree with the
    boundary attached to the two complete checker-selected horns. -/
theorem agrees :
    (tensor (faceMap globular.{u}) (Map.identityMap (parameter S))).thenMap (horns S) =
      (tensor boundaryInclusion.{u} (Map.identityMap (parameter S))).thenMap (onCell S member) := by
  apply Map.equal_of_apply_eq
  rintro d ⟨⟨⟨j, k⟩, sign⟩, p⟩
  rcases sign with wall | cap
  · obtain ⟨side, seen⟩ := (clockGuard_iff.{u} j.down).mp wall
    have exactSide : (⟨(j, k), .inl wall⟩ : Boundary.{u}.At d) = (edgeJ side).apply k :=
      Subtype.ext (Prod.ext (congrArg ULift.up seen) rfl)
    exact (congrArg (fun val => (horns S).apply ((faceMap globular.{u}).apply val, p)) exactSide).trans
      ((horn_fixed S side k p).trans
        ((cell_j S member side k p).symm.trans
          (congrArg (fun val => (onCell S member).apply (val.val, p)) exactSide.symm)))
  · obtain ⟨side, seen⟩ := (clockGuard_iff.{u} k.down).mp cap
    have exactSide : (⟨(j, k), .inr cap⟩ : Boundary.{u}.At d) = (edgeK side).apply j :=
      Subtype.ext (Prod.ext rfl (congrArg ULift.up seen))
    exact (congrArg (fun val => (horns S).apply ((faceMap globular.{u}).apply val, p)) exactSide).trans
      ((horn_next S side j p).trans
        ((cell_k S member side j p).symm.trans
          (congrArg (fun val => (onCell S member).apply (val.val, p)) exactSide.symm)))

theorem cell_over :
    (onCell S member).thenMap S.projection = snd ClockSquare.{u} (parameter S) := by
  apply Map.equal_of_apply_eq
  rintro d ⟨tick, p⟩
  let square := squareAt S member p
  have base := square.atBase.trans
    (congrArg (fun index => (parameter S).restrict index (SquareAxes.dropBoth d)) (member.atParameter p))
  exact (congrArg (fun map => map.apply (geometricSquare.forward.apply tick, genericCube d))
    (name_projects S.E S.projection square.value p base)).trans (nameMap_generic p)

/-- The named fifth proof and the selected horns form an actual model
    of the original globular attaching shape at this rechecked site. -/
def record : FamilyMap (snd Globular.{u} (parameter S)) S.projection (Map.identityMap _) where
  value := descendProduct boundaryInclusion.{u} (faceMap globular.{u}) (parameter S) (horns S) (onCell S member) (agrees S member)
  over := by
    have exactProjection : (descendProduct boundaryInclusion.{u} (faceMap globular.{u}) (parameter S)
        (horns S) (onCell S member) (agrees S member)).thenMap S.projection = snd Globular.{u} (parameter S) :=
      product_ext boundaryInclusion.{u} (faceMap globular.{u}) (parameter S) (selected_over S.reader) (cell_over S member)
    intro d point
    exact congrArg (fun map => map.apply point) exactProjection

abbrev seedIn := seed boundaryInclusion.{u} (faceMap globular.{u})
abbrev cellIn := cell boundaryInclusion.{u} (faceMap globular.{u})

theorem record_seed :
    (tensor seedIn (Map.identityMap (parameter S))).thenMap (record S member).value = horns S := rfl

theorem record_cell :
    (tensor cellIn (Map.identityMap (parameter S))).thenMap (record S member).value = onCell S member := rfl

open SignatureNativeVariableBaseAttachmentLifting (transpose transpose_evaluate evaluate_transpose)
open SignatureNativeTorusSquareCubeChart (read read_name name_read read_restrict read_kEnd read_jEnd read_projects
  readBlock readBlock_nameBlock outerParameter clockParameter)

/-- A model of the exact globular attachment, with the checker-selected
    names held on the entire recorded horn source. -/
structure Recorded where
  map : FamilyMap (snd Globular.{u} (parameter S)) S.projection (Map.identityMap _)
  selected_seed : (tensor seedIn (Map.identityMap (parameter S))).thenMap map.value = horns S

def present : Recorded S :=
  ⟨record S member, record_seed S member⟩

private abbrev rawCell (x : Recorded S) : Map (Product ClockSquare.{u} (parameter S)) S.E :=
  (tensor cellIn (Map.identityMap (parameter S))).thenMap x.map.value

private theorem raw_agrees (x : Recorded S) :
    (tensor (faceMap globular.{u}) (Map.identityMap (parameter S))).thenMap (horns S) =
      (tensor boundaryInclusion.{u} (Map.identityMap (parameter S))).thenMap (rawCell S x) :=
  (congrArg (tensor (faceMap globular.{u}) (Map.identityMap (parameter S))).thenMap x.selected_seed).symm.trans
    (congrArg (fun map => (tensor map (Map.identityMap (parameter S))).thenMap x.map.value)
      (SignatureNativePrefixCellAttachment.glue boundaryInclusion.{u} (faceMap globular.{u})))

private abbrev rawNames (x : Recorded S) :=
  transpose ((tensor geometricSquare.backward (Map.identityMap _)).thenMap (rawCell S x))

private theorem raw_name_at (x : Recorded S) {d : Nat} (p : (parameter S).At d) :
    ((rawNames S x).apply p).thenMap S.projection = (outerParameter 2 d).thenMap (nameMap p) :=
  Map.equal_of_apply_eq fun pair => x.map.over (cellIn.apply (geometricSquare.backward.apply pair.1), (nameMap p).apply pair.2)

open SignatureNativePointedChoiceFilling (restrict)

theorem named_loop_natural (side : Bool) {d e : Nat} (p : (parameter S).At d) (outer : CubeSub d e)
    (tick : Clock.{u}.At e) :
    (nameBlock S.E (n := 1) (d := d) ((S.loop side).apply p)).apply (tick, Quot.mk _ outer) =
      (nameBlock S.E (n := 1) (d := e) ((S.loop side).apply ((parameter S).restrict p outer))).apply (tick, genericCube e) := by
  have moved := (nameBlock_restrict S.E (n := 1) ((S.loop side).apply p) outer).trans
    (congrArg (nameBlock S.E (n := 1)) ((S.loop side).natural p outer))
  exact (congrArg (fun val => (nameBlock S.E (n := 1) (d := d) ((S.loop side).apply p)).apply (tick, val))
    (nameMap_generic (context := representable d) (Quot.mk CubeEquivalent outer))).symm.trans
      (congrArg (fun map => map.apply (tick, genericCube e)) moved)

private theorem named_point_natural {d e : Nat} (p : (parameter S).At d) (outer : CubeSub d e) (tick : Clock.{u}.At e) :
    (nameBlock S.E (n := 1) (d := d) (S.E.restrict (S.point.apply p) CubeSub.weaken)).apply (tick, Quot.mk _ outer) =
      S.point.apply ((parameter S).restrict p outer) := by
  rcases tick with ⟨tick⟩
  induction tick using Quot.ind with
  | mk tick =>
    exact (nameBlock_mk S.E (n := 1) (d := d) (S.E.restrict (S.point.apply p) CubeSub.weaken) tick outer).trans
      ((S.E.compose (S.point.apply p) CubeSub.weaken _).trans
        ((congrArg (S.E.restrict (S.point.apply p)) (SignatureNativeUniverseCotensors.clocks_join tick outer)).trans
          (S.point.natural p outer)))

private theorem raw_k_name (x : Recorded S) {d : Nat} (p : (parameter S).At d) (side : Bool) :
    (clockParameter d (CubeSub.close side : CubeSub 2 1)).thenMap ((rawNames S x).apply p) =
      nameBlock S.E (n := 1) (d := d) ((S.loop side).apply p) := by
  apply Map.equal_of_apply_eq
  rintro e ⟨tick, outer⟩
  induction outer using Quot.ind with
  | mk outer =>
    let q := (parameter S).restrict p outer
    have carrier : geometricSquare.backward.apply ((liftedCubeMap (CubeSub.close side : CubeSub 2 1)).apply tick) =
        (kFace side).apply tick :=
      (congrArg (fun map => geometricSquare.backward.apply (map.apply tick)) (geometricSquare_k side)).symm.trans
        (geometricSquare.backward_forward ((kFace side).apply tick))
    have moved : ((clockParameter d (CubeSub.close side : CubeSub 2 1)).thenMap ((rawNames S x).apply p)).apply (tick, Quot.mk _ outer) =
        (rawCell S x).apply ((kFace side).apply tick, q) :=
      congrArg (fun value => (rawCell S x).apply (value, q)) carrier
    exact moved.trans ((congrArg (fun map => map.apply ((edgeK side).apply tick, q)) (raw_agrees S x)).symm.trans
      ((horn_next S side tick q).trans (named_loop_natural S side p outer tick).symm))

private theorem raw_j_name (x : Recorded S) {d : Nat} (p : (parameter S).At d) (side : Bool) :
    (clockParameter d (SquareAxes.closeJ 0 side)).thenMap ((rawNames S x).apply p) =
      nameBlock S.E (n := 1) (d := d) (S.E.restrict (S.point.apply p) CubeSub.weaken) := by
  apply Map.equal_of_apply_eq
  rintro e ⟨tick, outer⟩
  induction outer using Quot.ind with
  | mk outer =>
    let q := (parameter S).restrict p outer
    have carrier : geometricSquare.backward.apply ((liftedCubeMap (SquareAxes.closeJ 0 side)).apply tick) =
        (jFace side).apply tick :=
      (congrArg (fun map => geometricSquare.backward.apply (map.apply tick)) (geometricSquare_j side)).symm.trans
        (geometricSquare.backward_forward ((jFace side).apply tick))
    have moved : ((clockParameter d (SquareAxes.closeJ 0 side)).thenMap ((rawNames S x).apply p)).apply (tick, Quot.mk _ outer) =
        (rawCell S x).apply ((jFace side).apply tick, q) :=
      congrArg (fun value => (rawCell S x).apply (value, q)) carrier
    exact moved.trans ((congrArg (fun map => map.apply ((edgeJ side).apply tick, q)) (raw_agrees S x)).symm.trans
      ((horn_fixed S side tick q).trans (named_point_natural S p outer tick).symm))

def readSquare (x : Recorded S) {d : Nat} (p : (parameter S).At d) : S.square p where
  value := read S.E ((rawNames S x).apply p)
  atBase := read_projects S.E S.projection ((rawNames S x).apply p) p (raw_name_at S x p)
  lower := (read_kEnd S.E ((rawNames S x).apply p) false).symm.trans
    ((congrArg (readBlock S.E (n := 1) (d := d)) (raw_k_name S x p false)).trans (readBlock_nameBlock S.E _))
  upper := (read_kEnd S.E ((rawNames S x).apply p) true).symm.trans
    ((congrArg (readBlock S.E (n := 1) (d := d)) (raw_k_name S x p true)).trans (readBlock_nameBlock S.E _))
  side sign := (read_jEnd S.E ((rawNames S x).apply p) sign).symm.trans
    ((congrArg (readBlock S.E (n := 1) (d := d)) (raw_j_name S x p sign)).trans (readBlock_nameBlock S.E _))

theorem read_natural (x : Recorded S) {d e : Nat} (p : (parameter S).At d) (sub : CubeSub d e) :
    S.E.restrict (readSquare S x p).value sub.lift.lift = (readSquare S x ((parameter S).restrict p sub)).value :=
  (read_restrict S.E ((rawNames S x).apply p) sub).symm.trans
    (congrArg (read S.E) ((rawNames S x).natural p sub))

/-- An arbitrary map from the globular shape with both recorded horns
    equal to the checked names reads as a member of the actual fifth code. -/
def readMember (x : Recorded S) : MemberAt S.code.name where
  term := .named {
    apply p := S.named (readSquare S x p)
    natural p sub := S.ext
      ((congrArg (fun val => (parameter S).restrict val sub) (S.named_base (readSquare S x p))).trans
        (S.named_base (readSquare S x ((parameter S).restrict p sub))).symm)
      ((S.value_natural _ sub).symm.trans
        ((congrArg (fun val => S.E.restrict val sub.lift.lift) (S.named_value (readSquare S x p))).trans
          ((read_natural S x p sub).trans (S.named_value (readSquare S x ((parameter S).restrict p sub))).symm))) }
  atParameter p := S.named_base (readSquare S x p)

theorem readMember_value (x : Recorded S) {d : Nat} (p : (parameter S).At d) :
    S.value ((readMember S x).term.name.apply p) = (readSquare S x p).value :=
  S.named_value (readSquare S x p)

private abbrev unname {A E : Context.{u}} (map : Map (Product ClockSquare.{u} A) E) :=
  transpose ((tensor geometricSquare.backward (Map.identityMap A)).thenMap map)

private abbrev nameSurface {A E : Context.{u}}
    (names : Map A (maps SignatureNativeTorusSquareCubeChart.ClockSquare.{u+1} E)) :=
  (tensor geometricSquare.forward (Map.identityMap A)).thenMap (evaluate names)

private theorem unname_name {A E : Context.{u}}
    (names : Map A (maps SignatureNativeTorusSquareCubeChart.ClockSquare.{u+1} E)) :
    unname (nameSurface names) = names := by
  have roundTrip : (tensor geometricSquare.backward (Map.identityMap A)).thenMap
      (tensor geometricSquare.forward (Map.identityMap A)) = Map.identityMap (Product _ A) :=
    Map.equal_of_apply_eq fun probe => Prod.ext (geometricSquare.forward_backward probe.1) rfl
  exact (congrArg (fun move => transpose (move.thenMap (evaluate names))) roundTrip).trans (transpose_evaluate names)

private theorem name_unname {A E : Context.{u}} (map : Map (Product ClockSquare.{u} A) E) :
    nameSurface (unname map) = map := by
  have roundTrip : (tensor geometricSquare.forward (Map.identityMap A)).thenMap
      (tensor geometricSquare.backward (Map.identityMap A)) = Map.identityMap (Product ClockSquare.{u} A) :=
    Map.equal_of_apply_eq fun probe => Prod.ext (geometricSquare.backward_forward probe.1) rfl
  exact (congrArg (tensor geometricSquare.forward (Map.identityMap A)).thenMap
    (evaluate_transpose ((tensor geometricSquare.backward (Map.identityMap A)).thenMap map))).trans
      (congrArg (fun move => move.thenMap map) roundTrip)

theorem read_present : (readMember S (present S member)).term.name = member.term.name := by
  let recorded := present S member
  have obs : rawNames S recorded = squareNames S member :=
    (congrArg unname (record_cell S member)).trans (unname_name (squareNames S member))
  apply Map.equal_of_apply_eq
  intro d p
  apply S.ext
  · exact (S.named_base (readSquare S recorded p)).trans (member.atParameter p).symm
  · exact (readMember_value S recorded p).trans
      ((congrArg (fun (map : Map (parameter S) (maps _ S.E)) => read S.E (map.apply p)) obs).trans (read_name S.E (squareAt S member p).value))

theorem present_read (x : Recorded S) : (present S (readMember S x)).map.value = x.map.value := by
  have obs : squareNames S (readMember S x) = rawNames S x := by
    apply Map.equal_of_apply_eq
    intro d p
    exact (congrArg (name S.E) (readMember_value S x p)).trans (name_read S.E ((rawNames S x).apply p))
  apply product_ext boundaryInclusion.{u} (faceMap globular.{u}) (parameter S)
  · exact (record_seed S (readMember S x)).trans x.selected_seed.symm
  · exact (record_cell S (readMember S x)).trans ((congrArg nameSurface obs).trans (name_unname (rawCell S x)))

private theorem unname_move {A E F : Context.{u}} (map : Map (Product ClockSquare.{u} A) E) (move : Map E F) :
    unname (map.thenMap move) = (unname map).thenMap
      (SignatureNativePointedChoiceFilling.postcompose SignatureNativeTorusSquareCubeChart.ClockSquare.{u+1} move) := rfl

private theorem unname_base {A D E : Context.{u}} (map : Map (Product ClockSquare.{u} D) E) (change : Map A D) :
    unname ((tensor (Map.identityMap ClockSquare.{u}) change).thenMap map) = change.thenMap (unname map) := by
  apply Map.equal_of_apply_eq
  intro d p
  apply Map.equal_of_apply_eq
  intro e probe
  exact congrArg (fun value => map.apply (geometricSquare.backward.apply probe.1, value))
    (congrArg (fun name => name.apply probe.2) (nameMap_natural change p))

private theorem name_move {E F : Context.{u}} (move : Map E F) {d : Nat} (value : E.At ((d+1)+1)) :
    (name E value).thenMap move = name F (move.apply value) :=
  congrArg (SignatureNativeTorusSquareCubeChart.fuseMap 2 d).thenMap (nameMap_natural move value)

/-- Preserve the actual whole square exactly when postcomposition
    preserves the name on the entire new globular attachment cell. -/
theorem preserve_cell_iff {T : CheckedBoundary.{u}} (next : MemberAt T.code.name)
    (change : Map (parameter S) (parameter T)) (move : Map S.E T.E) :
    (onCell S member).thenMap move = (tensor (Map.identityMap ClockSquare.{u}) change).thenMap (onCell T next) ↔
    ∀ {d} (probe : (parameter S).At d),
      move.apply (S.value (member.term.name.apply probe)) = T.value (next.term.name.apply (change.apply probe)) := by
  let post := SignatureNativePointedChoiceFilling.postcompose SignatureNativeTorusSquareCubeChart.ClockSquare.{u+1} move
  have left : unname ((onCell S member).thenMap move) = (squareNames S member).thenMap post :=
    (unname_move (onCell S member) move).trans (congrArg (fun map => map.thenMap post) (unname_name (squareNames S member)))
  have right : unname ((tensor (Map.identityMap ClockSquare.{u}) change).thenMap (onCell T next)) =
      change.thenMap (squareNames T next) :=
    (unname_base (onCell T next) change).trans (congrArg change.thenMap (unname_name (squareNames T next)))
  constructor
  · intro same d probe
    have value := congrArg (fun map => map.apply probe) (left.symm.trans ((congrArg unname same).trans right))
    exact (read_name T.E _).symm.trans
      ((congrArg (read T.E) ((name_move move (S.value (member.term.name.apply probe))).symm.trans value)).trans
        (read_name T.E _))
  · intro same
    have value : (squareNames S member).thenMap post = change.thenMap (squareNames T next) := by
      apply Map.equal_of_apply_eq
      intro d p
      exact (name_move move (S.value (member.term.name.apply p))).trans (congrArg (name T.E) (same p))
    exact (name_unname ((onCell S member).thenMap move)).symm.trans
      ((congrArg nameSurface (left.trans (value.trans right.symm))).trans
        (name_unname ((tensor (Map.identityMap ClockSquare.{u}) change).thenMap (onCell T next))))

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusRecordedGuard

import CubicalSignatureNativeSignedPathFunctor
import CubicalSignatureNativeGuardedCellModelsPullbacks

namespace NatCubical.Glue.Sections.SignatureNativeSignedMappingPathPullback

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeCodeLinePullbacks (Cylinder)
open SignatureNativeFixedCodeLineTransport (Line Move category)
open SignatureNativeUniverseRoofs (Model Arrow Marked)
open SignatureNativeUniverseMappingPaths
  (literal triples pack unpack pack_unpack unpack_pack graph first last trajectory_last)
open SignatureNativeSignedPathFunctor (identity pathLine lower upper upper_marked)
open SignatureNativeSignedMappingPathFactor
  (middle left right signed read read_signed read_injective nameMove nameMove_reads nameCube read_nameCube read_first read_last)
open SignatureNativeSignedRestriction (AtSigns lineLift signedNamed)
open SignatureNativePrefixCodeLineKanRealignment (signFace)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open OperationalHypercovers (Pullback)

universe u

noncomputable section

variable {A : Context.{u}} {ends : Bool → Model A} {X Y : Line ends} (f : Move ends X Y)

private abbrev yId := (identity Y).whole
private abbrev lowMap := (lower Y).whole.value
private abbrev leftMap := (left f).whole.value

private theorem literal_graph_line {S T : Model (Cylinder A)} (move : Arrow S T) {d : Nat}
    (point : S.family.total.At d) :
    ((pack move).apply ((graph move).value.apply point)).val.2 = T.family.total.restrict (move.value.apply point) CubeSub.weaken := by
  change ((SmallDisplayedPaths.Member.decode (family := T) (line := SignatureNativeUniverseMappingPaths.line move) _).encode).value = _
  exact congrArg PathLine.Member.value (SmallDisplayedPaths.Member.encode_decode _)

private theorem pack_signed {d : Nat} (side : Bool) (point : (ends side).family.total.At d) :
    ((pack f.whole).apply ((signed f side).value.apply point)).val =
      ((X.include side).value.apply point, Y.whole.family.total.restrict ((Y.include side).value.apply point) CubeSub.weaken) :=
  Prod.ext (SignatureNativeSignedMappingPathFactor.first_signed f side point)
    ((literal_graph_line f.whole ((X.include side).value.apply point)).trans
      (congrArg (fun value => Y.whole.family.total.restrict value CubeSub.weaken)
        (congrArg (fun map => map.apply point) (f.signed side))))

private def intoPath : Map (literal f.whole) (literal (yId (Y := Y))) where
  apply point := ⟨(f.whole.value.apply point.val.1, point.val.2),
    Subtype.ext (Prod.ext (congrArg (fun base => base.val.1) point.property)
      ((congrArg (fun base => base.val.2) point.property).trans
        (congrArg ((Cylinder A).restrict · CubeSub.weaken) (f.whole.over point.val.1)).symm))⟩
  natural point sub := Subtype.ext (Prod.ext (f.whole.value.natural point.val.1 sub) rfl)

private theorem intoPath_signed (side : Bool) {d : Nat} (point : (ends side).family.total.At d) :
    (intoPath f).apply ((pack f.whole).apply ((signed f side).value.apply point)) =
      (pack (yId (Y := Y))).apply ((signed (identity Y) side).value.apply point) := by
  apply Subtype.ext
  let line := Y.whole.family.total.restrict ((Y.include side).value.apply point) CubeSub.weaken
  have firstEq : ((intoPath f).apply ((pack f.whole).apply ((signed f side).value.apply point))).val =
      (f.whole.value.apply ((X.include side).value.apply point), line) :=
    congrArg (fun pair => (f.whole.value.apply pair.1, pair.2)) (pack_signed f side point)
  have secondEq : (f.whole.value.apply ((X.include side).value.apply point), line) =
      ((Y.include side).value.apply point, line) :=
    Prod.ext (congrArg (fun map => map.apply point) (f.signed side)) rfl
  exact firstEq.trans (secondEq.trans (pack_signed (identity Y) side point).symm)

private def ambientRight : Arrow (middle f).whole (triples (yId (Y := Y))) where
  value := (read f).value.thenMap ((pack f.whole).thenMap ((intoPath f).thenMap (unpack (yId (Y := Y)))))
  over point :=
    (congrArg (fun p => p.val.1.1) (pack_unpack (yId (Y := Y)) ((intoPath f).apply ((pack f.whole).apply ((read f).value.apply point))))).trans
      ((f.whole.over ((first f.whole).value.apply ((read f).value.apply point))).trans ((read f).over point))

private theorem ambientRight_signed (side : Bool) {d : Nat} (point : (ends side).family.total.At d) :
    (ambientRight f).value.apply (((middle f).include side).value.apply point) =
      (signed (identity Y) side).value.apply point :=
  (congrArg (fun value => (unpack (yId (Y := Y))).apply ((intoPath f).apply ((pack f.whole).apply value)))
    (read_signed f side point)).trans
    ((congrArg (unpack (yId (Y := Y))).apply (intoPath_signed f side point)).trans (unpack_pack (yId (Y := Y)) _))

/-- Read the actual target path, preserving the chosen signed
endpoints. Its lower endpoint is the image under the original arrow. -/
def toPath : Move ends (middle f) (pathLine Y) :=
  nameMove (identity Y) (ambientRight f) (ambientRight_signed f)

private theorem toPath_packed {d : Nat} (point : (middle f).whole.family.total.At d) :
    (pack (yId (Y := Y))).apply ((read (identity Y)).value.apply ((toPath f).whole.value.apply point)) =
      (intoPath f).apply ((pack f.whole).apply ((read f).value.apply point)) :=
  (congrArg (fun arrow => (pack (yId (Y := Y))).apply (arrow.value.apply point))
    (nameMove_reads (identity Y) (ambientRight f) (ambientRight_signed f))).trans (pack_unpack (yId (Y := Y)) _)

/-- Naming the path factor as a path on its target retains the
entire original trajectory cube. -/
theorem toPath_trajectory {d : Nat} (point : (middle f).whole.family.total.At d) :
    ((pack (identity Y).whole).apply ((read (identity Y)).value.apply ((toPath f).whole.value.apply point))).val.2 =
      ((pack f.whole).apply ((read f).value.apply point)).val.2 :=
  congrArg (fun data => data.val.2) (toPath_packed f point)

theorem square : (category ends).thenDo (left f) f = (category ends).thenDo (toPath f) (lower Y) := by
  apply Move.ext ends
  apply FamilyMap.equal_of_value_eq
  intro d point
  exact (congrArg (fun entry => entry.val.1) (toPath_packed f point)).symm

/-- The upper projection of the original mapping-path factor is the
upper endpoint of exactly the same whole target path. -/
theorem upper_reads : (category ends).thenDo (toPath f) (upper Y) = right f := by
  apply Move.ext ends
  apply FamilyMap.equal_of_value_eq
  intro d point
  let old := (read f).value.apply point
  let next := (read (identity Y)).value.apply ((toPath f).whole.value.apply point)
  have oldUpper := congrArg (fun arrow => arrow.value.apply old) (trajectory_last f.whole)
  have nextUpper := congrArg (fun arrow => arrow.value.apply next) (trajectory_last (yId (Y := Y)))
  change Y.whole.family.total.restrict ((pack f.whole).apply old).val.2 (CubeSub.close true) = _ at oldUpper
  change Y.whole.family.total.restrict ((pack (yId (Y := Y))).apply next).val.2 (CubeSub.close true) = _ at nextUpper
  exact nextUpper.symm.trans
    ((congrArg (fun entry : (literal (yId (Y := Y))).At d => Y.whole.family.total.restrict entry.val.2 (CubeSub.close true))
      (toPath_packed f point)).trans oldUpper)

private abbrev Wanted := (lowMap (Y := Y)).pullback f.whole.value

private theorem pairBase {d : Nat} (point : (Wanted f).At d) : point.val.2.1 = point.val.1.1 :=
  ((lower Y).whole.over point.val.2).symm.trans
    ((congrArg Sigma.fst point.property).trans (f.whole.over point.val.1))

private def fromPullback : Map (Wanted f) (literal f.whole) where
  apply point :=
    let path := (pack (yId (Y := Y))).apply ((read (identity Y)).value.apply point.val.2)
    ⟨(point.val.1, path.val.2),
      Subtype.ext (Prod.ext
        ((congrArg (fun entry => entry.val.1) path.property).trans point.property)
        ((congrArg (fun entry => entry.val.2) path.property).trans
          (congrArg ((Cylinder A).restrict · CubeSub.weaken) (pairBase f point))))⟩
  natural point sub := Subtype.ext (Prod.ext rfl
    (congrArg (fun path => path.val.2) (((read (identity Y)).value.thenMap (pack (yId (Y := Y)))).natural point.val.2 sub)))

private abbrev ambientBack := (fromPullback f).thenMap (unpack f.whole)

private def signedPair (side : Bool) {d : Nat} (point : (ends side).family.total.At d) :
    (Wanted f).At d :=
  ⟨((X.include side).value.apply point, ((pathLine Y).include side).value.apply point),
    (congrArg (fun map => map.apply point) ((lower Y).signed side)).trans
      (congrArg (fun map => map.apply point) (f.signed side)).symm⟩

private theorem ambientBack_signed (side : Bool) {d : Nat} (point : (ends side).family.total.At d) :
    (ambientBack f).apply (signedPair f side point) = (signed f side).value.apply point := by
  have whole : (pack (yId (Y := Y))).apply ((read (identity Y)).value.apply (((pathLine Y).include side).value.apply point)) =
      (pack (yId (Y := Y))).apply ((signed (identity Y) side).value.apply point) :=
    congrArg (pack (yId (Y := Y))).apply (read_signed (identity Y) side point)
  have same : (fromPullback f).apply (signedPair f side point) = (pack f.whole).apply ((signed f side).value.apply point) := by
    apply Subtype.ext
    have coords : ((fromPullback f).apply (signedPair f side point)).val =
        ((X.include side).value.apply point, Y.whole.family.total.restrict ((Y.include side).value.apply point) CubeSub.weaken) :=
      Prod.ext rfl ((congrArg (fun path => path.val.2) whole).trans
        (congrArg Prod.snd (pack_signed (identity Y) side point)))
    exact coords.trans (pack_signed f side point).symm
  exact (congrArg (unpack f.whole).apply same).trans (unpack_pack f.whole _)

private theorem signed_restriction {d e : Nat} (point : (Wanted f).At d)
    (sub : CubeSub d e) (side : Bool) (active : (signFace A side).Holds ((Cylinder A).restrict point.val.1.1 sub)) :
    ∃ endpoint, (Wanted f).restrict point sub = signedPair f side endpoint := by
  let restricted := (Wanted f).restrict point sub
  let x := restricted.val.1
  let path := restricted.val.2
  have visible : (signFace A side).Holds x.1 := active
  let first := (lineLift X side).lift x.1.1 x (signedNamed x.1 side visible).symm
  have firstReads : (X.include side).value.apply first = x := (lineLift X side).lift_value _ _ _
  have pathVisible : (signFace A side).Holds path.1 := (pairBase f restricted).symm ▸ visible
  let next := (lineLift (pathLine Y) side).lift path.1.1 path (signedNamed path.1 side pathVisible).symm
  have nextReads : ((pathLine Y).include side).value.apply next = path := (lineLift (pathLine Y) side).lift_value _ _ _
  have same : first = next := Y.include_injective side
    ((congrArg (fun map => map.apply first) (f.signed side)).symm.trans
      ((congrArg f.whole.value.apply firstReads).trans (restricted.property.symm.trans
        ((congrArg (lowMap (Y := Y)).apply nextReads.symm).trans (congrArg (fun map => map.apply next) ((lower Y).signed side))))))
  exact ⟨first, Subtype.ext (Prod.ext firstReads.symm (nextReads.symm.trans
    (congrArg ((pathLine Y).include side).value.apply same.symm)))⟩

private theorem ambientBack_atSigns {d : Nat} (point : (Wanted f).At d) :
    AtSigns (signed f) ((ambientBack f).apply point) := by
  intro e sub side active
  have visible : (signFace A side).Holds ((Cylinder A).restrict point.val.1.1 sub) := active
  obtain ⟨endpoint, shared⟩ := signed_restriction f point sub side visible
  exact ⟨endpoint, (ambientBack_signed f side endpoint).symm.trans
    ((congrArg (ambientBack f).apply shared.symm).trans ((ambientBack f).natural point sub).symm)⟩

private def decode : Map (Wanted f) (middle f).whole.family.total where
  apply point := nameCube f ((ambientBack f).apply point) (ambientBack_atSigns f point)
  natural point sub := read_injective f
    (((read f).value.natural _ sub).symm.trans ((congrArg (fun value => (triples f.whole).family.total.restrict value sub)
      (read_nameCube f _ (ambientBack_atSigns f point))).trans (((ambientBack f).natural point sub).trans
        (read_nameCube f _ (ambientBack_atSigns f ((Wanted f).restrict point sub))).symm)))

private theorem decode_reads {d : Nat} (point : (Wanted f).At d) :
    (pack f.whole).apply ((read f).value.apply ((decode f).apply point)) = (fromPullback f).apply point :=
  (congrArg (pack f.whole).apply (read_nameCube f _ (ambientBack_atSigns f point))).trans (pack_unpack f.whole _)

private theorem decode_left {d : Nat} (point : (Wanted f).At d) :
    (leftMap f).apply ((decode f).apply point) = point.val.1 :=
  congrArg (fun entry => entry.val.1) (decode_reads f point)

private theorem decode_right {d : Nat} (point : (Wanted f).At d) :
    (toPath f).whole.value.apply ((decode f).apply point) = point.val.2 := by
  apply read_injective (identity Y)
  let source := (read (identity Y)).value.apply ((toPath f).whole.value.apply ((decode f).apply point))
  let target := (read (identity Y)).value.apply point.val.2
  have packed : (pack (yId (Y := Y))).apply source = (pack (yId (Y := Y))).apply target :=
    (toPath_packed f ((decode f).apply point)).trans
      ((congrArg (intoPath f).apply (decode_reads f point)).trans
        (Subtype.ext (Prod.ext point.property.symm rfl)))
  exact (unpack_pack (yId (Y := Y)) source).symm.trans
    ((congrArg (unpack (yId (Y := Y))).apply packed).trans (unpack_pack (yId (Y := Y)) target))

/-- The actual fixed-signed mapping-path factor is the strict
presheaf pullback of the actual signed lower endpoint along f. -/
def totalPullback : TotalPullback f.whole.value (lowMap (Y := Y)) (leftMap f) (toPath f).whole.value where
  square := congrArg (fun move => move.whole.value) (square f)
  unpack := decode f
  unpack_left := Map.equal_of_apply_eq (decode_left f)
  unpack_right := Map.equal_of_apply_eq (decode_right f)
  unpack_pair point := by
    apply read_injective f
    let pair := (TotalPullback.pair (leftMap f) (toPath f).whole.value
      (congrArg (fun move => move.whole.value) (square f))).apply point
    let source := (read f).value.apply ((decode f).apply pair)
    let target := (read f).value.apply point
    have packed : (pack f.whole).apply source = (pack f.whole).apply target :=
      (decode_reads f pair).trans (Subtype.ext (Prod.ext rfl (congrArg (fun entry => entry.val.2) (toPath_packed f point))))
    exact (unpack_pack f.whole source).symm.trans ((congrArg (unpack f.whole).apply packed).trans (unpack_pack f.whole target))

section Cone

variable {Z : Line ends} (p : Move ends Z X) (q : Move ends Z (pathLine Y))
  (agrees : (category ends).thenDo p f = (category ends).thenDo q (lower Y))

private abbrev agreement := congrArg (fun move => move.whole.value) agrees

private abbrev liftTotal := (totalPullback f).lift p.whole.value q.whole.value (agreement f p q agrees)

private theorem lift_left_total :
    (liftTotal f p q agrees).thenMap (leftMap f) = p.whole.value :=
  (totalPullback f).lift_left p.whole.value q.whole.value (agreement f p q agrees)

private theorem lift_right_total :
    (liftTotal f p q agrees).thenMap (toPath f).whole.value = q.whole.value :=
  (totalPullback f).lift_right p.whole.value q.whole.value (agreement f p q agrees)

private def lift : Move ends Z (middle f) where
  whole := ⟨liftTotal f p q agrees, fun point =>
    ((left f).whole.over ((liftTotal f p q agrees).apply point)).symm.trans
      ((congrArg (fun m => X.whole.family.projection.apply (m.apply point)) (lift_left_total f p q agrees)).trans
        (p.whole.over point))⟩
  signed side := (totalPullback f).hom_ext
    ((congrArg (Z.include side).value.thenMap (lift_left_total f p q agrees)).trans
      ((p.signed side).trans ((left f).signed side).symm))
    ((congrArg (Z.include side).value.thenMap (lift_right_total f p q agrees)).trans
      ((q.signed side).trans ((toPath f).signed side).symm))

end Cone

/-- The presheaf pullback is a pullback of the strict signed lines.
The universal map keeps both prescribed signed inclusions. -/
def pullback : Pullback (D := category ends) f (lower Y) where
  apex := middle f
  left := left f
  right := toPath f
  square := square f
  lift := lift f
  lift_left p q agrees := Move.ext ends (FamilyMap.equal_of_value_eq fun point =>
    congrArg (fun map => map.apply point) (lift_left_total f p q agrees))
  lift_right p q agrees := Move.ext ends (FamilyMap.equal_of_value_eq fun point =>
    congrArg (fun map => map.apply point) (lift_right_total f p q agrees))
  unique p q agrees candidate before after := Move.ext ends (FamilyMap.equal_of_value_eq fun point =>
    congrArg (fun map => map.apply point) ((totalPullback f).lift_unique p.whole.value q.whole.value
      (agreement f p q agrees) candidate.whole.value (congrArg (fun move => move.whole.value) before)
      (congrArg (fun move => move.whole.value) after)))

private def swapTo : Map (Wanted f) (f.whole.value.pullback (lowMap (Y := Y))) where
  apply point := ⟨point.val.swap, point.property.symm⟩
  natural _ _ := Subtype.ext rfl

private def swapBack : Map (f.whole.value.pullback (lowMap (Y := Y))) (Wanted f) where
  apply point := ⟨point.val.swap, point.property.symm⟩
  natural _ _ := Subtype.ext rfl

/-- The outgoing comparison to the target path is marked when the
original arrow is marked, by actual pullback of its uniform fillers. -/
def toPathUniform (chosen : UniformFillers (over := f.whole.value) Cofibrations.original) :
    UniformFillers (over := (toPath f).whole.value) Cofibrations.original :=
  let pb := totalPullback f
  let packed := TotalPullback.pair (leftMap f) (toPath f).whole.value pb.square
  UniformFillers.retract (larger := f.whole.value.pullbackProjection (lowMap (Y := Y))) {
    intoDomain := packed.thenMap (swapTo f)
    backDomain := (swapBack f).thenMap pb.unpack
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare _ := rfl
    backSquare point := decode_right f ((swapBack f).apply point)
    domainCancel := pb.unpack_pair
    baseCancel _ := rfl } (chosen.pullback (lowMap (Y := Y)))

theorem right_marked (marked : Marked f.whole) : Marked (right f).whole := by
  obtain ⟨chosen⟩ := marked
  have both := Marked.thenMap (a := (toPath f).whole) (b := (upper Y).whole) ⟨toPathUniform f chosen⟩ (upper_marked Y)
  exact (congrArg (fun move => Marked move.whole) (upper_reads f)) ▸ both

/-- A chosen uniform filler on the actual ambient last projection
also gives the original right mark directly, fixing both signs. -/
theorem right_marked_of_lastUniform
    (chosen : UniformFillers (over := (last f.whole).value) Cofibrations.original) : Marked (right f).whole :=
  (SignatureNativeSignedMappingPathFactor.markedFactor f chosen).right_marked

end
end NatCubical.Glue.Sections.SignatureNativeSignedMappingPathPullback

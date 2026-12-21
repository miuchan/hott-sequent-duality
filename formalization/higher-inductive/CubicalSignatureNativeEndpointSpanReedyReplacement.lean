import CubicalSignatureNativeFixedCodeLineTransport
import CubicalSignatureNativeRelativeMappingPathContraction

namespace NatCubical.Glue.Sections.SignatureNativeEndpointSpanReedyReplacement

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model Arrow Marked)
open SignatureNativeFixedCodeLineTransport (EndpointSpan SpanMove)
open SignatureNativeUniverseMappingPaths
  (paired leftPoint rightPoint triples first last graph graph_last firstUniform lastKan literal pack unpack pack_unpack unpack_pack)
open SignatureNativeRelativeMappingPathContraction (QuasiInverse)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open CubicalMaps (Iso)

universe u

noncomputable section

variable {A : Context.{u}} {ends : Bool → Model A} (S : EndpointSpan ends)

/-- The simultaneous values of the two signed endpoint maps. -/
abbrev endpointPair (ends : Bool → Model A) : Model A := paired (ends false) (ends true)

private def coordinate (side : Bool) : Map (endpointPair ends).family.total (ends side).family.total :=
  match side with
  | false => leftPoint
  | true => rightPoint

private theorem coordinate_base (side : Bool) {d : Nat} (point : (endpointPair ends).family.total.At d) :
    ((coordinate side).apply point).1 = point.1 := by
  cases side <;> rfl

private def pairPoint {d : Nat} (lower : (ends false).family.total.At d) (upper : (ends true).family.total.At d)
    (same : upper.1 = lower.1) : (endpointPair ends).family.total.At d :=
  ⟨lower.1, ⟨lower.2, cast (congrArg (ends true).family.fibre same) upper.2⟩⟩

private theorem pairPoint_lower {d : Nat} (lower : (ends false).family.total.At d)
    (upper : (ends true).family.total.At d) (same : upper.1 = lower.1) :
    (coordinate false).apply (pairPoint lower upper same) = lower := rfl

private theorem pairPoint_upper {d : Nat} (lower : (ends false).family.total.At d)
    (upper : (ends true).family.total.At d) (same : upper.1 = lower.1) :
    (coordinate true).apply (pairPoint lower upper same) = upper := by
  obtain ⟨upperBase, upperValue⟩ := upper
  obtain ⟨lowerBase, lowerValue⟩ := lower
  change upperBase = lowerBase at same
  cases same
  rfl

def endpointProjection (side : Bool) : Arrow (endpointPair ends) (ends side) :=
  ⟨coordinate side, coordinate_base side⟩

theorem endpointPair_ext {d : Nat} {x y : (endpointPair ends).family.total.At d}
    (lower : (endpointProjection false).value.apply x = (endpointProjection false).value.apply y)
    (upper : (endpointProjection true).value.apply x = (endpointProjection true).value.apply y) : x = y := by
  obtain ⟨p, leftP, rightP⟩ := x
  obtain ⟨q, leftQ, rightQ⟩ := y
  have base := congrArg Sigma.fst lower
  change p = q at base
  subst q
  change (⟨p, leftP⟩ : (ends false).family.total.At d) = ⟨p, leftQ⟩ at lower
  change (⟨p, rightP⟩ : (ends true).family.total.At d) = ⟨p, rightQ⟩ at upper
  have left := eq_of_heq (Sigma.mk.inj lower).2
  have right := eq_of_heq (Sigma.mk.inj upper).2
  cases left
  cases right
  rfl

private def jointPoint {d : Nat} (point : S.apex.family.total.At d) : (endpointPair ends).family.total.At d :=
  pairPoint ((S.leg false).value.apply point) ((S.leg true).value.apply point)
    (((S.leg true).over point).trans ((S.leg false).over point).symm)

private theorem jointPoint_coordinate (side : Bool) {d : Nat} (point : S.apex.family.total.At d) :
    (coordinate side).apply (jointPoint S point) = (S.leg side).value.apply point := by
  cases side
  · rfl
  · exact pairPoint_upper _ _ (((S.leg true).over point).trans ((S.leg false).over point).symm)

/-- Keep both endpoint maps, on a single actual displayed product. -/
def joint : Arrow S.apex (endpointPair ends) where
  value := ⟨jointPoint S, fun point sub => by
    apply endpointPair_ext
    · exact ((coordinate false).natural (jointPoint S point) sub).trans
        ((congrArg ((ends false).family.total.restrict · sub) (jointPoint_coordinate S false point)).trans
          (((S.leg false).value.natural point sub).trans (jointPoint_coordinate S false _).symm))
    · exact ((coordinate true).natural (jointPoint S point) sub).trans
        ((congrArg ((ends true).family.total.restrict · sub) (jointPoint_coordinate S true point)).trans
          (((S.leg true).value.natural point sub).trans (jointPoint_coordinate S true _).symm))⟩
  over := (S.leg false).over

theorem joint_coordinate (side : Bool) : (joint S).thenFamily (endpointProjection side) = S.leg side :=
  FamilyMap.equal_of_value_eq (jointPoint_coordinate S side)

theorem joint_ext {source : Model A} {first next : Arrow source (endpointPair ends)}
    (lower : first.thenFamily (endpointProjection false) = next.thenFamily (endpointProjection false))
    (upper : first.thenFamily (endpointProjection true) = next.thenFamily (endpointProjection true)) :
    first = next :=
  FamilyMap.equal_of_value_eq fun point =>
    endpointPair_ext (congrArg (fun arrow => arrow.value.apply point) lower)
      (congrArg (fun arrow => arrow.value.apply point) upper)

private theorem literal_base {target : Model A} {f : Arrow S.apex target} {d : Nat} (point : (literal f).At d) :
    point.val.2.1 = A.restrict point.val.1.1 CubeSub.weaken :=
  congrArg (fun value => value.val.2) point.property

private theorem literal_lower {target : Model A} {f : Arrow S.apex target} {d : Nat} (point : (literal f).At d) :
    target.family.total.restrict point.val.2 (CubeSub.close false) = f.value.apply point.val.1 :=
  congrArg (fun value => value.val.1) point.property

private def splitLiteral (side : Bool) : Map (literal (joint S)) (literal (S.leg side)) where
  apply point := ⟨(point.val.1, (coordinate side).apply point.val.2),
    Subtype.ext (Prod.ext
      (((coordinate side).natural point.val.2 (CubeSub.close false)).trans
        ((congrArg (coordinate side).apply (literal_lower S point)).trans
          (congrArg (fun map => map.value.apply point.val.1) (joint_coordinate S side))))
      ((coordinate_base side point.val.2).trans (literal_base S point)))⟩
  natural point sub := Subtype.ext (Prod.ext rfl ((coordinate side).natural point.val.2 sub.lift))

/-- Read either coordinate of the actual paired target path. -/
def split (side : Bool) : Arrow (triples (joint S)) (triples (S.leg side)) :=
  ⟨(pack (joint S)).thenMap ((splitLiteral S side).thenMap (unpack (S.leg side))), fun _ => rfl⟩

private theorem split_first (side : Bool) :
    (split S side).thenFamily (first (S.leg side)) = first (joint S) :=
  FamilyMap.equal_of_value_eq fun _ => rfl

private theorem pack_split (side : Bool) {d : Nat} (point : (triples (joint S)).family.total.At d) :
    (pack (S.leg side)).apply ((split S side).value.apply point) =
      (splitLiteral S side).apply ((pack (joint S)).apply point) :=
  pack_unpack (S.leg side) _

private theorem last_reads {B : Context.{u}} {source target : Model B} (map : Arrow source target)
    {d : Nat} (point : (triples map).family.total.At d) :
    target.family.total.restrict ((pack map).apply point).val.2 (CubeSub.close true) = (last map).value.apply point :=
  congrArg (fun arrow => arrow.value.apply point)
    (SignatureNativeUniverseMappingPaths.trajectory_last map)

theorem split_last (side : Bool) :
    (split S side).thenFamily (last (S.leg side)) = (last (joint S)).thenFamily (endpointProjection side) := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  exact (last_reads (S.leg side) _).symm.trans
    ((congrArg (fun value : (literal (S.leg side)).At d =>
      (ends side).family.total.restrict value.val.2 (CubeSub.close true)) (pack_split S side point)).trans
      (((coordinate side).natural ((pack (joint S)).apply point).val.2 (CubeSub.close true)).trans
        (congrArg (coordinate side).apply (last_reads (joint S) point))))

section Join

private theorem joined_base {d : Nat} (lower : (literal (S.leg false)).At d) (upper : (literal (S.leg true)).At d)
    (agrees : lower.val.1 = upper.val.1) : upper.val.2.1 = lower.val.2.1 :=
  (literal_base S upper).trans
    ((congrArg (fun value : S.apex.family.total.At d => A.restrict value.1 CubeSub.weaken) agrees).symm.trans
      (literal_base S lower).symm)

private def joinedLiteral {d : Nat} (lower : (literal (S.leg false)).At d) (upper : (literal (S.leg true)).At d)
    (agrees : lower.val.1 = upper.val.1) : (literal (joint S)).At d :=
  let same := joined_base S lower upper agrees
  let combined := pairPoint lower.val.2 upper.val.2 same
  ⟨(lower.val.1, combined),
    Subtype.ext (Prod.ext (by
      change (endpointPair ends).family.total.restrict combined (CubeSub.close false) = (joint S).value.apply lower.val.1
      apply endpointPair_ext
      · exact ((coordinate false).natural combined (CubeSub.close false)).trans
          ((congrArg ((ends false).family.total.restrict · (CubeSub.close false)) (pairPoint_lower _ _ same)).trans
            ((literal_lower S lower).trans
              (jointPoint_coordinate S false lower.val.1).symm))
      · exact ((coordinate true).natural combined (CubeSub.close false)).trans
          ((congrArg ((ends true).family.total.restrict · (CubeSub.close false)) (pairPoint_upper _ _ same)).trans
            ((literal_lower S upper).trans
              ((congrArg (S.leg true).value.apply agrees.symm).trans
                (jointPoint_coordinate S true lower.val.1).symm)))) (literal_base S lower))⟩

private theorem joined_lower {d : Nat} (lower : (literal (S.leg false)).At d) (upper : (literal (S.leg true)).At d)
    (agrees : lower.val.1 = upper.val.1) :
    (splitLiteral S false).apply (joinedLiteral S lower upper agrees) = lower :=
  Subtype.ext rfl

private theorem joined_upper {d : Nat} (lower : (literal (S.leg false)).At d) (upper : (literal (S.leg true)).At d)
    (agrees : lower.val.1 = upper.val.1) :
    (splitLiteral S true).apply (joinedLiteral S lower upper agrees) = upper :=
  Subtype.ext (Prod.ext agrees (pairPoint_upper _ _ (joined_base S lower upper agrees)))

private theorem literal_ext {d : Nat} {x y : (literal (joint S)).At d}
    (lower : (splitLiteral S false).apply x = (splitLiteral S false).apply y)
    (upper : (splitLiteral S true).apply x = (splitLiteral S true).apply y) : x = y :=
  Subtype.ext (Prod.ext (congrArg (fun member => member.val.1) lower)
    (endpointPair_ext (congrArg (fun member => member.val.2) lower) (congrArg (fun member => member.val.2) upper)))

private abbrev PathPair (side : Bool) :=
  (first (S.leg (!side))).value.pullback (first (S.leg side)).value

private def readPair (side : Bool) : Map (triples (joint S)).family.total (PathPair S side) where
  apply point := ⟨((split S side).value.apply point, (split S (!side)).value.apply point),
    (congrArg (fun map => map.value.apply point) (split_first S (!side))).trans
      (congrArg (fun map => map.value.apply point) (split_first S side)).symm⟩
  natural point sub := Subtype.ext (Prod.ext ((split S side).value.natural point sub)
    ((split S (!side)).value.natural point sub))

private def joined (side : Bool) {d : Nat} (point : (PathPair S side).At d) : (literal (joint S)).At d :=
  match side with
  | false => joinedLiteral S ((pack (S.leg false)).apply point.val.1) ((pack (S.leg true)).apply point.val.2) point.property.symm
  | true => joinedLiteral S ((pack (S.leg false)).apply point.val.2) ((pack (S.leg true)).apply point.val.1) point.property

private theorem joined_read (side : Bool) {d : Nat} (point : (PathPair S side).At d) :
    (splitLiteral S side).apply (joined S side point) = (pack (S.leg side)).apply point.val.1 := by
  cases side
  · exact joined_lower S _ _ point.property.symm
  · exact joined_upper S _ _ point.property

private theorem joined_other (side : Bool) {d : Nat} (point : (PathPair S side).At d) :
    (splitLiteral S (!side)).apply (joined S side point) = (pack (S.leg (!side))).apply point.val.2 := by
  cases side
  · exact joined_upper S _ _ point.property.symm
  · exact joined_lower S _ _ point.property

private theorem joined_natural (side : Bool) {d e : Nat} (point : (PathPair S side).At d) (sub : CubeSub d e) :
    (literal (joint S)).restrict (joined S side point) sub = joined S side ((PathPair S side).restrict point sub) := by
  cases side <;> apply literal_ext S
  · exact ((splitLiteral S false).natural _ sub).trans
      ((congrArg ((literal (S.leg false)).restrict · sub) (joined_read S false point)).trans
        (((pack (S.leg false)).natural _ sub).trans (joined_read S false ((PathPair S false).restrict point sub)).symm))
  · exact ((splitLiteral S true).natural _ sub).trans
      ((congrArg ((literal (S.leg true)).restrict · sub) (joined_other S false point)).trans
        (((pack (S.leg true)).natural _ sub).trans (joined_other S false ((PathPair S false).restrict point sub)).symm))
  · exact ((splitLiteral S false).natural _ sub).trans
      ((congrArg ((literal (S.leg false)).restrict · sub) (joined_other S true point)).trans
        (((pack (S.leg false)).natural _ sub).trans (joined_other S true ((PathPair S true).restrict point sub)).symm))
  · exact ((splitLiteral S true).natural _ sub).trans
      ((congrArg ((literal (S.leg true)).restrict · sub) (joined_read S true point)).trans
        (((pack (S.leg true)).natural _ sub).trans (joined_read S true ((PathPair S true).restrict point sub)).symm))

private def namePair (side : Bool) : Map (PathPair S side) (triples (joint S)).family.total :=
  (⟨joined S side, joined_natural S side⟩ : Map (PathPair S side) (literal (joint S))).thenMap (unpack (joint S))

private theorem namePair_split (side tag : Bool) {d : Nat} (point : (PathPair S side).At d) :
    (split S tag).value.apply ((namePair S side).apply point) =
      (unpack (S.leg tag)).apply ((splitLiteral S tag).apply (joined S side point)) :=
  congrArg (fun literalPath => (unpack (S.leg tag)).apply ((splitLiteral S tag).apply literalPath))
    (pack_unpack (joint S) (joined S side point))

private theorem namePair_read (side : Bool) {d : Nat} (point : (PathPair S side).At d) :
    (split S side).value.apply ((namePair S side).apply point) = point.val.1 :=
  (namePair_split S side side point).trans
    ((congrArg (unpack (S.leg side)).apply (joined_read S side point)).trans (unpack_pack _ _))

private theorem namePair_other (side : Bool) {d : Nat} (point : (PathPair S side).At d) :
    (split S (!side)).value.apply ((namePair S side).apply point) = point.val.2 :=
  (namePair_split S side (!side) point).trans
    ((congrArg (unpack (S.leg (!side))).apply (joined_other S side point)).trans (unpack_pack _ _))

/-- Paths in the displayed product have exactly the two original
    coordinate paths with a common source. -/
def coordinatePaths (side : Bool) : Iso (triples (joint S)).family.total (PathPair S side) where
  forward := readPair S side
  backward := namePair S side
  forward_backward point := Subtype.ext (Prod.ext (namePair_read S side point) (namePair_other S side point))
  backward_forward point := by
    have same : joined S side ((readPair S side).apply point) = (pack (joint S)).apply point := by
      cases side <;> apply literal_ext S
      · exact (joined_read S false _).trans (pack_split S false point)
      · exact (joined_other S false _).trans (pack_split S true point)
      · exact (joined_other S true _).trans (pack_split S false point)
      · exact (joined_read S true _).trans (pack_split S true point)
    exact (congrArg (unpack (joint S)).apply same).trans (unpack_pack _ _)

/-- Forgetting the other vertical endpoint path is a base change of
    its original marked first projection. -/
def splitUniform (side : Bool) : UniformFillers (over := (split S side).value) Cofibrations.original :=
  UniformFillers.retract
    (larger := (first (S.leg (!side))).value.pullbackProjection (first (S.leg side)).value)
    { intoDomain := (coordinatePaths S side).forward
      backDomain := (coordinatePaths S side).backward
      intoBase := Map.identityMap _
      backBase := Map.identityMap _
      intoSquare := fun _ => rfl
      backSquare := namePair_read S side
      domainCancel := (coordinatePaths S side).backward_forward
      baseCancel := fun _ => rfl }
    ((firstUniform (S.leg (!side))).pullback (first (S.leg side)).value)

end Join

/-- Reedy replacement uses the small ordinary mapping path of the
    actual pair. Both individual legs retain their original marks. -/
def replacement : EndpointSpan ends where
  apex := triples (joint S)
  leg side := (last (joint S)).thenFamily (endpointProjection side)
  cover side := by
    rw [← split_last S side]
    exact ⟨(splitUniform S side).compose
      ((QuasiInverse.ofUniform (f := S.leg side) (Classical.choice (S.cover side))).lastUniform)⟩

theorem joint_replacement : joint (replacement S) = last (joint S) := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  apply endpointPair_ext
  · exact congrArg (fun map => map.value.apply point) (joint_coordinate (replacement S) false)
  · exact congrArg (fun map => map.value.apply point) (joint_coordinate (replacement S) true)

/-- Simultaneous endpoint evaluation is now Kan. The individual
    uniform marks are the ones of the original endpoint span category. -/
def jointKan : Kan Cofibrations.original (joint (replacement S)).value :=
  (joint_replacement S).symm ▸ lastKan (joint S)

/-- The graph into the replacement commutes with the actual signed legs. -/
def unit : SpanMove ends S (replacement S) where
  value := graph (joint S)
  commutes side := by
    apply FamilyMap.equal_of_value_eq
    intro d point
    exact (congrArg (coordinate side).apply
      (congrArg (fun map => map.value.apply point) (graph_last (joint S)))).trans
      (congrArg (fun map => map.value.apply point) (joint_coordinate S side))

end
end NatCubical.Glue.Sections.SignatureNativeEndpointSpanReedyReplacement

import CubicalSignatureNativeTorusProtectedFreeFace
import CubicalSignatureNativeCheckedTorusJComposition

namespace NatCubical.Glue.Sections.SignatureNativeTorusProtectedRelationComposition

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureSurface (MemberAt)
open SignatureNativeTorusCells (BasedSquare)
open SignatureNativeTorusCheckedFillers (data ambient)
open SignatureNativeTorusSquareDecode (identity readLoop cubeValue_natural)
open SignatureNativeTorusJComposition (Site Arrow request compare successive sameEnds checked_end composition composition_end upper)
open SignatureNativeTorusJTransport (imageRelation sourceSquares)
open SignatureNativeTorusProtectedFreeFace (Track endEdge)
open SignatureNativeTorusDeclaredRelationCoherence (paste paste_pull)
open SignatureNativeCheckedTorusProofNames (Square SquaresAt nameAt nameAt_whole nameCube nameCube_base nameCube_observes cube_ext observe)
open SignatureNativeRelativeSectionCubes (pathMap)

universe u

noncomputable section

variable {S : Context.{u}} {first middle last : Site S} (f : Arrow first middle) (g : Arrow middle last)

private abbrev E := (data last.reader).total
private abbrev atPoint {d : Nat} (point : S.At d) := (data last.reader).point.apply (last.parameter.apply point)
private abbrev firstEdge {d : Nat} (order : Bool) (point : S.At d) :=
  (f.thenDo g).value.value.apply (readLoop first.reader (first.checked order).output (first.parameter.apply point))
private abbrev lastEdge {d : Nat} (order : Bool) (point : S.At d) :=
  readLoop last.reader (last.checked order).output (last.parameter.apply point)

abbrev Source := SquaresAt first.reader (first.checked false).output (first.checked true).output first.parameter
abbrev Target := SquaresAt last.reader (last.checked false).output (last.checked true).output last.parameter
abbrev Code := (identity last.reader (last.checked false).output (last.checked true).output).code

private abbrev track (staged order : Bool) : Track last order :=
  if staged then successive f g order else compare (f.thenDo g) order

private theorem track_end (staged order side : Bool) {d : Nat} (point : S.At d) :
    endEdge last order (track f g staged order) side point =
      if side then lastEdge (last := last) order point else firstEdge f g order point := by
  cases staged
  · exact checked_end (f.thenDo g) order side point
  · exact (congrArg (fun map => upper last (map.apply point)) (sameEnds f g order side).symm).trans
      (checked_end (f.thenDo g) order side point)

private def endpoints {d : Nat} (staged order : Bool) (point : S.At d) :
    BasedSquare (data last.reader).over (last.parameter.apply point) (atPoint (last := last) point)
      (firstEdge f g order point) (lastEdge (last := last) order point) :=
  let original := SignatureNativeTorusProtectedFreeFace.square last order (track f g staged order) point
  ⟨original.value, original.atBase, original.lower.trans (track_end f g staged order false point),
    original.upper.trans (track_end f g staged order true point), original.side⟩

variable (source : Source (first := first))

private abbrev image {d : Nat} (point : S.At d) :=
  imageRelation first.reader last.reader first.parameter last.parameter (f.thenDo g).value (f.thenDo g).reads
    first.converts first.checked source point

private theorem image_natural {d e : Nat} (point : S.At d) (sub : CubeSub d e) :
    (E (last := last)).restrict (image f g source point).value sub.lift.lift = (image f g source (S.restrict point sub)).value :=
  ((f.thenDo g).value.value.natural _ sub.lift.lift).trans
    (congrArg (f.thenDo g).value.value.apply (source.natural point sub))

/-- Paste the image of the whole source relation with either the
    direct protected endpoint lines or the two concatenated lines. -/
def transport (staged : Bool) : Target (last := last) where
  square point := paste (ambient last.reader) (endpoints f g staged false point) (image f g source point)
    (endpoints f g staged true point)
  natural point sub := paste_pull (ambient last.reader) sub (last.parameter.natural point sub)
    (((data last.reader).point.natural (last.parameter.apply point) sub).trans
      (congrArg (data last.reader).point.apply (last.parameter.natural point sub))) _ _ _ _ _ _
    (SignatureNativeTorusProtectedFreeFace.square_natural last false (track f g staged false) point sub)
    (image_natural f g source point sub)
    (SignatureNativeTorusProtectedFreeFace.square_natural last true (track f g staged true) point sub)

private def higherEndpoint {d : Nat} (order : Bool) (point : S.At d) :
    BasedSquare (data last.reader).over (last.scope.total.restrict (last.parameter.apply point) CubeSub.weaken)
      ((E (last := last)).restrict (atPoint (last := last) point) CubeSub.weaken)
      ((E (last := last)).restrict (firstEdge f g order point) CubeSub.weaken.lift)
      ((E (last := last)).restrict (lastEdge (last := last) order point) CubeSub.weaken.lift) :=
  let original := SignatureNativeTorusProtectedFreeFace.cylinder last order (track f g false order) (composition f g order) point
  ⟨original.value, original.atBase,
    original.lower.trans (congrArg (fun cube => (E (last := last)).restrict cube CubeSub.weaken.lift)
      (track_end f g false order false point)),
    original.upper.trans (congrArg (fun cube => (E (last := last)).restrict cube CubeSub.weaken.lift)
      (track_end f g false order true point)), original.side⟩

def comparisonCube {d : Nat} (point : S.At d) :
    BasedSquare (data last.reader).over (last.scope.total.restrict (last.parameter.apply point) CubeSub.weaken)
      ((E (last := last)).restrict (atPoint (last := last) point) CubeSub.weaken)
      ((E (last := last)).restrict (lastEdge (last := last) false point) CubeSub.weaken.lift)
      ((E (last := last)).restrict (lastEdge (last := last) true point) CubeSub.weaken.lift) :=
  paste (ambient last.reader) (higherEndpoint f g false point) ((image f g source point).pull CubeSub.weaken)
    (higherEndpoint f g true point)

private theorem selected_face (order side : Bool) :
    (((composition f g order).atEnd side).value) = pathMap (request last order) (track f g side order) := by
  cases side
  · exact composition_end f g order false
  · exact composition_end f g order true

theorem comparisonCube_face {d : Nat} (point : S.At d) (side : Bool) :
    (E (last := last)).restrict (comparisonCube f g source point).value (CubeSub.close side).lift.lift =
      ((transport f g source side).square point).value :=
  paste_pull (ambient last.reader) (CubeSub.close side)
    (restrict_weaken_close last.scope.total (last.parameter.apply point) side)
    (restrict_weaken_close (E (last := last)) (atPoint (last := last) point) side) _ _ _ _ _ _
    (SignatureNativeTorusProtectedFreeFace.cylinder_face last false (track f g false false) (composition f g false)
      point side (track f g side false) (selected_face f g false side))
    (by
      change (E (last := last)).restrict ((E (last := last)).restrict (image f g source point).value CubeSub.weaken.lift.lift)
        (CubeSub.close side).lift.lift = (image f g source point).value
      rw [(E (last := last)).compose, CubeSub.lift_compose, CubeSub.lift_compose, weaken_close,
        cube_lift_identity, cube_lift_identity, (E (last := last)).identity])
    (SignatureNativeTorusProtectedFreeFace.cylinder_face last true (track f g false true) (composition f g true)
      point side (track f g side true) (selected_face f g true side))

theorem comparisonCube_natural {d e : Nat} (point : S.At d) (sub : CubeSub d e) :
    (E (last := last)).restrict (comparisonCube f g source point).value sub.lift.lift.lift =
      (comparisonCube f g source (S.restrict point sub)).value := by
  let F := E (last := last)
  let A := last.scope.total
  have base := (restrict_weaken_lift A (last.parameter.apply point) sub).trans
    (congrArg (fun cube => A.restrict cube CubeSub.weaken) (last.parameter.natural point sub))
  have named := (restrict_weaken_lift F (atPoint (last := last) point) sub).trans
    (congrArg (fun cube => F.restrict cube CubeSub.weaken)
      (((data last.reader).point.natural (last.parameter.apply point) sub).trans
        (congrArg (data last.reader).point.apply (last.parameter.natural point sub))))
  have middle : F.restrict ((image f g source point).pull CubeSub.weaken).value sub.lift.lift.lift =
      ((image f g source (S.restrict point sub)).pull CubeSub.weaken).value := by
    change F.restrict (F.restrict (image f g source point).value CubeSub.weaken.lift.lift) sub.lift.lift.lift =
      F.restrict (image f g source (S.restrict point sub)).value CubeSub.weaken.lift.lift
    rw [F.compose, CubeSub.lift_compose, CubeSub.lift_compose, weaken_lift sub,
      ← CubeSub.lift_compose, ← CubeSub.lift_compose, ← F.compose, image_natural]
  exact paste_pull (ambient last.reader) sub.lift base named _ _ _ _ _ _
    (SignatureNativeTorusProtectedFreeFace.cylinder_natural last false (track f g false false) (composition f g false) point sub)
    middle
    (SignatureNativeTorusProtectedFreeFace.cylinder_natural last true (track f g false true) (composition f g true) point sub)

/-- The two transported relations are genuine names in the written
    target proof code at the common exterior parameter. -/
def proof (staged : Bool) : MemberAt (last.parameter.thenMap (Code (last := last))) :=
  nameAt last.reader (last.checked false).output (last.checked true).output last.parameter (transport f g source staged)

private theorem read_weaken {d : Nat} (order : Bool) (parameter : last.scope.total.At d) :
    (E (last := last)).restrict (readLoop last.reader (last.checked order).output parameter) CubeSub.weaken.lift =
      readLoop last.reader (last.checked order).output (last.scope.total.restrict parameter CubeSub.weaken) := by
  let decoded := (last.checked order).output.term.name.thenMap last.reader.loopIdentity.proofDecode
  exact congrArg (fun point : last.reader.loopIdentity.line.displayed.total.At (d+1) => point.2.value)
    (decoded.natural parameter CubeSub.weaken)

private def namedCube {d : Nat} (point : S.At d) :
    Square last.reader (last.checked false).output (last.checked true).output
      (last.scope.total.restrict (last.parameter.apply point) CubeSub.weaken) :=
  let original := comparisonCube f g source point
  ⟨original.value, original.atBase,
    original.lower.trans (read_weaken (last := last) false (last.parameter.apply point)),
    original.upper.trans (read_weaken (last := last) true (last.parameter.apply point)),
    fun side => (original.side side).trans (congrArg (fun value => (E (last := last)).restrict value CubeSub.weaken)
      ((data last.reader).point.natural (last.parameter.apply point) CubeSub.weaken))⟩

private abbrev projection := (Russell.decodeFibrant (Code (last := last))).family.projection

/-- The whole comparison lives in the literal checked fifth proof
    family, over the fixed target parameter, in every exterior rank. -/
def proofHomotopy : RelativeMapHomotopy last.parameter (projection (last := last)) where
  line point := nameCube last.reader (last.checked false).output (last.checked true).output (namedCube f g source point)
  lineAt point := nameCube_base last.reader (last.checked false).output (last.checked true).output (namedCube f g source point)
  natural point sub := by
    let lower := (last.checked false).output
    let upper := (last.checked true).output
    let named := nameCube last.reader lower upper (namedCube f g source point)
    let next := nameCube last.reader lower upper (namedCube f g source (S.restrict point sub))
    apply cube_ext last.reader lower upper
    · change last.scope.total.restrict named.1 sub.lift = next.1
      exact (congrArg (fun point => last.scope.total.restrict point sub.lift)
        (nameCube_base last.reader lower upper (namedCube f g source point))).trans
        ((restrict_weaken_lift last.scope.total (last.parameter.apply point) sub).trans
          ((congrArg (fun point => last.scope.total.restrict point CubeSub.weaken) (last.parameter.natural point sub)).trans
            (nameCube_base last.reader lower upper (namedCube f g source (S.restrict point sub))).symm))
    · exact (cubeValue_natural last.reader lower upper named sub.lift).symm.trans
        ((congrArg (fun cube => (E (last := last)).restrict cube sub.lift.lift.lift)
          (nameCube_observes last.reader lower upper (namedCube f g source point))).trans
          ((comparisonCube_natural f g source point sub).trans
            (nameCube_observes last.reader lower upper (namedCube f g source (S.restrict point sub))).symm))

theorem proofHomotopy_reads {d : Nat} (point : S.At d) :
    observe last.reader (last.checked false).output (last.checked true).output ((proofHomotopy f g source).line point) =
      (comparisonCube f g source point).value :=
  nameCube_observes last.reader (last.checked false).output (last.checked true).output (namedCube f g source point)

theorem proofHomotopy_end (side : Bool) :
    ((proofHomotopy f g source).atEnd side).value =
      (proof f g source side).term.name.thenMap (SignatureLexical.decodedMap last.parameter (Code (last := last))).value := by
  apply Map.equal_of_apply_eq
  intro d point
  let lower := (last.checked false).output
  let upper := (last.checked true).output
  let original := proof f g source side
  let decoded := SignatureLexical.decodedMap last.parameter (Code (last := last))
  let value := original.term.name.apply point
  apply cube_ext last.reader lower upper
  · exact (((proofHomotopy f g source).atEnd side).over point).trans
      ((decoded.over value).trans (congrArg last.parameter.apply (original.atParameter point))).symm
  · change observe last.reader lower upper
      ((Russell.decodeFibrant (Code (last := last))).family.total.restrict ((proofHomotopy f g source).line point)
        (CubeSub.close side)) = observe last.reader lower upper (decoded.value.apply value)
    exact (cubeValue_natural last.reader lower upper ((proofHomotopy f g source).line point) (CubeSub.close side)).symm.trans
      ((congrArg (fun cube => (E (last := last)).restrict cube (CubeSub.close side).lift.lift)
        (nameCube_observes last.reader lower upper (namedCube f g source point))).trans
        ((comparisonCube_face f g source point side).trans
          (nameAt_whole last.reader lower upper last.parameter (transport f g source side) point).symm))

section Native

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader

open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthModels (checkedReader actualChart)
open SignatureNativeCheckedTorusFifthCoherentTransport (nativeMove)
open SignatureNativeCheckedTorusJComposition (nativeArity nativeArrowAt nativeDirect nativeDirect_comp evaluatedSite)

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}}
  (site : SignatureNativePrefixLexicalSites.Site P.paths scope) (host : Host.{u}) (accepts : Reflexive host)
  {X Y Z : (installed site host accepts).models.Obj}
  (firstMove : (installed site host accepts).models.Hom X Y) (nextMove : (installed site host accepts).models.Hom Y Z)
  (exterior : Map S (nativeArity site host accepts X))

private abbrev nativeFirst := nativeArrowAt site host accepts firstMove exterior
private abbrev nativeNext := nativeArrowAt site host accepts nextMove (exterior.thenMap (nativeMove site host accepts firstMove).base)

private abbrev sourceOf {A B : Site S} (_ : Arrow A B) := A

variable (chosen : Source (first := sourceOf (nativeFirst site host accepts firstMove exterior)))

/-- The proof-level composition comparison for actual native maps,
    after any exterior restriction at the source. -/
abbrev nativeProofHomotopy :=
  proofHomotopy (nativeFirst site host accepts firstMove exterior) (nativeNext site host accepts firstMove nextMove exterior) chosen

abbrev nativeProofHomotopy_end (side : Bool) :=
  proofHomotopy_end (nativeFirst site host accepts firstMove exterior)
    (nativeNext site host accepts firstMove nextMove exterior) chosen side

/-- The direct family map in this comparison is the map induced by
    the actual composite of the two four-declaration arrows. -/
theorem nativeComposite_reads : nativeDirect site host accepts firstMove nextMove exterior =
    (nativeFirst site host accepts firstMove exterior).thenDo (nativeNext site host accepts firstMove nextMove exterior) :=
  nativeDirect_comp site host accepts firstMove nextMove exterior

end Native

end
end NatCubical.Glue.Sections.SignatureNativeTorusProtectedRelationComposition

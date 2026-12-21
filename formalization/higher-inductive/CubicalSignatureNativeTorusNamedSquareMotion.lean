import CubicalSignatureNativeCheckedTorusProofNames
import CubicalSignatureNativeTorusSquareMotion

namespace NatCubical.Glue.Sections.SignatureNativeTorusNamedSquareMotion

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureSurface (MemberAt)
open SignatureNativeTorusCompositeSource (PrefixRead)
open SignatureNativeTorusSquareDecode (identity decodeCube cubeValue cubeValue_natural readLoop)
open SignatureNativeCheckedTorusProofNames (Square SquaresAt nameAt nameCube nameCube_base nameCube_observes cube_ext observe nameAt_whole)
open SignatureNativeTorusCells.BasedSquare (Motion)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} {S : Context.{u}} (reader : PrefixRead host scope)
  (lower upper : MemberAt reader.loopCode) (parameter : Map S scope.total)

private abbrev code := (identity reader lower upper).code
private abbrev projection := (Russell.decodeFibrant (code reader lower upper)).family.projection

/-- The decoded map of a member named in the checked proof family
    pulled along the actual exterior parameter. -/
abbrev decoded (proof : MemberAt (parameter.thenMap (code reader lower upper))) :=
  proof.term.name.thenMap (SignatureLexical.decodedMap parameter (code reader lower upper)).value

/-- Read every whole proof cube of the named term at its original
    exterior parameter. This includes terms produced by transport. -/
def readAt (proof : MemberAt (parameter.thenMap (code reader lower upper))) : SquaresAt reader lower upper parameter where
  square point := decodeCube reader lower upper ((decoded reader lower upper parameter proof).apply point)
    (((SignatureLexical.decodedMap parameter (code reader lower upper)).over (proof.term.name.apply point)).trans
      (congrArg parameter.apply (proof.atParameter point)))
  natural point sub := (cubeValue_natural reader lower upper ((decoded reader lower upper parameter proof).apply point) sub).trans
    (congrArg (cubeValue reader lower upper) ((decoded reader lower upper parameter proof).natural point sub))

theorem readAt_name (squares : SquaresAt reader lower upper parameter) {d : Nat} (point : S.At d) :
    ((readAt reader lower upper parameter (nameAt reader lower upper parameter squares)).square point).value =
      (squares.square point).value := nameAt_whole reader lower upper parameter squares point

private theorem read_weaken (name : MemberAt reader.loopCode) {d : Nat} (parameter : scope.total.At d) :
    (SignatureNativeTorusCheckedFillers.data reader).total.restrict (readLoop reader name parameter) CubeSub.weaken.lift =
      readLoop reader name (scope.total.restrict parameter CubeSub.weaken) :=
  congrArg (fun cube : reader.loopIdentity.line.displayed.total.At (d+1) => cube.2.value)
    ((name.term.name.thenMap reader.loopIdentity.proofDecode).natural parameter CubeSub.weaken)

variable (before after : ∀ {d : Nat} (point : S.At d), Square reader lower upper (parameter.apply point))
  (motion : ∀ {d : Nat} (point : S.At d), Motion (before point) (after point))

private abbrev E := (SignatureNativeTorusCheckedFillers.data reader).total

private def squareAtTime {d : Nat} (point : S.At d) :
    Square reader lower upper (scope.total.restrict (parameter.apply point) CubeSub.weaken) :=
  let cube := (motion point).cube
  ⟨cube.value, cube.atBase, cube.lower.trans (read_weaken reader lower (parameter.apply point)),
    cube.upper.trans (read_weaken reader upper (parameter.apply point)),
    fun side => (cube.side side).trans (congrArg (fun cube => (E reader).restrict cube CubeSub.weaken)
      ((SignatureNativeTorusCheckedFillers.data reader).point.natural (parameter.apply point) CubeSub.weaken))⟩

variable (natural : ∀ {d e : Nat} (point : S.At d) (sub : CubeSub d e),
  (E reader).restrict (motion point).cube.value sub.lift.lift.lift = (motion (S.restrict point sub)).cube.value)

/-- Name a uniform motion as a genuine path in the written fifth
    proof family, over the fixed actual exterior parameter. -/
def nameMotion : RelativeMapHomotopy parameter (projection reader lower upper) where
  line point := nameCube reader lower upper (squareAtTime reader lower upper parameter before after motion point)
  lineAt point := nameCube_base reader lower upper (squareAtTime reader lower upper parameter before after motion point)
  natural point sub := by
    let square := squareAtTime reader lower upper parameter before after motion point
    let moved := squareAtTime reader lower upper parameter before after motion (S.restrict point sub)
    let named := nameCube reader lower upper square
    let next := nameCube reader lower upper moved
    apply cube_ext reader lower upper
    · change scope.total.restrict named.1 sub.lift = next.1
      exact (congrArg (fun value => scope.total.restrict value sub.lift) (nameCube_base reader lower upper square)).trans
        ((restrict_weaken_lift scope.total (parameter.apply point) sub).trans
          ((congrArg (fun value => scope.total.restrict value CubeSub.weaken) (parameter.natural point sub)).trans
            (nameCube_base reader lower upper moved).symm))
    · exact (cubeValue_natural reader lower upper named sub.lift).symm.trans
        ((congrArg (fun value => (E reader).restrict value sub.lift.lift.lift) (nameCube_observes reader lower upper square)).trans
          ((natural point sub).trans (nameCube_observes reader lower upper moved).symm))

theorem nameMotion_end (side : Bool) {d : Nat} (point : S.At d) :
    ((nameMotion reader lower upper parameter before after motion natural).atEnd side).value.apply point =
      nameCube reader lower upper (if side then after point else before point) := by
  let original := squareAtTime reader lower upper parameter before after motion point
  let named := nameCube reader lower upper original
  let endpoint := if side then after point else before point
  apply cube_ext reader lower upper
  · exact (((nameMotion reader lower upper parameter before after motion natural).atEnd side).over point).trans
      (nameCube_base reader lower upper endpoint).symm
  · change observe reader lower upper ((Russell.decodeFibrant (code reader lower upper)).family.total.restrict named
      (CubeSub.close side)) = observe reader lower upper (nameCube reader lower upper endpoint)
    exact (cubeValue_natural reader lower upper named (CubeSub.close side)).symm.trans
      ((congrArg (fun cube => (E reader).restrict cube (CubeSub.close side).lift.lift)
        (nameCube_observes reader lower upper original)).trans
        (((motion point).face side).trans (nameCube_observes reader lower upper endpoint).symm))

theorem named_endpoint (squares : SquaresAt reader lower upper parameter) {d : Nat} (point : S.At d) :
    nameCube reader lower upper (squares.square point) =
      (decoded reader lower upper parameter (nameAt reader lower upper parameter squares)).apply point := by
  let term := nameAt reader lower upper parameter squares
  let map := SignatureLexical.decodedMap parameter (code reader lower upper)
  apply cube_ext reader lower upper
  · exact (nameCube_base reader lower upper (squares.square point)).trans
      (((map.over (term.term.name.apply point)).trans (congrArg parameter.apply (term.atParameter point))).symm)
  · exact (nameCube_observes reader lower upper (squares.square point)).trans
      (nameAt_whole reader lower upper parameter squares point).symm

end
end NatCubical.Glue.Sections.SignatureNativeTorusNamedSquareMotion

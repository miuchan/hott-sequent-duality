import CubicalSignatureNativeTorusSelectedOperands
import CubicalSignatureNativeTorusMotiveFiller
import CubicalSignatureNativeTorusCompositeComparison

namespace NatCubical.Glue.Sections.SignatureNativeTorusCheckedFillers

open BoundSides (CubeSub)
open BasedIdentity (PointedFamily Motive)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedTermIdentity (JRead)
open SignatureNativeTorusCompositeSource (PrefixRead Reflexive loopIndex)
open SignatureNativeTorusCells (Loops CompositeFiller Cell BasedSquare cell_iff_relation_with)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} (prefixRead : PrefixRead host scope)

abbrev data := prefixRead.binder.pointed

abbrev ambient := (Russell.decodeFibrant prefixRead.domain.name).kan

def decodedLoop (side : Bool) :=
  (prefixRead.loop side).term.name.thenMap prefixRead.loopIdentity.proofDecode

theorem decodedLoop_parameter (side : Bool) {d : Nat} (parameter : scope.total.At d) :
    ((decodedLoop prefixRead side).apply parameter).1 = parameter :=
  (prefixRead.loopIdentity.proof_decode_parameter _).trans ((prefixRead.loop side).atParameter parameter)

/-- Both actual stored proofs read as entire exterior-relative lines
    in the originally named small family. -/
def loop (side : Bool) : RelativeMapHomotopy (Map.identityMap scope.total) (data prefixRead).over where
  line parameter := ((decodedLoop prefixRead side).apply parameter).2.value
  lineAt parameter := ((decodedLoop prefixRead side).apply parameter).2.atLine.trans
    (congrArg (fun point => scope.total.restrict point CubeSub.weaken) (decodedLoop_parameter prefixRead side parameter))
  natural parameter sub := congrArg (fun (value : prefixRead.loopIdentity.line.displayed.total.At _) => value.2.value)
    ((decodedLoop prefixRead side).natural parameter sub)

theorem loop_end (side endpoint : Bool) :
    ((loop prefixRead side).atEnd endpoint).value = (data prefixRead).point := by
  apply Map.equal_of_apply_eq
  intro d parameter
  have named := ((decodedLoop prefixRead side).apply parameter).2.endpoint endpoint
  cases endpoint <;> exact named.trans (congrArg (data prefixRead).point.apply
    (decodedLoop_parameter prefixRead side parameter))

/-- The two original written loops at the same exterior parameter.
    The two choices for `side` retain the two written composition orders. -/
def loopsAt (side : Bool) {d : Nat} (parameter : scope.total.At d) : Loops (data prefixRead).over parameter where
  point := (data prefixRead).point.apply parameter
  pointAt := (data prefixRead).atPoint parameter
  first := (loop prefixRead side).line parameter
  next := (loop prefixRead (!side)).line parameter
  firstAt := (loop prefixRead side).lineAt parameter
  nextAt := (loop prefixRead (!side)).lineAt parameter
  firstEnd j := congrArg (fun map => map.apply parameter) (loop_end prefixRead side j)
  nextEnd j := congrArg (fun map => map.apply parameter) (loop_end prefixRead (!side) j)

theorem loops_swap {d : Nat} (parameter : scope.total.At d) :
    loopsAt prefixRead true parameter = (loopsAt prefixRead false parameter).swap := rfl

def basedArgument (side : Bool) {d : Nat} (parameter : scope.total.At d) : (data prefixRead).Based d where
  parameter := parameter
  path := (loop prefixRead (!side)).line parameter
  along := (loop prefixRead (!side)).lineAt parameter
  starts := (loopsAt prefixRead side parameter).nextEnd false

theorem argument_from_source (side : Bool) {d : Nat} (parameter : scope.total.At d) :
    (prefixRead.writtenArguments side).identity.apply parameter = basedArgument prefixRead side parameter :=
  PointedFamily.Based.equal ((prefixRead.writtenArguments side).parameter_at parameter)
    ((congrArg (fun map => (map.apply parameter).2.value)
      (prefixRead.loopIdentity.proof_decode_eq_member (prefixRead.loop (!side)))).symm)

/-- The actual named J call has precisely the argument used by the
    canonical based motive at the same original exterior parameter. -/
theorem argument_from_check (converts : Reflexive host) (side : Bool)
    (call : JRead host scope (prefixRead.center converts).start SignatureNativeTorusCompositeSource.motive
      (.variable (loopIndex side)) (.variable 2) (.variable (loopIndex (!side))))
    {d : Nat} (parameter : scope.total.At d) :
    ((prefixRead.original converts side call).fixed.result.arguments.identity.apply parameter) =
      basedArgument prefixRead side parameter :=
  (congrArg (fun arguments => arguments.identity.apply parameter)
    (prefixRead.original_arguments converts side call)).trans (argument_from_source prefixRead side parameter)

abbrev motive (side : Bool) : Motive (data prefixRead) :=
  SignatureNativeTorusMotiveFiller.motive (data prefixRead) (loop prefixRead side)
    (loop_end prefixRead side true) (ambient prefixRead)

def filler (side : Bool) {d : Nat} (parameter : scope.total.At d) :
    CompositeFiller (loopsAt prefixRead side parameter) where
  value := SignatureNativeTorusMotiveFiller.square (data prefixRead) (loop prefixRead side)
    (loop_end prefixRead side true) (ambient prefixRead) (basedArgument prefixRead side parameter)
  atBase := SignatureNativeTorusMotiveFiller.square_base _ _ _ _ _
  method := SignatureNativeTorusMotiveFiller.square_bottom _ _ _ _ _
  sides j := (SignatureNativeTorusMotiveFiller.square_side (data prefixRead) (loop prefixRead side)
    (loop_end prefixRead side true) (ambient prefixRead) (basedArgument prefixRead side parameter) j).trans (by
      cases j
      · exact congrArg (fun point => (data prefixRead).total.restrict point CubeSub.weaken)
          ((loopsAt prefixRead side parameter).firstEnd false)
      · rfl)

theorem filler_natural (side : Bool) {d e : Nat} (parameter : scope.total.At d) (sub : CubeSub d e) :
    (data prefixRead).total.restrict (filler prefixRead side parameter).value sub.lift.lift =
      (filler prefixRead side (scope.total.restrict parameter sub)).value := by
  have compared : (data prefixRead).based.restrict (basedArgument prefixRead side parameter) sub =
      basedArgument prefixRead side (scope.total.restrict parameter sub) :=
    PointedFamily.Based.equal rfl ((loop prefixRead (!side)).natural parameter sub)
  exact (SignatureNativeTorusMotiveFiller.square_natural (data prefixRead) (loop prefixRead side)
    (loop_end prefixRead side true) (ambient prefixRead) (basedArgument prefixRead side parameter) sub).trans
      (congrArg (SignatureNativeTorusMotiveFiller.square (data prefixRead) (loop prefixRead side)
        (loop_end prefixRead side true) (ambient prefixRead)) compared)

theorem filler_result (side : Bool) {d : Nat} (parameter : scope.total.At d) :
    (filler prefixRead side parameter).result =
      ((motive prefixRead side).eliminate (basedArgument prefixRead side parameter)).2.value :=
  SignatureNativeTorusMotiveFiller.square_top _ _ _ _ _

theorem filler_result_concat (side : Bool) {d : Nat} (parameter : scope.total.At d) :
    (filler prefixRead side parameter).result = (loopsAt prefixRead side parameter).composite (ambient prefixRead) :=
  (filler_result prefixRead side parameter).trans
    (SignatureNativeTorusMotiveFiller.eliminate_concat _ _ _ _ _)

abbrev swappedFiller {d : Nat} (parameter : scope.total.At d) :
    CompositeFiller (loopsAt prefixRead false parameter).swap :=
  filler prefixRead true parameter

/-- The literal torus cell is inhabited exactly when the two
    canonical J results on the original written loops are related by
    a square with both path endpoints fixed. -/
theorem cell_iff_canonical_composites {d : Nat} (parameter : scope.total.At d) :
    Nonempty (Cell (loopsAt prefixRead false parameter)) ↔
      Nonempty (BasedSquare (data prefixRead).over parameter ((data prefixRead).point.apply parameter)
        (filler prefixRead false parameter).result (filler prefixRead true parameter).result) :=
  cell_iff_relation_with (ambient prefixRead) (filler prefixRead false parameter) (swappedFiller prefixRead parameter)

end
end NatCubical.Glue.Sections.SignatureNativeTorusCheckedFillers

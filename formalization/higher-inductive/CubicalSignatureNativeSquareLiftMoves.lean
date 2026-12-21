import CubicalSignatureNativeRelativePathLiftSpan
import CubicalSignatureNativeOrdinaryPathUniformity

namespace NatCubical.Glue.Sections.SignatureNativeSquareLiftMoves

open BoundSides (CubeSub)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open BrownMappingPaths (paths endpoint applyPaths)
open BrownMappingPathFibration (RelativeEnds relativeEnds relativeEndsMap)
open SignatureNativeRelativePathLiftSpan (squareLifts)

universe u
noncomputable section

variable {A D K S T : Presheaf.{u+1}} (source : Map A K) (target : Map D K)
  (move : Map A D) (over : move.thenMap target = source)

/-- A map of the original family acts on both points of the relative
     boundary request and leaves its named whole base line in place. -/
def ends : Map (relativeEnds source) (relativeEnds target) where
  apply x := ⟨x.named, fun side => move.apply (x.point side),
    fun side => (congrArg (fun f => f.apply (x.point side)) over).trans (x.atEnd side)⟩
  natural x sub := RelativeEnds.ext _ rfl (funext fun side => move.natural (x.point side) sub)

variable {source target move over} (input : Map S (paths (relativeEnds source)))
  (output : Map T (paths (relativeEnds target)))
  (change : Map S T) (commutes : input.thenMap (applyPaths (ends source target move over)) = change.thenMap output)

private abbrev Old := squareLifts source input
private abbrev New := squareLifts target output
private abbrev parameter : Map (New output) T := (applyPaths (relativeEndsMap target)).pullbackProjection output

private theorem moved_end {d : Nat} (x : (Old input).At d) (side : Bool) :
    move.apply ((endpoint A side).apply (d := d+1) x.val.2) =
      ((input.apply x.val.1).point side |> move.apply) :=
  congrArg (fun value => move.apply (value.point side)) x.property

/-- Postcompose the full square by the actual map and transport its
    exterior parameter using the strict boundary square. -/
def map : Map (Old input) (New output) where
  apply x := ⟨(change.apply x.val.1, move.apply x.val.2), (RelativeEnds.ext _
    ((congrArg (fun f => f.apply x.val.2) over).trans (congrArg RelativeEnds.named x.property))
    (funext fun side => (move.natural x.val.2 (CubeSub.close side)).trans (moved_end input x side))).trans
      (congrArg (fun f => f.apply x.val.1) commutes)⟩
  natural x sub := Subtype.ext (Prod.ext (change.natural x.val.1 sub) (move.natural x.val.2 sub.lift.lift))

private abbrev Pulled := change.pullback (parameter output)

include over commutes in
private theorem request_side {d : Nat} (x : (Pulled output change).At d) (side : Bool) :
    move.apply ((input.apply x.val.2).point side) =
      (endpoint D side).apply (d := d+1) x.val.1.val.2 := by
  have points := congrArg (fun f => (f.apply x.val.2).point side) commutes
  exact points.trans ((congrArg (fun t => (output.apply t).point side) x.property).trans
    (congrArg (fun y => y.point side) x.val.1.property).symm)

private def request : Map (Pulled output change) (paths (relativeEnds move)) where
  apply x := ⟨x.val.1.val.2, (input.apply x.val.2).point, request_side input output change commutes x⟩
  natural x sub := RelativeEnds.ext _ rfl (funext fun side =>
    congrArg (fun y => y.point side) (input.natural x.val.2 sub))

private abbrev lifted := (applyPaths (relativeEndsMap move)).pullback (request input output change commutes)

private def moveBase : Map (Old input) (Pulled output change) where
  apply p := ⟨((map input output change commutes).apply p, p.val.1), rfl⟩
  natural p sub := Subtype.ext (Prod.ext ((map input output change commutes).natural p sub) rfl)

private def pack : Map (Old input) (lifted input output change commutes) where
  apply p := ⟨((moveBase input output change commutes).apply p, p.val.2), RelativeEnds.ext _ rfl
    (funext fun side => congrArg (fun x => x.point side) p.property)⟩
  natural p sub := Subtype.ext (Prod.ext ((moveBase input output change commutes).natural p sub) rfl)

private theorem unpack_named {d : Nat} (p : (lifted input output change commutes).At d) :
    source.apply p.val.2 = (input.apply p.val.1.val.2).named := by
  have sourceOver := congrArg (fun f => f.apply p.val.2) over
  have targetPath := congrArg RelativeEnds.named p.property
  have named := congrArg (fun f => (f.apply p.val.1.val.2).named) commutes
  exact sourceOver.symm.trans ((congrArg target.apply targetPath).trans
    ((congrArg RelativeEnds.named p.val.1.val.1.property).trans
      ((congrArg (fun x => (output.apply x).named) p.val.1.property).symm.trans named.symm)))

private def unpack : Map (lifted input output change commutes) (Old input) where
  apply p := ⟨(p.val.1.val.2, p.val.2), RelativeEnds.ext _ (unpack_named input output change commutes p)
    (funext fun side => congrArg (fun x => x.point side) p.property)⟩
  natural _ _ := rfl

private theorem unpack_move {d : Nat} (p : (lifted input output change commutes).At d) :
    (map input output change commutes).apply ((unpack input output change commutes).apply p) = p.val.1.val.1 :=
  Subtype.ext (Prod.ext p.val.1.property (congrArg RelativeEnds.named p.property))

/-- Moving squares preserves uniform original lifts under actual
    uniform changes of the parameter and the target family. The
    chosen whole-square lift fixes both original prescribed sides. -/
def uniform (base : UniformFillers (over := change) Cofibrations.original)
    (targetUniform : UniformFillers (over := move) Cofibrations.original) :
    UniformFillers (over := map input output change commutes) Cofibrations.original :=
  let lift := SignatureNativeOrdinaryPathUniformity.pathUniform (relativeEndsMap move)
    (SignatureNativePointedEndpointFilling.relativeEndsUniform move targetUniform)
  UniformFillers.retract
    (larger := ((applyPaths (relativeEndsMap move)).pullbackProjection (request input output change commutes)).thenMap
      (change.pullbackProjection (parameter output)))
    { intoDomain := pack input output change commutes
      backDomain := unpack input output change commutes
      intoBase := Map.identityMap _
      backBase := Map.identityMap _
      intoSquare _ := rfl
      backSquare := unpack_move input output change commutes
      domainCancel _ := rfl
      baseCancel _ := rfl }
    ((lift.pullback (request input output change commutes)).compose (base.pullback (parameter output)))

end
end NatCubical.Glue.Sections.SignatureNativeSquareLiftMoves

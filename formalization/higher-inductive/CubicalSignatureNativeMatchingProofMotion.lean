import CubicalSignatureNativeCheckedWholeProofAlignment
import CubicalSignatureNativePointedEndpointFilling

namespace NatCubical.Glue.Sections.SignatureNativeMatchingProofMotion

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BoundSides (CubeSub)
open SignatureIdentityCompiler (Binder Context)
open BrownMappingPaths (paths endpoint applyPaths constant)
open BrownMappingPathFibration (RelativeEnds relativeEnds relativeEndsMap)
open SignatureNativePointedEndpointFilling (relativeEndsUniform)
open BrownDenominators (UniformFillers)
open SignatureNativeCheckedWholeProofAlignment (Alignment upper)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixUniverseModels (matchingMap)

universe u

noncomputable section

variable {A E Q G : Context.{u}} {code : Map G russellUniverse.{u}}
  (projection : Map E Q) (previous : Map A G) (first last : Map A (Binder.codes code).scope)

/-- A whole moving matching request. The read retains the same earlier
    argument and the same named upper code along its entire base line. -/
structure Observations where
  before : Map A E
  after : Map A E
  read : Map E (Binder.codes code).scope
  previousRead : Map Q G
  upperRead : Map Q russellUniverse.{u}
  read_previous : read.thenMap (Binder.codes code).forget = projection.thenMap previousRead
  read_upper : read.thenMap (upper code) = projection.thenMap upperRead
  first_exact : before.thenMap read = first
  last_exact : after.thenMap read = last
  track : Map A (paths Q)
  track_end : ∀ side, track.thenMap (endpoint Q side) =
    (if side then after else before).thenMap projection
  track_previous : track.thenMap (applyPaths previousRead) = previous.thenMap (constant G)
  track_upper : track.thenMap (applyPaths upperRead) = (first.thenMap (upper code)).thenMap (constant russellUniverse)

variable {projection previous first last} (data : Observations projection previous first last)
  (mark : UniformFillers (over := projection) Cofibrations.original)

private def request : Map A (relativeEnds projection) where
  apply p := ⟨data.track.apply p, fun side => (if side then data.after else data.before).apply p,
    fun side => (congrArg (fun m => m.apply p) (data.track_end side)).symm⟩
  natural p sub := RelativeEnds.ext _ (data.track.natural p sub)
    (funext fun side => (if side then data.after else data.before).natural p sub)

private abbrev chosen := relativeEndsUniform projection mark

/-- Lift the actual whole matching request keeping both original proof
    values, even when the later observation moves. -/
def lifted : Map A (paths E) := (request data).thenMap (chosen mark).contractedFibres.centre

theorem lifted_projects : (lifted data mark).thenMap (applyPaths projection) = data.track :=
  Map.equal_of_apply_eq fun p => congrArg RelativeEnds.named
    ((chosen mark).contractedFibres.sectionAt ((request data).apply p))

theorem lifted_end (side : Bool) : (lifted data mark).thenMap (endpoint E side) =
    (if side then data.after else data.before) :=
  Map.equal_of_apply_eq fun p => congrArg (fun req => req.point side)
    ((chosen mark).contractedFibres.sectionAt ((request data).apply p))

/-- Realize the moving matching request as an alignment of the original
    whole proofs, preserving both checked code endpoints. -/
def alignment : Alignment previous first last where
  line :=
    { line := fun p => data.read.apply ((lifted data mark).apply p)
      lineAt p :=
        (congrArg (fun m => m.apply ((lifted data mark).apply p)) data.read_previous).trans
          ((congrArg (fun value => data.previousRead.apply value) (congrArg (fun m => m.apply p) (lifted_projects data mark))).trans
            (congrArg (fun m => m.apply p) data.track_previous))
      natural p sub := (data.read.natural ((lifted data mark).apply p) sub.lift).trans
        (congrArg data.read.apply ((lifted data mark).natural p sub)) }
  fromProof := Map.equal_of_apply_eq fun p =>
    (data.read.natural ((lifted data mark).apply p) (CubeSub.close false)).trans
      ((congrArg (fun m => data.read.apply (m.apply p)) (lifted_end data mark false)).trans
        (congrArg (fun m => m.apply p) data.first_exact))
  toProof := Map.equal_of_apply_eq fun p =>
    (data.read.natural ((lifted data mark).apply p) (CubeSub.close true)).trans
      ((congrArg (fun m => data.read.apply (m.apply p)) (lifted_end data mark true)).trans
        (congrArg (fun m => m.apply p) data.last_exact))
  fixesUpper p :=
    (congrArg (fun m => m.apply ((lifted data mark).apply p)) data.read_upper).trans
      ((congrArg data.upperRead.apply (congrArg (fun m => m.apply p) (lifted_projects data mark))).trans
        (congrArg (fun m => m.apply p) data.track_upper))

section Native

variable {B : Context.{u}} {P : Prefix B} {arity : Shape P.paths}
  {X Y : (P.adjoinUniverse arity).models.Obj} (move : (P.adjoinUniverse arity).models.Hom X Y)
  (marked : (P.adjoinUniverse arity).Marked move)
  (observation : Observations (matchingMap move) previous first last)

/-- Use the original relative matching mark of the actual checked
    universe extension. The matching request may move in the later
    proof coordinate while both checked code names stay fixed. -/
def alignmentOfMarked : Alignment previous first last :=
  alignment observation (Classical.choice marked.2)

end Native

end
end NatCubical.Glue.Sections.SignatureNativeMatchingProofMotion

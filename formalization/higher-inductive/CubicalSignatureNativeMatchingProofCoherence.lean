import CubicalSignatureNativeComposedMatchingProofMotion

namespace NatCubical.Glue.Sections.SignatureNativeMatchingProofCoherence

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Binder Context)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint applyPaths)
open BrownMappingPathFibration (RelativeEnds relativeEnds relativeEndsMap)
open BrownDenominators (UniformFillers)
open SignatureNativePointedEndpointFilling (relativeEndsUniform)
open SignatureNativeRelativeSectionCubes (join join_end)
open SignatureNativeMatchingProofMotion (Observations lifted lifted_projects lifted_end)

universe u

noncomputable section

variable {A E Q G : Context.{u}} {code : Map G russellUniverse.{u}}
  {projection : Map E Q} {previous : Map A G} {first last : Map A (Binder.codes code).scope}
  (data : Observations projection previous first last)

private def request : Map A (relativeEnds projection) where
  apply p := ⟨data.track.apply p, fun side => (if side then data.after else data.before).apply p,
    fun side => (congrArg (fun m => m.apply p) (data.track_end side)).symm⟩
  natural p sub := RelativeEnds.ext _ (data.track.natural p sub)
    (funext fun side => (if side then data.after else data.before).natural p sub)

structure Complete where
  line : Map A (paths E)
  reads : line.thenMap (relativeEndsMap projection) = request data

theorem Complete.track (lift : Complete data) : lift.line.thenMap (applyPaths projection) = data.track :=
  Map.equal_of_apply_eq fun p => congrArg RelativeEnds.named (congrArg (fun m => m.apply p) lift.reads)

theorem Complete.faces (lift : Complete data) (side : Bool) : lift.line.thenMap (endpoint E side) =
    if side then data.after else data.before :=
  Map.equal_of_apply_eq fun p => congrArg (fun v => v.point side) (congrArg (fun m => m.apply p) lift.reads)

def canonical (mark : UniformFillers (over := projection) Cofibrations.original) : Complete data where
  line := lifted data mark
  reads := Map.equal_of_apply_eq fun p => RelativeEnds.ext projection
    (congrArg (fun m => m.apply p) (lifted_projects data mark))
    (funext fun side => congrArg (fun m => m.apply p) (lifted_end data mark side))

variable (mark : UniformFillers (over := projection) Cofibrations.original) (left right : Complete data)

/-- All lifts of the checked whole request compare while their actual ends and the entire lower trajectory remain fixed. -/
def compare : RelativeMapHomotopy (request data) (relativeEndsMap projection) :=
  join (relativeEndsUniform projection mark) (request data) left.line right.line left.reads right.reads

theorem compare_end (side : Bool) : ((compare data mark left right).atEnd side).value =
    if side then right.line else left.line :=
  join_end (relativeEndsUniform projection mark) (request data) left.line right.line left.reads right.reads side

theorem compare_trajectory {d : Nat} (p : A.At d) :
    (applyPaths projection).apply ((compare data mark left right).line p) =
      (paths Q).restrict (data.track.apply p) CubeSub.weaken :=
  congrArg RelativeEnds.named ((compare data mark left right).lineAt p)

theorem compare_face (side : Bool) {d : Nat} (p : A.At d) :
    (endpoint E side).apply ((compare data mark left right).line p) =
      E.restrict ((if side then data.after else data.before).apply p) CubeSub.weaken :=
  congrArg (fun checked => checked.point side) ((compare data mark left right).lineAt p)

/-- Reading the comparison through the actual native proof map gives a square of complete checked proofs. -/
def proofSquare : Map A (paths (paths (Binder.codes code).scope)) :=
  ⟨fun p => data.read.apply ((compare data mark left right).line p),
    fun p sub => (data.read.natural ((compare data mark left right).line p) sub.lift.lift).trans
      (congrArg data.read.apply ((compare data mark left right).natural p sub))⟩

theorem proofSquare_end (side : Bool) :
    (proofSquare data mark left right).thenMap (endpoint (paths (Binder.codes code).scope) side) =
      (if side then right.line else left.line).thenMap (applyPaths data.read) := by
  apply Map.equal_of_apply_eq
  intro d p
  exact (data.read.natural ((compare data mark left right).line p) (CubeSub.close side).lift).trans
    (congrArg (fun m => data.read.apply (m.apply p)) (compare_end data mark left right side))

theorem proofSquare_fixed (side : Bool) {d : Nat} (p : A.At d) :
    (endpoint (Binder.codes code).scope side).apply ((proofSquare data mark left right).apply p) =
      (Binder.codes code).scope.restrict ((if side then last else first).apply p) CubeSub.weaken := by
  change (Binder.codes code).scope.restrict (data.read.apply ((compare data mark left right).line p)) (CubeSub.close side) = _
  have reads : (if side then data.after else data.before).thenMap data.read = if side then last else first := by
    cases side
    · exact data.first_exact
    · exact data.last_exact
  exact (data.read.natural ((compare data mark left right).line p) (CubeSub.close side)).trans
    ((congrArg data.read.apply (compare_face data mark left right side p)).trans
      ((data.read.natural ((if side then data.after else data.before).apply p) CubeSub.weaken).symm.trans
        (congrArg (fun map => (Binder.codes code).scope.restrict (map.apply p) CubeSub.weaken) reads)))

section Composed

open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeComposedMatchingProofMotion (Reads observations)

variable {B : Context.{u}} {P : Prefix B} {arity : Shape P.paths}
  {X Y Z : (P.adjoinUniverse arity).models.Obj} (f : (P.adjoinUniverse arity).models.Hom X Y)
  (g : (P.adjoinUniverse arity).models.Hom Y Z)
  (reads : Reads f g previous first last)
  (firstMarked : (P.adjoinUniverse arity).Marked f) (secondMarked : (P.adjoinUniverse arity).Marked g)
  (alternative : Complete (observations f g reads secondMarked))

/-- Compare another lift of the computed two-mark request to the original selected lift of that request. -/
def composedSquare : Map A (paths (paths (Binder.codes code).scope)) :=
  let passed := Classical.choice firstMarked.2
  let expected := observations f g reads secondMarked
  proofSquare expected passed (canonical expected passed) alternative

theorem composedSquare_fixed (side : Bool) {d : Nat} (p : A.At d) :
    (endpoint (Binder.codes code).scope side).apply ((composedSquare f g reads firstMarked secondMarked alternative).apply p) =
      (Binder.codes code).scope.restrict ((if side then last else first).apply p) CubeSub.weaken :=
  proofSquare_fixed _ _ _ alternative side p

end Composed

end
end NatCubical.Glue.Sections.SignatureNativeMatchingProofCoherence

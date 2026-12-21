import CubicalSignatureNativeClockEndpoints
import CubicalSignatureNativePrefixRelativeMapSpaces
import CubicalSignatureNativePointedEndpointFilling

namespace NatCubical.Glue.Sections.SignatureNativeRelativeSectionCubes

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureAlgebraMapCubes (Parameters forget)
open SignatureNativePrefixRelativeMapSpaces (Space)
open SignatureNativeGuardedCellFilling (pullFace faceContext inclusion extend extend_over extend_on_face)
open SignatureNativeClockEndpoints (clockGuard_iff readSign readSign_end readSign_restrict newestClock_close newestClock_lift)
open SignatureNativePathInputRule (Clock clockGuard newestClock)
open RelativeMapHomotopy (endPosition)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths (paths)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPathFibration
  (relativeEndsMap RelativeEnds)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {A E Q : Presheaf.{u}} {projection : Map E Q}
  (uniform : UniformFillers (over := projection) Cofibrations.original) (base : Map A Q)

def exterior {rank : Nat} (face : Extent rank) (allowed : Cofibrations.original.allows face) :
    CofibrantParameterFace Cofibrations.original (Parameters A rank) :=
  CofibrantParameterFace.ofExtent face allowed ⟨Prod.snd, fun _ _ => rfl⟩

variable {rank : Nat} {face : Extent rank} (allowed : Cofibrations.original.allows face)
  (boundary : Map (faceContext (exterior (A := A) face allowed)) E)
  (over : boundary.thenMap projection = (inclusion (exterior (A := A) face allowed)).thenMap ((forget A rank).thenMap base))

/-- Any compatible original exterior face of a cube of sections can be
    completed, with the entire section lying over the same base map. -/
def fill : {value : Map (Parameters A rank) E // value.thenMap projection = (forget A rank).thenMap base} :=
  ⟨extend (exterior face allowed) uniform ((forget A rank).thenMap base) boundary over,
    extend_over (exterior face allowed) uniform ((forget A rank).thenMap base) boundary over⟩

theorem fill_reads : (inclusion (exterior (A := A) face allowed)).thenMap (fill uniform base allowed boundary over).val = boundary :=
  extend_on_face (exterior face allowed) uniform ((forget A rank).thenMap base) boundary over

section Paths

variable (left right : Map A E) (leftOver : left.thenMap projection = base) (rightOver : right.thenMap projection = base)

private def clock : Map (Parameters A 1) Clock.{u} := ⟨fun point => ⟨point.2⟩, fun _ _ => rfl⟩
private abbrev signed := pullFace clockGuard.{u} (clock (A := A))

private def ends : Map (faceContext (signed (A := A))) E where
  apply point := (if readSign point.val.2 then right else left).apply point.val.1
  natural point sub := by
    have stable := readSign_restrict.{u} point.val.2 point.property sub
    change E.restrict ((if readSign point.val.2 then right else left).apply point.val.1) sub =
      (if readSign ((representable 1).restrict point.val.2 sub) then right else left).apply (A.restrict point.val.1 sub)
    rw [stable]
    exact (if readSign point.val.2 then right else left).natural point.val.1 sub

include leftOver rightOver in
private theorem ends_over : (ends left right).thenMap projection = (inclusion signed).thenMap ((forget A 1).thenMap base) := by
  apply Map.equal_of_apply_eq
  intro d point
  change projection.apply ((if readSign point.val.2 then right else left).apply point.val.1) = base.apply point.val.1
  split
  · exact congrArg (fun map => map.apply point.val.1) rightOver
  · exact congrArg (fun map => map.apply point.val.1) leftOver

private abbrev pathFill := extend signed uniform ((forget A 1).thenMap base) (ends left right)
  (ends_over base left right leftOver rightOver)

/-- The two prescribed full sections are joined directly by one
    relative path over the original base, with no intermediate section. -/
def join : RelativeMapHomotopy base projection where
  line {d} point := (pathFill uniform base left right leftOver rightOver).apply (A.restrict point CubeSub.weaken, newestClock d)
  lineAt {d} point :=
    (congrArg (fun map => map.apply (A.restrict point CubeSub.weaken, newestClock d))
      (extend_over signed uniform ((forget A 1).thenMap base) (ends left right) (ends_over base left right leftOver rightOver))).trans
        (base.natural point CubeSub.weaken).symm
  natural {_ _} point sub := ((pathFill uniform base left right leftOver rightOver).natural _ sub.lift).trans
    (congrArg (pathFill uniform base left right leftOver rightOver).apply
      (Prod.ext (restrict_weaken_lift A point sub) (newestClock_lift sub)))

theorem join_end (side : Bool) :
    ((join uniform base left right leftOver rightOver).atEnd side).value = if side then right else left := by
  apply Map.equal_of_apply_eq
  intro d point
  let start : (Parameters A 1).At (d+1) := (A.restrict point CubeSub.weaken, newestClock d)
  let signedPoint : (Parameters A 1).At d := (point, endPosition side)
  have selected : signed.Holds signedPoint := (clockGuard_iff.{u} (endPosition side)).mpr ⟨side, rfl⟩
  have restricted : (Parameters A 1).restrict start (CubeSub.close side) = signedPoint :=
    Prod.ext (restrict_weaken_close A point side) (newestClock_close d side)
  have reached := (pathFill uniform base left right leftOver rightOver).natural start (CubeSub.close side)
  have faceReads := congrArg (fun map => map.apply ⟨signedPoint, selected⟩)
    (extend_on_face signed uniform ((forget A 1).thenMap base) (ends left right) (ends_over base left right leftOver rightOver))
  exact reached.trans ((congrArg (pathFill uniform base left right leftOver rightOver).apply restricted).trans
    (faceReads.trans (congrArg (fun value => (if value then right else left).apply point) (readSign_end side))))

end Paths

/-- Follow the whole path through an evaluation over a commuting base
    square, keeping the comparison over the prescribed result base. -/
def evaluate {V W : Presheaf.{u}} {overV : Map V W} (line : RelativeMapHomotopy base projection)
    (read : Map E V) (index : Map Q W) (square : read.thenMap overV = projection.thenMap index) :
    RelativeMapHomotopy (base.thenMap index) overV where
  line point := read.apply (line.line point)
  lineAt point := (congrArg (fun map => map.apply (line.line point)) square).trans
    ((congrArg index.apply (line.lineAt point)).trans (index.natural (base.apply point) CubeSub.weaken).symm)
  natural point sub := (read.natural (line.line point) sub.lift).trans (congrArg read.apply (line.natural point sub))

theorem evaluate_end {V W : Presheaf.{u}} {overV : Map V W} (line : RelativeMapHomotopy base projection)
    (read : Map E V) (index : Map Q W) (square : read.thenMap overV = projection.thenMap index) (side : Bool) :
    ((evaluate base line read index square).atEnd side).value = (line.atEnd side).value.thenMap read :=
  Map.equal_of_apply_eq fun point => read.natural (line.line point) (CubeSub.close side)

abbrev pathMap (line : RelativeMapHomotopy base projection) : Map A (paths E) := ⟨line.line, line.natural⟩

variable (first next : RelativeMapHomotopy base projection)
  (sameEnds : ∀ side, (first.atEnd side).value = (next.atEnd side).value)

include sameEnds in
private theorem sameRequest : (pathMap base next).thenMap (relativeEndsMap projection) =
    (pathMap base first).thenMap (relativeEndsMap projection) := by
  apply Map.equal_of_apply_eq
  intro d point
  apply RelativeEnds.ext projection
  · exact (next.lineAt point).trans (first.lineAt point).symm
  · exact funext fun side => congrArg (fun map : Map A E => map.apply point) (sameEnds side).symm

/-- Two comparison lines with the same two endpoints have a whole
    comparison in the relative path display fixing both endpoints. -/
def parallel : RelativeMapHomotopy ((pathMap base first).thenMap (relativeEndsMap projection)) (relativeEndsMap projection) :=
  join (SignatureNativePointedEndpointFilling.relativeEndsUniform projection uniform) _
    (pathMap base first) (pathMap base next) rfl (sameRequest base first next sameEnds)

theorem parallel_end (side : Bool) :
    ((parallel uniform base first next sameEnds).atEnd side).value =
      if side then pathMap base next else pathMap base first :=
  join_end (SignatureNativePointedEndpointFilling.relativeEndsUniform projection uniform) _
    (pathMap base first) (pathMap base next) rfl (sameRequest base first next sameEnds) side

end
end NatCubical.Glue.Sections.SignatureNativeRelativeSectionCubes

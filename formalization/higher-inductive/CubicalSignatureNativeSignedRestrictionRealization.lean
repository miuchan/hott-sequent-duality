import CubicalSignatureNativeSignedRestrictionMatching
import CubicalSignatureNativeSignedCartesianRealignment

namespace NatCubical.Glue.Sections.SignatureNativeSignedRestrictionRealization

open SignatureIdentityCompiler (Context)
open SignatureNativeCodeLinePullbacks (Cylinder)
open SignatureNativeFixedCodeLineTransport (Line Move)
open SignatureNativeUniverseRoofs (Model Arrow Marked)
open SignatureNativeSignedRestriction
  (Inclusions AtSigns display embed insert insertLift factor uniformProjection)
open SignatureNativeSignedRestrictionMatching (Chart)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {A : Context.{u}} {ends : Bool → Model A} {Y : Line ends} {ambient : Model (Cylinder A)}
  (boundary : Inclusions ambient ends) (map : Arrow ambient Y.whole)
  (reads : ∀ side {d : Nat} (p : (ends side).family.total.At d),
    map.value.apply ((boundary side).value.apply p) = (Y.include side).value.apply p)
  (filling : UniformFillers (over := map.value) Cofibrations.original)

include reads in
private theorem bound_injective (side : Bool) {d : Nat} : Function.Injective (@(boundary side).value.apply d) :=
  fun a b eq => Line.include_injective Y side ((reads side a).symm.trans
    ((congrArg map.value.apply eq).trans (reads side b)))

private abbrev boundLift (side : Bool) := insertLift boundary side (fun eq => bound_injective boundary map reads side eq)
private abbrev uniform := uniformProjection boundary map reads filling

private def restricted : Model (Cylinder A) := by
  have exactProjection : ((embed boundary).thenFamily map).value.thenMap Y.whole.family.projection =
      (display boundary).projection :=
    Map.equal_of_apply_eq fun p => map.over ((embed boundary).value.apply p)
  exact ⟨display boundary, exactProjection ▸ DependentSum.composedKan Y.whole.kan (uniform boundary map reads filling).kan⟩

private abbrev chart := SignatureNativeSignedCartesianRealignment.chart (restricted boundary map reads filling)
  (insert boundary) (boundLift boundary map reads)

/-- With a uniform projection to an exact signed line, the ambient
signed restriction itself has the original endpoint families and Kan
operations on the nose. -/
def line : Line ends :=
  SignatureNativeSignedCartesianRealignment.line (restricted boundary map reads filling)
    (insert boundary) (boundLift boundary map reads)

private theorem chart_over {d : Nat} (p : (line boundary map reads filling).whole.family.total.At d) :
    ((chart boundary map reads filling).forward.apply p).1 = p.1 :=
  congrArg (fun f => f.apply p) (SignatureNativeSignedCartesianRealignment.chart_over
    (restricted boundary map reads filling) (insert boundary) (boundLift boundary map reads))

private def read : Arrow (line boundary map reads filling).whole ambient :=
  ⟨(chart boundary map reads filling).forward.thenMap (embed boundary).value, chart_over boundary map reads filling⟩

private theorem read_signed (side : Bool) {d : Nat} (p : (ends side).family.total.At d) :
    (read boundary map reads filling).value.apply (((line boundary map reads filling).include side).value.apply p) =
      (boundary side).value.apply p :=
  congrArg (embed boundary).value.apply
    (SignatureNativeSignedCartesianRealignment.include_reads (restricted boundary map reads filling)
      (insert boundary) (boundLift boundary map reads) side p)

def signedChart : Chart (line boundary map reads filling) ambient where
  boundaries := boundary
  read := read boundary map reads filling
  read_signed := read_signed boundary map reads filling
  injective := fun {_} {p q} same =>
    let e := chart boundary map reads filling
    (e.backward_forward p).symm.trans ((congrArg e.backward.apply
      (SignatureNativeSignedRestriction.embed_injective boundary same)).trans (e.backward_forward q))
  name p fits := (chart boundary map reads filling).backward.apply (SignatureNativeSignedRestriction.take boundary p fits)
  name_reads _ _ := congrArg (embed boundary).value.apply ((chart boundary map reads filling).forward_backward _)

def projection : Move ends (line boundary map reads filling) Y where
  whole := (read boundary map reads filling).thenFamily map
  signed side := Map.equal_of_apply_eq fun p =>
    (congrArg map.value.apply (read_signed boundary map reads filling side p)).trans (reads side p)

def projectionUniform : UniformFillers (over := (projection boundary map reads filling).whole.value) Cofibrations.original :=
  let e := chart boundary map reads filling
  UniformFillers.retract (larger := ((embed boundary).thenFamily map).value) {
    intoDomain := e.forward
    backDomain := e.backward
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare _ := rfl
    backSquare p := congrArg (fun point => map.value.apply ((embed boundary).value.apply point)) (e.forward_backward p)
    domainCancel := e.backward_forward
    baseCancel _ := rfl } (uniform boundary map reads filling)

end
end NatCubical.Glue.Sections.SignatureNativeSignedRestrictionRealization

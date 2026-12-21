import CubicalSignatureNativeKanArgumentGraphTransport
import CubicalSignatureNativeNonSingletonEndpointUniformExample

namespace NatCubical.Glue.Sections.SignatureNativeKanGraphNonregular

open BoundSides (CubeSub)
open VertexLabelKernel (Vertex vertexSub pre vertex_square)
open SignatureIdentityCompiler (Context)
open SignatureNativeNonSingletonEndpointUniformExample (labels)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (indices)
open SignatureNativePrefixDisplayPresentation (native)
open SignatureNativeArgumentGraphContraction (OldArguments addAt)
open SignatureNativeKanArgumentGraphTransport (transportBody)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint constant relativeLowerUniform)

noncomputable section
set_option maxHeartbeats 1900000

variable (A : Context.{0})

private def setFree {d : Nat} (extent : Extent d) (value : (labels A).family.total.At d) :
    (labels A).family.total.At d := by
  classical
  exact ⟨value.1, fun vertex => if extent.holds (vertexSub vertex) then value.2 vertex else true⟩

private theorem setFree_natural {d e : Nat} (extent : Extent d) (value : (labels A).family.total.At d) (sub : CubeSub d e) :
    (labels A).family.total.restrict (setFree A extent value) sub =
      setFree A (extent.pull sub) ((labels A).family.total.restrict value sub) := by
  classical
  refine Sigma.ext (show A.restrict value.1 sub = A.restrict value.1 sub from rfl) (heq_of_eq ?_)
  funext vertex
  have same := extent.congruent (vertex_square sub vertex)
  change (if extent.holds (vertexSub (pre sub vertex)) then value.2 (pre sub vertex) else true) =
    (if extent.holds (sub.thenDo (vertexSub vertex)) then value.2 (pre sub vertex) else true)
  by_cases visible : extent.holds (vertexSub (pre sub vertex))
  · rw [ite_eq_left visible, ite_eq_left (same.mpr visible)]
  · rw [ite_eq_right visible, ite_eq_right (fun yes => visible (same.mp yes))]

private theorem setFree_full {d : Nat} (extent : Extent d) (value : (labels A).family.total.At d)
    (full : extent.holds CubeSub.identity) : setFree A extent value = value := by
  classical
  refine Sigma.ext (show value.1 = value.1 from rfl) (heq_of_eq ?_)
  funext vertex
  have visible := extent.stable full (vertexSub vertex)
  rw [cube_left_identity] at visible
  exact ite_eq_left visible

/-- An ordinary chosen Kan operation may set every unconstrained new
    vertex to true, while agreeing with the exact original side data. -/
def kan : Kan Cofibrations.original (labels A).family.projection where
  compose box allowed := setFree A box.extent ((labels A).kan.compose box allowed)
  atUpper box allowed := (labels A).kan.atUpper box allowed
  natural box allowed sub := (setFree_natural A box.extent ((labels A).kan.compose box allowed) sub).trans
    (congrArg (setFree A (box.extent.pull sub)) ((labels A).kan.natural box allowed sub))
  full box allowed active := (setFree_full A box.extent ((labels A).kan.compose box allowed) active).trans
    ((labels A).kan.full box allowed active)

private abbrev Requests := (endpoint A false).pullback (labels A).family.projection

private def emptyWall (d : Nat) : Wall (labels A).family.total (Extent.empty d) where
  value _ active := (Extent.empty_elim active).elim
  natural _ _ active _ := (Extent.empty_elim active).elim
  congruent _ active _ := (Extent.empty_elim active).elim

private def emptyBox {d : Nat} (request : (Requests A).At d) : Box (labels A).family.projection d where
  parameter := request.val.2
  extent := Extent.empty d
  cap := request.val.1
  side := emptyWall A d
  capAt := request.property.symm
  sideAt _ active := (Extent.empty_elim active).elim
  lower _ active := (Extent.empty_elim active).elim

/-- The selected lower-path lift under this valid ordinary Kan operation
    always returns a true label when there are no prescribed walls. -/
theorem selected_upper {d : Nat} (request : (Requests A).At d) (vertex : Vertex d) :
    ((endpoint (labels A).family.total true).apply
      ((relativeLowerUniform (labels A).family.projection (kan A)).contractedFibres.centre.apply request)).2 vertex = true := by
  classical
  have reads := congrArg (fun point : (labels A).family.total.At d => point.2 vertex)
    ((kan A).cchmFilling.upper (emptyBox A request) (Extent.empty_allowed d))
  exact reads.trans (ite_eq_right Extent.empty_elim)

/-- A false lower cap over a literal stationary base path is sent to true
    by the chosen whole lower-path lift of this ordinary Kan operation. -/
theorem stationary_false_cap (parameter : A.At 0) :
    let cap : (labels A).family.total.At 0 := ⟨parameter, fun _ => false⟩
    let request : (Requests A).At 0 := ⟨(cap, (constant A).apply parameter),
      restrict_weaken_close A parameter false⟩
    (endpoint (labels A).family.total true).apply
        ((relativeLowerUniform (labels A).family.projection (kan A)).contractedFibres.centre.apply request) ≠ cap := by
  intro cap request same
  exact Bool.noConfusion ((selected_upper A request Fin.elim0).symm.trans
    (congrArg (fun point : (labels A).family.total.At 0 => point.2 Fin.elim0) same))

section Native

variable {B : Context.{0}} (P : Prefix B) {X Y : P.models.Obj} (f : P.models.Hom X Y)
  {Q : Context.{0}} (request : Map Q ((indices P.paths).space X))

private abbrev Apex := ((native P.paths).family (P.paths f).apex).family.total
private abbrev graphValue := ((native P.paths).endpoint.change (P.paths f).graph).value
private abbrev oldArgument := ((native P.paths).family X).family.projection.pullbackForget request

/-- Use the false Boolean table on every actually drawn graph argument. -/
def falseBoundary : Map (OldArguments P request) (labels (Apex P f)).family.total where
  apply point := ⟨(graphValue P f).apply ((oldArgument P request).apply point), fun _ => false⟩
  natural point sub := Sigma.ext (((oldArgument P request).thenMap (graphValue P f)).natural point sub) HEq.rfl

/-- The actual body extension induced by ordinary Kan transport need not
    reproduce its original graph boundary strictly, even on a vertex. -/
theorem native_transport_changes_graph (point : (OldArguments P request).At 0) :
    let body := transportBody P f request (labels (Apex P f)).family.projection (falseBoundary P f request)
      rfl (kan (Apex P f))
    body.apply ((addAt P f request).apply point) ≠ (falseBoundary P f request).apply point := by
  intro body same
  have reads : (body.apply ((addAt P f request).apply point)).2 Fin.elim0 = true :=
    selected_upper (Apex P f) _ Fin.elim0
  exact Bool.noConfusion (reads.symm.trans
    (congrArg (fun value : (labels (Apex P f)).family.total.At 0 => value.2 Fin.elim0) same))

end Native

end
end NatCubical.Glue.Sections.SignatureNativeKanGraphNonregular

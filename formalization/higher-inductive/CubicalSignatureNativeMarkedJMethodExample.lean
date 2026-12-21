import CubicalSignatureNativeMarkedJMethodComparison
import CubicalSignatureNativeNonSingletonEndpointUniformExample
import CubicalSignatureNativeCheckedTwoPointsFree

namespace NatCubical.Glue.Sections.SignatureNativeMarkedJMethodExample

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeNonSingletonEndpointUniformExample (labels collapse collapse_marked different_labels)
open SignatureNativeMarkedJMethodComparison (MethodReads methodPath)
open SignatureNativeBasedJMethodPathTransport (MethodPath jComparison)
open BasedIdentity (Motive PointedFamily PointedMap)

noncomputable section

variable {B : Context.{0}} {P : Prefix B} {scope : Scope.{0}} (site : Site P.paths scope) (X : P.models.Obj)

private abbrev A := site.input.space X

private def pointed : PointedFamily (A site X) where
  total := A site X
  over := Map.identityMap _
  point := Map.identityMap _
  atPoint _ := rfl

private def identity : PointedMap (pointed site X) (pointed site X) (Map.identityMap _) :=
  ⟨FamilyMap.identityFamily _, fun _ => rfl⟩

private def label (K : Context.{0}) (bit : Bool) : Map K (labels K).family.total where
  apply point := ⟨point, fun _ => bit⟩
  natural _ _ := rfl

/-- Both motives have exactly the original chosen native operations.
    Their written reflexivity values use different Boolean labels. -/
def motive (bit : Bool) : Motive (pointed site X) where
  total := (labels (pointed site X).based).family.total
  over := (labels (pointed site X).based).family.projection
  kan := (labels (pointed site X).based).kan
  method := (pointed site X).reflexivity.thenMap (label _ bit)
  atMethod _ := rfl

private def value : FamilyMap (motive site X false).over (motive site X true).over (identity site X).basedMap :=
  ⟨Map.identityMap _, fun _ => rfl⟩

private def reads : MethodReads (collapse site X) (value site X) where
  parameter := Map.identityMap _
  first := label (A site X) false
  last := label (A site X) true
  firstOver := rfl
  lastOver := rfl
  common := rfl
  reader := ⟨fun point => ⟨(pointed site X).reflValue point.1, point.2⟩,
    fun point sub => Sigma.ext ((pointed site X).reflexivity.natural point.1 sub) HEq.rfl⟩
  baseRead := (pointed site X).reflexivity
  readerOver := rfl
  parameterRead := rfl
  transported := rfl
  target := rfl

/-- The actual original native collapse mark supplies a comparison of
    the reflexivity methods and therefore a relative comparison of J. -/
def comparison : MethodPath (identity site X) (motive site X false) (motive site X true) :=
  methodPath (collapse site X) (collapse_marked site X) (value site X) (reads site X)

theorem method_endpoints_distinct (point : (A site X).At 0) :
    ((comparison site X).method.atEnd false).value.apply point ≠
      ((comparison site X).method.atEnd true).value.apply point := by
  rw [(comparison site X).transported, (comparison site X).chosen]
  exact different_labels (A := (pointed site X).based) ((pointed site X).reflValue point)

def jPath := jComparison (comparison site X)

section Discrete

private abbrev discrete := SignatureNativeCheckedTwoPointsFree.labels (A site X)
private abbrev discreteModel : (P.adjoinUniverse site.input).models.Obj := ⟨X, discrete site X⟩

/-- Even the original marked identity supplies no method path between
    different discrete labels. The common later observation cannot be
    omitted without a substitute for this compatibility. -/
theorem marked_identity_no_method_path (point : (A site X).At 0) :
    (P.adjoinUniverse site.input).Marked ((P.adjoinUniverse site.input).models.id (discreteModel site X)) ∧
      ¬ ∃ line : RelativeMapHomotopy (Map.identityMap _) (discrete site X).family.projection,
        (line.atEnd false).value = SignatureNativeCheckedTwoPointsFree.label (A site X) false ∧
        (line.atEnd true).value = SignatureNativeCheckedTwoPointsFree.label (A site X) true := by
  refine ⟨(P.adjoinUniverse site.input).identityMarked (discreteModel site X), ?_⟩
  rintro ⟨line, left, right⟩
  have leftBit : (line.line point).2.down = false :=
    congrArg (fun map => (map.apply point).2.down) left
  have rightBit : (line.line point).2.down = true :=
    congrArg (fun map => (map.apply point).2.down) right
  exact Bool.noConfusion (leftBit.symm.trans rightBit)

end Discrete

end
end NatCubical.Glue.Sections.SignatureNativeMarkedJMethodExample

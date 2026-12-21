import CubicalSignatureCocycleMarkedRefinements
import CubicalSignatureNativeNonSingletonEndpointUniformExample
import CubicalSignatureNativeGuardedVerticalRoofFibres
import CubicalSignatureAdaptiveRoofUnitHomotopy
import CubicalSignatureMarkedComma

namespace NatCubical.Glue.Sections.SignatureNativeMarkedRoofCofinalityObstruction

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Morphism external)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixUniverseModels (matchingMap matchingTarget)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativeNonSingletonEndpointUniformExample (withLabels withUnit collapse collapse_marked)
open SignatureNativeGuardedVerticalRoofFibres (no_contraction_of_observation)
open SignatureCocycleNerveInitiality (Contraction constant)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open RoofNerves GuardedCarrierReflection

noncomputable section

private abbrev base : Context.{0} := onePoint.{1}
private abbrev native := Prefix.native base

private def site : Site native.paths (Scope.empty base) where
  input := external native.paths base
  generated := .fixed _
  parameter := Morphism.id _
  chart _ := Map.identityMap _
  over _ := rfl

private abbrev old := native.adjoinUniverse site.input
private abbrev seed := native.terminal.obj
private abbrev source := withUnit site seed
private abbrev target := withLabels site seed

private abbrev all := Cocycle.category (D := old.models) old.Marked source target
private abbrev marked := SignatureCocycleMarkedRefinements.category old.Marked old.hypercovers source target
private abbrev forget := SignatureCocycleMarkedRefinements.include_ old.Marked old.hypercovers source target

private def select (label : Bool) : old.models.Hom source target where
  old := native.models.id seed
  value := ⟨⟨fun member => ⟨member.1, fun _ => label⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

/-- The two literal right maps are different constant labels in the
    same selected target family, with the original marked left leg. -/
def vertex (label : Bool) : all.Obj := ⟨source, old.models.id source, select label, old.identityMarked source⟩

def common : all.Obj := ⟨target, collapse site seed, old.models.id target, collapse_marked site seed⟩

private def toCommon (roof : all.Obj) : all.Hom roof common where
  value := roof.right
  left := (old.terminal.unique (old.models.thenDo roof.right (collapse site seed))).trans (old.terminal.unique roof.left).symm
  right := old.models.then_id roof.right

/-- The receiving roof with right identity is terminal in the entire
    original earlier refinement category. -/
def originalContraction : Contraction all :=
  ⟨common, .step (Nerve.transformationHomotopy {
    component := toCommon
    natural {first _next} move := Cocycle.Refinement.ext old.Marked (move.right.trans (old.models.then_id first.right).symm) })⟩

def originalPath : Nerve.EdgePath all (vertex false) (vertex true) :=
  .thenPath (.edge (toCommon (vertex false))) (.backward (toCommon (vertex true)))

private theorem suppliesVertex {X Y : old.models.Obj} (f : old.models.Hom X Y) (cover : old.Marked f)
    (value : Y.family.family.total.At 0) : ∃ preimage : X.family.family.total.At 0, f.value.value.apply preimage = value := by
  have fills := Classical.choice cover.2
  let demand : (matchingTarget f).At 0 := ⟨(value, PUnit.unit), Subsingleton.elim (α := PUnit.{2}) _ _⟩
  let preimage := fills.contractedFibres.centre.apply demand
  exact ⟨preimage, congrArg (fun q => q.val.1) (fills.contractedFibres.sectionAt demand)⟩

/-- Remember whether the right image contains a member with true label
    at an actual zero-dimensional probe. -/
def seesTrue (roof : all.Obj) : Prop :=
  ∃ value : roof.apex.family.family.total.At 0, (roof.right.value.value.apply value).2 Fin.elim0 = true

private theorem observation {first next : marked.Obj} (arrow : marked.Hom first next) : seesTrue first = seesTrue next := by
  have reads (point : first.apex.family.family.total.At 0) :
      next.right.value.value.apply (arrow.val.value.value.value.apply point) = first.right.value.value.apply point :=
    congrArg (fun move => move.value.value.apply point) arrow.val.right
  apply propext
  constructor
  · rintro ⟨point, trueAt⟩
    exact ⟨arrow.val.value.value.value.apply point, (congrArg (fun value => value.2 Fin.elim0) (reads point)).trans trueAt⟩
  · rintro ⟨point, trueAt⟩
    obtain ⟨preimage, readsPreimage⟩ := suppliesVertex arrow.val.value arrow.property point
    exact ⟨preimage, ((congrArg (fun value => value.2 Fin.elim0) ((reads preimage).symm.trans
      (congrArg next.right.value.value.apply readsPreimage)))).trans trueAt⟩

private theorem falseVertex : ¬ seesTrue (vertex false) := by
  rintro ⟨point, shows⟩
  exact Bool.noConfusion shows

private theorem trueVertex : seesTrue (vertex true) := ⟨⟨PUnit.unit, PUnit.unit⟩, rfl⟩

private theorem path_observation {first next : marked.Obj} (path : Nerve.EdgePath marked first next) :
    seesTrue first = seesTrue next := by
  induction path with
  | constant _ => rfl
  | edge arrow => exact observation arrow
  | backward arrow => exact (observation arrow).symm
  | thenPath _ _ left right => exact left.trans right

/-- The same two original roofs lie in distinct components of the
    original marked-refinement category. Thus its inclusion into all
    earlier refinements fails even to reflect path components. -/
theorem no_marked_path : ¬ Nonempty (Nerve.EdgePath marked (vertex false) (vertex true)) := by
  rintro ⟨matchPath⟩
  exact falseVertex ((path_observation matchPath).mpr trueVertex)

private abbrev under := MarkedComma.category forget (vertex false)

private def fromIdentity : under.Obj := ⟨vertex false, all.id (vertex false)⟩
private def fromCommon : under.Obj := ⟨common, toCommon (vertex false)⟩

private theorem commonTrue : seesTrue common := ⟨⟨PUnit.unit, fun _ => true⟩, rfl⟩

/-- The exact comma tested by finality of the marked inclusion already
    fails to contract at the false-label roof. -/
theorem no_finality_comma : ¬ Nonempty (Contraction under) :=
  no_contraction_of_observation (fun (value : under.Obj) => (ULift.up (seesTrue value.model) : ULift.{1} Prop))
    (fun move => congrArg ULift.up (observation move.val))
    (a := fromIdentity) (b := fromCommon) (fun same => falseVertex ((congrArg ULift.down same).mpr commonTrue))

end
end NatCubical.Glue.Sections.SignatureNativeMarkedRoofCofinalityObstruction

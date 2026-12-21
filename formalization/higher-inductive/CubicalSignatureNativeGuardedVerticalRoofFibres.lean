import CubicalSignatureNativeGuardedChoiceNerve
import CubicalSignatureNativeGuardedStationaryFieldPaths

namespace NatCubical.Glue.Sections.SignatureNativeGuardedVerticalRoofFibres

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointPathNames (Naming)
open SignatureNativePrefixGuardedEndpoints (Rule Model EarlierRoof GuardedRoof Choices strictFibre legMap legRequest leg_wall
  jointMap jointRequest joint_wall)
open SignatureNativeGuardedChoiceNerve (Object Refinement)
open SignatureNativeGuardedRefinementChoices (inputMap)
open SignatureNativeGuardedStationaryFieldPaths (Field model lowerRoof rightValue_diff)
open SignatureNativeGuardedCellCorners (choiceUniform choice_whole choice_guard fixedChoices fixedRequest onePoint)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open BrownDenominators (ContractedFibres UniformFillers)
open SignatureCocycleNerveInitiality (Contraction constant)
open GuardedHomotopyZigzags (SimplicialZigzag)
open RoofNerves

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {D : Shape old.paths} {entry : Endpoint D} {motion : Motions entry}
  {rule : Rule entry motion} {source target : Model rule}

variable (roof : EarlierRoof source target) (rank : Nat)

abbrev Move (a b : (Choices source target roof).At rank) :=
  {f : Refinement (⟨roof, a⟩ : Object source target rank) ⟨roof, b⟩ //
    f.old = Cocycle.Refinement.identity old.Marked roof}

/-- The strict fibre uses the original refinements over the older identity.
    The endpoints and both strict outgoing roof triangles are retained. -/
def category : SortCategory where
  Obj := (Choices source target roof).At rank
  Hom := Move roof rank
  id chosen := ⟨Refinement.id ⟨roof, chosen⟩, rfl⟩
  thenDo first next := ⟨first.val.compose next.val, by
    change Cocycle.Refinement.compose old.Marked first.val.old next.val.old = _
    rw [first.property, next.property]
    exact Cocycle.Refinement.ext old.Marked (old.models.id_then _)⟩
  id_then f := Subtype.ext (Refinement.ext (old.models.id_then f.val.old.value))
  then_id f := Subtype.ext (Refinement.ext (old.models.then_id f.val.old.value))
  assoc f g h := Subtype.ext (Refinement.ext (old.models.assoc f.val.old.value g.val.old.value h.val.old.value))

/-- A vertical refinement forces literal equality of whole guarded cubes,
    since the old identity acts as the identity on the input and output. -/
theorem endpoints_equal {a b : (category roof rank).Obj} (f : (category roof rank).Hom a b) : a = b := by
  have keeps := f.val.preserves
  change a.val.2.thenMap (entry.change f.val.old.value).value = (inputMap f.val.old rank).thenMap b.val.2 at keeps
  rw [f.property] at keeps
  have param : inputMap (Cocycle.Refinement.identity old.Marked roof) rank = Map.identityMap _ :=
    Map.equal_of_apply_eq fun point => Prod.ext
      (congrArg (fun map => map.apply point.1) (rule.input.change_id roof.apex)) rfl
  change a.val.2.thenMap (entry.change (old.models.id roof.apex)).value = _ at keeps
  rw [entry.map_id, param] at keeps
  exact Subtype.ext (Prod.ext (Subsingleton.elim (α := PUnit.{u+2}) _ _) keeps)

private theorem zigzag_reads {C E : SortCategory.{u+1,u+1}} {α : Type (u+1)} (observe : E.Obj → α)
    (agrees : ∀ {a b}, E.Hom a b → observe a = observe b) {F G : RoofLocalization.Functor C E}
    (path : SimplicialZigzag F G) (x : C.Obj) : observe (F.obj x) = observe (G.obj x) := by
  induction path with
  | refl _ => rfl
  | @step f g homotopy =>
    let source := constant (Nerve.ordinal 1) C x
    let edge := homotopy.value source (Nerve.OrdinalMap.identity 1)
    have access (side : Bool) : edge.obj (if side then 1 else 0) = (if side then g.obj x else f.obj x) := by
      let pick := Nerve.constantTime 0 side
      have restrict := congrArg (fun simplex => simplex.obj 0)
        (homotopy.natural source (Nerve.OrdinalMap.identity 1) pick).symm
      change edge.obj (if side then 1 else 0) = (homotopy.value (Nerve.restrict source pick) pick).obj 0 at restrict
      cases side with
      | false => exact restrict.trans (congrArg (fun simplex => simplex.obj 0) (homotopy.atZero (Nerve.restrict source pick)))
      | true => exact restrict.trans (congrArg (fun simplex => simplex.obj 0) (homotopy.atOne (Nerve.restrict source pick)))
    exact (congrArg observe (access false)).symm.trans
      ((agrees (edge.map (show (Nerve.ordinal 1).Hom 0 1 from ⟨by decide⟩))).trans (congrArg observe (access true)))
  | reverse _ eq => exact eq.symm
  | trans _ _ first next => exact first.trans next

/-- Any observation preserved by strict refinements is constant along
    each component of the genuine simplicial nerve. -/
theorem no_contraction_of_observation {C : SortCategory.{u+1,u+1}} {α : Type (u+1)} (observe : C.Obj → α)
    (agrees : ∀ {a b}, C.Hom a b → observe a = observe b) {a b : C.Obj} (distinct : observe a ≠ observe b) :
    ¬ Nonempty (Contraction C) := by
  rintro ⟨contracted⟩
  exact distinct ((zigzag_reads observe agrees contracted.homotopy a).trans
    (zigzag_reads observe agrees contracted.homotopy b).symm)

/-- The strict fibre of the original category cannot contract in the
    presence of two actual distinct choices over the same earlier roof. -/
theorem no_nerve_contraction {a b : (category roof rank).Obj} (distinct : a ≠ b) :
    ¬ Nonempty (Contraction (category roof rank)) :=
  no_contraction_of_observation id (endpoints_equal roof rank) distinct

section NativeExample

variable {X : old.models.Obj} (first next : Field rule X) (names : Naming entry motion)

abbrev testRoof := SignatureNativeGuardedStationaryUniquenessLimit.testRoof (model first)

variable (uniform : UniformFillers (over := (entry.family X).family.projection) Cofibrations.original)

private theorem apexValue_congr {a b : GuardedRoof source target} (same : a = b) : HEq a.apex.value b.apex.value :=
  same ▸ HEq.rfl

include names uniform in
/-- The two paths with the same lower field yield distinct rank-zero
    objects over one actual marked earlier roof. -/
theorem lower_roofs_no_nerve_contraction (distinct : first.value ≠ next.value) :
    ¬ Nonempty (Contraction (category (testRoof first) 0)) := by
  let chart := strictFibre (model first) (model first) (testRoof first)
  let one := chart.backward ⟨lowerRoof first first names uniform, rfl⟩
  let other := chart.backward ⟨lowerRoof first next names uniform, rfl⟩
  apply no_nerve_contraction (testRoof first) 0 (a := one) (b := other)
  intro same
  have roofs := (chart.forward_back ⟨lowerRoof first first names uniform, rfl⟩).symm.trans
    ((congrArg chart.forward same).trans (chart.forward_back ⟨lowerRoof first next names uniform, rfl⟩))
  have equal := apexValue_congr (congrArg Subtype.val roofs)
  exact rightValue_diff first next names uniform distinct (eq_of_heq equal)

private abbrev face := rule.originalArity.face (testRoof first).apex
private abbrev wall := rule.boundary.map (testRoof first).apex
private abbrev leftMap := legMap (model first) (testRoof first).left
private abbrev leftRequest := legRequest (model first) (testRoof first).left
private abbrev leftCondition := fixedRequest (face first) (leftMap first) (leftRequest first) (wall first)
  (leg_wall (model first) (testRoof first).left)
private abbrev wholeCondition := fixedRequest (face first) (jointMap (model first) (model first) (testRoof first))
  (jointRequest (model first) (model first) (testRoof first)) (wall first)
  (joint_wall (model first) (model first) (testRoof first))
private abbrev OneSide := fixedChoices (face first) (leftMap first) (leftRequest first) (wall first)
  (leg_wall (model first) (testRoof first).left)
private abbrev BothSides := Choices (model first) (model first) (testRoof first)

private def readOne : Map (BothSides first) (OneSide first) where
  apply chosen := ⟨chosen.val, Subtype.ext (Prod.ext
    (Map.equal_of_apply_eq fun point => congrArg (fun map => (map.apply point).val.1)
      (choice_whole (face first) _ (wholeCondition first) chosen))
    (choice_guard (face first) _ (wholeCondition first) chosen))⟩
  natural _ _ := Subtype.ext rfl

private def useTwice : Map (OneSide first) (BothSides first) where
  apply chosen := by
    refine ⟨chosen.val, Subtype.ext (Prod.ext ?_ (choice_guard (face first) _ (leftCondition first) chosen))⟩
    apply Map.equal_of_apply_eq
    intro d point
    have fits := congrArg (fun map => map.apply point) (choice_whole (face first) _ (leftCondition first) chosen)
    exact Subtype.ext (Prod.ext fits fits)
  natural _ _ := Subtype.ext rfl

private abbrev terminal (A : Context.{u}) : Map A onePoint.{u+1} := ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩

/-- On the actual marked roof whose two strict older legs are the same
    lower evaluation, satisfying the first request satisfies both. The
    single original marked comparison gives uniform choice fillers. -/
def lower_roofs_uniform (markedOutput : UniformFillers (over := leftMap first) Cofibrations.original) :
    UniformFillers (over := terminal (BothSides first)) Cofibrations.original :=
  UniformFillers.retract (larger := terminal (OneSide first)) {
    intoDomain := readOne first
    backDomain := useTwice first
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare _ := rfl
    backSquare _ := rfl
    domainCancel _ := Subtype.ext rfl
    baseCancel _ := rfl } (choiceUniform (face first) (leftMap first) (leftCondition first) markedOutput)

include names uniform in
/-- With the original lower comparison uniform, this same native roof
    has contractible exterior choices and a noncontractible strict
    rank-zero nerve. Thus a comparison must use nonvertical old roofs. -/
theorem lower_roofs_comparison_limit (distinct : first.value ≠ next.value)
    (markedOutput : UniformFillers (over := leftMap first) Cofibrations.original) :
    Nonempty (ContractedFibres (terminal (BothSides first))) ∧ ¬ Nonempty (Contraction (category (testRoof first) 0)) :=
  ⟨⟨(lower_roofs_uniform first markedOutput).contractedFibres⟩,
    lower_roofs_no_nerve_contraction first next names uniform distinct⟩

end NativeExample

end
end NatCubical.Glue.Sections.SignatureNativeGuardedVerticalRoofFibres

import CubicalSignatureNativePrefixGuardedRoofComma
import CubicalSignatureNativePrefixGuardedEndpointLimits

namespace NatCubical.Glue.Sections.SignatureNativePrefixGuardedRoofComma

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions projection)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixGuardedEndpoints (Rule Model Arrow EarlierRoof GuardedRoof forgetRoof forgetRefinement
  Apex jointMap choiceApex choicesContracted)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixCodeLinePairMarkedPullback (markedSupport)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback JointlyMonic)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open RoofNerves
open OperationalHypercovers (Cocycle Pullback)
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {D : Shape old.paths} {entry : Endpoint D} {motion : Motions entry}
  {rule : Rule entry motion} {source target : Model rule} {roof : EarlierRoof source target}

section EarlierCone

variable (reference : Factor source target roof) (marked : old.Marked reference.leg.value)
  (factor : Factor source target roof)

abbrev selectedCone := old.markedPullback factor.leg.value reference.leg.value marked
abbrev cone := (selectedCone reference marked factor).val.cone

private abbrev firstValue :=
  (rule.input.change (cone reference marked factor).left).thenMap factor.guarded.apex.value
private abbrev secondValue :=
  (rule.input.change (cone reference marked factor).right).thenMap reference.guarded.apex.value

/-- Compatibility is on the actual selected marked cone in the earlier
    prefix, at its evaluated constructor arity, in the result total over
    the receiving roof. -/
abbrev ConeAgreement :=
  (firstValue reference marked factor).thenMap (entry.change factor.leg.value).value =
    (secondValue reference marked factor).thenMap (entry.change reference.leg.value).value

/-- The actual marked cone is also a roof from the two guarded apexes. -/
def bridge : EarlierRoof factor.guarded.apex reference.guarded.apex :=
  ⟨(cone reference marked factor).apex, (cone reference marked factor).left,
    (cone reference marked factor).right, (selectedCone reference marked factor).property⟩

theorem coneAgreement_of_uniform
    (uniform : UniformFillers (over := jointMap factor.guarded.apex reference.guarded.apex
      (bridge reference marked factor)) Cofibrations.original) :
    ConeAgreement reference marked factor := by
  let earlier := bridge reference marked factor
  let first := factor.guarded.apex
  let second := reference.guarded.apex
  let contract := choicesContracted first second earlier uniform
  let cell := (choiceApex first second earlier).forward (contract.centre.apply (d := 0) PUnit.unit)
  let p := cone reference marked factor
  exact (congrArg (fun map => map.thenMap (entry.change factor.leg.value).value) cell.left).symm.trans
    ((congrArg cell.value.thenMap (entry.map_comp p.left factor.leg.value).symm).trans
      ((congrArg (fun f => cell.value.thenMap (entry.change f).value) p.square).trans
        ((congrArg cell.value.thenMap (entry.map_comp p.right reference.leg.value)).trans
          (congrArg (fun map => map.thenMap (entry.change reference.leg.value).value) cell.right))))

end EarlierCone

/-- To deform the comparison comma, choose one factor with a marked
    comparison. Support and compatibility are checked on its actual old
    marked pullback against each other factor. -/
structure Pairing (source target : Model rule) (roof : EarlierRoof source target) where
  reference : Factor source target roof
  marked : old.Marked reference.leg.value
  baseSupport : old.Supported D
  outputSupport : EndpointSupport old entry
  agreement : ∀ factor : Factor source target roof, ConeAgreement reference marked factor

namespace Pairing

/-- The needed agreement at the earlier marked cones can be obtained
    directly from their actual joint uniform matching operations. -/
def ofUniform (reference : Factor source target roof) (marked : old.Marked reference.leg.value)
    (base : old.Supported D) (output : EndpointSupport old entry)
    (chosen : ∀ factor : Factor source target roof,
      UniformFillers (over := jointMap factor.guarded.apex reference.guarded.apex
        (bridge reference marked factor)) Cofibrations.original) :
    Pairing source target roof :=
  ⟨reference, marked, base, output, fun factor => coneAgreement_of_uniform reference marked factor (chosen factor)⟩

variable (pairing : Pairing source target roof)
  (factor : Factor source target roof)

private abbrev atCone := cone pairing.reference pairing.marked factor
private abbrev totalAt := EndpointSupport.marked old pairing.outputSupport factor.leg.value pairing.reference.leg.value pairing.marked

private def cellValue :
    Map (rule.input.space (atCone pairing factor).apex) (entry.family (atCone pairing factor).apex).family.total :=
  (totalAt pairing factor).lift
    (firstValue pairing.reference pairing.marked factor) (secondValue pairing.reference pairing.marked factor)
    (pairing.agreement factor)

private theorem cell_left :
    (cellValue pairing factor).thenMap (entry.change (atCone pairing factor).left).value =
      firstValue pairing.reference pairing.marked factor :=
  (totalAt pairing factor).lift_left _ _ _

private theorem cell_right :
    (cellValue pairing factor).thenMap (entry.change (atCone pairing factor).right).value =
      secondValue pairing.reference pairing.marked factor :=
  (totalAt pairing factor).lift_right _ _ _

private theorem cell_at_ends {T : Model rule} (leg : old.models.Hom (atCone pairing factor).apex T.old)
    (reads : (cellValue pairing factor).thenMap (entry.change leg).value = (rule.input.change leg).thenMap T.value) :
    ((cellValue pairing factor).thenMap (entry.family (atCone pairing factor).apex).family.projection).thenMap (D.change leg) =
      (rule.result.map (atCone pairing factor).apex).thenMap (D.change leg) :=
  (congrArg (cellValue pairing factor).thenMap ((projection entry motion).natural leg)).trans
    ((congrArg (fun value => value.thenMap (entry.family T.old).family.projection) reads).trans
      ((congrArg (rule.input.change leg).thenMap T.over).trans (rule.result.natural leg).symm))

private theorem cell_guard_at_ends {T : Model rule} (leg : old.models.Hom (atCone pairing factor).apex T.old)
    (reads : (cellValue pairing factor).thenMap (entry.change leg).value = (rule.input.change leg).thenMap T.value) :
    ((rule.includeGuard.map (atCone pairing factor).apex).thenMap (cellValue pairing factor)).thenMap (entry.change leg).value =
      (rule.boundary.map (atCone pairing factor).apex).thenMap (entry.change leg).value :=
  (congrArg (rule.includeGuard.map (atCone pairing factor).apex).thenMap reads).trans
    ((congrArg (fun value => value.thenMap T.value) (rule.includeGuard.natural leg)).trans
      ((congrArg (rule.guard.change leg).thenMap T.onBoundary).trans (rule.boundary.natural leg).symm))

/-- Pair the genuinely compatible guarded values on the computed marked
    cone. The index and the actual face are retained. -/
def cell : Apex factor.guarded.apex pairing.reference.guarded.apex (bridge pairing.reference pairing.marked factor) where
  value := cellValue pairing factor
  index := JointlyMonic.hom_ext
    (markedSupport old D pairing.baseSupport factor.leg.value pairing.reference.leg.value pairing.marked).jointlyMonic
    (cell_at_ends pairing factor (atCone pairing factor).left (cell_left pairing factor))
    (cell_at_ends pairing factor (atCone pairing factor).right (cell_right pairing factor))
  boundary := (totalAt pairing factor).hom_ext
    (cell_guard_at_ends pairing factor (atCone pairing factor).left (cell_left pairing factor))
    (cell_guard_at_ends pairing factor (atCone pairing factor).right (cell_right pairing factor))
  left := cell_left pairing factor
  right := cell_right pairing factor

private abbrev toFirst := (cell pairing factor).strictRoof.left
private abbrev toReference := (cell pairing factor).strictRoof.right

private def pairedRoof : GuardedRoof source target where
  apex := (cell pairing factor).model
  left := (toFirst pairing factor).thenMap factor.guarded.left
  right := (toFirst pairing factor).thenMap factor.guarded.right
  cover := old.composeMarked (selectedCone pairing.reference pairing.marked factor).property factor.guarded.cover

private def firstRef : (After source target).Hom (pairedRoof pairing factor) factor.guarded :=
  ⟨toFirst pairing factor, rfl, rfl⟩

def paired : Factor source target roof :=
  ⟨pairedRoof pairing factor,
    (Before source target).thenDo ((compare source target).map (firstRef pairing factor)) factor.leg⟩

def pairedFirst : (factors source target roof).Hom (paired pairing factor) factor :=
  ⟨firstRef pairing factor, rfl⟩

private theorem triangle {T : old.models.Obj}
    (firstLeg : old.models.Hom factor.guarded.apex.old T)
    (referenceLeg : old.models.Hom pairing.reference.guarded.apex.old T)
    (original : old.models.Hom roof.apex T)
    (readsFirst : old.models.thenDo factor.leg.value original = firstLeg)
    (readsReference : old.models.thenDo pairing.reference.leg.value original = referenceLeg) :
    old.models.thenDo (atCone pairing factor).right referenceLeg =
      old.models.thenDo (atCone pairing factor).left firstLeg :=
  (congrArg ((old.models.thenDo (atCone pairing factor).right)) readsReference.symm).trans
    ((old.models.assoc _ _ _).symm.trans
      ((congrArg (fun f => old.models.thenDo f original) (atCone pairing factor).square.symm).trans
        ((old.models.assoc _ _ _).trans
          (congrArg ((old.models.thenDo (atCone pairing factor).left)) readsFirst))))

private def referenceRef : (After source target).Hom (pairedRoof pairing factor) pairing.reference.guarded :=
  ⟨toReference pairing factor,
    Arrow.ext (triangle pairing factor factor.guarded.left.old pairing.reference.guarded.left.old roof.left
      factor.leg.left pairing.reference.leg.left),
    Arrow.ext (triangle pairing factor factor.guarded.right.old pairing.reference.guarded.right.old roof.right
      factor.leg.right pairing.reference.leg.right)⟩

def pairedReference : (factors source target roof).Hom (paired pairing factor) pairing.reference :=
  ⟨referenceRef pairing factor, Cocycle.Refinement.ext old.Marked (atCone pairing factor).square.symm⟩


section Functoriality

variable {first next : Factor source target roof}
  (arrow : (factors source target roof).Hom first next)

private theorem arrow_agrees :
    old.models.thenDo (old.models.thenDo (atCone pairing first).left arrow.val.value.old) next.leg.value =
      old.models.thenDo (atCone pairing first).right pairing.reference.leg.value :=
  (old.models.assoc _ _ _).trans
    ((congrArg ((old.models.thenDo (atCone pairing first).left))
      (congrArg Cocycle.Refinement.value arrow.property)).trans (atCone pairing first).square)

private def oldArrow : old.models.Hom (atCone pairing first).apex (atCone pairing next).apex :=
  (atCone pairing next).lift
    (old.models.thenDo (atCone pairing first).left arrow.val.value.old)
    (atCone pairing first).right (arrow_agrees pairing arrow)

private theorem oldArrow_left :
    old.models.thenDo (oldArrow pairing arrow) (atCone pairing next).left =
      old.models.thenDo (atCone pairing first).left arrow.val.value.old :=
  (atCone pairing next).lift_left _ _ (arrow_agrees pairing arrow)

private theorem oldArrow_right :
    old.models.thenDo (oldArrow pairing arrow) (atCone pairing next).right = (atCone pairing first).right :=
  (atCone pairing next).lift_right _ _ (arrow_agrees pairing arrow)

private theorem preserves_coordinate {X Z L R : Model rule}
    (change : old.models.Hom X.old Z.old) (firstLeg : Arrow X L) (nextLeg : Arrow Z R) (oldMap : Arrow L R)
    (agree : old.models.thenDo change nextLeg.old = old.models.thenDo firstLeg.old oldMap.old) :
    (X.value.thenMap (entry.change change).value).thenMap (entry.change nextLeg.old).value =
      ((rule.input.change change).thenMap Z.value).thenMap (entry.change nextLeg.old).value := by
  calc
    _ = X.value.thenMap (entry.change (old.models.thenDo change nextLeg.old)).value :=
      congrArg X.value.thenMap (entry.map_comp change nextLeg.old).symm
    _ = X.value.thenMap (entry.change (old.models.thenDo firstLeg.old oldMap.old)).value :=
      congrArg (fun f => X.value.thenMap (entry.change f).value) agree
    _ = (X.value.thenMap (entry.change firstLeg.old).value).thenMap (entry.change oldMap.old).value :=
      congrArg X.value.thenMap (entry.map_comp firstLeg.old oldMap.old)
    _ = ((rule.input.change firstLeg.old).thenMap L.value).thenMap (entry.change oldMap.old).value :=
      congrArg (fun f => f.thenMap (entry.change oldMap.old).value) firstLeg.preserves
    _ = (rule.input.change firstLeg.old).thenMap ((rule.input.change oldMap.old).thenMap R.value) :=
      congrArg (rule.input.change firstLeg.old).thenMap oldMap.preserves
    _ = (rule.input.change (old.models.thenDo firstLeg.old oldMap.old)).thenMap R.value :=
      congrArg (fun f => f.thenMap R.value) (rule.input.change_comp firstLeg.old oldMap.old).symm
    _ = (rule.input.change (old.models.thenDo change nextLeg.old)).thenMap R.value :=
      congrArg (fun f => (rule.input.change f).thenMap R.value) agree.symm
    _ = (rule.input.change change).thenMap ((rule.input.change nextLeg.old).thenMap R.value) :=
      congrArg (fun f => f.thenMap R.value) (rule.input.change_comp change nextLeg.old)
    _ = _ :=
      congrArg (rule.input.change change).thenMap nextLeg.preserves.symm

private def mappedArrow : Arrow (pairedRoof pairing first).apex (pairedRoof pairing next).apex where
  old := oldArrow pairing arrow
  preserves := by
    let A := (pairedRoof pairing first).apex
    let Z := (pairedRoof pairing next).apex
    let leftIn : Arrow A first.guarded.apex := toFirst pairing first
    let leftOut : Arrow Z next.guarded.apex := toFirst pairing next
    let rightIn : Arrow A pairing.reference.guarded.apex := toReference pairing first
    let rightOut : Arrow Z pairing.reference.guarded.apex := toReference pairing next
    let oldChange : old.models.Hom A.old Z.old := oldArrow pairing arrow
    apply (totalAt pairing next).hom_ext
    · exact preserves_coordinate oldChange leftIn leftOut arrow.val.value
        (oldArrow_left pairing arrow)
    · exact preserves_coordinate oldChange rightIn rightOut (Arrow.id pairing.reference.guarded.apex)
        ((oldArrow_right pairing arrow).trans (old.models.then_id (atCone pairing first).right).symm)

private theorem preserves_roof_leg {T : old.models.Obj} (firstLeg : old.models.Hom first.guarded.apex.old T)
    (nextLeg : old.models.Hom next.guarded.apex.old T)
    (commutes : old.models.thenDo arrow.val.value.old nextLeg = firstLeg) :
    old.models.thenDo (oldArrow pairing arrow) (old.models.thenDo (atCone pairing next).left nextLeg) =
      old.models.thenDo (atCone pairing first).left firstLeg :=
  (old.models.assoc _ _ _).symm.trans
    ((congrArg (fun f => old.models.thenDo f nextLeg) (oldArrow_left pairing arrow)).trans
      ((old.models.assoc _ _ _).trans
        (congrArg ((old.models.thenDo (atCone pairing first).left)) commutes)))

private def mappedRef :
    (After source target).Hom (pairedRoof pairing first) (pairedRoof pairing next) :=
  ⟨mappedArrow pairing arrow,
    Arrow.ext (preserves_roof_leg pairing arrow first.guarded.left.old next.guarded.left.old
      (congrArg Arrow.old arrow.val.left)),
    Arrow.ext (preserves_roof_leg pairing arrow first.guarded.right.old next.guarded.right.old
      (congrArg Arrow.old arrow.val.right))⟩

def pairedMap : (factors source target roof).Hom (paired pairing first) (paired pairing next) :=
  ⟨mappedRef pairing arrow, Cocycle.Refinement.ext old.Marked
    (preserves_roof_leg pairing arrow first.leg.value next.leg.value
      (congrArg Cocycle.Refinement.value arrow.property))⟩

end Functoriality

private theorem oldArrow_id (factor : Factor source target roof) :
    oldArrow pairing ((factors source target roof).id factor) = old.models.id (atCone pairing factor).apex :=
  ((atCone pairing factor).unique _ _ (arrow_agrees pairing ((factors source target roof).id factor))
    (old.models.id (atCone pairing factor).apex)
      ((old.models.id_then _).trans (old.models.then_id _).symm) (old.models.id_then _)).symm

private theorem oldArrow_comp {first middle last : Factor source target roof}
    (one : (factors source target roof).Hom first middle) (two : (factors source target roof).Hom middle last) :
    oldArrow pairing ((factors source target roof).thenDo one two) =
      old.models.thenDo (oldArrow pairing one) (oldArrow pairing two) := by
  let composite := (factors source target roof).thenDo one two
  refine ((atCone pairing last).unique _ _ (arrow_agrees pairing composite)
    (old.models.thenDo (oldArrow pairing one) (oldArrow pairing two)) ?_ ?_).symm
  · exact (old.models.assoc _ _ _).trans
      ((congrArg (old.models.thenDo (oldArrow pairing one)) (oldArrow_left pairing two)).trans
        ((old.models.assoc _ _ _).symm.trans
          ((congrArg (fun f => old.models.thenDo f two.val.value.old) (oldArrow_left pairing one)).trans
            (old.models.assoc _ _ _))))
  · exact (old.models.assoc _ _ _).trans
      ((congrArg (old.models.thenDo (oldArrow pairing one)) (oldArrow_right pairing two)).trans
        (oldArrow_right pairing one))

/-- The chosen marked pullback comparison is actually functorial in
    all strict comparison factors. It uses uniqueness of both native
    pullback arrows and complete result values. -/
def pairedFunctor : Functor (factors source target roof) (factors source target roof) where
  obj := paired pairing
  map := pairedMap pairing
  map_id factor := factor_ext source target roof (oldArrow_id pairing factor)
  map_comp one two := factor_ext source target roof (oldArrow_comp pairing one two)

def referenceConstant : Functor (factors source target roof) (factors source target roof) where
  obj _ := pairing.reference
  map _ := (factors source target roof).id pairing.reference
  map_id _ := rfl
  map_comp _ _ := ((factors source target roof).id_then _).symm

/-- The natural common refinement compares both actual factors, yielding
    a zigzag of simplicial homotopies in every simplex degree. -/
def toIdentity : Nerve.SimplicialHomotopy (pairedFunctor pairing) (Nerve.identity (factors source target roof)) :=
  Nerve.transformationHomotopy {
    component := pairedFirst pairing
    natural arrow := factor_ext source target roof (oldArrow_left pairing arrow) }

def toReferenceHomotopy : Nerve.SimplicialHomotopy (pairedFunctor pairing) (referenceConstant pairing) :=
  Nerve.transformationHomotopy {
    component := pairedReference pairing
    natural arrow := factor_ext source target roof
      ((oldArrow_right pairing arrow).trans (old.models.then_id _).symm) }

end Pairing
end
end NatCubical.Glue.Sections.SignatureNativePrefixGuardedRoofComma

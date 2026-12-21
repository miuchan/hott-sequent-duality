import CubicalSignatureNativeVerticalAlgebraAdjunction

namespace NatCubical.Glue.Sections.SignatureNativeVerticalCompletionBaseChange

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Move Algebra StageMap Preserves first)
open SignatureNativePrefixRecursiveCellTower.Ordinal (verticalComplete)
open SignatureNativePrefixRecursiveCellTower.Ordinal.FromStage.Relative (baseMap)
open SignatureNativePrefixVerticalPathTower (signature withClocks includeGuard boundary)
open SignatureNativePathInputRule (Clock)
open SignatureNativePrefixCellAttachment (descend ext)
open SignatureNativeVerticalBaseChange (pull pullMove pullAlgebra)
open SignatureNativeVerticalSliceAdjunction (curry uncurry uncurry_pre uncurry_curry uncurry_injective)
open SignatureNativeVerticalAlgebraAdjunction (pushAlgebra preserves_iff)
open PrincipalMatching (OrdinalShape)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

section Free

variable {A : Context.{u}} {O : OrdinalShape.{u}} {start : O.Index}
  (noLast : ∀ stage, ∃ later, O.before stage later) (least : ∀ stage, O.atOrBefore start stage)
  (seed : Object A)

abbrev complete := verticalComplete seed start noLast

/-- The original seed inclusion is the before leg of the actual first
    partial stage in the completed carrier. -/
abbrev seedUnit : Move seed (complete noLast seed (start := start)).algebra.carrier :=
  (baseMap least (complete noLast seed)).before

private def firstAnchor (target : Algebra (signature A)) (incoming : Move seed target.carrier) :
    StageMap (signature A) (first (signature A) seed) target where
  before := incoming
  after := ⟨descend (includeGuard seed).val (boundary seed).val incoming.val (target.evaluate incoming).val
    (target.evaluates_guard incoming).symm,
    ext (includeGuard seed).val (boundary seed).val incoming.property (target.evaluate incoming).property⟩
  onSeed := rfl
  onOperations := rfl

def extend (target : Algebra (signature A)) (incoming : Move seed target.carrier) :
    Move (complete noLast seed (start := start)).algebra.carrier target.carrier :=
  SignatureNativePrefixRecursiveCellTower.Ordinal.FromStage.Relative.extend least (complete noLast seed)
    (firstAnchor seed target incoming)

theorem extend_preserves (target : Algebra (signature A)) (incoming : Move seed target.carrier) :
    Preserves (signature A) (complete noLast seed (start := start)).algebra target (extend noLast least seed target incoming) :=
  SignatureNativePrefixRecursiveCellTower.Ordinal.FromStage.Relative.extend_preserves least (complete noLast seed)
    (firstAnchor seed target incoming)

theorem extend_seed (target : Algebra (signature A)) (incoming : Move seed target.carrier) :
    (seedUnit noLast least seed).thenDo (extend noLast least seed target incoming) = incoming :=
  Subtype.ext (SignatureNativePrefixRecursiveCellTower.Ordinal.FromStage.Relative.extend_before least
    (complete noLast seed) (firstAnchor seed target incoming))

theorem extend_unique (target : Algebra (signature A)) (incoming : Move seed target.carrier)
    (candidate : Move (complete noLast seed (start := start)).algebra.carrier target.carrier)
    (preserved : Preserves (signature A) (complete noLast seed (start := start)).algebra target candidate)
    (agrees : (seedUnit noLast least seed).thenDo candidate = incoming) :
    candidate = extend noLast least seed target incoming := by
  let model := complete noLast seed (start := start)
  let unit := baseMap least model
  let anchored := firstAnchor seed target incoming
  apply SignatureNativePrefixRecursiveCellTower.Ordinal.FromStage.Relative.extend_unique least model anchored candidate preserved
  apply ext (includeGuard seed).val (boundary seed).val
  · exact (congrArg (fun map => map.thenMap candidate.val) unit.onSeed).trans (congrArg Subtype.val agrees)
  · have cut := (congrArg (fun map => map.thenMap candidate.val) unit.onOperations).trans
      ((congrArg ((withClocks Clock).map (seedUnit noLast least seed)).val.thenMap preserved).trans
        (congrArg (fun map => map.val.thenMap target.operation.val)
          ((withClocks Clock).map_comp (seedUnit noLast least seed) candidate)).symm)
    exact cut.trans (congrArg (fun map => (target.evaluate map).val) agrees)

end Free

section BaseChange

variable {A N : Context.{u}} (base : Map N A) (seed : Object A)
  {O : OrdinalShape.{u}} {start : O.Index}
  (noLast : ∀ stage, ∃ later, O.before stage later) (least : ∀ stage, O.atOrBefore start stage)

abbrev pulledComplete := pullAlgebra base (complete noLast seed (start := start)).algebra
abbrev completePulled := (complete noLast (pull base seed) (start := start)).algebra

/-- Transposition extends a map from the pulled seed to the prescribed
    target through the pullback of the original completed algebra. -/
def extendPulled (target : Algebra (signature N)) (incoming : Move (pull base seed) target.carrier) :
    Move (pulledComplete base seed (start := start) noLast).carrier target.carrier :=
  uncurry base (extend noLast least seed (pushAlgebra base target) (curry base incoming))

theorem extendPulled_preserves (target : Algebra (signature N)) (incoming : Move (pull base seed) target.carrier) :
    Preserves (signature N) (pulledComplete base seed (start := start) noLast) target (extendPulled base seed noLast least target incoming) :=
  (preserves_iff base target _).mp (extend_preserves noLast least seed (pushAlgebra base target) (curry base incoming))

theorem extendPulled_seed (target : Algebra (signature N)) (incoming : Move (pull base seed) target.carrier) :
    (pullMove base (seedUnit noLast least seed)).thenDo (extendPulled base seed noLast least target incoming) = incoming :=
  (congrArg (uncurry base) (extend_seed noLast least seed (pushAlgebra base target) (curry base incoming))).trans
    (uncurry_curry base incoming)

theorem extendPulled_unique (target : Algebra (signature N)) (incoming : Move (pull base seed) target.carrier)
    (candidate : Move (pulledComplete base seed (start := start) noLast).carrier target.carrier)
    (preserved : Preserves (signature N) (pulledComplete base seed (start := start) noLast) target candidate)
    (agrees : (pullMove base (seedUnit noLast least seed)).thenDo candidate = incoming) :
    candidate = extendPulled base seed noLast least target incoming := by
  have evaluates : uncurry base (curry base candidate) = candidate := uncurry_curry base candidate
  have under : (seedUnit noLast least seed).thenDo (curry base candidate) = curry base incoming := by
    apply uncurry_injective base
    exact (uncurry_pre base (seedUnit noLast least seed) (curry base candidate)).trans
      ((congrArg ((pullMove base (seedUnit noLast least seed)).thenDo) evaluates).trans
        (agrees.trans (uncurry_curry base incoming).symm))
  have keeps := (preserves_iff base target (curry base candidate)).mpr (evaluates.symm ▸ preserved)
  exact (uncurry_curry base candidate).symm.trans (congrArg (uncurry base)
    (extend_unique noLast least seed (pushAlgebra base target) (curry base incoming) (curry base candidate) keeps under))

/-- The new completion maps strictly to the literal pullback of the
    original completed carrier under the pulled original seed. -/
def forward : Move (completePulled base seed (start := start) noLast).carrier
    (pulledComplete base seed (start := start) noLast).carrier :=
  extend noLast least (pull base seed) (pulledComplete base seed noLast) (pullMove base (seedUnit noLast least seed))

def backward : Move (pulledComplete base seed (start := start) noLast).carrier
    (completePulled base seed (start := start) noLast).carrier :=
  extendPulled base seed noLast least (completePulled base seed noLast) (seedUnit noLast least (pull base seed))

theorem forward_preserves : Preserves (signature N) (completePulled base seed (start := start) noLast)
    (pulledComplete base seed noLast) (forward base seed noLast least) :=
  extend_preserves noLast least (pull base seed) _ _

theorem backward_preserves : Preserves (signature N) (pulledComplete base seed (start := start) noLast)
    (completePulled base seed noLast) (backward base seed noLast least) :=
  extendPulled_preserves base seed noLast least _ _

theorem forward_seed : (seedUnit noLast least (pull base seed)).thenDo (forward base seed noLast least) =
    pullMove base (seedUnit noLast least seed) :=
  extend_seed noLast least (pull base seed) _ _

theorem backward_seed : (pullMove base (seedUnit noLast least seed)).thenDo (backward base seed noLast least) =
    seedUnit noLast least (pull base seed) :=
  extendPulled_seed base seed noLast least _ _

private theorem left_inverse : (forward base seed noLast least).thenDo (backward base seed noLast least) =
    Move.id (completePulled base seed (start := start) noLast).carrier := by
  let completed := completePulled base seed (start := start) noLast
  let unit := seedUnit noLast least (pull base seed)
  let composite := (forward base seed noLast least).thenDo (backward base seed noLast least)
  have seedSquare : unit.thenDo composite = unit :=
    (congrArg (fun map => map.thenDo (backward base seed noLast least)) (forward_seed base seed noLast least)).trans
      (backward_seed base seed noLast least)
  have keeps := (forward_preserves base seed noLast least).thenDo (backward_preserves base seed noLast least)
  exact (extend_unique noLast least (pull base seed) completed unit composite keeps seedSquare).trans
    (extend_unique noLast least (pull base seed) completed unit (Move.id completed.carrier)
      (Preserves.identity completed) rfl).symm

private theorem right_inverse : (backward base seed noLast least).thenDo (forward base seed noLast least) =
    Move.id (pulledComplete base seed (start := start) noLast).carrier := by
  let completed := pulledComplete base seed (start := start) noLast
  let unit := pullMove base (seedUnit noLast least seed)
  let composite := (backward base seed noLast least).thenDo (forward base seed noLast least)
  have seedSquare : unit.thenDo composite = unit :=
    (congrArg (fun map => map.thenDo (forward base seed noLast least)) (backward_seed base seed noLast least)).trans
      (forward_seed base seed noLast least)
  have keeps := (backward_preserves base seed noLast least).thenDo (forward_preserves base seed noLast least)
  exact (extendPulled_unique base seed noLast least completed unit composite keeps seedSquare).trans
    (extendPulled_unique base seed noLast least completed unit (Move.id completed.carrier)
      (Preserves.identity completed) rfl).symm

/-- Completing the original vertical tower and pulling back its
    completed algebra commute by a strict isomorphism over the new base. -/
def completionIso : Iso (completePulled base seed (start := start) noLast).carrier.total
    (pulledComplete base seed (start := start) noLast).carrier.total where
  forward := (forward base seed noLast least).val
  backward := (backward base seed noLast least).val
  backward_forward point := congrArg (fun map => map.val.apply point) (left_inverse base seed noLast least)
  forward_backward point := congrArg (fun map => map.val.apply point) (right_inverse base seed noLast least)

end BaseChange

end
end NatCubical.Glue.Sections.SignatureNativeVerticalCompletionBaseChange

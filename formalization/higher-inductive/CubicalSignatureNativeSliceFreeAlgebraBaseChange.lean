import CubicalSignatureNativeSliceAlgebraBaseChange
import CubicalSignatureNativePrefixOrdinalRelativeFree

namespace NatCubical.Glue.Sections.SignatureNativeSliceFreeAlgebraBaseChange

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Move Signature StageMap Algebra Preserves first)
open SignatureNativePrefixRecursiveCellTower.Ordinal.FromStage (history)
open SignatureNativePrefixRecursiveCellTower.Ordinal.FromStage.Relative (baseMap)
open SignatureNativePrefixCellAttachment (descend ext)
open SignatureNativeVerticalBaseChange (pull pullMove)
open SignatureNativeVerticalSliceAdjunction (curry uncurry uncurry_pre uncurry_curry uncurry_injective)
open SignatureNativeSliceAlgebraBaseChange (SignatureChange)
open PrincipalMatching (OrdinalShape)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

variable {A N : Context.{u}}

/-- The strict seed universal property of an actual raw recursive algebra. -/
structure FreeSeed (theory : Signature A) (seed : Object A) where
  algebra : Algebra theory
  unit : Move seed algebra.carrier
  extend : ∀ target : Algebra theory, Move seed target.carrier → Move algebra.carrier target.carrier
  preserves : ∀ (target : Algebra theory) (incoming : Move seed target.carrier), Preserves theory algebra target (extend target incoming)
  reads : ∀ (target : Algebra theory) (incoming : Move seed target.carrier), unit.thenDo (extend target incoming) = incoming
  unique : ∀ (target : Algebra theory) (incoming : Move seed target.carrier) (candidate : Move algebra.carrier target.carrier),
    Preserves theory algebra target candidate → unit.thenDo candidate = incoming → candidate = extend target incoming

namespace FreeSeed

section Completion

variable {theory : Signature A} (seed : Object A)

private def firstAnchor (target : Algebra theory) (incoming : Move seed target.carrier) :
    StageMap theory (first theory seed) target where
  before := incoming
  after := ⟨descend (theory.includeGuard seed).val (theory.boundary seed).val incoming.val (target.evaluate incoming).val
    (target.evaluates_guard incoming).symm,
    ext (theory.includeGuard seed).val (theory.boundary seed).val incoming.property (target.evaluate incoming).property⟩
  onSeed := rfl
  onOperations := rfl

variable {O : OrdinalShape.{u}} {start : O.Index} (least : ∀ i, O.atOrBefore start i)
  (complete : (history (O := O) theory (first theory seed) start).Complete)

open SignatureNativePrefixRecursiveCellTower.Ordinal.FromStage.Relative in
/-- Use the actual completion of the first partial stage. Its unit is
    the before leg of that stage, with no new choice of seed. -/
def ofFirstCompletion : FreeSeed theory seed where
  algebra := complete.algebra
  unit := (baseMap least complete).before
  extend target incoming := SignatureNativePrefixRecursiveCellTower.Ordinal.FromStage.Relative.extend
    least complete (firstAnchor seed target incoming)
  preserves target incoming := extend_preserves least complete (firstAnchor seed target incoming)
  reads target incoming := Subtype.ext (extend_before least complete (firstAnchor seed target incoming))
  unique target incoming candidate preserved agrees := by
    let unit := baseMap least complete
    let anchored := firstAnchor seed target incoming
    apply extend_unique least complete anchored candidate preserved
    apply ext (theory.includeGuard seed).val (theory.boundary seed).val
    · exact (congrArg (fun map => map.thenMap candidate.val) unit.onSeed).trans (congrArg Subtype.val agrees)
    · have cut := (congrArg (fun map => map.thenMap candidate.val) unit.onOperations).trans
        ((congrArg (theory.input.map unit.before).val.thenMap preserved).trans
          (congrArg (fun map => map.val.thenMap target.operation.val)
            (theory.input.map_comp unit.before candidate)).symm)
      exact cut.trans (congrArg (fun map => (target.evaluate map).val) agrees)

end Completion

section BaseChange

variable {base : Map N A} {before : Signature A} {after : Signature N} {seed : Object A}
    (chart : SignatureChange base before after) (original : FreeSeed before seed)

private def extension (target : Algebra after) (incoming : Move (pull base seed) target.carrier) :
    Move (chart.pullAlgebra original.algebra).carrier target.carrier :=
  uncurry base (original.extend (chart.pushAlgebra target) (curry base incoming))

/-- The pulled exact seed is free in the changed recursive signature,
    using the strict inverse transpose on actual algebra maps. -/
def pullFree : FreeSeed after (pull base seed) where
  algebra := chart.pullAlgebra original.algebra
  unit := pullMove base original.unit
  extend := extension chart original
  preserves target incoming := (chart.preserves_iff target _).mp
    (original.preserves (chart.pushAlgebra target) (curry base incoming))
  reads target incoming :=
    (congrArg (uncurry base) (original.reads (chart.pushAlgebra target) (curry base incoming))).trans
      (uncurry_curry base incoming)
  unique target incoming candidate preserves under := by
    have evaluates : uncurry base (curry base candidate) = candidate := uncurry_curry base candidate
    have named : original.unit.thenDo (curry base candidate) = curry base incoming := by
      apply uncurry_injective base
      exact (uncurry_pre base original.unit (curry base candidate)).trans
        ((congrArg (pullMove base original.unit).thenDo evaluates).trans
          (under.trans (uncurry_curry base incoming).symm))
    have keeps := (chart.preserves_iff target (curry base candidate)).mpr (evaluates.symm ▸ preserves)
    exact evaluates.symm.trans (congrArg (uncurry base)
      (original.unique (chart.pushAlgebra target) (curry base incoming) (curry base candidate) keeps named))

end BaseChange

section Comparison

variable {theory : Signature A} {seed : Object A}
  (left right : FreeSeed theory seed)

def forward : Move left.algebra.carrier right.algebra.carrier := left.extend right.algebra right.unit

theorem forward_preserves : Preserves theory left.algebra right.algebra (forward left right) :=
  left.preserves right.algebra right.unit

theorem forward_seed : left.unit.thenDo (forward left right) = right.unit :=
  left.reads right.algebra right.unit

theorem inverse : (forward left right).thenDo (forward right left) = Move.id left.algebra.carrier := by
  let composite := (forward left right).thenDo (forward right left)
  have under : left.unit.thenDo composite = left.unit :=
    (congrArg (fun map => map.thenDo (forward right left)) (forward_seed left right)).trans (forward_seed right left)
  have keeps := (forward_preserves left right).thenDo (forward_preserves right left)
  exact (left.unique left.algebra left.unit composite keeps under).trans
    (left.unique left.algebra left.unit (Move.id left.algebra.carrier) (Preserves.identity left.algebra) rfl).symm

def iso : Iso left.algebra.carrier.total right.algebra.carrier.total where
  forward := (forward left right).val
  backward := (forward right left).val
  backward_forward point := congrArg (fun map => map.val.apply point) (inverse left right)
  forward_backward point := congrArg (fun map => map.val.apply point) (inverse right left)

end Comparison
end FreeSeed

end
end NatCubical.Glue.Sections.SignatureNativeSliceFreeAlgebraBaseChange

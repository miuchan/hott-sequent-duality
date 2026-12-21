import CubicalSignatureNativePrefixSliceArityContinuity
import CubicalSignatureNativePrefixVerticalPathTower

namespace NatCubical.Glue.Sections.SignatureNativePrefixVerticalPathFree

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower
open SignatureNativePathInputExactness (Vertical)
open SignatureNativePrefixVerticalPathTower (signature withClocks ClockBoundary)
open SignatureNativePathInputRule (Clock)

universe u

noncomputable section

variable {A : Context.{u}} (original : Sequence A) (Q : Context.{u})

/-- Whole vertical paths use the cube one degree higher of the actual
    total. A fixed external clock or guard requires no new stage choice. -/
theorem clockContinuity : original.ContinuousAtProbes (withClocks Q) where
  represented {d} point := by
    let total := point.1.val.2
    let parameter := point.1.val.1
    obtain ⟨n, before, reads⟩ := original.chain.represented total
    have over : (original.stage n).project.apply before = A.restrict parameter BoundSides.CubeSub.weaken :=
      (congrArg (fun move => move.apply before) (original.leg n).property).symm.trans
        ((congrArg original.colimit.project.apply reads).trans point.1.property)
    exact ⟨n, (⟨(parameter, before), over⟩, point.2),
      Prod.ext (Subtype.ext (Prod.ext rfl reads)) rfl⟩
  equalized {a b d} first next same := by
    have bases : first.1.val.1 = next.1.val.1 :=
      congrArg (fun point => point.1.val.1) same
    have clocks : first.2 = next.2 := congrArg Prod.snd same
    have total : (original.chain.inclusion a).apply first.1.val.2 =
        (original.chain.inclusion b).apply next.1.val.2 :=
      congrArg (fun point => point.1.val.2) same
    obtain ⟨later, fromA, fromB, together⟩ :=
      (original.chain.inclusion_equal_iff first.1.val.2 next.1.val.2).1 total
    exact ⟨later, fromA, fromB, Prod.ext (Subtype.ext (Prod.ext bases together)) clocks⟩

variable (start : Object A)

/-- The selected carrier sequence for the actual vertical path rule
    preserves both its complete arity and its original signed guard. -/
def continuity : Continuity (signature A) start where
  inputs := (clockContinuity (series (signature A) start) Clock).continuous
  guards := (clockContinuity (series (signature A) start) ClockBoundary).continuous

/-- The ordinary free recursively defined path operation over the
    original seed, before choosing any fibrant replacement. -/
def free : Algebra (signature A) :=
  freeAlgebra (signature A) start (continuity start)

variable {target : Algebra (signature A)} (incoming : Move start target.carrier)

abbrev evaluation : Move (free start).carrier target.carrier :=
  extend (signature A) start incoming

theorem evaluation_operation : Preserves (signature A) (free start) target (evaluation start incoming) :=
  extend_preserves (signature A) start (continuity start) incoming

theorem evaluation_seed :
    (includeStage (signature A) start 0).val.thenMap (evaluation start incoming).val = incoming.val :=
  extend_seed (signature A) start incoming

theorem evaluation_unique (candidate : Move (free start).carrier target.carrier)
    (preserved : Preserves (signature A) (free start) target candidate)
    (agrees : (includeStage (signature A) start 0).val.thenMap candidate.val = incoming.val) :
    candidate = evaluation start incoming :=
  extend_unique (signature A) start (continuity start) incoming candidate preserved agrees

end
end NatCubical.Glue.Sections.SignatureNativePrefixVerticalPathFree

import CubicalSignatureNativePrefixOmegaShape
import CubicalSignatureNativePrefixDirectedLimits
import CubicalSignatureNativePrefixSliceSequence
import CubicalSignatureAdaptiveCoverLifting

namespace NatCubical.Glue.Sections.SignatureNativePrefixOmegaShape

open SignatureIdentityCompiler (Context)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

/-- The actual sequence as a directed diagram on the strict predecessors of ω. -/
def earlierChain (sequence : SignatureNativePrefixSliceSequence.Chain.{u}) : SignatureNativePrefixDirectedSlice.Chain.{0,u + 1} lower where
  stage a := sequence.stage (stageNumber a)
  advance step := sequence.advance ((stageNumber_reaches _ _).mp step)
  identity point := congrArg (fun map => map.apply point) (sequence.advance_refl _)
  compose first next point :=
    congrArg (fun map => map.apply point) (sequence.advance_compose ((stageNumber_reaches _ _).mp first)
      ((stageNumber_reaches _ _).mp next))

variable (sequence : SignatureNativePrefixSliceSequence.Chain.{u})

private def forwardCone : SignatureNativePrefixDirectedSlice.Cocone (earlierChain sequence) sequence.colimit where
  maps a := sequence.inclusion (stageNumber a)
  compatible step := sequence.inclusion_advance ((stageNumber_reaches _ _).mp step)

private def backwardCone : SignatureNativePrefixSliceSequence.Cocone sequence (earlierChain sequence).colimit where
  maps n := (earlierChain sequence).inclusion (stageOf n)
  successor n := by
    have immediate : sequence.advance (Nat.le_succ n) = sequence.next n :=
      (sequence.advance_step (Nat.le_refl n)).trans
        (congrArg (fun map => map.thenMap (sequence.next n)) (sequence.advance_refl n))
    rw [← immediate]
    exact (earlierChain sequence).inclusion_advance ((stage_reaches n (n + 1)).mpr (Nat.le_succ n))

/-- At ω both colimits represent the same original stage cubes. -/
def colimitIso : Iso (earlierChain sequence).colimit sequence.colimit where
  forward := (forwardCone sequence).factor
  backward := (backwardCone sequence).factor
  backward_forward := by
    intro d point
    obtain ⟨a, value, rfl⟩ := (earlierChain sequence).represented point
    rcases a with ⟨a, below⟩
    cases a with
    | none => exact False.elim below
    | some n => rfl
  forward_backward := by
    intro d point
    obtain ⟨n, value, rfl⟩ := sequence.represented point
    rfl

theorem colimitIso_forward_stage (a : lower.Stage) :
    ((earlierChain sequence).inclusion a).thenMap (colimitIso sequence).forward =
      sequence.inclusion (stageNumber a) := rfl

theorem colimitIso_backward_stage (n : Nat) :
    (sequence.inclusion n).thenMap (colimitIso sequence).backward =
      (earlierChain sequence).inclusion (stageOf n) := rfl

variable {sequence} {A : Context.{u}} (source : SignatureNativePrefixSliceSequence.Over sequence A)

def earlierOver : SignatureNativePrefixDirectedSlice.Over (earlierChain sequence) A where
  project a := source.project (stageNumber a)
  compatible step := source.cocone.advance ((stageNumber_reaches _ _).mp step)

theorem colimitIso_over :
    (colimitIso sequence).forward.thenMap source.projection = (earlierOver source).projection :=
  (earlierChain sequence).ext fun _ => rfl

def colimitOver : FamilyMap (earlierOver source).projection source.projection (Map.identityMap A) :=
  ⟨(colimitIso sequence).forward, fun point => congrArg (fun map => map.apply point) (colimitIso_over source)⟩

theorem addLimit_reads_sequence (n : Nat) :
    ((earlierChain sequence).addLimit.advance
      (PrincipalMatching.DirectedStages.reaches_top lower (some (stageOf n)))).thenMap
        (colimitIso sequence).forward = sequence.inclusion n := rfl

end NatCubical.Glue.Sections.SignatureNativePrefixOmegaShape

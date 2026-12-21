import ReadyCutDynamic
import CubicalRecursiveDependentCut

namespace NatCubical.Glue.Sections.RecursiveKanJudgements

open ScheduledRussellProducts (Small)
open AnnotatedJudgementCheck (Language)
open ReadyCuts (Rooted)
open ReadyCuts

variable {target : Language} {type : Small target.family} {codes : Codes target type}
variable (field : codes.Field d) (formation : FormationCompiler.Derivation target.family type)
variable {result : Inferred field → Type 1}

/-- The stored recursive judgment selects and allocates the entire
dependent continuation after the argument graph terminates. -/
def dynamicCut (next : (actual : Inferred field) → Rooted (result actual)) :
    DynamicCut.Run (compileField formation field) next :=
  DynamicCut.run (compileField formation field) next

theorem dynamicCut_terminal (next : (actual : Inferred field) → Rooted (result actual))
    {state : DynamicCut.Configuration (compileField formation field) next}
    (done : DynamicCut.Terminal (compileField formation field) next state) :
    DynamicCut.result (compileField formation field) next done =
      ⟨selected field, (next (selected field)).canonical⟩ :=
  (DynamicCut.result_exact (compileField formation field) next done).trans
    (congrArg (fun actual => (⟨actual, (next actual).canonical⟩ : Sigma result))
      (compileField_canonical field formation))

theorem dynamicCut_value (next : (actual : Inferred field) → Rooted (result actual)) :
    (dynamicCut field formation next).value = ⟨selected field, (next (selected field)).canonical⟩ :=
  dynamicCut_terminal field formation next (dynamicCut field formation next).terminal

theorem dynamicCut_count (next : (actual : Inferred field) → Rooted (result actual)) :
    (dynamicCut field formation next).firstNodes.length + (dynamicCut field formation next).nextNodes.length =
      (compileField formation field).program.count + (next (selected field)).program.count := by
  rw [(dynamicCut field formation next).node_count, (dynamicCut field formation next).head.read_exact,
    compileField_canonical field formation]

namespace Example

open AnnotatedJudgementCheck (NatCode natLanguage natOver terminalLanguage)
open PresheafNat (fibrantNat discreteMotive)

private def natCodes : Codes terminalLanguage fibrantNat where
  Code _ := NatCode
  denote := natLanguage.denote
  rename := natLanguage.rename
  rename_denote := natLanguage.rename_denote
  equal := natLanguage.equal
  equal_iff := natLanguage.equal_iff
  encode := natOver.encode
  sound := natOver.sound

private def natKernel : Kernel natCodes where
  result raw _ := raw.cap
  result_exact _ _ := rfl

private def inner (n : Nat) : Term natCodes d :=
  .compose () (.given (.numeral n)) .nil

private def source (n : Nat) : Term natCodes 0 :=
  .compose () (inner n) (.cons .top (inner n) .nil)

private theorem inner_rule (n : Nat) : Term.Synthesizes natKernel (inner (d := d) n) (.numeral n) := by
  let raw : AnnotatedJudgementCheck.RawBox natCodes.language terminalLanguage d :=
    ⟨(), .numeral n, []⟩
  have valid : AnnotatedJudgementCheck.RawBox.Valid natCodes.projection raw :=
    ⟨rfl, fun _ absent => False.elim (List.not_mem_nil absent),
      fun _ absent => False.elim (List.not_mem_nil absent), .nil⟩
  exact Term.Synthesizes.compose (kernel := natKernel) () (.given (NatCode.numeral n)) .nil valid

private theorem source_rule (n : Nat) : Term.Synthesizes natKernel (source n) (.numeral n) := by
  apply Term.Synthesizes.compose () (inner_rule n) (.cons .top (inner_rule n) .nil)
  constructor
  · rfl
  · intro row membership
    have same := List.mem_singleton.mp membership
    subst row
    intro e sub active
    rfl
  · intro row membership
    have same := List.mem_singleton.mp membership
    subst row
    intro e sub active
    rfl
  · simp

private def ready (n : Nat) : natCodes.Field 0 :=
  ((source n).infer natKernel).get ((Term.accepted natKernel (source n)).mpr ⟨_, source_rule n⟩)

private def observed {field : natCodes.Field 0} (judgement : Inferred field) : Nat :=
  let member := cast (congrArg (fun type : Small terminalLanguage.family => type.family.total.At 0)
    judgement.atType) judgement.member
  member.2

private abbrev motive := discreteMotive (fun index => Fin (index + 1))

private def buildIndex : Nat → Rooted (ULift.{1} Nat)
  | 0 => .atom ⟨0⟩
  | n+1 => (buildIndex n).map (fun previous => ⟨previous.down + 1⟩)

private def select {field : natCodes.Field 0} (judgement : Inferred field) :
    Rooted (ULift.{1} (motive.family.fibre (d := 0) (observed judgement))) :=
  (buildIndex (observed judgement)).map (fun index =>
    ⟨⟨index.down % (observed judgement + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩⟩)

private def executed (n : Nat) := dynamicCut (ready n) (.given fibrantNat) select

#guard (executed 3).nextNodes.length == 5
#guard (executed 5).nextNodes.length == 7
#guard (executed 3).value.2.down.val == 3
#guard (executed 5).value.2.down.val == 5

end Example
end NatCubical.Glue.Sections.RecursiveKanJudgements

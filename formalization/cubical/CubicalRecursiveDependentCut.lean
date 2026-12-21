import ReadyCutDependent
import CubicalRecursiveKanJudgements

namespace NatCubical.Glue.Sections.RecursiveKanJudgements

open ScheduledRussellProducts (Small)
open AnnotatedJudgementCheck (Language)
open JudgementCompiler (JudgementResult)
open ReadyCuts

variable {target : Language} {type : Small target.family} {codes : Codes target type}
variable (field : codes.Field d) (formation : FormationCompiler.Derivation target.family type)

abbrev Inferred :=
  JudgementResult (target.denote (codes.encode field.code)) (codes.denote field.code)

def selected : Inferred field :=
  ⟨type, codes.denote field.code, (codes.sound field.code).symm, rfl, HEq.rfl⟩

theorem compileField_canonical : (compileField formation field).canonical = selected field :=
  JudgementCompiler.judgement_canonical formation field.derive (codes.sound field.code).symm

variable {result : Inferred field → Type 1}

/-- Use one compiled recursive judgment as the shared argument of a
dependent continuation. Identifying its conclusion index does not
allocate a new node or replay either graph. -/
def dependentCut (next : DependentTemplate (Inferred field) result) : Rooted (result (selected field)) :=
  let graph := GatedGraph.rooted (compileField formation field) next
  ⟨graph.program, graph.root, graph.resultType.trans (congrArg result (compileField_canonical field formation))⟩

theorem dependentCut_count (next : DependentTemplate (Inferred field) result) :
    (dependentCut field formation next).program.count =
      (compileField formation field).program.count + next.count := rfl

private theorem specialize_transport {left right : Inferred field}
    (next : DependentTemplate (Inferred field) result) (equal : left = right) :
    cast (congrArg result equal) (next.specialize left).canonical = (next.specialize right).canonical := by
  cases equal
  rfl

theorem dependentCut_canonical (next : DependentTemplate (Inferred field) result) :
    (dependentCut field formation next).canonical = (next.specialize (selected field)).canonical := by
  let graph := GatedGraph.rooted (compileField formation field) next
  let equal := compileField_canonical field formation
  change cast (graph.resultType.trans (congrArg result equal)) (ReadyCuts.canonical graph.program graph.root) = _
  rw [← cast_cast]
  change cast (congrArg result equal) graph.canonical = _
  exact (congrArg (cast (congrArg result equal)) (GatedGraph.rooted_canonical (compileField formation field) next)).trans
    (specialize_transport field next equal)

theorem dependentCut_terminal (next : DependentTemplate (Inferred field) result)
    {state : ReadyCuts.State (dependentCut field formation next).program}
    (reached : ReadyCuts.Reaches (ReadyCuts.initial (dependentCut field formation next).program) state)
    (terminal : ReadyCuts.Terminal state) :
    let compiled := dependentCut field formation next
    (state.values compiled.root).map (cast compiled.resultType) =
      some (next.specialize (selected field)).canonical :=
  ((dependentCut field formation next).terminal_value reached terminal).trans
    (congrArg some (dependentCut_canonical field formation next))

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

private def source : Term natCodes 0 :=
  .compose () (.compose () (.given (.next (.numeral 2))) .nil)
    (.cons .top (.compose () (.given (.numeral 3)) .nil) .nil)

private def ready : natCodes.Field 0 := (source.infer natKernel).get (by rfl)

private def observed (judgement : Inferred ready) : Nat :=
  let member := cast (congrArg (fun type : Small terminalLanguage.family => type.family.total.At 0)
    judgement.atType) judgement.member
  member.2

private abbrev motive := discreteMotive (fun index => Fin (index + 1))

private def select : DependentTemplate (Inferred ready)
    (fun judgement => ULift.{1} (motive.family.fibre (d := 0) (observed judgement))) :=
  DependentTemplate.single (fun judgement => ⟨⟨observed judgement, Nat.lt_succ_self _⟩⟩)

private def graph := dependentCut ready (.given fibrantNat) select

#guard graph.program.count == (compileField (.given fibrantNat) ready).program.count + 1

private theorem selected_member :
    (select.specialize (selected ready)).canonical =
      (⟨(⟨3, by decide⟩ : Fin 4)⟩ : ULift.{1} (Fin 4)) := by
  exact (DependentTemplate.single_canonical _ _).trans rfl

theorem terminal_member {state : ReadyCuts.State graph.program}
    (reaches : ReadyCuts.Reaches (ReadyCuts.initial graph.program) state) (terminal : ReadyCuts.Terminal state) :
    (state.values graph.root).map (cast graph.resultType) =
      some (⟨(⟨3, by decide⟩ : Fin 4)⟩ : ULift.{1} (Fin 4)) :=
  (dependentCut_terminal ready (.given fibrantNat) select reaches terminal).trans (congrArg some selected_member)

end Example
end NatCubical.Glue.Sections.RecursiveKanJudgements

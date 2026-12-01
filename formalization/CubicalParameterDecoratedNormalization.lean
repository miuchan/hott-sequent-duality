import CubicalParameterDecoratedKan

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterDecorated

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)

/-- Every composition not removed by normalization is already normal
in its indexed operands and has no contraction selected by this policy. -/
def KanNormal (search : KanWallSearch) :
    {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {type : Small context} → {member : Section type} → ParameterDecorated scope member → Prop
  | _, _, _, _, _, .given .. | _, _, _, _, _, .variable .. => True
  | _, _, _, _, _, .lambda _ child | _, _, _, _, _, .first _ child | _, _, _, _, _, .second _ child
  | _, _, _, _, _, .convert _ _ child | _, _, _, _, _, .pathAbstract child
  | _, _, _, _, _, .pathApply _ _ child _ _ _ | _, _, _, _, _, .unglue _ child => child.KanNormal search
  | _, _, _, _, _, .apply _ left right | _, _, _, _, _, .pair _ left right
  | _, _, _, _, _, .glue _ left right _ | _, _, _, _, _, .ascribeRussell _ left right =>
    left.KanNormal search ∧ right.KanNormal search
  | _, _, _, _, _, .pathAbstractAt ends term _ => (∀ side, (ends side).KanNormal search) ∧ term.KanNormal search
  | _, _, _, _, _, .compose faces _ _ form cap walls _ =>
    selectKanContraction search faces form = none ∧ cap.KanNormal search ∧ ∀ i, (walls i).KanNormal search

structure KanNormalization {context : Presheaf.{0}} {scope : Telescope context count}
    {type : Small context} {member : Section type} (search : KanWallSearch) (source : ParameterDecorated scope member) where
  term : ParameterDecorated scope member
  formation : term.read.formation = source.read.formation
  normal : term.KanNormal search

/-- Traverse all decorated syntax. When a formed Kan box has a selected
head contraction, its stored boundary suffices, so the operands need
no further checking. Otherwise recursively normalize its cap and walls. -/
def normalizeKan (search : KanWallSearch) :
    {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {type : Small context} → {member : Section type} →
    (source : ParameterDecorated scope member) → KanNormalization search source
  | _, _, _, _, _, .given form member => ⟨.given form member, rfl, True.intro⟩
  | _, _, _, _, _, .variable scope index => ⟨.variable scope index, rfl, True.intro⟩
  | _, _, _, _, _, .lambda form child =>
    let reduced := child.normalizeKan search
    ⟨.lambda form reduced.term, congrArg (Derivation.pi form) reduced.formation, reduced.normal⟩
  | _, _, _, _, _, .apply form left right =>
    let fn := left.normalizeKan search
    let arg := right.normalizeKan search
    ⟨.apply form fn.term arg.term, rfl, ⟨fn.normal, arg.normal⟩⟩
  | _, _, _, _, _, .pair form left right =>
    let first := left.normalizeKan search
    let second := right.normalizeKan search
    ⟨.pair form first.term second.term, congrArg (fun head => Derivation.sigma head form) first.formation,
      ⟨first.normal, second.normal⟩⟩
  | _, _, _, _, _, .first form child =>
    let reduced := child.normalizeKan search
    ⟨.first form reduced.term, rfl, reduced.normal⟩
  | _, _, _, _, _, .second form child =>
    let reduced := child.normalizeKan search
    ⟨.second form reduced.term, rfl, reduced.normal⟩
  | _, _, _, _, _, .convert form certificate child =>
    let reduced := child.normalizeKan search
    ⟨.convert form certificate reduced.term, rfl, reduced.normal⟩
  | _, _, _, _, _, .pathAbstract child =>
    let reduced := child.normalizeKan search
    ⟨.pathAbstract reduced.term, congrArg (fun form => DependentPaths.formPath form _) reduced.formation, reduced.normal⟩
  | _, _, _, _, _, .pathAbstractAt ends body fit =>
    let reduced := body.normalizeKan search
    let boundaries := fun side => (ends side).normalizeKan search
    ⟨.pathAbstractAt (fun side => (boundaries side).term) reduced.term fit,
      congrArg (fun form => DependentPaths.formPath form _) reduced.formation,
      ⟨fun side => (boundaries side).normal, reduced.normal⟩⟩
  | _, _, _, _, _, .pathApply form line child written position denotes =>
    let reduced := child.normalizeKan search
    ⟨.pathApply form line reduced.term written position denotes, rfl, reduced.normal⟩
  | _, _, scope, _, _, .compose faces written denotes form cap walls fit =>
    match find : selectKanContraction search faces form with
    | some step =>
      let target := step.contract (scope := scope) form fit
      have exactTarget := step.contract_eq (scope := scope) form fit
      ⟨target, congrArg (fun term => term.read.formation) exactTarget, by
        change KanNormal search (step.contract form fit)
        rw [exactTarget]
        trivial⟩
    | none =>
      let lower := cap.normalizeKan search
      let upper := fun i => (walls i).normalizeKan search
      ⟨.compose faces written denotes form lower.term (fun i => (upper i).term) fit,
        rfl, ⟨find, lower.normal, fun i => (upper i).normal⟩⟩
  | _, _, _, _, _, .glue formed base part fit =>
    let baseResult := base.normalizeKan search
    let faceResult := part.normalizeKan search
    ⟨.glue formed baseResult.term faceResult.term fit, rfl, ⟨baseResult.normal, faceResult.normal⟩⟩
  | _, _, _, _, _, .unglue formed child =>
    let reduced := child.normalizeKan search
    ⟨.unglue formed reduced.term, rfl, reduced.normal⟩
  | _, _, _, _, _, .ascribeRussell meaning code value =>
    let codeResult := code.normalizeKan search
    let valueResult := value.normalizeKan search
    ⟨.ascribeRussell meaning codeResult.term valueResult.term, rfl, ⟨codeResult.normal, valueResult.normal⟩⟩

theorem normalizeKan_reading {context : Presheaf.{0}} {scope : Telescope context count}
    {type : Small context} {member : Section type} (search : KanWallSearch)
    (term : ParameterDecorated scope member) :
    (term.normalizeKan search).term.inferredMember = term.inferredMember :=
  congrArg (InferredMember.mk type member) (term.normalizeKan search).formation

theorem normalizeKan_fixed {context : Presheaf.{0}} {scope : Telescope context count}
    {type : Small context} {member : Section type} (search : KanWallSearch) (term : ParameterDecorated scope member) :
    term.KanNormal search → (term.normalizeKan search).term = term := by
  induction term <;> intro normal
  all_goals simp_all only [normalizeKan, KanNormal]
  case compose =>
    split
    · rename_i selected found
      rw [normal.1] at found
      contradiction
    · rfl

theorem normalizeKan_idempotent {context : Presheaf.{0}} {scope : Telescope context count}
    {type : Small context} {member : Section type} (search : KanWallSearch)
    (term : ParameterDecorated scope member) :
    ((term.normalizeKan search).term.normalizeKan search).term = (term.normalizeKan search).term :=
  normalizeKan_fixed search _ (term.normalizeKan search).normal

/-- Move a decorated term to an arbitrary mixed context via native
elimination. The generated comparison is kept as a local certificate. -/
def pull {old new : Presheaf.{0}} {scope : Telescope old count}
    {type : Small old} {member : Section type} (term : ParameterDecorated scope member)
    (target : Telescope new newCount) (change : Map new old) :
    ParameterDecorated target (member.pull change) :=
  term.read.eliminateDecoratedAlong target change

theorem pull_formation {old new : Presheaf.{0}} {scope : Telescope old count}
    {type : Small old} {member : Section type} (term : ParameterDecorated scope member)
    (target : Telescope new newCount) (change : Map new old) :
    (term.pull target change).read.formation = .pull term.read.formation change := by
  unfold pull
  rw [NativeJudgement.eliminateDecoratedAlong_read, NativeJudgement.eliminateAlong_formation]

/-- A change of site can expose another wall. The two orders have the
same exact reading even in that case, including the pulled formation. -/
theorem normalizeKan_pull_reading {old new : Presheaf.{0}} {scope : Telescope old count}
    {type : Small old} {member : Section type} (term : ParameterDecorated scope member)
    (target : Telescope new newCount) (change : Map new old) (here there : KanWallSearch) :
    (((term.normalizeKan here).term.pull target change).normalizeKan there).term.inferredMember =
      ((term.pull target change).normalizeKan there).term.inferredMember := by
  rw [normalizeKan_reading there, normalizeKan_reading there]
  simp only [inferredMember, pull_formation, (term.normalizeKan here).formation]

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.ParameterDecorated

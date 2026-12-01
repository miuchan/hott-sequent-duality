import CubicalNativePathCutElimination
import CubicalNativeGlueCutElimination
import CubicalNativeKanCutElimination
import CubicalNativeRussellCutElimination

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.NativeJudgement

open ScheduledRussellProducts (Small)
open FormationCompiler (Comparison Derivation)
open MixedSubstitution (liftDimension)

/-- Rebuild a checked native derivation at an arbitrary mixed site
without explicit cuts. Every recursive premise is rechecked at its
own actual pulled scope. -/
def eliminateAlong :
    {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {type : Small context} → {member : Section type} → NativeJudgement cuts scope member →
    {new : Presheaf.{0}} → {newCount : Nat} → (localScope : Telescope new newCount) →
    (change : Map new context) → NativeJudgement false localScope (member.pull change)
  | _, _, _, _, _, .supplied form member, _, _, _, change =>
      .supplied (.pull form change) (member.pull change)
  | _, _, _, _, _, .variable scope index, _, _, _, change =>
      .supplied (.pull (variableFormation scope index) change) ((variableSection scope index).pull change)
  | _, _, _, _, _, .lambda (domain := domain) (bodyType := bodyType) (body := oldBody) form body, _, _, scope, change =>
      let head := Comparison.canonical domain change
      let tail := Comparison.canonical bodyType head.map.value
      let child := body.eliminateAlong (.term scope (domain.reindex change)) head.map.value
      let introProof := (NativeJudgement.lambda (.pull form change) child : NativeJudgement false scope
        (DependentPiSigma.lambda (oldBody.pull head.map.value)))
      finish (head.pi tail) (.pi form body.formation) introProof
        (pi_substitute_lambda head tail oldBody _ (Section.recover_compares tail oldBody))
  | _, _, _, _, _, .apply (domain := domain) (bodyType := bodyType)
      (function := fnValue) (argument := argValue) form fn arg, _, _, scope, change =>
      let head := Comparison.canonical domain change
      let tail := Comparison.canonical bodyType head.map.value
      let fnProof := localizeProof (head.pi tail) fnValue
        (.pi (.pull arg.formation change) (.pull form head.map.value)) (fn.eliminateAlong scope change)
      let argProof := arg.eliminateAlong scope change
      let agree : Section.Compares head argValue (argValue.pull change) := Section.recover_compares head argValue
      let selected := selectedBody head tail argValue (argValue.pull change) agree
      let applicationProof := (NativeJudgement.apply (.pull form head.map.value) fnProof argProof : NativeJudgement false scope
          (application (CutFreeJudgement.localize (head.pi tail) fnValue) (argValue.pull change)))
      finish selected (.pull form argValue.member) applicationProof
        (pi_substitute_apply head tail fnValue _ argValue _
          (CutFreeJudgement.localize_compares (head.pi tail) fnValue) agree)
  | _, _, _, _, _, .pair (domain := domain) (bodyType := bodyType)
      (first := oldFirst) (second := oldSecond) form firstProof secondProof, _, _, scope, change =>
      let head := Comparison.canonical domain change
      let tail := Comparison.canonical bodyType head.map.value
      let firstLocal := firstProof.eliminateAlong scope change
      let agrees : Section.Compares head oldFirst (oldFirst.pull change) := Section.recover_compares head oldFirst
      let selected := selectedBody head tail oldFirst (oldFirst.pull change) agrees
      let secondLocal := localizeProof selected oldSecond
        (.pull (.pull form head.map.value) (oldFirst.pull change).member)
        (secondProof.eliminateAlong scope change)
      let pairProof := (NativeJudgement.pair (.pull form head.map.value) firstLocal secondLocal : NativeJudgement false scope
          (pairTerm (oldFirst.pull change) (CutFreeJudgement.localize selected oldSecond)))
      finish (head.sigma tail) (.sigma firstProof.formation form) pairProof
        (sigma_substitute_pair head tail oldFirst _ oldSecond _ agrees
          (CutFreeJudgement.localize_compares selected oldSecond))
  | _, _, _, _, _, .first (domain := domain) (bodyType := bodyType) (pair := oldPair) form proof, _, _, scope, change =>
      let head := Comparison.canonical domain change
      let tail := Comparison.canonical bodyType head.map.value
      let localPair := localizeProof (head.sigma tail) oldPair
        (.sigma (.pull form change) (.pull (.given bodyType) head.map.value)) (proof.eliminateAlong scope change)
      let projection := (NativeJudgement.first (.pull form change) localPair :
        NativeJudgement false scope (sigmaFirst (CutFreeJudgement.localize (head.sigma tail) oldPair)))
      finish head form projection
        (sigma_substitute_first head tail oldPair _
          (CutFreeJudgement.localize_compares (head.sigma tail) oldPair))
  | _, _, _, _, _, .second (domain := domain) (bodyType := bodyType) (pair := oldPair) form proof, _, _, scope, change =>
      let head := Comparison.canonical domain change
      let tail := Comparison.canonical bodyType head.map.value
      let localMember := CutFreeJudgement.localize (head.sigma tail) oldPair
      let localPair := localizeProof (head.sigma tail) oldPair
        (.sigma (.pull (.given domain) change) (.pull form head.map.value)) (proof.eliminateAlong scope change)
      let pairMatch : Section.Compares (head.sigma tail) oldPair localMember :=
        CutFreeJudgement.localize_compares (head.sigma tail) oldPair
      let selected := selectedBody head tail (sigmaFirst oldPair) (sigmaFirst localMember)
        (sigma_substitute_first head tail oldPair localMember pairMatch)
      let projection := (NativeJudgement.second (.pull form head.map.value) localPair :
        NativeJudgement false scope (sigmaSecond localMember))
      finish selected (.pull form (sigmaFirst oldPair).member) projection
        (sigma_substitute_second head tail oldPair localMember pairMatch)
  | _, _, _, _, _, .convert (member := member) form iso proof, _, _, scope, change =>
      (CutFreeJudgement.convert_pull iso member change) ▸
        (.convert (.pull form change) (iso.reindex change) (proof.eliminateAlong scope change))
  | _, _, _, _, _, .substitute (change := earlier) (type := original) (member := member) _ _ proof, _, _, scope, later =>
      let combined := Comparison.canonical original (later.thenMap earlier)
      let factored := Comparison.factor earlier later combined
      finish factored (.pull proof.formation earlier)
        (proof.eliminateAlong scope (later.thenMap earlier)) (CutFreeJudgement.factor_compares earlier later member)
  | _, _, _, _, _, .path body, _, _, scope, change =>
      pullPath body.formation scope change (body.eliminateAlong (.dimension scope) (liftDimension change))
  | _, _, _, _, _, .pathAt ends body checked, _, _, scope, change =>
      pullPathAt body.formation checked scope change
        (fun side => (ends side).eliminateAlong scope change)
        (body.eliminateAlong (.dimension scope) (liftDimension change))
  | _, _, _, _, _, .pathApply form data operand position, _, _, scope, change =>
      pullPathApply form data position scope change (operand.eliminateAlong scope change)
  | _, _, _, _, _, .kan faces form cap walls valid, _, _, scope, change =>
      pullKan faces form valid scope change (cap.eliminateAlong scope change)
        (fun i => (walls i).eliminateAlong (pulledKanWallScope faces scope change i) (kanWallChange faces change i))
  | _, _, _, _, _, .glue formed left right checked, _, _, scope, change =>
      pullGlue formed checked scope change (left.eliminateAlong scope change)
        (right.eliminateAlong (.face scope (formed.input.face.pull change)) (formed.input.face.contextMap change))
  | _, _, _, _, _, .unglue formed operand, _, _, scope, change =>
      pullUnglue formed scope change (operand.eliminateAlong scope change)
  | _, _, _, _, _, .russell meaning code value, _, _, scope, change =>
      pullRussell meaning change scope (code.eliminateAlong scope change) (value.eliminateAlong scope change)

theorem eliminateAlong_formation {context new : Presheaf.{0}}
    {scope : Telescope context count} {type : Small context} {member : Section type}
    (proof : NativeJudgement cuts scope member) (target : Telescope new newCount) (change : Map new context) :
    (proof.eliminateAlong target change).formation = .pull proof.formation change := by
  cases proof with
  | kan faces form cap walls valid =>
    simpa only [eliminateAlong, formation] using
      pullKan_formation faces form valid target change (cap.eliminateAlong target change)
        (fun i => (walls i).eliminateAlong (pulledKanWallScope faces target change i) (kanWallChange faces change i))
  | _ => simp only [eliminateAlong, finish, cast_formation, formation,
    pullPath_formation, pullPathAt_formation, pullPathApply_formation,
    pullGlue_formation, pullUnglue_formation, pullRussell_formation]

/-- Invocation at the original context. Logical and cubical rules
retain their original operands until an actual cut moves them. -/
def eliminate :
    {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {type : Small context} → {member : Section type} →
    NativeJudgement cuts scope member → NativeJudgement false scope member
  | _, _, _, _, _, .supplied form member => .supplied form member
  | _, _, _, _, _, .variable scope index => .variable scope index
  | _, _, _, _, _, .lambda form body => .lambda form body.eliminate
  | _, _, _, _, _, .apply form fn arg => .apply form fn.eliminate arg.eliminate
  | _, _, _, _, _, .pair form left right => .pair form left.eliminate right.eliminate
  | _, _, _, _, _, .first form arg => .first form arg.eliminate
  | _, _, _, _, _, .second form arg => .second form arg.eliminate
  | _, _, scope, _, _, .substitute (change := change) _ _ child => child.eliminateAlong scope change
  | _, _, _, _, _, .convert form iso child => .convert form iso child.eliminate
  | _, _, _, _, _, .path body => .path body.eliminate
  | _, _, _, _, _, .pathAt ends body fit => .pathAt (fun side => (ends side).eliminate) body.eliminate fit
  | _, _, _, _, _, .pathApply form line part position => .pathApply form line part.eliminate position
  | _, _, _, _, _, .kan faces form cap walls fit => .kan faces form cap.eliminate (fun i => (walls i).eliminate) fit
  | _, _, _, _, _, .glue formed base part fit => .glue formed base.eliminate part.eliminate fit
  | _, _, _, _, _, .unglue formed part => .unglue formed part.eliminate
  | _, _, _, _, _, .russell meaning code value => .russell meaning code.eliminate value.eliminate

theorem eliminate_formation {context : Presheaf.{0}}
    {scope : Telescope context count} {type : Small context} {member : Section type}
    (proof : NativeJudgement cuts scope member) : proof.eliminate.formation = proof.formation := by
  induction proof <;> simp_all only [eliminate, formation, eliminateAlong_formation]

theorem eliminateAlong_tree {context : Presheaf.{0}} {scope : Telescope context count}
    {type : Small context} {member : Section type} (proof : NativeJudgement cuts scope member) :
    ∀ {new : Presheaf.{0}} {newCount : Nat} (target : Telescope new newCount) (change : Map new context),
      (proof.eliminateAlong target change).tree = proof.tree := by
  induction proof with
  | kan faces form cap walls valid capIH wallsIH =>
    intro _ _ target change
    simp only [eliminateAlong, tree]
    have exactTree := pullKan_tree faces form valid target change (cap.eliminateAlong target change)
      (fun i => (walls i).eliminateAlong (pulledKanWallScope faces target change i) (kanWallChange faces change i))
    refine exactTree.trans ?_
    have wallShapes : (fun i => ((walls i).eliminateAlong (pulledKanWallScope faces target change i)
        (kanWallChange faces change i)).tree) = fun i => (walls i).tree :=
      funext (fun i => wallsIH i _ _)
    rw [capIH target change]
    exact congrArg (fun rows => RuleTree.node .kan (cap.tree :: List.ofFn rows)) wallShapes
  | _ =>
    intro _ _ target change
    simp_all only [eliminateAlong, tree, finish, cast_tree, localizeProof, pullPath_tree,
      pullPathAt_tree, pullPathApply_tree, pullGlue_tree, pullUnglue_tree, pullRussell_tree]

theorem eliminate_tree {context : Presheaf.{0}} {scope : Telescope context count}
    {type : Small context} {member : Section type} (proof : NativeJudgement cuts scope member) :
    proof.eliminate.tree = proof.tree := by
  induction proof <;> simp_all only [eliminate, tree, eliminateAlong_tree]

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.NativeJudgement

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.NativeRussellCutExample

open PresheafNat (terminal naturals fibrantNat discreteMotive)
open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open MixedSubstitution (Code)
open DependentRussell (selected selectedFormation)

private abbrev parameters := Telescope.empty terminal
private abbrev sourceScope := Telescope.term parameters fibrantNat

private abbrev carrier := variableType sourceScope (0 : Fin 1)
private def witness : Section carrier := variableSection sourceScope (0 : Fin 1)
private def indexFamily : Small naturals := discreteMotive fun n => Fin (n+1)
private def index : Map carrier.family.total naturals := ⟨fun member => member.2, fun _ _ => rfl⟩
private def meaning : Map carrier.family.total russellUniverse.{0} := index.thenMap indexFamily.classify
private def indexedAt : Map fibrantNat.family.total naturals := witness.member.thenMap index

private theorem selection : selected witness meaning = indexFamily.reindex indexedAt := by
  change Russell.decodeFibrant (indexedAt.thenMap indexFamily.classify) = _
  rw [DependentRussell.reuse_substitute, Russell.decodeFibrant_classify]

private def marked : Section (indexFamily.reindex indexedAt) :=
  ⟨⟨fun site => ⟨site, ⟨indexedAt.apply site, Nat.lt_succ_self _⟩⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def chosen : Section (selected witness meaning) := selection.symm ▸ marked
private abbrev tagType := fibrantNat.reindex
  ((selected witness meaning).family.projection.thenMap fibrantNat.family.projection)

private def tag : Section (tagType.reindex chosen.member) :=
  ⟨⟨fun site => ⟨site, (3 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def checkedValue : NativeJudgement true sourceScope (sigmaFirst (pairTerm chosen tag)) :=
  .first (selectedFormation witness meaning)
    (.pair (.given tagType) (.supplied (selectedFormation witness meaning) chosen)
      (.supplied (.pull (.given tagType) chosen.member) tag))

private def checkedRussell : NativeJudgement true sourceScope (sigmaFirst (pairTerm chosen tag)) :=
  .russell meaning (.variable sourceScope (0 : Fin 1)) checkedValue

private def numeralAt (n : Nat) : Map terminal fibrantNat.family.total :=
  ⟨fun site => ⟨site, n⟩, fun _ _ => rfl⟩

private def checkedCut (n : Nat) :
    NativeJudgement true parameters ((sigmaFirst (pairTerm chosen tag)).pull (numeralAt n)) :=
  .substitute rfl (Code.factor sourceScope (numeralAt n)) checkedRussell

/-- The inserted numeral chooses the actual Fin fibre. Cut elimination
keeps the Russell node, its carrier, and the value's pair and
projection, with the original cut's exact selected formation. -/
theorem dependent_carrier_cut (n : Nat) :
    (checkedCut n).eliminate.tree =
      .node .russell [.node .leaf [], .node .first [.node .pair [.node .leaf [], .node .leaf []]]] ∧
    (checkedCut n).eliminate.formation = .pull (selectedFormation witness meaning) (numeralAt n) ∧
    ((selected witness meaning).reindex (numeralAt n)).family.fibre (d := 0) () = Fin (n+1) := by
  refine ⟨(checkedCut n).eliminate_tree, (checkedCut n).eliminate_formation, ?_⟩
  rw [selection]
  rfl

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.NativeRussellCutExample

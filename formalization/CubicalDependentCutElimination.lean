import CubicalRawPathReduction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open ScheduledRussellProducts (Small)
open FormationCompiler (Comparison Derivation)

namespace Judgement

/-- Absence of explicit term substitution throughout a checked derivation.
Type formation annotations and specified conversion maps are retained. -/
def CutFree : {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {type : Small context} → {member : Section type} → Judgement scope member → Prop
  | _, _, _, _, _, .supplied _ _ | _, _, _, _, _, .variable _ _ => True
  | _, _, _, _, _, .lambda _ body => body.CutFree
  | _, _, _, _, _, .apply _ fn arg => fn.CutFree ∧ arg.CutFree
  | _, _, _, _, _, .pair _ left right => left.CutFree ∧ right.CutFree
  | _, _, _, _, _, .first _ projected | _, _, _, _, _, .second _ projected => projected.CutFree
  | _, _, _, _, _, .substitute _ _ => False
  | _, _, _, _, _, .convert _ _ arg => arg.CutFree

end Judgement

abbrev CutFreeJudgement {context : Presheaf.{0}} (scope : Telescope context count)
    {type : Small context} (member : Section type) :=
  {proof : Judgement scope member // proof.CutFree}

namespace CutFreeJudgement

variable {old new : Presheaf.{0}} {scope : Telescope new count} {change : Map new old}
variable {source : Small old} {localType : Small new}

private theorem section_ext {context : Presheaf.{0}} {type : Small context} {left right : Section type}
    (equal : left.member = right.member) : left = right := by
  cases left
  cases right
  cases equal
  rfl

def convertProof {before after : Small new} {member : Section before}
    (proof : CutFreeJudgement scope member) (form : Derivation new after) (iso : FibrantIso before after) :
    CutFreeJudgement scope (convert iso member) :=
  ⟨.convert form iso proof.val, proof.property⟩

def reverseIso (iso : FibrantIso localType (source.reindex change)) :
    FibrantIso (source.reindex change) localType :=
  ⟨iso.backward, iso.forward, iso.forward_backward, iso.backward_forward,
    iso.backward_preserves, iso.forward_preserves⟩

private theorem comparison_forward (comparison : Comparison localType source change)
    (member : localType.family.total.At d) :
    (source.family.reindexFamilyMap change).value.apply (comparison.iso.forward.value.apply member) =
      comparison.map.value.apply member :=
  Fibrant.reindexIso_forward_project comparison.map comparison.lift comparison.preserves member

theorem convert_to_pull (comparison : Comparison localType source change)
    {original : Section source} {current : Section localType}
    (agrees : Section.Compares comparison original current) :
    convert comparison.iso current = original.pull change := by
  apply section_ext
  apply Section.recover_unique (Comparison.canonical source change) (original.along change)
  intro d site
  exact (comparison_forward comparison (current.member.apply site)).trans (agrees site)

/-- Retain the reassembled derivation, using the canonical comparison
only to restore the specified output type and section. -/
def finish (comparison : Comparison localType source change) {original : Section source} {current : Section localType}
    (form : Derivation old source) (built : CutFreeJudgement scope current)
    (agrees : Section.Compares comparison original current) : CutFreeJudgement scope (original.pull change) :=
  (convert_to_pull comparison agrees) ▸ built.convertProof (.pull form change) comparison.iso

theorem cast_formation {type : Small new} {first next : Section type}
    (proof : CutFreeJudgement scope first) (same : first = next) :
    (same ▸ proof : CutFreeJudgement scope next).val.formation = proof.val.formation := by
  subst next
  rfl

theorem finish_formation (comparison : Comparison localType source change)
    {original : Section source} {current : Section localType}
    (form : Derivation old source) (built : CutFreeJudgement scope current)
    (agrees : Section.Compares comparison original current) :
    (finish comparison form built agrees).val.formation = .pull form change :=
  cast_formation (built.convertProof (.pull form change) comparison.iso) (convert_to_pull comparison agrees)

def localize (comparison : Comparison localType source change) (original : Section source) :
    Section localType :=
  convert (reverseIso comparison.iso) (original.pull change)

theorem localize_compares (comparison : Comparison localType source change) (original : Section source) :
    Section.Compares comparison original (localize comparison original) := by
  intro d site
  let pulled := (original.pull change).member.apply site
  change comparison.map.value.apply (comparison.iso.backward.value.apply pulled) =
    original.member.apply (change.apply site)
  have forward := comparison_forward comparison (comparison.iso.backward.value.apply pulled)
  rw [comparison.iso.forward_backward pulled] at forward
  exact forward.symm.trans (Section.recover_value (Comparison.canonical source change) (original.along change) site)

def localizeProof (comparison : Comparison localType source change) (original : Section source)
    (form : Derivation new localType) (proof : CutFreeJudgement scope (original.pull change)) :
    CutFreeJudgement scope (localize comparison original) :=
  proof.convertProof form (reverseIso comparison.iso)

theorem convert_pull {B : Small old} (iso : FibrantIso source B) (member : Section source)
    (sub : Map new old) :
    convert (iso.reindex sub) (member.pull sub) = (convert iso member).pull sub := by
  apply section_ext
  apply Section.recover_unique (Comparison.canonical B sub) ((convert iso member).along sub)
  intro d site
  exact (iso.reindex_forward_project sub ((member.pull sub).member.apply site)).trans
    (congrArg iso.forward.value.apply (Section.recover_value (Comparison.canonical source sub) (member.along sub) site))

theorem factor_compares {middle : Presheaf.{0}} (outer : Map middle old) (inner : Map new middle)
    (member : Section source) :
    Section.Compares
      (Comparison.factor outer inner (Comparison.canonical source (inner.thenMap outer)))
      (member.pull outer) (member.pull (inner.thenMap outer)) := by
  intro d site
  let projection := source.family.reindexFamilyMap outer
  let lifts := source.family.reindexLift outer
  let target := (member.pull (inner.thenMap outer)).member.apply site
  let factor := Comparison.factor outer inner (Comparison.canonical source (inner.thenMap outer))
  apply lifts.ext
  · exact (factor.map.over target).trans
      ((congrArg inner.apply ((member.pull (inner.thenMap outer)).indexed site)).trans
        ((member.pull outer).indexed (inner.apply site)).symm)
  · change projection.value.apply (lifts.lift (inner.apply target.1)
      ((source.family.reindexFamilyMap (inner.thenMap outer)).value.apply target)
      ((source.family.reindexFamilyMap (inner.thenMap outer)).over target)) =
      projection.value.apply ((member.pull outer).member.apply (inner.apply site))
    exact (lifts.lift_value _ _ _).trans
      ((Section.recover_value (Comparison.canonical source (inner.thenMap outer))
        (member.along (inner.thenMap outer)) site).trans
        (Section.recover_value (Comparison.canonical source outer) (member.along outer) (inner.apply site)).symm)

end CutFreeJudgement

namespace Judgement

/-- Move a cut into the premises of the actual checked constructors.
For application and projections the captured sections determine the
result's Cartesian comparison at their dynamically selected indices. -/
def eliminateAlong :
    {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {type : Small context} → {member : Section type} → Judgement scope member →
    {new : Presheaf.{0}} → {newCount : Nat} → (localScope : Telescope new newCount) →
    (change : Map new context) → CutFreeJudgement localScope (member.pull change)
  | _, _, _, _, _, .supplied form member, _, _, _, change =>
      ⟨.supplied (.pull form change) (member.pull change), True.intro⟩
  | _, _, _, _, _, .variable scope index, _, _, _, change =>
      ⟨.supplied (.pull (variableFormation scope index) change) ((variableSection scope index).pull change), True.intro⟩
  | _, _, _, _, _, .lambda (domain := domain) (bodyType := bodyType) (body := oldBody) form body, _, _, scope, change =>
      let head := Comparison.canonical domain change
      let tail := Comparison.canonical bodyType head.map.value
      let child := body.eliminateAlong (.term scope (domain.reindex change)) head.map.value
      let introProof := (⟨.lambda (.pull form change) child.val, child.property⟩ : CutFreeJudgement scope
        (DependentPiSigma.lambda (oldBody.pull head.map.value)))
      CutFreeJudgement.finish (head.pi tail) (.pi form body.formation) introProof
        (pi_substitute_lambda head tail oldBody _ (Section.recover_compares tail oldBody))
  | _, _, _, _, _, .apply (domain := domain) (bodyType := bodyType)
      (function := fnValue) (argument := argValue) form fn arg, _, _, scope, change =>
      let head := Comparison.canonical domain change
      let tail := Comparison.canonical bodyType head.map.value
      let fnProof := CutFreeJudgement.localizeProof (head.pi tail) fnValue
        (.pi (.pull arg.formation change) (.pull form head.map.value)) (fn.eliminateAlong scope change)
      let argProof := arg.eliminateAlong scope change
      let agree : Section.Compares head argValue (argValue.pull change) := Section.recover_compares head argValue
      let selected := selectedBody head tail argValue (argValue.pull change) agree
      let applicationProof := (⟨.apply (.pull form head.map.value) fnProof.val argProof.val,
        ⟨fnProof.property, argProof.property⟩⟩ : CutFreeJudgement scope
          (application (CutFreeJudgement.localize (head.pi tail) fnValue) (argValue.pull change)))
      CutFreeJudgement.finish selected (.pull form argValue.member) applicationProof
        (pi_substitute_apply head tail fnValue _ argValue _
          (CutFreeJudgement.localize_compares (head.pi tail) fnValue) agree)
  | _, _, _, _, _, .pair (domain := domain) (bodyType := bodyType)
      (first := oldFirst) (second := oldSecond) form firstProof secondProof, _, _, scope, change =>
      let head := Comparison.canonical domain change
      let tail := Comparison.canonical bodyType head.map.value
      let firstLocal := firstProof.eliminateAlong scope change
      let agrees : Section.Compares head oldFirst (oldFirst.pull change) := Section.recover_compares head oldFirst
      let selected := selectedBody head tail oldFirst (oldFirst.pull change) agrees
      let secondLocal := CutFreeJudgement.localizeProof selected oldSecond
        (.pull (.pull form head.map.value) (oldFirst.pull change).member)
        (secondProof.eliminateAlong scope change)
      let pairProof := (⟨.pair (.pull form head.map.value) firstLocal.val secondLocal.val,
        ⟨firstLocal.property, secondLocal.property⟩⟩ : CutFreeJudgement scope
          (pairTerm (oldFirst.pull change) (CutFreeJudgement.localize selected oldSecond)))
      CutFreeJudgement.finish (head.sigma tail) (.sigma firstProof.formation form) pairProof
        (sigma_substitute_pair head tail oldFirst _ oldSecond _ agrees
          (CutFreeJudgement.localize_compares selected oldSecond))
  | _, _, _, _, _, .first (domain := domain) (bodyType := bodyType) (pair := oldPair) form proof, _, _, scope, change =>
      let head := Comparison.canonical domain change
      let tail := Comparison.canonical bodyType head.map.value
      let localPair := CutFreeJudgement.localizeProof (head.sigma tail) oldPair
        (.sigma (.pull form change) (.pull (.given bodyType) head.map.value)) (proof.eliminateAlong scope change)
      let projection := (⟨.first (.pull form change) localPair.val, localPair.property⟩ :
        CutFreeJudgement scope (sigmaFirst (CutFreeJudgement.localize (head.sigma tail) oldPair)))
      CutFreeJudgement.finish head form projection
        (sigma_substitute_first head tail oldPair _
          (CutFreeJudgement.localize_compares (head.sigma tail) oldPair))
  | _, _, _, _, _, .second (domain := domain) (bodyType := bodyType) (pair := oldPair) form proof, _, _, scope, change =>
      let head := Comparison.canonical domain change
      let tail := Comparison.canonical bodyType head.map.value
      let localMember := CutFreeJudgement.localize (head.sigma tail) oldPair
      let localPair := CutFreeJudgement.localizeProof (head.sigma tail) oldPair
        (.sigma (.pull (.given domain) change) (.pull form head.map.value)) (proof.eliminateAlong scope change)
      let pairMatch : Section.Compares (head.sigma tail) oldPair localMember :=
        CutFreeJudgement.localize_compares (head.sigma tail) oldPair
      let selected := selectedBody head tail (sigmaFirst oldPair) (sigmaFirst localMember)
        (sigma_substitute_first head tail oldPair localMember pairMatch)
      let projection := (⟨.second (.pull form head.map.value) localPair.val, localPair.property⟩ :
        CutFreeJudgement scope (sigmaSecond localMember))
      CutFreeJudgement.finish selected (.pull form (sigmaFirst oldPair).member) projection
        (sigma_substitute_second head tail oldPair localMember pairMatch)
  | _, _, _, _, _, .convert (member := member) form iso proof, _, _, scope, change =>
      (CutFreeJudgement.convert_pull iso member change) ▸
        ((proof.eliminateAlong scope change).convertProof (.pull form change) (iso.reindex change))
  | _, _, _, _, _, .substitute (change := earlier) (type := original) (member := member) _ proof, _, _, scope, later =>
      let combined := Comparison.canonical original (later.thenMap earlier)
      let factored := Comparison.factor earlier later combined
      CutFreeJudgement.finish factored (.pull proof.formation earlier)
        (proof.eliminateAlong scope (later.thenMap earlier)) (CutFreeJudgement.factor_compares earlier later member)

theorem eliminateAlong_formation {context new : Presheaf.{0}}
    {scope : Telescope context count} {type : Small context} {member : Section type}
    (proof : Judgement scope member) (localScope : Telescope new newCount) (change : Map new context) :
    (proof.eliminateAlong localScope change).val.formation = .pull proof.formation change := by
  cases proof <;> simp only [eliminateAlong, formation, CutFreeJudgement.finish,
    CutFreeJudgement.cast_formation, CutFreeJudgement.convertProof]

/-- Cut elimination at the original judgement, with the original
indices. Only a cut invokes rebuilding in a different context. -/
def eliminate :
    {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {type : Small context} → {member : Section type} →
    Judgement scope member → CutFreeJudgement scope member
  | _, _, _, _, _, .supplied form member => ⟨.supplied form member, True.intro⟩
  | _, _, _, _, _, .variable scope index => ⟨.variable scope index, True.intro⟩
  | _, _, _, _, _, .lambda form body =>
    let built := body.eliminate
    ⟨.lambda form built.val, built.property⟩
  | _, _, _, _, _, .apply form fn arg =>
    let fnBuilt := fn.eliminate
    let argBuilt := arg.eliminate
    ⟨.apply form fnBuilt.val argBuilt.val, ⟨fnBuilt.property, argBuilt.property⟩⟩
  | _, _, _, _, _, .pair form left right =>
    let first := left.eliminate
    let next := right.eliminate
    ⟨.pair form first.val next.val, ⟨first.property, next.property⟩⟩
  | _, _, _, _, _, .first form arg =>
    let built := arg.eliminate
    ⟨.first form built.val, built.property⟩
  | _, _, _, _, _, .second form arg =>
    let built := arg.eliminate
    ⟨.second form built.val, built.property⟩
  | _, _, scope, _, _, .substitute (change := map) _ proof => proof.eliminateAlong scope map
  | _, _, _, _, _, .convert form iso arg => arg.eliminate.convertProof form iso

theorem eliminate_formation :
    {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {type : Small context} → {member : Section type} →
    (proof : Judgement scope member) → proof.eliminate.val.formation = proof.formation
  | _, _, _, _, _, .supplied _ _ | _, _, _, _, _, .variable _ _ => rfl
  | _, _, _, _, _, .lambda form body => congrArg (Derivation.pi form) body.eliminate_formation
  | _, _, _, _, _, .pair form left _ => congrArg (fun value => Derivation.sigma value form) left.eliminate_formation
  | _, _, _, _, _, .apply _ _ _ | _, _, _, _, _, .first _ _ | _, _, _, _, _, .second _ _
    | _, _, _, _, _, .convert _ _ _ => rfl
  | _, _, scope, _, _, .substitute (change := map) _ proof => proof.eliminateAlong_formation scope map

end Judgement

namespace Judgement

/-- The ordinary logical tree, forgetting type conversions and cuts. -/
inductive RuleTree where
  | leaf
  | lambda (body : RuleTree)
  | apply (function argument : RuleTree)
  | pair (left right : RuleTree)
  | first (target : RuleTree)
  | second (target : RuleTree)
deriving DecidableEq

def ruleTree : {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {type : Small context} → {member : Section type} → Judgement scope member → RuleTree
  | _, _, _, _, _, .supplied _ _ | _, _, _, _, _, .variable _ _ => .leaf
  | _, _, _, _, _, .lambda _ body => .lambda body.ruleTree
  | _, _, _, _, _, .apply _ fn arg => .apply fn.ruleTree arg.ruleTree
  | _, _, _, _, _, .pair _ left right => .pair left.ruleTree right.ruleTree
  | _, _, _, _, _, .first _ projected => .first projected.ruleTree
  | _, _, _, _, _, .second _ projected => .second projected.ruleTree
  | _, _, _, _, _, .substitute _ proof | _, _, _, _, _, .convert _ _ proof => proof.ruleTree

end Judgement

namespace CutFreeJudgement

variable {old new : Presheaf.{0}} {scope : Telescope new count} {change : Map new old}
variable {source : Small old} {localType : Small new}

theorem cast_tree {type : Small new} {first next : Section type}
    (proof : CutFreeJudgement scope first) (same : first = next) :
    (same ▸ proof : CutFreeJudgement scope next).val.ruleTree = proof.val.ruleTree := by
  subst next
  rfl

theorem finish_tree (comparison : Comparison localType source change)
    {original : Section source} {current : Section localType}
    (form : Derivation old source) (built : CutFreeJudgement scope current)
    (agrees : Section.Compares comparison original current) :
    (finish comparison form built agrees).val.ruleTree = built.val.ruleTree :=
  cast_tree (built.convertProof (.pull form change) comparison.iso) (convert_to_pull comparison agrees)

end CutFreeJudgement

namespace Judgement

theorem eliminateAlong_tree {context : Presheaf.{0}}
    {scope : Telescope context count} {type : Small context} {member : Section type}
    (proof : Judgement scope member) :
    ∀ {new : Presheaf.{0}} {newCount : Nat} (localScope : Telescope new newCount) (change : Map new context),
      (proof.eliminateAlong localScope change).val.ruleTree = proof.ruleTree := by
  induction proof with
  | supplied form member => intros; rfl
  | «variable» scope index => intros; rfl
  | lambda form body ih =>
    intro _ _ localScope change
    simp only [eliminateAlong, CutFreeJudgement.finish, CutFreeJudgement.cast_tree,
      CutFreeJudgement.convertProof, ruleTree, ih]
  | apply form fn arg ihFn ihArg =>
    intro _ _ localScope change
    simp only [eliminateAlong, CutFreeJudgement.finish, CutFreeJudgement.cast_tree,
      CutFreeJudgement.localizeProof, CutFreeJudgement.convertProof, ruleTree, ihFn, ihArg]
  | pair form left right ihLeft ihRight =>
    intro _ _ localScope change
    simp only [eliminateAlong, CutFreeJudgement.finish, CutFreeJudgement.cast_tree,
      CutFreeJudgement.localizeProof, CutFreeJudgement.convertProof, ruleTree, ihLeft, ihRight]
  | first form proof ih =>
    intro _ _ localScope change
    simp only [eliminateAlong, CutFreeJudgement.finish, CutFreeJudgement.cast_tree,
      CutFreeJudgement.localizeProof, CutFreeJudgement.convertProof, ruleTree, ih]
  | second form proof ih =>
    intro _ _ localScope change
    simp only [eliminateAlong, CutFreeJudgement.finish, CutFreeJudgement.cast_tree,
      CutFreeJudgement.localizeProof, CutFreeJudgement.convertProof, ruleTree, ih]
  | substitute written proof ih =>
    intro _ _ localScope change
    simp only [eliminateAlong, CutFreeJudgement.finish,
      CutFreeJudgement.convertProof, ruleTree, ih]
  | convert form iso proof ih =>
    intro _ _ localScope change
    simp only [eliminateAlong, CutFreeJudgement.cast_tree, CutFreeJudgement.convertProof, ruleTree, ih]

theorem eliminate_tree {context : Presheaf.{0}} {scope : Telescope context count}
    {type : Small context} {member : Section type} (proof : Judgement scope member) :
    proof.eliminate.val.ruleTree = proof.ruleTree := by
  induction proof with
  | supplied _ _ | «variable» _ _ => rfl
  | lambda _ _ ih => exact congrArg RuleTree.lambda ih
  | apply _ _ _ one next => simp only [eliminate, ruleTree, one, next]
  | pair _ _ _ one next => simp only [eliminate, ruleTree, one, next]
  | first _ _ ih => exact congrArg RuleTree.first ih
  | second _ _ ih => exact congrArg RuleTree.second ih
  | substitute written proof _ => exact proof.eliminateAlong_tree _ _
  | convert _ _ _ ih => exact ih

end Judgement

namespace Typed

def eliminateCuts {context : Presheaf.{0}} {scope : Telescope context count} (before : Typed scope) :
    {after : Typed scope // after.checked.derivation.CutFree} :=
  let normalized := before.checked.derivation.eliminate
  ⟨⟨before.type, ⟨before.checked.member, normalized.val⟩⟩, normalized.property⟩

theorem eliminateCuts_reading {context : Presheaf.{0}} {scope : Telescope context count} (before : Typed scope) :
    before.eliminateCuts.val.inferredMember = before.inferredMember :=
  congrArg (InferredMember.mk before.type before.checked.member) before.checked.derivation.eliminate_formation

theorem eliminateCuts_tree {context : Presheaf.{0}} {scope : Telescope context count} (before : Typed scope) :
    before.eliminateCuts.val.checked.derivation.ruleTree = before.checked.derivation.ruleTree :=
  before.checked.derivation.eliminate_tree

end Typed

namespace Raw

def eliminateCuts {context : Presheaf.{0}} {scope : Telescope context count} (term : Raw scope) (registry : Conversions) :
    Option {after : Typed scope // after.checked.derivation.CutFree} :=
  (term.infer registry).map Typed.eliminateCuts

theorem eliminateCuts_accepts {context : Presheaf.{0}} {scope : Telescope context count} (term : Raw scope)
    (registry : Conversions) : (term.eliminateCuts registry).isSome = (term.infer registry).isSome :=
  Option.isSome_map

theorem eliminateCuts_exact {context : Presheaf.{0}} {scope : Telescope context count} (term : Raw scope)
    (registry : Conversions) {accepted : Typed scope} (read : term.infer registry = some accepted) :
    ∃ after, term.eliminateCuts registry = some after ∧ after.val.inferredMember = accepted.inferredMember := by
  exact ⟨accepted.eliminateCuts, congrArg (Option.map Typed.eliminateCuts) read, accepted.eliminateCuts_reading⟩

end Raw

namespace CutEliminationExample

open PresheafNat (terminal naturals fibrantNat discreteMotive)
open MixedSubstitution (Code)

private abbrev scope := Telescope.empty terminal

private def numeral (n : Nat) : Section fibrantNat :=
  ⟨⟨fun site => ⟨site, n⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def number : Map fibrantNat.family.total naturals :=
  ⟨fun value => value.2, fun _ _ => rfl⟩

private def family : Small fibrantNat.family.total :=
  (discreteMotive (fun n => Fin (n+1))).reindex number

private def finMember (n : Nat) (label : Fin (n+1)) : Section (family.reindex (numeral n).member) :=
  ⟨⟨fun site => ⟨site, label⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def projected (n : Nat) (label : Fin (n+1)) :
    Judgement scope (sigmaSecond (pairTerm (numeral n) (finMember n label))) :=
  .second (.given family) (.pair (.given family)
    (.supplied (.given fibrantNat) (numeral n))
    (.supplied (.pull (.given family) (numeral n).member) (finMember n label)))

private def identityCode : Code terminal scope (Map.identityMap terminal) :=
  Code.factor scope (Map.identityMap terminal)

private def nested (n : Nat) (label : Fin (n+1)) :
    Judgement scope
      (((sigmaSecond (pairTerm (numeral n) (finMember n label))).pull (Map.identityMap terminal)).pull
        (Map.identityMap terminal)) :=
  .substitute identityCode (.substitute identityCode (projected n label))

/-- A pair and its dependency-selecting second projection both survive
two nested explicit cuts. The selected finite value remains in its fibre. -/
theorem nested_projection (n : Nat) (label : Fin (n+1)) :
    (nested n label).eliminate.val.CutFree ∧
    (nested n label).eliminate.val.ruleTree = .second (.pair .leaf .leaf) ∧
    (nested n label).eliminate.val.formation = (nested n label).formation :=
  ⟨(nested n label).eliminate.property, (nested n label).eliminate_tree, (nested n label).eliminate_formation⟩

private def pullDepth : {context : Presheaf.{0}} → {type : Small context} → Derivation context type → Nat
  | _, _, .pull inner _ => pullDepth inner + 1
  | _, _, _ => 0

private def literal : Raw scope := .given (.given fibrantNat) (numeral 7)
private def silent : Conversions := ⟨fun _ _ => none⟩
private def twoCuts : Raw scope := .substitute scope identityCode (.substitute scope identityCode literal)
private def fusedCut : Raw scope := .substitute scope (identityCode.precompose (Map.identityMap terminal)) literal

/-- Even when both maps are identities, literal raw fusion changes the
formation tree that a registry is allowed to inspect. -/
theorem literal_fusion_changes_reading :
    (twoCuts.infer silent).map Typed.inferredMember ≠ (fusedCut.infer silent).map Typed.inferredMember := by
  intro equality
  have observe := congrArg (Option.map (fun entry : InferredMember terminal => pullDepth entry.formation)) equality
  change (some 2 : Option Nat) = some 1 at observe
  contradiction

end CutEliminationExample

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

import CubicalParameterExpectedOrdinary

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open ScheduledRussellProducts (Small)
open FormationCompiler (Comparison Derivation)
open NativeJudgement (RuleTree)

namespace SurfaceAt

variable {old new : Presheaf.{0}} {source : Telescope old count} {target : Telescope new newCount}
variable {type : Small old} {localType : Small new}

theorem literalReading {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
    {form : Derivation context type} (checked : SurfaceAt scope form) :
    checked.term.inferredMember = ⟨type, checked.member, form⟩ :=
  congrArg (InferredMember.mk type checked.member) checked.formation

def pullChecked {form : Derivation old type} (checked : SurfaceAt source form)
    (target : Telescope new newCount) (change : Map new old) :
    SurfaceAt target (.pull form change) :=
  ⟨checked.member.pull change, checked.term.pull target change,
    (ParameterDecorated.pull_formation checked.term target change).trans
      (congrArg (fun formed => Derivation.pull formed change) checked.formation)⟩

theorem pullChecked_tree {form : Derivation old type} (checked : SurfaceAt source form)
    (target : Telescope new newCount) (change : Map new old) :
    (checked.pullChecked target change).term.ruleTree = checked.term.ruleTree :=
  (SurfaceReading.ofDecorated checked.term).pull_tree target change

/-- After pulling the original term, expose an independently formed
target type by the inverse of its actual Cartesian comparison. -/
def localizeChecked {change : Map new old} (comparison : Comparison localType type change)
    {form : Derivation old type} (checked : SurfaceAt source form) (target : Telescope new newCount)
    (localForm : Derivation new localType) : SurfaceAt target localForm :=
  ⟨CutFreeJudgement.localize comparison checked.member,
    .convert localForm (CutFreeJudgement.reverseIso comparison.iso) (checked.pullChecked target change).term, rfl⟩

theorem localizeChecked_compares {change : Map new old} (comparison : Comparison localType type change)
    {form : Derivation old type} (checked : SurfaceAt source form) (target : Telescope new newCount)
    (localForm : Derivation new localType) :
    Section.Compares comparison checked.member (checked.localizeChecked comparison target localForm).member :=
  CutFreeJudgement.localize_compares comparison checked.member

theorem localizeChecked_tree {change : Map new old} (comparison : Comparison localType type change)
    {form : Derivation old type} (checked : SurfaceAt source form) (target : Telescope new newCount)
    (localForm : Derivation new localType) :
    (checked.localizeChecked comparison target localForm).term.ruleTree = checked.term.ruleTree :=
  checked.pullChecked_tree target change

private def retarget {first next : Section localType} (term : ParameterDecorated target first)
    (equal : first = next) : ParameterDecorated target next :=
  equal ▸ term

private theorem retarget_formation {first next : Section localType}
    (term : ParameterDecorated target first) (equal : first = next) :
    (retarget term equal).read.formation = term.read.formation := by
  subst next
  rfl

private theorem retarget_tree {first next : Section localType}
    (term : ParameterDecorated target first) (equal : first = next) :
    (retarget term equal).ruleTree = term.ruleTree := by
  subst next
  rfl

/-- Keep the independently checked target term and attach the comparison
to the literal pulled formation. Cartesian uniqueness identifies its
member with the actual pullback. -/
def restorePull {change : Map new old} (comparison : Comparison localType type change)
    (form : Derivation old type) (member : Section type) {localForm : Derivation new localType}
    (checked : SurfaceAt target localForm) (agrees : Section.Compares comparison member checked.member) :
    SurfaceAt target (.pull form change) :=
  let written := ParameterDecorated.convert (.pull form change) comparison.iso checked.term
  let exactMember := CutFreeJudgement.convert_to_pull comparison agrees
  ⟨member.pull change, retarget written exactMember, retarget_formation written exactMember⟩

theorem restorePull_tree {change : Map new old} (comparison : Comparison localType type change)
    (form : Derivation old type) (member : Section type) {localForm : Derivation new localType}
    (checked : SurfaceAt target localForm) (agrees : Section.Compares comparison member checked.member) :
    (restorePull comparison form member checked agrees).term.ruleTree = checked.term.ruleTree :=
  retarget_tree _ (CutFreeJudgement.convert_to_pull comparison agrees)

/-- The actual formed codomain is selected at the actual argument. -/
def applyChecked {domain : Small old} {codomain : Small domain.family.total}
    {head : Derivation old domain} (tail : Derivation _ codomain)
    (fn : SurfaceAt source (.pi head tail)) (arg : SurfaceAt source head) :
    SurfaceAt source (.pull tail arg.member.member) :=
  ⟨application fn.member arg.member, .apply tail fn.term arg.term, rfl⟩

section Across

variable {change : Map new old}
variable {domain : Small old} {codomain : Small domain.family.total}
variable {localDomain : Small new} {localCodomain : Small localDomain.family.total}
variable (domainComparison : Comparison localDomain domain change)
variable (tailComparison : Comparison localCodomain codomain domainComparison.map.value)
variable {head : Derivation old domain} {tail : Derivation _ codomain}
variable {localHead : Derivation new localDomain} {localTail : Derivation _ localCodomain}

/-- Form the application of the two independently checked target
operands. Compare its result in the fibre selected by the target
argument, rather than replacing either operand by a canonical lift. -/
def applicationAcross (fn : SurfaceAt source (.pi head tail)) (arg : SurfaceAt source head)
    (localFn : SurfaceAt target (.pi localHead localTail)) (localArg : SurfaceAt target localHead)
    (fnAgrees : Section.Compares (domainComparison.pi tailComparison) fn.member localFn.member)
    (argAgrees : Section.Compares domainComparison arg.member localArg.member) :
    SurfaceAt target (.pull (.pull tail arg.member.member) change) :=
  restorePull (selectedBody domainComparison tailComparison arg.member localArg.member argAgrees)
    (.pull tail arg.member.member) (application fn.member arg.member)
    (applyChecked localTail localFn localArg)
    (pi_substitute_apply domainComparison tailComparison fn.member localFn.member arg.member localArg.member
      fnAgrees argAgrees)

theorem applicationAcross_reading (fn : SurfaceAt source (.pi head tail)) (arg : SurfaceAt source head)
    (localFn : SurfaceAt target (.pi localHead localTail)) (localArg : SurfaceAt target localHead)
    (fnAgrees : Section.Compares (domainComparison.pi tailComparison) fn.member localFn.member)
    (argAgrees : Section.Compares domainComparison arg.member localArg.member) :
    (applicationAcross domainComparison tailComparison fn arg localFn localArg fnAgrees argAgrees).term.inferredMember =
      ((applyChecked tail fn arg).pullChecked target change).term.inferredMember := by
  rw [literalReading, literalReading]
  rfl

theorem applicationAcross_tree (fn : SurfaceAt source (.pi head tail)) (arg : SurfaceAt source head)
    (localFn : SurfaceAt target (.pi localHead localTail)) (localArg : SurfaceAt target localHead)
    (fnAgrees : Section.Compares (domainComparison.pi tailComparison) fn.member localFn.member)
    (argAgrees : Section.Compares domainComparison arg.member localArg.member) :
    (applicationAcross domainComparison tailComparison fn arg localFn localArg fnAgrees argAgrees).term.ruleTree =
      .node .apply [localFn.term.ruleTree, localArg.term.ruleTree] :=
  restorePull_tree _ _ _ _ (pi_substitute_apply domainComparison tailComparison fn.member localFn.member
    arg.member localArg.member fnAgrees argAgrees)

/-- The second target operand is checked in the fibre over the actual
first target operand. Reassemble the two terms before comparing. -/
def pairAcross (first : SurfaceAt source head) (second : SurfaceAt source (.pull tail first.member.member))
    (localFirst : SurfaceAt target localHead) (localSecond : SurfaceAt target (.pull localTail localFirst.member.member))
    (firstAgrees : Section.Compares domainComparison first.member localFirst.member)
    (secondAgrees : Section.Compares (selectedBody domainComparison tailComparison first.member localFirst.member firstAgrees)
      second.member localSecond.member) :
    SurfaceAt target (.pull (.sigma head tail) change) :=
  restorePull (domainComparison.sigma tailComparison) (.sigma head tail) (pairTerm first.member second.member)
    (ExpectedType.pairResult localTail localFirst localSecond)
    (sigma_substitute_pair domainComparison tailComparison first.member localFirst.member
      second.member localSecond.member firstAgrees secondAgrees)

theorem pairAcross_reading (first : SurfaceAt source head) (second : SurfaceAt source (.pull tail first.member.member))
    (localFirst : SurfaceAt target localHead) (localSecond : SurfaceAt target (.pull localTail localFirst.member.member))
    (firstAgrees : Section.Compares domainComparison first.member localFirst.member)
    (secondAgrees : Section.Compares (selectedBody domainComparison tailComparison first.member localFirst.member firstAgrees)
      second.member localSecond.member) :
    (pairAcross domainComparison tailComparison first second localFirst localSecond firstAgrees secondAgrees).term.inferredMember =
      ((ExpectedType.pairResult tail first second).pullChecked target change).term.inferredMember := by
  rw [literalReading, literalReading]
  rfl

theorem pairAcross_tree (first : SurfaceAt source head) (second : SurfaceAt source (.pull tail first.member.member))
    (localFirst : SurfaceAt target localHead) (localSecond : SurfaceAt target (.pull localTail localFirst.member.member))
    (firstAgrees : Section.Compares domainComparison first.member localFirst.member)
    (secondAgrees : Section.Compares (selectedBody domainComparison tailComparison first.member localFirst.member firstAgrees)
      second.member localSecond.member) :
    (pairAcross domainComparison tailComparison first second localFirst localSecond firstAgrees secondAgrees).term.ruleTree =
      .node .pair [localFirst.term.ruleTree, localSecond.term.ruleTree] :=
  restorePull_tree _ _ _ _ (sigma_substitute_pair domainComparison tailComparison first.member localFirst.member
    second.member localSecond.member firstAgrees secondAgrees)

end Across

section Canonical

variable {domain : Small old} {codomain : Small domain.family.total}
variable {head : Derivation old domain} {tail : Derivation _ codomain}

/-- Obtain both premises of the application square by actual checked
pullback. Expose the pulled function at the recomputed product head
using the chosen product comparison. -/
def pullApplication (fn : SurfaceAt source (.pi head tail)) (arg : SurfaceAt source head)
    (target : Telescope new newCount) (change : Map new old) :
    SurfaceAt target (.pull (.pull tail arg.member.member) change) :=
  let domainComparison := Comparison.canonical domain change
  let tailComparison := Comparison.canonical codomain domainComparison.map.value
  let movedArg := arg.pullChecked target change
  let movedFn := fn.localizeChecked (domainComparison.pi tailComparison) target
    (.pi (.pull head change) (.pull tail domainComparison.map.value))
  applicationAcross domainComparison tailComparison fn arg movedFn movedArg
    (fn.localizeChecked_compares (domainComparison.pi tailComparison) target _)
    (Section.recover_compares domainComparison arg.member)

theorem pullApplication_exact (fn : SurfaceAt source (.pi head tail)) (arg : SurfaceAt source head)
    (target : Telescope new newCount) (change : Map new old) :
    let moved := pullApplication fn arg target change
    let pulled := (applyChecked tail fn arg).pullChecked target change
    moved.term.inferredMember = pulled.term.inferredMember ∧ moved.term.ruleTree = pulled.term.ruleTree := by
  dsimp only
  constructor
  · rw [literalReading, literalReading]
    rfl
  · let domainComparison := Comparison.canonical domain change
    let tailComparison := Comparison.canonical codomain domainComparison.map.value
    let localForm := Derivation.pi (.pull head change) (.pull tail domainComparison.map.value)
    let movedFn := fn.localizeChecked (domainComparison.pi tailComparison) target localForm
    let movedArg := arg.pullChecked target change
    calc
      _ = RuleTree.node .apply [movedFn.term.ruleTree, movedArg.term.ruleTree] :=
        applicationAcross_tree domainComparison tailComparison fn arg movedFn movedArg
          (fn.localizeChecked_compares (domainComparison.pi tailComparison) target localForm)
          (Section.recover_compares domainComparison arg.member)
      _ = RuleTree.node .apply [fn.term.ruleTree, arg.term.ruleTree] := by
        exact (congrArg (fun tree => RuleTree.node .apply [tree, movedArg.term.ruleTree])
          (fn.localizeChecked_tree (domainComparison.pi tailComparison) target localForm)).trans
          (congrArg (fun tree => RuleTree.node .apply [fn.term.ruleTree, tree]) (arg.pullChecked_tree target change))
      _ = _ := ((applyChecked tail fn arg).pullChecked_tree target change).symm

/-- The actual first pullback selects the second target formation.
Its dependent comparison is the one used to expose the second term. -/
def pullPair (first : SurfaceAt source head) (second : SurfaceAt source (.pull tail first.member.member))
    (target : Telescope new newCount) (change : Map new old) :
    SurfaceAt target (.pull (.sigma head tail) change) :=
  let domainComparison := Comparison.canonical domain change
  let tailComparison := Comparison.canonical codomain domainComparison.map.value
  let movedFirst := first.pullChecked target change
  let firstAgrees : Section.Compares domainComparison first.member movedFirst.member :=
    Section.recover_compares domainComparison first.member
  let selected := selectedBody domainComparison tailComparison first.member movedFirst.member firstAgrees
  let movedSecond := second.localizeChecked selected target
    (.pull (.pull tail domainComparison.map.value) movedFirst.member.member)
  pairAcross domainComparison tailComparison first second movedFirst movedSecond firstAgrees
    (second.localizeChecked_compares selected target _)

theorem pullPair_exact (first : SurfaceAt source head) (second : SurfaceAt source (.pull tail first.member.member))
    (target : Telescope new newCount) (change : Map new old) :
    let moved := pullPair first second target change
    let pulled := (ExpectedType.pairResult tail first second).pullChecked target change
    moved.term.inferredMember = pulled.term.inferredMember ∧ moved.term.ruleTree = pulled.term.ruleTree := by
  dsimp only
  constructor
  · rw [literalReading, literalReading]
    rfl
  · let domainComparison := Comparison.canonical domain change
    let tailComparison := Comparison.canonical codomain domainComparison.map.value
    let movedFirst := first.pullChecked target change
    let firstAgrees : Section.Compares domainComparison first.member movedFirst.member :=
      Section.recover_compares domainComparison first.member
    let selected := selectedBody domainComparison tailComparison first.member movedFirst.member firstAgrees
    let localForm := Derivation.pull (.pull tail domainComparison.map.value) movedFirst.member.member
    let movedSecond := second.localizeChecked selected target localForm
    calc
      _ = RuleTree.node .pair [movedFirst.term.ruleTree, movedSecond.term.ruleTree] :=
        pairAcross_tree domainComparison tailComparison first second movedFirst movedSecond firstAgrees
          (second.localizeChecked_compares selected target localForm)
      _ = RuleTree.node .pair [first.term.ruleTree, second.term.ruleTree] := by
        exact (congrArg (fun tree => RuleTree.node .pair [tree, movedSecond.term.ruleTree])
          (first.pullChecked_tree target change)).trans
          (congrArg (fun tree => RuleTree.node .pair [first.term.ruleTree, tree])
            (second.localizeChecked_tree selected target localForm))
      _ = _ := ((ExpectedType.pairResult tail first second).pullChecked_tree target change).symm

end Canonical

end SurfaceAt

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

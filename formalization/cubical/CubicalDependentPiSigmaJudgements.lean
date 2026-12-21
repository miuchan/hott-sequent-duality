import CubicalDependentTelescopeSubstitution

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open BoundSides (CubeSub)
open ScheduledRussellProducts (Small)
open FormationCompiler (Comparison Derivation)
open MixedSubstitution (TermField Code)

abbrev Section {context : Presheaf.{0}} (type : Small context) :=
  TermField type (Map.identityMap context)

namespace Section

variable {old localContext : Presheaf.{0}} {original : Small old} {localType : Small localContext}
variable {change : Map localContext old}

/-- Lift a dependent member supplied at the actual changed context
into the formation compiler's chosen rebuilt family. -/
def recover (comparison : Comparison localType original change) (member : TermField original change) :
    Section localType where
  member :=
    { apply := fun site => comparison.lift.lift site (member.member.apply site) (member.indexed site)
      natural := fun site sub => by
        apply comparison.lift.ext
        · exact (localType.family.projection.natural _ sub).symm.trans
            ((congrArg (fun value => localContext.restrict value sub) (comparison.lift.lift_parameter _ _ _)).trans
              (comparison.lift.lift_parameter _ _ _).symm)
        · exact (comparison.map.value.natural _ sub).symm.trans
            ((congrArg (fun value => original.family.total.restrict value sub) (comparison.lift.lift_value _ _ _)).trans
              ((member.member.natural site sub).trans (comparison.lift.lift_value _ _ _).symm)) }
  indexed _ := comparison.lift.lift_parameter _ _ _

theorem recover_value (comparison : Comparison localType original change) (member : TermField original change)
    (site : localContext.At d) :
    comparison.map.value.apply ((recover comparison member).member.apply site) = member.member.apply site :=
  comparison.lift.lift_value _ _ _

def along (originalTerm : Section original) (change : Map localContext old) : TermField original change :=
  ⟨change.thenMap originalTerm.member, fun value => originalTerm.indexed (change.apply value)⟩

def pull (originalTerm : Section original) (change : Map localContext old) : Section (original.reindex change) :=
  recover (Comparison.canonical original change) (along originalTerm change)

def rebuilt (originalTerm : Section original) (formation : Derivation old original) (change : Map localContext old) :
    Section (formation.rebuild change).value :=
  recover (formation.rebuild change).comparison (along originalTerm change)

theorem recover_unique (comparison : Comparison localType original change) (oldTerm : TermField original change)
    (candidate : Section localType)
    (projects : ∀ {d} (site : localContext.At d), comparison.map.value.apply (candidate.member.apply site) =
      oldTerm.member.apply site) :
    candidate.member = (recover comparison oldTerm).member := by
  apply Map.equal_of_apply_eq
  intro d site
  exact comparison.lift.ext ((candidate.indexed site).trans ((recover comparison oldTerm).indexed site).symm)
    ((projects site).trans (recover_value comparison oldTerm site).symm)

theorem rebuilt_restrict (originalTerm : Section original) (formation : Derivation old original) (change : Map localContext old)
    (site : localContext.At d) (sub : CubeSub d e) :
    (formation.rebuild change).comparison.map.value.apply
      ((formation.rebuild change).value.family.total.restrict
        ((originalTerm.rebuilt formation change).member.apply site) sub) =
      originalTerm.member.apply (change.apply (localContext.restrict site sub)) := by
  exact (congrArg (formation.rebuild change).comparison.map.value.apply
    ((originalTerm.rebuilt formation change).member.natural site sub)).trans (recover_value _ _ _)

end Section

section Constructors

variable {context : Presheaf.{0}} {domain : Small context} {bodyType : Small domain.family.total}

def variableType (scope : Telescope context count) (index : Fin count) : Small context :=
  (scope.field index).inContext

def variableSection (scope : Telescope context count) (index : Fin count) : Section (variableType scope index) :=
  ⟨(scope.field index).sectionMap, (scope.field index).sectionMap_over⟩

def variableFormation (scope : Telescope context count) (index : Fin count) :
    Derivation context (variableType scope index) :=
  .pull (.given (scope.field index).type) (scope.field index).parameter

def lambda (body : Section bodyType) : Section (domain.pi bodyType) :=
  ⟨DependentProduct.abstract body.member body.indexed, fun _ => rfl⟩

/-- Read the open function in its genuinely extended context. -/
def openBody (function : Section (domain.pi bodyType)) : Section bodyType :=
  ⟨DependentProduct.applyMap function.member function.indexed,
    DependentProduct.applyMap_at function.member function.indexed⟩

def application (function : Section (domain.pi bodyType)) (argument : Section domain) :
    Section (bodyType.reindex argument.member) :=
  (openBody function).pull argument.member

theorem pi_beta_open (body : Section bodyType) : (openBody (lambda body)).member = body.member :=
  DependentProduct.abstraction_beta body.member body.indexed

theorem pi_eta (function : Section (domain.pi bodyType)) : (lambda (openBody function)).member = function.member :=
  DependentProduct.abstraction_eta function.member function.indexed

theorem pi_apply_index (function : Section (domain.pi bodyType)) (argument : Section domain)
    (site : context.At d) :
    bodyType.family.projection.apply
      ((bodyType.family.reindexFamilyMap argument.member).value.apply ((application function argument).member.apply site)) =
      argument.member.apply site := by
  exact (congrArg bodyType.family.projection.apply
    (Section.recover_value (Comparison.canonical bodyType argument.member)
      ((openBody function).along argument.member) site)).trans
    ((openBody function).indexed (argument.member.apply site))

theorem pi_beta (body : Section bodyType) (argument : Section domain) :
    (application (lambda body) argument).member = (body.pull argument.member).member := by
  apply Section.recover_unique (Comparison.canonical bodyType argument.member)
  intro d site
  exact (Section.recover_value (Comparison.canonical bodyType argument.member)
    ((openBody (lambda body)).along argument.member) site).trans
      (congrArg (fun (candidate : Map domain.family.total bodyType.family.total) =>
        candidate.apply (argument.member.apply site)) (pi_beta_open body))

private def sumPack : Map bodyType.family.total (domain.sigma bodyType).family.total :=
  ⟨fun member => ⟨member.1.1, ⟨member.1.2, member.2⟩⟩, fun _ _ => rfl⟩

private abbrev sumUnpack : Map (domain.sigma bodyType).family.total bodyType.family.total :=
  (domain.family.sigmaNested bodyType.family).value

def sigmaFirst (pair : Section (domain.sigma bodyType)) : Section domain where
  member := (pair.member.thenMap sumUnpack).thenMap bodyType.family.projection
  indexed site := pair.indexed site

def sigmaSecond (pair : Section (domain.sigma bodyType)) :
    Section (bodyType.reindex (sigmaFirst pair).member) :=
  Section.recover (Comparison.canonical bodyType (sigmaFirst pair).member)
    ⟨pair.member.thenMap sumUnpack, fun _ => rfl⟩

/-- Pair with a checked second member already in the fibre over the
actual checked first member. -/
def pairTerm (first : Section domain) (second : Section (bodyType.reindex first.member)) :
    Section (domain.sigma bodyType) where
  member := (second.member.thenMap (bodyType.family.reindexFamilyMap first.member).value).thenMap sumPack
  indexed site := by
    change domain.family.projection.apply (first.member.apply
      ((bodyType.reindex first.member).family.projection.apply (second.member.apply site))) = site
    rw [second.indexed]
    exact first.indexed site

theorem sigma_beta_first (first : Section domain) (second : Section (bodyType.reindex first.member)) :
    (sigmaFirst (pairTerm first second)).member = first.member := by
  apply Map.equal_of_apply_eq
  intro d site
  change first.member.apply ((bodyType.reindex first.member).family.projection.apply (second.member.apply site)) =
    first.member.apply site
  rw [second.indexed]
  rfl

theorem sigma_beta_second (first : Section domain) (second : Section (bodyType.reindex first.member))
    (site : context.At d) :
    let other := (sigmaFirst (pairTerm first second)).member
    (bodyType.family.reindexFamilyMap other).value.apply ((sigmaSecond (pairTerm first second)).member.apply site) =
      (bodyType.family.reindexFamilyMap first.member).value.apply (second.member.apply site) := by
  intro other
  exact Section.recover_value (Comparison.canonical bodyType other) _ site

theorem sigma_eta (pair : Section (domain.sigma bodyType)) :
    (pairTerm (sigmaFirst pair) (sigmaSecond pair)).member = pair.member := by
  apply Map.equal_of_apply_eq
  intro d site
  change sumPack.apply
    ((bodyType.family.reindexFamilyMap (sigmaFirst pair).member).value.apply ((sigmaSecond pair).member.apply site)) =
      pair.member.apply site
  exact (congrArg sumPack.apply
    (Section.recover_value (Comparison.canonical bodyType (sigmaFirst pair).member)
      ⟨pair.member.thenMap sumUnpack, fun _ => rfl⟩ site)).trans rfl

end Constructors


/-- Transport a term to a new native presentation of its formed type. -/
def convert {context : Presheaf.{0}} {before after : Small context}
    (type : FibrantIso before after) (term : Section before) : Section after :=
  ⟨term.member.thenMap type.forward.value, fun site => (type.forward.over _).trans (term.indexed site)⟩

/-- The checked Pi/Sigma rules carry actual dependent sections as their
conclusions. Formation trees are produced by the inference rules;
application and the second projection compute their type index. -/
inductive Judgement : {context : Presheaf.{0}} → {count : Nat} → Telescope context count →
    {type : Small context} → Section type → Type 1
  | supplied {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
      (formation : Derivation context type) (member : Section type) : Judgement scope member
  | variable {context : Presheaf.{0}} (scope : Telescope context count) (index : Fin count) :
      Judgement scope (variableSection scope index)
  | lambda {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} {body : Section bodyType} (domainForm : Derivation context domain)
      (checked : Judgement (.term scope domain) body) : Judgement scope (lambda body)
  | apply {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} {function : Section (domain.pi bodyType)} {argument : Section domain}
      (bodyForm : Derivation domain.family.total bodyType) (fn : Judgement scope function)
      (arg : Judgement scope argument) : Judgement scope (application function argument)
  | pair {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} {first : Section domain}
      {second : Section (bodyType.reindex first.member)} (bodyForm : Derivation domain.family.total bodyType)
      (left : Judgement scope first) (right : Judgement scope second) : Judgement scope (pairTerm first second)
  | first {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} {pair : Section (domain.sigma bodyType)}
      (domainForm : Derivation context domain) (arg : Judgement scope pair) : Judgement scope (sigmaFirst pair)
  | second {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} {pair : Section (domain.sigma bodyType)}
      (bodyForm : Derivation domain.family.total bodyType) (arg : Judgement scope pair) : Judgement scope (sigmaSecond pair)
  | substitute {context new : Presheaf.{0}} {scope : Telescope context count} {newScope : Telescope new newCount}
      {type : Small context} {member : Section type} {change : Map new context}
      (sub : Code new scope change) (arg : Judgement scope member) : Judgement newScope (member.pull change)
  | convert {context : Presheaf.{0}} {scope : Telescope context count} {before after : Small context} {member : Section before}
      (form : Derivation context after) (iso : FibrantIso before after) (arg : Judgement scope member) :
      Judgement scope (convert iso member)

namespace Judgement

def formation : {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {type : Small context} → {member : Section type} → Judgement scope member → Derivation context type
  | _, _, _, _, _, .supplied form _ => form
  | _, _, _, _, _, .variable scope index => variableFormation scope index
  | _, _, _, _, _, .lambda head checked => .pi head checked.formation
  | _, _, _, _, _, .apply (argument := actual) tail _ _ => .pull tail actual.member
  | _, _, _, _, _, .pair tail left _ => .sigma left.formation tail
  | _, _, _, _, _, .first head _ => head
  | _, _, _, _, _, .second (pair := actual) tail _ => .pull tail (sigmaFirst actual).member
  | _, _, _, _, _, .substitute (change := map) _ arg => .pull arg.formation map
  | _, _, _, _, _, .convert form _ _ => form

variable {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context} {member : Section type}

def value (_typed : Judgement scope member) {site : context.At d}
    (assignment : Assignment scope site) : JudgementCompiler.Value type.family.total (member.member.apply site) :=
  .ready (assignment.compile.map fun actual =>
    ⟨member.member.apply actual.val, congrArg member.member.apply actual.property⟩)

def compile (typed : Judgement scope member) {site : context.At d} (assignment : Assignment scope site) :
    ReadyCuts.Rooted (JudgementCompiler.JudgementResult site (member.member.apply site)) :=
  JudgementCompiler.compileJudgement typed.formation (typed.value assignment) (member.indexed site)

theorem terminal (typed : Judgement scope member) {site : context.At d} (assignment : Assignment scope site)
    {state : ReadyCuts.State (typed.compile assignment).program}
    (reached : ReadyCuts.Reaches (ReadyCuts.initial (typed.compile assignment).program) state)
    (finished : ReadyCuts.Terminal state) :
    let graph := typed.compile assignment
    (state.values graph.root).map (cast graph.resultType) =
      some ⟨type, member.member.apply site, member.indexed site, rfl, HEq.rfl⟩ :=
  JudgementCompiler.judgement_terminal _ _ _ reached finished

/-- Rebuild the formed type and retain its actual dependent member over
an arbitrary written mixed substitution, including all signed probes. -/
def rebuildTerm {new : Presheaf.{0}} {change : Map new context} {newScope : Telescope new newCount}
    (typed : Judgement scope member) (_written : Code new scope change) :
    Judgement newScope (member.rebuilt typed.formation change) :=
  .supplied (typed.formation.rebuild change).tree (member.rebuilt typed.formation change)

theorem rebuildTerm_projects {new : Presheaf.{0}} {change : Map new context}
    (typed : Judgement scope member) (_written : Code new scope change) (site : new.At d) :
    (typed.formation.rebuild change).comparison.map.value.apply
      ((member.rebuilt typed.formation change).member.apply site) = member.member.apply (change.apply site) :=
  Section.recover_value _ _ _

theorem rebuildTerm_restrict {new : Presheaf.{0}} {change : Map new context}
    (typed : Judgement scope member) (_written : Code new scope change) (site : new.At d) (sub : CubeSub d e) :
    (typed.formation.rebuild change).comparison.map.value.apply
      ((typed.formation.rebuild change).value.family.total.restrict
        ((member.rebuilt typed.formation change).member.apply site) sub) =
      member.member.apply (change.apply (new.restrict site sub)) :=
  Section.rebuilt_restrict member typed.formation change site sub

end Judgement


section ConstructorSubstitution

variable {old new : Presheaf.{0}} {change : Map new old}
variable {domain : Small old} {bodyType : Small domain.family.total}
variable {localDomain : Small new} {localBody : Small localDomain.family.total}
variable (head : Comparison localDomain domain change)
variable (tail : Comparison localBody bodyType head.map.value)

/-- Compatibility of a local section with an old section over a
Cartesian formation comparison. This is checked at actual members. -/
def Section.Compares {A : Small old} {B : Small new} (comparison : Comparison B A change)
    (original : Section A) (current : Section B) : Prop :=
  ∀ {d} (site : new.At d),
    comparison.map.value.apply (current.member.apply site) = original.member.apply (change.apply site)

theorem Section.recover_compares {A : Small old} {B : Small new} (comparison : Comparison B A change)
    (original : Section A) : Section.Compares comparison original (recover comparison (original.along change)) :=
  fun site => recover_value comparison (original.along change) site

private theorem comparison_transport {X Y : Presheaf.{0}} {A : Small Y} {B : Small X}
    {first next : Map X Y} (equal : first = next) (comparison : Comparison B A first)
    (value : B.family.total.At d) :
    (equal ▸ comparison : Comparison B A next).map.value.apply value = comparison.map.value.apply value := by
  subst next
  rfl

/-- Pull the body through the section for the actual argument, then
factor the resulting comparison through the old selected instance. -/
def selectedBody (argument : Section domain) (localArgument : Section localDomain)
    (agrees : Section.Compares head argument localArgument) :
    Comparison (localBody.reindex localArgument.member) (bodyType.reindex argument.member) change := by
  let localPull := Comparison.canonical localBody localArgument.member
  let combined : Comparison (localBody.reindex localArgument.member) bodyType
      (localArgument.member.thenMap head.map.value) :=
    ⟨localPull.map.thenFamily tail.map, localPull.lift.thenLift tail.lift,
      FamilyMap.Preserves.thenFamily localPull.preserves tail.preserves⟩
  let equality : localArgument.member.thenMap head.map.value = change.thenMap argument.member :=
    Map.equal_of_apply_eq agrees
  exact Comparison.factor argument.member change (equality ▸ combined)

theorem selectedBody_projects (argument : Section domain) (localArgument : Section localDomain)
    (agrees : Section.Compares head argument localArgument)
    (member : (localBody.reindex localArgument.member).family.total.At d) :
    (bodyType.family.reindexFamilyMap argument.member).value.apply
      ((selectedBody head tail argument localArgument agrees).map.value.apply member) =
        tail.map.value.apply ((localBody.family.reindexFamilyMap localArgument.member).value.apply member) := by
  unfold selectedBody
  let localPull := Comparison.canonical localBody localArgument.member
  let combined : Comparison (localBody.reindex localArgument.member) bodyType
      (localArgument.member.thenMap head.map.value) :=
    ⟨localPull.map.thenFamily tail.map, localPull.lift.thenLift tail.lift,
      FamilyMap.Preserves.thenFamily localPull.preserves tail.preserves⟩
  let equality : localArgument.member.thenMap head.map.value = change.thenMap argument.member :=
    Map.equal_of_apply_eq agrees
  have factored : (bodyType.family.reindexFamilyMap argument.member).value.apply
      ((Comparison.factor argument.member change (equality ▸ combined)).map.value.apply member) =
      (equality ▸ combined : Comparison (localBody.reindex localArgument.member) bodyType
        (change.thenMap argument.member)).map.value.apply member := by
    exact (bodyType.family.reindexLift argument.member).lift_value _ _
      ((equality ▸ combined : Comparison (localBody.reindex localArgument.member) bodyType
        (change.thenMap argument.member)).map.over member)
  exact factored.trans (comparison_transport equality combined member)

theorem pi_substitute_lambda (oldBody : Section bodyType) (newBody : Section localBody)
    (bodyMatches : Section.Compares tail oldBody newBody) :
    Section.Compares (head.pi tail) (lambda oldBody) (lambda newBody) := by
  intro d site
  change (⟨change.apply site, DependentProduct.mappedSection head.map tail.map head.lift
    ((lambda newBody).member.apply site).2⟩ : (domain.pi bodyType).family.total.At d) =
      (lambda oldBody).member.apply (change.apply site)
  refine Sigma.ext rfl ?_
  apply heq_of_eq
  apply DependentProduct.Section.ext
  intro e sub oldArgument named
  let atLocal : domain.family.projection.apply oldArgument = change.apply (new.restrict site sub) :=
    named.trans (change.natural site sub)
  let argument := head.lift.lift (new.restrict site sub) oldArgument atLocal
  have maps := head.lift.lift_value (new.restrict site sub) oldArgument atLocal
  have base := head.lift.lift_parameter (new.restrict site sub) oldArgument atLocal
  have observed := DependentProduct.mappedSection_apply head.map tail.map head.lift
    ((lambda newBody).member.apply site).2 sub argument base (maps.symm ▸ named)
  change (DependentProduct.mappedSection head.map tail.map head.lift
    ((lambda newBody).member.apply site).2).apply sub oldArgument named = oldBody.member.apply oldArgument
  calc
    _ = (DependentProduct.mappedSection head.map tail.map head.lift
        ((lambda newBody).member.apply site).2).apply sub (head.map.value.apply argument) (maps.symm ▸ named) :=
      (DependentProduct.Section.apply_arg_eq _ sub maps _ _).symm
    _ = tail.map.value.apply (newBody.member.apply argument) := observed
    _ = oldBody.member.apply oldArgument := (bodyMatches argument).trans (congrArg oldBody.member.apply maps)

theorem pi_substitute_apply (oldFn : Section (domain.pi bodyType)) (newFn : Section (localDomain.pi localBody))
    (oldArg : Section domain) (newArg : Section localDomain)
    (fnMatches : Section.Compares (head.pi tail) oldFn newFn) (argMatches : Section.Compares head oldArg newArg) :
    Section.Compares (selectedBody head tail oldArg newArg argMatches) (application oldFn oldArg) (application newFn newArg) := by
  intro d site
  apply (bodyType.family.reindexLift oldArg.member).ext
  · exact ((selectedBody head tail oldArg newArg argMatches).map.over _).trans
      ((congrArg change.apply ((application newFn newArg).indexed site)).trans
        ((application oldFn oldArg).indexed (change.apply site)).symm)
  · rw [selectedBody_projects]
    have newRecovered := Section.recover_value (Comparison.canonical localBody newArg.member)
      ((openBody newFn).along newArg.member) site
    have oldRecovered := Section.recover_value (Comparison.canonical bodyType oldArg.member)
      ((openBody oldFn).along oldArg.member) (change.apply site)
    refine (congrArg tail.map.value.apply newRecovered).trans ?_
    refine Eq.trans ?_ oldRecovered.symm
    let newFunction := newFn.member.apply site
    let newArgument := newArg.member.apply site
    let oldFunction := oldFn.member.apply (change.apply site)
    let oldArgument := oldArg.member.apply (change.apply site)
    have fitNew : localDomain.family.projection.apply newArgument = newFunction.1 :=
      (newArg.indexed site).trans (newFn.indexed site).symm
    have fitOld : domain.family.projection.apply oldArgument = oldFunction.1 :=
      (oldArg.indexed (change.apply site)).trans (oldFn.indexed (change.apply site)).symm
    have actualNew : (openBody newFn).member.apply newArgument =
        DependentProduct.evaluate newFunction newArgument fitNew :=
      DependentProduct.evaluate_eq
        (congrArg newFn.member.apply (newArg.indexed site)) rfl
        (newFn.indexed (localDomain.family.projection.apply newArgument)).symm fitNew
    have actualOld : (openBody oldFn).member.apply oldArgument =
        DependentProduct.evaluate oldFunction oldArgument fitOld :=
      DependentProduct.evaluate_eq
        (congrArg oldFn.member.apply (oldArg.indexed (change.apply site))) rfl
        (oldFn.indexed (domain.family.projection.apply oldArgument)).symm fitOld
    let mappedFunction := (head.pi tail).map.value.apply newFunction
    have actualFit : domain.family.projection.apply (head.map.value.apply newArgument) = mappedFunction.1 :=
      (head.map.over _).trans (congrArg change.apply fitNew)
    exact (congrArg tail.map.value.apply actualNew).trans
      ((DependentProduct.productMap_evaluate head.map tail.map head.lift newFunction newArgument fitNew actualFit).trans
        ((DependentProduct.evaluate_eq (fnMatches site) (argMatches site) actualFit fitOld).trans actualOld.symm))

private theorem sigma_projects (member : (localDomain.sigma localBody).family.total.At d) :
    (domain.family.sigmaNested bodyType.family).value.apply ((head.sigma tail).map.value.apply member) =
      tail.map.value.apply ((localDomain.family.sigmaNested localBody.family).value.apply member) := rfl

theorem sigma_substitute_pair (oldFirst : Section domain) (newFirst : Section localDomain)
    (oldSecond : Section (bodyType.reindex oldFirst.member)) (newSecond : Section (localBody.reindex newFirst.member))
    (firstMatches : Section.Compares head oldFirst newFirst)
    (secondMatches : Section.Compares (selectedBody head tail oldFirst newFirst firstMatches) oldSecond newSecond) :
    Section.Compares (head.sigma tail) (pairTerm oldFirst oldSecond) (pairTerm newFirst newSecond) := by
  intro d site
  let unpack := domain.family.sigmaNested bodyType.family
  apply (domain.family.sigmaNestedLift bodyType.family).ext
  · exact ((head.sigma tail).map.over _).trans
      ((congrArg change.apply ((pairTerm newFirst newSecond).indexed site)).trans
        ((pairTerm oldFirst oldSecond).indexed (change.apply site)).symm)
  · have mapped := congrArg (bodyType.family.reindexFamilyMap oldFirst.member).value.apply (secondMatches site)
    have projected := selectedBody_projects head tail oldFirst newFirst firstMatches (newSecond.member.apply site)
    exact projected.symm.trans mapped

theorem sigma_substitute_first (oldPair : Section (domain.sigma bodyType))
    (newPair : Section (localDomain.sigma localBody)) (matchesPair : Section.Compares (head.sigma tail) oldPair newPair) :
    Section.Compares head (sigmaFirst oldPair) (sigmaFirst newPair) := by
  intro d site
  let unpack := (localDomain.family.sigmaNested localBody.family).value
  let packed := (domain.family.sigmaNested bodyType.family).value
  have agrees := congrArg (fun (member : (domain.sigma bodyType).family.total.At d) =>
    bodyType.family.projection.apply (packed.apply member)) (matchesPair site)
  rw [sigma_projects head tail] at agrees
  exact (tail.map.over (unpack.apply (newPair.member.apply site))).symm.trans agrees

theorem sigma_substitute_second (oldPair : Section (domain.sigma bodyType))
    (newPair : Section (localDomain.sigma localBody)) (matchesPair : Section.Compares (head.sigma tail) oldPair newPair) :
    Section.Compares (selectedBody head tail (sigmaFirst oldPair) (sigmaFirst newPair)
      (sigma_substitute_first head tail oldPair newPair matchesPair))
        (sigmaSecond oldPair) (sigmaSecond newPair) := by
  intro d site
  let outer := selectedBody head tail (sigmaFirst oldPair) (sigmaFirst newPair)
    (sigma_substitute_first head tail oldPair newPair matchesPair)
  apply (bodyType.family.reindexLift (sigmaFirst oldPair).member).ext
  · exact (outer.map.over _).trans
      ((congrArg change.apply ((sigmaSecond newPair).indexed site)).trans
        ((sigmaSecond oldPair).indexed (change.apply site)).symm)
  · rw [selectedBody_projects]
    let unpackNew := (localDomain.family.sigmaNested localBody.family).value
    let unpackOld := (domain.family.sigmaNested bodyType.family).value
    have newValue := Section.recover_value (Comparison.canonical localBody (sigmaFirst newPair).member)
      ⟨newPair.member.thenMap unpackNew, fun _ => rfl⟩ site
    have oldValue := Section.recover_value (Comparison.canonical bodyType (sigmaFirst oldPair).member)
      ⟨oldPair.member.thenMap unpackOld, fun _ => rfl⟩ (change.apply site)
    exact (congrArg tail.map.value.apply newValue).trans
      ((sigma_projects head tail (newPair.member.apply site)).symm.trans
        ((congrArg unpackOld.apply (matchesPair site)).trans oldValue.symm))

end ConstructorSubstitution

namespace RunningExample

open PresheafNat (terminal naturals fibrantNat discreteMotive)

private abbrev Site := fibrantNat.family.total
private def natIndex : Map Site naturals := ⟨fun x => x.2, fun _ _ => rfl⟩
private def bodyType : Small Site := (discreteMotive (fun n => Fin (n+1))).reindex natIndex
private def body : Section bodyType :=
  ⟨⟨fun site => ⟨site, ⟨site.2, Nat.lt_succ_self site.2⟩⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
private def argument (n : Nat) : Section fibrantNat :=
  ⟨⟨fun site => ⟨site, n⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
private abbrev root := Telescope.empty terminal

private def assignment : Assignment root (d := 1) () :=
  .parameters (.atom ⟨(), rfl⟩)

private def applyTerm (n : Nat) : Judgement root (application (lambda body) (argument n)) :=
  .apply (.given bodyType)
    (.lambda (.given fibrantNat) (.supplied (.given bodyType) body))
    (.supplied (.given fibrantNat) (argument n))

private def sumTerm (n : Nat) : Judgement root (pairTerm (argument n) (application (lambda body) (argument n))) :=
  .pair (.given bodyType) (.supplied (.given fibrantNat) (argument n)) (applyTerm n)

private def runMember {T : Small terminal} {term : Section T} (typed : Judgement root term) :
    Option (T.family.total.At 1) :=
  let graph := typed.compile assignment
  let last := ReadyCuts.run (ReadyCuts.initial graph.program)
  ((last.target.values graph.root).map (cast graph.resultType)).map (fun result =>
    cast (congrArg (fun (classified : Small terminal) => classified.family.total.At 1) result.atType) result.member)

private def runApp (n : Nat) : Option Nat :=
  (runMember (applyTerm n)).map (fun result =>
    ((bodyType.family.reindexFamilyMap (argument n).member).value.apply result).2.val)

private def runSecond (n : Nat) : Option Nat :=
  let pair := pairTerm (argument n) (application (lambda body) (argument n))
  let field : Judgement root (sigmaSecond pair) := .second (.given bodyType) (sumTerm n)
  (runMember field).map (fun result =>
    ((bodyType.family.reindexFamilyMap (sigmaFirst pair).member).value.apply result).2.val)

#guard runApp 2 == some 2
#guard runApp 5 == some 5
#guard runSecond 3 == some 3
#guard runSecond 7 == some 7

end RunningExample

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

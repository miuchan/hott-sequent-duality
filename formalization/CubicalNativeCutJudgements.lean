import CubicalRawPiSigmaElaboration
import CubicalDependentCutElimination

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open ScheduledRussellProducts (Small)
open FormationCompiler (Comparison Derivation)
open MixedSubstitution (Code)

-- The two modes share the same native rules. Only the source admits explicit substitution.
inductive NativeJudgement (cuts : Bool) : {context : Presheaf.{0}} → {count : Nat} → Telescope context count →
    {type : Small context} → Section type → Type 1
  | supplied {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
      (formation : Derivation context type) (member : Section type) : NativeJudgement cuts scope member
  | variable {context : Presheaf.{0}} (scope : Telescope context count) (index : Fin count) :
      NativeJudgement cuts scope (variableSection scope index)
  | lambda {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} {body : Section bodyType} (domainForm : Derivation context domain)
      (checked : NativeJudgement cuts (.term scope domain) body) : NativeJudgement cuts scope (lambda body)
  | apply {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} {function : Section (domain.pi bodyType)} {argument : Section domain}
      (bodyForm : Derivation domain.family.total bodyType) (fn : NativeJudgement cuts scope function)
      (arg : NativeJudgement cuts scope argument) : NativeJudgement cuts scope (application function argument)
  | pair {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} {first : Section domain}
      {second : Section (bodyType.reindex first.member)} (bodyForm : Derivation domain.family.total bodyType)
      (left : NativeJudgement cuts scope first) (right : NativeJudgement cuts scope second) : NativeJudgement cuts scope (pairTerm first second)
  | first {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} {pair : Section (domain.sigma bodyType)}
      (domainForm : Derivation context domain) (arg : NativeJudgement cuts scope pair) : NativeJudgement cuts scope (sigmaFirst pair)
  | second {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} {pair : Section (domain.sigma bodyType)}
      (bodyForm : Derivation domain.family.total bodyType) (arg : NativeJudgement cuts scope pair) : NativeJudgement cuts scope (sigmaSecond pair)
  | substitute {context new : Presheaf.{0}} {scope : Telescope context count} {newScope : Telescope new newCount}
      {type : Small context} {member : Section type} {change : Map new context}
      (enabled : cuts = true) (sub : Code new scope change) (arg : NativeJudgement cuts scope member) : NativeJudgement cuts newScope (member.pull change)
  | convert {context : Presheaf.{0}} {scope : Telescope context count} {before after : Small context} {member : Section before}
      (form : Derivation context after) (iso : FibrantIso before after) (arg : NativeJudgement cuts scope member) :
      NativeJudgement cuts scope (convert iso member)

  | path {context : Presheaf.{0}} {scope : Telescope context count} {ambient : DependentPaths.Ambient context}
      {body : Section ambient} (premise : NativeJudgement cuts (.dimension scope) body) :
      NativeJudgement cuts scope (DependentPaths.abstract body)
  | pathAt {context : Presheaf.{0}} {scope : Telescope context count} {ambient : DependentPaths.Ambient context}
      {body : Section ambient} {ends : DependentPaths.Endpoints ambient}
      (boundary : ∀ side, NativeJudgement cuts scope (ends side))
      (premise : NativeJudgement cuts (.dimension scope) body) (checked : DependentPaths.BoundaryMatches body ends) :
      NativeJudgement cuts scope (DependentPaths.abstractAt body ends checked)
  | pathApply {context lineContext : Presheaf.{0}} {scope : Telescope context count}
      {family : Small lineContext} (form : Derivation lineContext family)
      (line : PathLine context family.family.projection)
      {path : Section (line.fibrant family.kan)} (premise : NativeJudgement cuts scope path)
      (position : Map context DependentPaths.Interval) :
      NativeJudgement cuts scope (DependentPaths.applyHead line path position)
  | kan {context : Presheaf.{0}} {scope : Telescope context count} {arity : Nat}
      (faces : Fin arity → DependentKan.Exterior context) {ambient : DependentPaths.Ambient context}
      (ambientForm : Derivation _ ambient)
      {capMember : Section (ambient.reindex (DependentPaths.endpointSite context false))}
      {sideMembers : DependentKan.Sides faces ambient}
      (cap : NativeJudgement cuts scope capMember)
      (walls : ∀ i, NativeJudgement cuts (.dimension (.face scope (faces i).face)) (sideMembers i))
      (valid : DependentKan.Valid faces capMember sideMembers) :
      NativeJudgement cuts scope (DependentKan.compose valid)
  | glue {context : Presheaf.{0}} {scope : Telescope context count}
      (formed : DependentGlue.Formation context)
      {base : Section formed.input.base} {part : Section formed.input.part}
      (baseProof : NativeJudgement cuts scope base)
      (partProof : NativeJudgement cuts (.face scope formed.input.face) part)
      (fit : DependentGlue.Compatible formed.input base part) :
      NativeJudgement cuts scope (DependentGlue.introduce formed.input formed.extension base part fit)
  | unglue {context : Presheaf.{0}} {scope : Telescope context count}
      (formed : DependentGlue.Formation context) {member : Section formed.type}
      (proof : NativeJudgement cuts scope member) :
      NativeJudgement cuts scope (DependentGlue.unglue formed.input member)
  | russell {context : Presheaf.{0}} {scope : Telescope context count} {carrier : Small context}
      (meaning : Map carrier.family.total russellUniverse.{0}) {code : Section carrier}
      (codeProof : NativeJudgement cuts scope code) {value : Section (DependentRussell.selected code meaning)}
      (valueProof : NativeJudgement cuts scope value) : NativeJudgement cuts scope value

namespace NativeJudgement

def formation : {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {type : Small context} → {member : Section type} → NativeJudgement cuts scope member → Derivation context type
  | _, _, _, _, _, .supplied form _ => form
  | _, _, _, _, _, .variable scope index => variableFormation scope index
  | _, _, _, _, _, .lambda form body => .pi form body.formation
  | _, _, _, _, _, .apply (argument := argument) form _ _ => .pull form argument.member
  | _, _, _, _, _, .pair form left _ => .sigma left.formation form
  | _, _, _, _, _, .first form _ => form
  | _, _, _, _, _, .second (pair := paired) form _ => .pull form (sigmaFirst paired).member
  | _, _, _, _, _, .substitute (change := change) _ _ child => .pull child.formation change
  | _, _, _, _, _, .convert form _ _ => form
  | _, _, _, _, _, .path (body := body) premise =>
    DependentPaths.formPath premise.formation (DependentPaths.computedEndpoints body)
  | _, _, _, _, _, .pathAt (ends := ends) _ premise _ => DependentPaths.formPath premise.formation ends
  | _, _, _, _, _, .pathApply form line _ position => .pull form (DependentPaths.evaluationSite line position)
  | context, _, _, _, _, .kan _ form _ _ _ => .pull form (DependentPaths.endpointSite context true)
  | _, _, _, _, _, .glue formed _ _ _ => formed.tree
  | _, _, _, _, _, .unglue formed _ => formed.base
  | _, _, _, _, _, .russell (code := code) meaning _ _ => DependentRussell.selectedFormation code meaning

inductive Rule where
  | leaf | lambda | apply | pair | first | second
  | path | pathAt | pathApply | kan | glue | unglue | russell

inductive RuleTree where
  | node (rule : Rule) (premises : List RuleTree)

def tree : {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {type : Small context} → {member : Section type} → NativeJudgement cuts scope member → RuleTree
  | _, _, _, _, _, .supplied _ _ | _, _, _, _, _, .variable _ _ => .node .leaf []
  | _, _, _, _, _, .lambda _ body => .node .lambda [body.tree]
  | _, _, _, _, _, .apply _ fn arg => .node .apply [fn.tree, arg.tree]
  | _, _, _, _, _, .pair _ left right => .node .pair [left.tree, right.tree]
  | _, _, _, _, _, .first _ projected => .node .first [projected.tree]
  | _, _, _, _, _, .second _ projected => .node .second [projected.tree]
  | _, _, _, _, _, .substitute _ _ child | _, _, _, _, _, .convert _ _ child => child.tree
  | _, _, _, _, _, .path body => .node .path [body.tree]
  | _, _, _, _, _, .pathAt ends body _ => .node .pathAt [(ends false).tree, (ends true).tree, body.tree]
  | _, _, _, _, _, .pathApply _ _ operand _ => .node .pathApply [operand.tree]
  | _, _, _, _, _, .kan _ _ cap walls _ => .node .kan (cap.tree :: List.ofFn (fun i => (walls i).tree))
  | _, _, _, _, _, .glue _ base part _ => .node .glue [base.tree, part.tree]
  | _, _, _, _, _, .unglue _ operand => .node .unglue [operand.tree]
  | _, _, _, _, _, .russell _ code value => .node .russell [code.tree, value.tree]

variable {old new : Presheaf.{0}} {scope : Telescope new count} {change : Map new old}
variable {source : Small old} {localType : Small new}

theorem cast_formation {type : Small new} {first next : Section type}
    (proof : NativeJudgement cuts scope first) (same : first = next) :
    (same ▸ proof : NativeJudgement cuts scope next).formation = proof.formation := by
  subst next
  rfl

theorem cast_tree {type : Small new} {first next : Section type}
    (proof : NativeJudgement cuts scope first) (same : first = next) :
    (same ▸ proof : NativeJudgement cuts scope next).tree = proof.tree := by
  subst next
  rfl

def finish (comparison : Comparison localType source change) {original : Section source} {current : Section localType}
    (form : Derivation old source) (built : NativeJudgement false scope current)
    (agrees : Section.Compares comparison original current) : NativeJudgement false scope (original.pull change) :=
  (CutFreeJudgement.convert_to_pull comparison agrees) ▸
    NativeJudgement.convert (.pull form change) comparison.iso built

theorem finish_formation (comparison : Comparison localType source change)
    {original : Section source} {current : Section localType}
    (form : Derivation old source) (built : NativeJudgement false scope current)
    (agrees : Section.Compares comparison original current) :
    (finish comparison form built agrees).formation = .pull form change :=
  cast_formation (NativeJudgement.convert (.pull form change) comparison.iso built)
    (CutFreeJudgement.convert_to_pull comparison agrees)

theorem finish_tree (comparison : Comparison localType source change)
    {original : Section source} {current : Section localType}
    (form : Derivation old source) (built : NativeJudgement false scope current)
    (agrees : Section.Compares comparison original current) :
    (finish comparison form built agrees).tree = built.tree :=
  cast_tree (NativeJudgement.convert (.pull form change) comparison.iso built)
    (CutFreeJudgement.convert_to_pull comparison agrees)

def localizeProof (comparison : Comparison localType source change) (original : Section source)
    (form : Derivation new localType) (proof : NativeJudgement false scope (original.pull change)) :
    NativeJudgement false scope (CutFreeJudgement.localize comparison original) :=
  .convert form (CutFreeJudgement.reverseIso comparison.iso) proof

end NativeJudgement

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

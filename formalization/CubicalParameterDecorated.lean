import CubicalParameterRaw

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open NativeJudgement (RuleTree)

/-- Cut-free parameter syntax with local, checked conversion data. A child
is indexed by its actual section. Dependent operands and certificate
arguments therefore refer to the very same section, even under binders. -/
inductive ParameterDecorated :
    {context : Presheaf.{0}} → {count : Nat} → Telescope context count →
    {type : Small context} → Section type → Type 1
  | given {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
      (form : Derivation context type) (member : Section type) : ParameterDecorated scope member
  | variable {context : Presheaf.{0}} (scope : Telescope context count) (index : Fin count) :
      ParameterDecorated scope (variableSection scope index)
  | lambda {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} {body : Section bodyType} (form : Derivation context domain)
      (term : ParameterDecorated (.term scope domain) body) : ParameterDecorated scope (lambda body)
  | apply {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} {function : Section (domain.pi bodyType)} {argument : Section domain}
      (form : Derivation domain.family.total bodyType)
      (fn : ParameterDecorated scope function) (arg : ParameterDecorated scope argument) :
      ParameterDecorated scope (application function argument)
  | pair {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} {first : Section domain} {second : Section (bodyType.reindex first.member)}
      (form : Derivation domain.family.total bodyType)
      (left : ParameterDecorated scope first) (right : ParameterDecorated scope second) :
      ParameterDecorated scope (pairTerm first second)
  | first {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} {pair : Section (domain.sigma bodyType)} (form : Derivation context domain)
      (term : ParameterDecorated scope pair) : ParameterDecorated scope (sigmaFirst pair)
  | second {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} {pair : Section (domain.sigma bodyType)}
      (form : Derivation domain.family.total bodyType)
      (term : ParameterDecorated scope pair) : ParameterDecorated scope (sigmaSecond pair)
  | convert {context : Presheaf.{0}} {scope : Telescope context count} {source target : Small context}
      {member : Section source} (form : Derivation context target) (certificate : FibrantIso source target)
      (term : ParameterDecorated scope member) : ParameterDecorated scope (convert certificate member)
  | pathAbstract {context : Presheaf.{0}} {scope : Telescope context count} {ambient : DependentPaths.Ambient context}
      {body : Section ambient} (term : ParameterDecorated (.dimension scope) body) :
      ParameterDecorated scope (DependentPaths.abstract body)
  | pathAbstractAt {context : Presheaf.{0}} {scope : Telescope context count} {ambient : DependentPaths.Ambient context}
      {body : Section ambient} {ends : DependentPaths.Endpoints ambient}
      (endpoints : ∀ side, ParameterDecorated scope (ends side))
      (term : ParameterDecorated (.dimension scope) body) (checked : DependentPaths.BoundaryMatches body ends) :
      ParameterDecorated scope (DependentPaths.abstractAt body ends checked)
  | pathApply {context lineContext : Presheaf.{0}} {scope : Telescope context count} {family : Small lineContext}
      (form : Derivation lineContext family) (line : PathLine context family.family.projection)
      {path : Section (line.fibrant family.kan)} (term : ParameterDecorated scope path)
      (written : WrittenPosition scope) (position : Map context DependentPaths.Interval)
      (denotes : written.interpret = position) : ParameterDecorated scope (DependentPaths.applyHead line path position)
  | compose {context : Presheaf.{0}} {scope : Telescope context count} {arity : Nat}
      (faces : Fin arity → DependentKan.Exterior context) (written : Fin arity → WrittenFace scope)
      (denotes : (fun i => (written i).interpret) = faces)
      {ambient : DependentPaths.Ambient context} (form : Derivation _ ambient)
      {cap : Section (ambient.reindex (DependentPaths.endpointSite context false))}
      {sides : DependentKan.Sides faces ambient}
      (lower : ParameterDecorated scope cap)
      (walls : ∀ i, ParameterDecorated (.dimension (.face scope (faces i).face)) (sides i))
      (checked : DependentKan.Valid faces cap sides) : ParameterDecorated scope (DependentKan.compose checked)
  | glue {context : Presheaf.{0}} {scope : Telescope context count}
      (formed : DependentGlue.Formation context) {base : Section formed.input.base} {part : Section formed.input.part}
      (whole : ParameterDecorated scope base) (onFace : ParameterDecorated (.face scope formed.input.face) part)
      (checked : DependentGlue.Compatible formed.input base part) :
      ParameterDecorated scope (DependentGlue.introduce formed.input formed.extension base part checked)
  | unglue {context : Presheaf.{0}} {scope : Telescope context count} (formed : DependentGlue.Formation context)
      {member : Section formed.type} (term : ParameterDecorated scope member) :
      ParameterDecorated scope (DependentGlue.unglue formed.input member)
  | ascribeRussell {context : Presheaf.{0}} {scope : Telescope context count} {carrier : Small context}
      (meaning : Map carrier.family.total russellUniverse.{0}) {code : Section carrier}
      (codeTerm : ParameterDecorated scope code) {value : Section (DependentRussell.selected code meaning)}
      (valueTerm : ParameterDecorated scope value) : ParameterDecorated scope value

namespace ParameterDecorated

/-- The compiler checks no registry. Each conversion is made with its
stored isomorphism, at the two already checked endpoint types. -/
def read :
    {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {type : Small context} → {member : Section type} →
    ParameterDecorated scope member → NativeJudgement false scope member
  | _, _, _, _, _, .given form member => .supplied form member
  | _, _, _, _, _, .variable scope index => .variable scope index
  | _, _, _, _, _, .lambda form body => .lambda form body.read
  | _, _, _, _, _, .apply form fn arg => .apply form fn.read arg.read
  | _, _, _, _, _, .pair form left right => .pair form left.read right.read
  | _, _, _, _, _, .first form term => .first form term.read
  | _, _, _, _, _, .second form term => .second form term.read
  | _, _, _, _, _, .convert form iso term => .convert form iso term.read
  | _, _, _, _, _, .pathAbstract body => .path body.read
  | _, _, _, _, _, .pathAbstractAt ends term checked => .pathAt (fun side => (ends side).read) term.read checked
  | _, _, _, _, _, .pathApply form line term _ position _ => .pathApply form line term.read position
  | _, _, _, _, _, .compose faces _ _ form cap walls checked =>
    .kan faces form cap.read (fun i => (walls i).read) checked
  | _, _, _, _, _, .glue formed base onFace checked => .glue formed base.read onFace.read checked
  | _, _, _, _, _, .unglue formed term => .unglue formed term.read
  | _, _, _, _, _, .ascribeRussell meaning code value => .russell meaning code.read value.read

def inferredMember {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
    {member : Section type} (term : ParameterDecorated scope member) : InferredMember context :=
  ⟨type, member, term.read.formation⟩

def ruleTree :
    {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {type : Small context} → {member : Section type} → ParameterDecorated scope member → RuleTree
  | _, _, _, _, _, .given .. | _, _, _, _, _, .variable .. => .node .leaf []
  | _, _, _, _, _, .lambda _ body => .node .lambda [body.ruleTree]
  | _, _, _, _, _, .apply _ fn arg => .node .apply [fn.ruleTree, arg.ruleTree]
  | _, _, _, _, _, .pair _ left right => .node .pair [left.ruleTree, right.ruleTree]
  | _, _, _, _, _, .first _ term => .node .first [term.ruleTree]
  | _, _, _, _, _, .second _ term => .node .second [term.ruleTree]
  | _, _, _, _, _, .convert _ _ term => term.ruleTree
  | _, _, _, _, _, .pathAbstract term => .node .path [term.ruleTree]
  | _, _, _, _, _, .pathAbstractAt ends body _ =>
    .node .pathAt [(ends false).ruleTree, (ends true).ruleTree, body.ruleTree]
  | _, _, _, _, _, .pathApply _ _ term _ _ _ => .node .pathApply [term.ruleTree]
  | _, _, _, _, _, .compose _ _ _ _ cap walls _ =>
    .node .kan (cap.ruleTree :: List.ofFn (fun i => (walls i).ruleTree))
  | _, _, _, _, _, .glue _ base onFace _ => .node .glue [base.ruleTree, onFace.ruleTree]
  | _, _, _, _, _, .unglue _ term => .node .unglue [term.ruleTree]
  | _, _, _, _, _, .ascribeRussell _ code value => .node .russell [code.ruleTree, value.ruleTree]

theorem read_tree {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
    {member : Section type} (term : ParameterDecorated scope member) : term.read.tree = term.ruleTree := by
  induction term <;> simp_all only [read, NativeJudgement.tree, ruleTree]

end ParameterDecorated

/-- Both readings expose the same inferred member and formation. The old
syntax is embedded as is, including all previously rejected inputs. -/
inductive ParameterSurface {context : Presheaf.{0}} (scope : Telescope context count) : Type 1 where
  | original (term : ParameterRaw scope)
  | decorated {type : Small context} {member : Section type} (term : ParameterDecorated scope member)

namespace ParameterSurface

def infer {context : Presheaf.{0}} {scope : Telescope context count} (registry : Conversions) :
    ParameterSurface scope → Option (InferredMember context)
  | .original term => (term.infer registry).map Typed.inferredMember
  | .decorated term => some term.inferredMember

def CutFreeSyntax {context : Presheaf.{0}} {scope : Telescope context count} : ParameterSurface scope → Prop
  | .original term => term.CutFreeSyntax
  | .decorated _ => True

def ruleTree {context : Presheaf.{0}} {scope : Telescope context count} : ParameterSurface scope → RuleTree
  | .original term => term.ruleTree
  | .decorated term => term.ruleTree

theorem original_exact {context : Presheaf.{0}} {scope : Telescope context count}
    (registry : Conversions) (term : ParameterRaw scope) :
    (original term).infer registry = (term.infer registry).map Typed.inferredMember ∧
      (original term).ruleTree = term.ruleTree ∧
      ((original term).CutFreeSyntax ↔ term.CutFreeSyntax) :=
  ⟨rfl, rfl, Iff.rfl⟩

theorem decorated_independent {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
    {member : Section type} (term : ParameterDecorated scope member) (before after : Conversions) :
    (decorated term).infer before = (decorated term).infer after :=
  rfl

end ParameterSurface

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

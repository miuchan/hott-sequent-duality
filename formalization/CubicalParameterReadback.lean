import CubicalParameterRaw
import CubicalNativeWrittenReadback

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)

namespace CodedComposition

private theorem reflectedFaces {context : Presheaf.{0}} (scope : Telescope context count)
    (faces : Fin arity → DependentKan.Exterior context) :
    (fun i => (WrittenFace.reflect scope (faces i)).interpret) = faces :=
  funext fun i => WrittenFace.interpret_reflect scope (faces i)

def reflect {context : Presheaf.{0}} (scope : Telescope context count)
    (faces : Fin arity → DependentKan.Exterior context) {ambient : DependentPaths.Ambient context}
    (formed : Derivation _ ambient) (boundary : DependentKan.BoundaryCheck faces ambient) :
    CodedComposition scope arity :=
  ⟨ambient, formed, fun i => WrittenFace.reflect scope (faces i), (reflectedFaces scope faces).symm ▸ boundary⟩

theorem reflect_faces {context : Presheaf.{0}} (scope : Telescope context count)
    (faces : Fin arity → DependentKan.Exterior context) {ambient : DependentPaths.Ambient context}
    (formed : Derivation _ ambient) (boundary : DependentKan.BoundaryCheck faces ambient) :
    (reflect scope faces formed boundary).faces = faces :=
  reflectedFaces scope faces

end CodedComposition

namespace NativeJudgement

/-- Checked premises for quoting native proofs. Positions and exterior
faces are recovered from the proofs themselves, in their actual scopes. -/
inductive ParameterQuotePlan (registry : Conversions) :
    {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {type : Small context} → {member : Section type} → NativeJudgement false scope member → Type 1
  | supplied {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
      (form : Derivation context type) (member : Section type) :
      ParameterQuotePlan registry (.supplied (scope := scope) form member)
  | variable {context : Presheaf.{0}} (scope : Telescope context count) (index : Fin count) :
      ParameterQuotePlan registry (.variable scope index)
  | lambda {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} {body : Section bodyType}
      (form : Derivation context domain) {premise : NativeJudgement false (.term scope domain) body} :
      ParameterQuotePlan registry premise → ParameterQuotePlan registry (.lambda form premise)
  | apply {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} {function : Section (domain.pi bodyType)} {argument : Section domain}
      (form : Derivation domain.family.total bodyType) {fn : NativeJudgement false scope function}
      {arg : NativeJudgement false scope argument} :
      ParameterQuotePlan registry fn → ParameterQuotePlan registry arg →
      IdentityQuery registry fn.formation (.pi arg.formation form) →
      IdentityQuery registry arg.formation arg.formation →
      ParameterQuotePlan registry (.apply form fn arg)
  | pair {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} {left : Section domain} {right : Section (bodyType.reindex left.member)}
      (form : Derivation domain.family.total bodyType) {first : NativeJudgement false scope left}
      {second : NativeJudgement false scope right} :
      ParameterQuotePlan registry first → ParameterQuotePlan registry second →
      IdentityQuery registry first.formation first.formation →
      IdentityQuery registry second.formation (.pull form left.member) →
      ParameterQuotePlan registry (.pair form first second)
  | first {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} {pair : Section (domain.sigma bodyType)}
      (form : Derivation context domain) (tail : Derivation domain.family.total bodyType)
      {operand : NativeJudgement false scope pair} :
      ParameterQuotePlan registry operand → IdentityQuery registry operand.formation (.sigma form tail) →
      ParameterQuotePlan registry (.first form operand)
  | second {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} {pair : Section (domain.sigma bodyType)}
      (head : Derivation context domain) (form : Derivation domain.family.total bodyType)
      {operand : NativeJudgement false scope pair} :
      ParameterQuotePlan registry operand → IdentityQuery registry operand.formation (.sigma head form) →
      ParameterQuotePlan registry (.second form operand)
  | convert {context : Presheaf.{0}} {scope : Telescope context count} {before after : Small context}
      {member : Section before} (form : Derivation context after) (iso : FibrantIso before after)
      {premise : NativeJudgement false scope member} :
      ParameterQuotePlan registry premise → registry.query premise.formation form = some iso →
      ParameterQuotePlan registry (.convert form iso premise)
  | path {context : Presheaf.{0}} {scope : Telescope context count} {ambient : DependentPaths.Ambient context}
      {body : Section ambient} {premise : NativeJudgement false (.dimension scope) body} :
      ParameterQuotePlan registry premise → ParameterQuotePlan registry (.path premise)
  | pathAt {context : Presheaf.{0}} {scope : Telescope context count} {ambient : DependentPaths.Ambient context}
      {body : Section ambient} {ends : DependentPaths.Endpoints ambient}
      {boundary : ∀ side, NativeJudgement false scope (ends side)}
      {premise : NativeJudgement false (.dimension scope) body}
      (fits : DependentPaths.BoundaryMatches body ends) (test : DependentPaths.BoundaryCheck ambient) :
      (∀ side, ParameterQuotePlan registry (boundary side)) → ParameterQuotePlan registry premise →
      (∀ side, IdentityQuery registry (boundary side).formation
        (.pull premise.formation (DependentPaths.endpointSite context side))) →
      IdentityQuery registry premise.formation premise.formation →
      ParameterQuotePlan registry (.pathAt boundary premise fits)
  | pathApply {context lineContext : Presheaf.{0}} {scope : Telescope context count}
      {family : Small lineContext} (form : Derivation lineContext family)
      (line : PathLine context family.family.projection)
      {path : Section (line.fibrant family.kan)} {premise : NativeJudgement false scope path}
      {position : Map context DependentPaths.Interval} :
      ParameterQuotePlan registry premise → IdentityQuery registry premise.formation (.path form line) →
      ParameterQuotePlan registry (.pathApply form line premise position)
  | glue {context : Presheaf.{0}} {scope : Telescope context count}
      (formed : DependentGlue.Formation context)
      {base : Section formed.input.base} {part : Section formed.input.part}
      {baseProof : NativeJudgement false scope base}
      {partProof : NativeJudgement false (.face scope formed.input.face) part}
      (fits : DependentGlue.Compatible formed.input base part) (test : DependentGlue.BoundaryCheck formed.input) :
      ParameterQuotePlan registry baseProof → ParameterQuotePlan registry partProof →
      IdentityQuery registry baseProof.formation formed.base → IdentityQuery registry partProof.formation formed.part →
      ParameterQuotePlan registry (.glue formed baseProof partProof fits)
  | unglue {context : Presheaf.{0}} {scope : Telescope context count}
      (formed : DependentGlue.Formation context) {member : Section formed.type}
      {premise : NativeJudgement false scope member} :
      ParameterQuotePlan registry premise → IdentityQuery registry premise.formation formed.tree →
      ParameterQuotePlan registry (.unglue formed premise)
  | russell {context : Presheaf.{0}} {scope : Telescope context count} {carrier : Small context}
      (meaning : Map carrier.family.total russellUniverse.{0}) {code : Section carrier}
      {codeProof : NativeJudgement false scope code} {value : Section (DependentRussell.selected code meaning)}
      {valueProof : NativeJudgement false scope value} :
      ParameterQuotePlan registry codeProof → ParameterQuotePlan registry valueProof →
      IdentityQuery registry codeProof.formation codeProof.formation →
      IdentityQuery registry valueProof.formation (DependentRussell.selectedFormation code meaning) →
      ParameterQuotePlan registry (.russell meaning codeProof valueProof)
  | kan {context : Presheaf.{0}} {scope : Telescope context count} {arity : Nat}
      (faces : Fin arity → DependentKan.Exterior context) {ambient : DependentPaths.Ambient context}
      (formed : Derivation _ ambient) (test : DependentKan.BoundaryCheck faces ambient)
      {base : Section (ambient.reindex (DependentPaths.endpointSite context false))}
      {sides : DependentKan.Sides faces ambient}
      {cap : NativeJudgement false scope base}
      {walls : ∀ i, NativeJudgement false (.dimension (.face scope (faces i).face)) (sides i)}
      (fits : DependentKan.Valid faces base sides) :
      ParameterQuotePlan registry cap → (∀ i, ParameterQuotePlan registry (walls i)) →
      IdentityQuery registry cap.formation (.pull formed (DependentPaths.endpointSite context false)) →
      (∀ i, IdentityQuery registry (walls i).formation (.pull formed (faces i).includeInterval)) →
      ParameterQuotePlan registry (.kan faces formed cap walls fits)

structure ParameterQuote {context : Presheaf.{0}} {scope : Telescope context count} (registry : Conversions)
    {type : Small context} {member : Section type} (original : NativeJudgement false scope member) where
  term : ParameterRaw scope
  derivation : Judgement scope member
  formation : derivation.formation = original.formation
  checked : ParameterElaborates registry term ⟨type, ⟨member, derivation⟩⟩
  cutFree : term.CutFreeSyntax
  tree : term.ruleTree = original.tree

namespace ParameterQuote

variable {context : Presheaf.{0}} {scope : Telescope context count} {registry : Conversions}
variable {type : Small context} {member : Section type} {original : NativeJudgement false scope member}

def typed (quoted : ParameterQuote registry original) : Typed scope := ⟨type, ⟨member, quoted.derivation⟩⟩

theorem recheck (quoted : ParameterQuote registry original) :
    quoted.term.infer registry = some quoted.typed :=
  (ParameterRaw.infer_iff _ _ _).mpr quoted.checked

theorem reading (quoted : ParameterQuote registry original) :
    quoted.typed.inferredMember = ⟨type, member, original.formation⟩ :=
  congrArg (InferredMember.mk type member) quoted.formation

private theorem conversion {after : Small context} (quoted : ParameterQuote registry original)
    (form : Derivation context after) (iso : FibrantIso type after)
    (query : registry.query original.formation form = some iso) :
    quoted.typed.coerceTo registry form =
      some ⟨DependentPiSigma.convert iso member, .convert form iso quoted.derivation⟩ := by
  change (registry.query quoted.derivation.formation form).map _ = _
  rw [quoted.formation, query]
  rfl

private def atIdentity (quoted : ParameterQuote registry original) (form : Derivation context type) : TypedAt scope type :=
  ⟨member, .convert form (FibrantIso.identity type) quoted.derivation⟩

private theorem identity_choice (quoted : ParameterQuote registry original) (form : Derivation context type)
    (query : IdentityQuery registry original.formation form) :
    quoted.typed.coerceTo registry form = some (quoted.atIdentity form) :=
  quoted.conversion form (FibrantIso.identity type) query

end ParameterQuote

private theorem stated_path_eq {context : Presheaf.{0}} {scope : Telescope context count}
    {ambient : DependentPaths.Ambient context} (form : Derivation _ ambient) (body : Section ambient)
    {written intended : DependentPaths.Endpoints ambient} (same : written = intended)
    (left : DependentPaths.BoundaryMatches body written) (right : DependentPaths.BoundaryMatches body intended) :
    (Typed.given (scope := scope) (DependentPaths.formPath form written) (DependentPaths.abstractAt body written left)) =
      (Typed.given (scope := scope) (DependentPaths.formPath form intended) (DependentPaths.abstractAt body intended right)) := by
  subst intended
  rfl

private def emitKan {context : Presheaf.{0}} {scope : Telescope context count} {registry : Conversions}
    {arity : Nat} (written : CodedComposition scope arity)
    {faces : Fin arity → DependentKan.Exterior context} (same : written.faces = faces)
    {base : Section written.capType} {sides : DependentKan.Sides faces written.ambient}
    {capProof : NativeJudgement false scope base}
    {wallProofs : ∀ i, NativeJudgement false (.dimension (.face scope (faces i).face)) (sides i)}
    (fits : DependentKan.Valid faces base sides)
    (cap : ParameterQuote registry capProof) (walls : ∀ i, ParameterQuote registry (wallProofs i))
    (capQuery : IdentityQuery registry capProof.formation written.capFormation)
    (wallQueries : ∀ i, IdentityQuery registry (wallProofs i).formation
      (.pull written.formed (faces i).includeInterval)) :
    ParameterQuote registry (.kan faces written.formed capProof wallProofs fits) := by
  subst faces
  let bottom := cap.atIdentity written.capFormation
  let sides := fun i => (walls i).atIdentity (written.sideFormation i)
  let ready := (written.boundary.exact bottom.member (fun i => (sides i).member)).mpr fits
  refine ⟨.compose written cap.term (fun i => (walls i).term), .supplied written.resultFormation _, rfl,
    .compose written cap.checked (fun i => (walls i).checked) (cap.identity_choice _ capQuery)
      (fun i => (walls i).identity_choice _ (wallQueries i)) ready,
    ⟨cap.cutFree, fun i => (walls i).cutFree⟩, ?_⟩
  simp only [ParameterRaw.ruleTree, tree, cap.tree]
  exact congrArg (fun rows => RuleTree.node .kan (_ :: List.ofFn rows)) (funext (fun i => (walls i).tree))

namespace ParameterQuotePlan

/-- Quote every native node into the nested grammar, retaining each
actual conversion, position, and checked boundary. -/
def emit {registry : Conversions} :
    {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {type : Small context} → {member : Section type} → {original : NativeJudgement false scope member} →
    ParameterQuotePlan registry original → ParameterQuote registry original
  | _, _, _, _, _, _, .supplied form member =>
    ⟨.given form member, .supplied form member, rfl, .given form member, True.intro, rfl⟩
  | _, _, _, _, _, _, .variable scope index =>
    ⟨.variable scope index, .variable scope index, rfl, .variable scope index, True.intro, rfl⟩
  | _, _, _, _, _, _, .lambda form premise =>
    let body := premise.emit
    ⟨.lambda form body.term, .lambda form body.derivation, congrArg (Derivation.pi form) body.formation,
      .lambda form body.checked, body.cutFree,
      congrArg (fun prior => RuleTree.node .lambda [prior]) body.tree⟩
  | _, _, _, _, _, _, .apply (arg := prior) tail function argument fnQuery argQuery =>
    let fn := function.emit
    let arg := argument.emit
    let head := prior.formation
    let fnAt := fn.atIdentity (.pi head tail)
    let argAt := arg.atIdentity head
    ⟨.apply head tail fn.term arg.term, .apply tail fnAt.derivation argAt.derivation, rfl,
      .apply head tail fn.checked arg.checked (fn.identity_choice _ fnQuery) (arg.identity_choice _ argQuery),
      ⟨fn.cutFree, arg.cutFree⟩, by simp only [ParameterRaw.ruleTree, tree, fn.tree, arg.tree]⟩
  | _, _, _, _, _, _, .pair (first := prior) tail leftPlan rightPlan firstQuery secondQuery =>
    let left := leftPlan.emit
    let right := rightPlan.emit
    let head := prior.formation
    let leftAt := left.atIdentity head
    let rightAt := right.atIdentity (.pull tail leftAt.member.member)
    ⟨.pair head tail left.term right.term, .pair tail leftAt.derivation rightAt.derivation, rfl,
      .pair head tail left.checked right.checked (left.identity_choice _ firstQuery)
        (right.identity_choice _ secondQuery),
      ⟨left.cutFree, right.cutFree⟩, by simp only [ParameterRaw.ruleTree, tree, left.tree, right.tree]⟩
  | _, _, _, _, _, _, .first head tail premise query =>
    let pair := premise.emit
    let atPair := pair.atIdentity (.sigma head tail)
    ⟨.first head tail pair.term, .first head atPair.derivation, rfl,
      .first head tail pair.checked (pair.identity_choice _ query), pair.cutFree,
      congrArg (fun prior => RuleTree.node .first [prior]) pair.tree⟩
  | _, _, _, _, _, _, .second head tail premise query =>
    let pair := premise.emit
    let atPair := pair.atIdentity (.sigma head tail)
    ⟨.second head tail pair.term, .second tail atPair.derivation, rfl,
      .second head tail pair.checked (pair.identity_choice _ query), pair.cutFree,
      congrArg (fun prior => RuleTree.node .second [prior]) pair.tree⟩
  | _, _, _, _, _, _, .convert form iso premise query =>
    let child := premise.emit
    ⟨.ascribe form child.term, .convert form iso child.derivation, rfl,
      .ascribe form child.checked (child.conversion form iso query), child.cutFree, child.tree⟩
  | _, _, _, _, _, _, .path (premise := originalBody) premise =>
    let body := premise.emit
    ⟨.pathAbstract body.term, .supplied (DependentPaths.formPath body.derivation.formation _) _,
      congrArg (fun form => DependentPaths.formPath form _) body.formation,
      .pathAbstract body.checked, body.cutFree,
      congrArg (fun prior => RuleTree.node .path [prior]) body.tree⟩
  | context, _, scope, _, _, _, .pathAt (ambient := ambient) (body := sourceBody) (ends := ends)
      (premise := sourceProof) fits test endpoints premise endpointQueries bodyQuery => by
    let lower := (endpoints false).emit
    let upper := (endpoints true).emit
    let body := premise.emit
    let written : WrittenPathAbstraction context := ⟨ambient, sourceProof.formation, test⟩
    let lowAt := lower.atIdentity (written.endpointFormation false)
    let highAt := upper.atIdentity (written.endpointFormation true)
    let bodyAt := body.atIdentity written.formation
    have sameEnds : written.endpoints lowAt.member highAt.member = ends := by
      funext side
      cases side <;> rfl
    have ready : test.test bodyAt.member (written.endpoints lowAt.member highAt.member) = true :=
      (test.exact _ _).mpr (sameEnds.symm ▸ fits)
    have reads := ParameterElaborates.pathAbstractAt written lower.checked upper.checked body.checked
      (lower.identity_choice _ (endpointQueries false)) (upper.identity_choice _ (endpointQueries true))
      (body.identity_choice _ bodyQuery) ready
    have output : Typed.pathAbstractAt written lowAt highAt bodyAt ready =
        Typed.given (scope := scope) (DependentPaths.formPath sourceProof.formation ends)
          (DependentPaths.abstractAt sourceBody ends fits) :=
      stated_path_eq sourceProof.formation sourceBody sameEnds ((test.exact _ _).mp ready) fits
    have checked : ParameterElaborates registry (.pathAbstractAt written lower.term upper.term body.term)
        (Typed.given (scope := scope) (DependentPaths.formPath sourceProof.formation ends)
          (DependentPaths.abstractAt sourceBody ends fits)) := by
      rw [← output]
      exact reads
    refine ⟨.pathAbstractAt written lower.term upper.term body.term,
      .supplied (DependentPaths.formPath sourceProof.formation ends) _, rfl, checked,
      ⟨lower.cutFree, upper.cutFree, body.cutFree⟩, ?_⟩
    simp only [ParameterRaw.ruleTree, tree, lower.tree, upper.tree, body.tree]
  | _, _, scope, _, _, _, .pathApply (position := actual) form line premise query => by
    let child := premise.emit
    let head := Derivation.path form line
    let arg := child.atIdentity head
    let written := WrittenPosition.reflect scope actual
    have annotated := ParameterElaborates.ascribe head child.checked (child.identity_choice head query)
    have selected : (⟨_, arg⟩ : Typed scope).pathApplyWritten written =
        some (Typed.given (.pull form (DependentPaths.evaluationSite line actual))
          (DependentPaths.applyHead line child.typed.checked.member actual)) := by
      change some (Typed.given (scope := scope)
        (.pull form (DependentPaths.evaluationSite line written.interpret))
        (DependentPaths.applyHead line child.typed.checked.member written.interpret)) = _
      rw [WrittenPosition.interpret_reflect]
    exact ⟨.pathApply (.ascribe head child.term) written,
      .supplied (.pull form (DependentPaths.evaluationSite line actual)) _, rfl,
      .pathApply written annotated selected, child.cutFree,
      congrArg (fun prior => RuleTree.node .pathApply [prior]) child.tree⟩
  | _, _, _, _, _, _, .glue formed fits test left right baseQuery partQuery =>
    let base := left.emit
    let part := right.emit
    let baseAt := base.atIdentity formed.base
    let partAt := part.atIdentity formed.part
    let ready := (test.exact baseAt.member partAt.member).mpr fits
    ⟨.glue formed test base.term part.term, .supplied formed.tree _, rfl,
      .glue formed test base.checked part.checked (base.identity_choice _ baseQuery)
        (part.identity_choice _ partQuery) ready,
      ⟨base.cutFree, part.cutFree⟩, by simp only [ParameterRaw.ruleTree, tree, base.tree, part.tree]⟩
  | _, _, _, _, _, _, .unglue formed premise query =>
    let part := premise.emit
    let annotated := ParameterElaborates.ascribe formed.tree part.checked (part.identity_choice _ query)
    ⟨.unglue (.ascribe formed.tree part.term), .supplied formed.base _, rfl,
      .unglue annotated rfl, part.cutFree, congrArg (fun prior => RuleTree.node .unglue [prior]) part.tree⟩
  | _, _, scope, _, _, _, .russell (codeProof := priorCode) meaning codePlan valuePlan codeQuery valueQuery => by
    let code := codePlan.emit
    let value := valuePlan.emit
    let form := priorCode.formation
    let codeAt := code.atIdentity form
    let selected := DependentRussell.selectedFormation codeAt.member meaning
    let valueAt := value.atIdentity selected
    have found : value.typed.ascribeDecoded registry codeAt meaning = some ⟨_, valueAt⟩ :=
      congrArg (Option.map (fun item => (⟨_, item⟩ : Typed scope)))
        (value.identity_choice selected valueQuery)
    exact ⟨.ascribeRussell form meaning code.term value.term, valueAt.derivation, rfl,
      .ascribeRussell form meaning code.checked value.checked (code.identity_choice form codeQuery) found,
      ⟨code.cutFree, value.cutFree⟩, by simp only [ParameterRaw.ruleTree, tree, code.tree, value.tree]⟩
  | _, _, scope, _, _, _, .kan faces formed test fits capPlan wallPlans capQuery wallQueries =>
    emitKan (CodedComposition.reflect scope faces formed test) (CodedComposition.reflect_faces scope faces formed test)
      fits capPlan.emit (fun i => (wallPlans i).emit) capQuery wallQueries

end ParameterQuotePlan

namespace NestedParameterExample

open PresheafNat (terminal fibrantNat)
open Russell.UATransport (intervalProduct)
open BoundSides (CubeSub)

private abbrev parameters := intervalProduct terminal
private abbrev outer := Telescope.empty parameters
private abbrev context := intervalProduct parameters
private abbrev inner := Telescope.dimension outer
private abbrev named := Telescope.dimension (Telescope.empty terminal)

private def outside := DependentKan.Exterior.scoped named (.literal (0 : Fin 1) true)
private def faces (_ : Fin 1) := outside.pull (forgetDimension parameters)

private abbrev ambient : DependentPaths.Ambient context :=
  fibrantNat.reindex (((forgetDimension context).thenMap (forgetDimension parameters)).thenMap
    (forgetDimension terminal))

private def formed : Derivation _ ambient := .given ambient

private def capValue : Section (ambient.reindex (DependentPaths.endpointSite context false)) :=
  ⟨⟨fun site => ⟨site, (6 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def sideValues : DependentKan.Sides faces ambient :=
  fun _ => ⟨⟨fun site => ⟨site, (6 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private theorem valid : DependentKan.Valid faces capValue sideValues := by
  constructor
  · intro d i site
    apply Sigma.ext
    · exact ((ambient.family.projection.natural _ (CubeSub.close false)).symm.trans
        ((congrArg (fun point => (intervalProduct context).restrict point (CubeSub.close false))
          (DependentKan.sideLine_parameter (faces i) (sideValues i) site)).trans
          (DependentKan.capMember_parameter false capValue site.val).symm))
    · rfl
  · intro d left right site leftActive rightActive
    have same : left = right := Subsingleton.elim _ _
    subst right
    rfl

private noncomputable def checker : DependentKan.BoundaryCheck faces ambient := by
  classical
  exact ⟨fun cap sides => decide (DependentKan.Valid faces cap sides),
    fun _ _ => Iff.of_eq decide_eq_true_eq⟩

private noncomputable def registry : Conversions where
  query {context} {before after} _ _ := by
    classical
    exact if same : before = after then some (same ▸ FibrantIso.identity before) else none

private theorem registered {base : Presheaf.{0}} {type : Small base}
    (before after : Derivation base type) : IdentityQuery registry before after := by
  classical
  change (if same : type = type then some (same ▸ FibrantIso.identity type) else none) = _
  rw [dite_eq_left rfl]

private def cap : NativeJudgement false inner capValue :=
  .supplied (.pull formed (DependentPaths.endpointSite context false)) capValue

private def walls (i : Fin 1) : NativeJudgement false (.dimension (.face inner (faces i).face)) (sideValues i) :=
  .supplied (.pull formed (faces i).includeInterval) (sideValues i)

private def box : NativeJudgement false inner (DependentKan.compose valid) :=
  .kan faces formed cap walls valid

private def path : NativeJudgement false outer (DependentPaths.abstract (DependentKan.compose valid)) :=
  .path box

private def line := DependentPaths.line (DependentPaths.computedEndpoints (DependentKan.compose valid))
private def parameter := MixedSubstitution.dimComponent terminal

private def applied : NativeJudgement false outer
    (DependentPaths.applyHead line (DependentPaths.abstract (DependentKan.compose valid)) parameter) :=
  .pathApply box.formation line path parameter

private noncomputable def plan : ParameterQuotePlan registry applied :=
  .pathApply box.formation line
    (.path (.kan faces formed checker valid
      (.supplied cap.formation capValue) (fun i => .supplied (walls i).formation (sideValues i))
      (registered _ _) (fun _ => registered _ _))) (registered _ _)

/-- A parameter-coded application in a dimension-free telescope
contains a path whose body is a Kan box depending on the same parameter. -/
theorem nested_application_rechecks :
    let result := plan.emit
    result.term.CutFreeSyntax ∧ result.term.infer registry = some result.typed ∧
      result.term.ruleTree = .node .pathApply [.node .path [.node .kan [.node .leaf [], .node .leaf []]]] :=
  ⟨plan.emit.cutFree, plan.emit.recheck, plan.emit.tree⟩

end NestedParameterExample

end NativeJudgement

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

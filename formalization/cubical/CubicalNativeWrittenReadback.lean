import CubicalRawNativeCutBridge
import CubicalDependentCutReadback
import CubicalRawGeometryElaboration

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.NativeJudgement

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open BoundSides (Dimension)

abbrev IdentityQuery {context : Presheaf.{0}} {type : Small context} (registry : Conversions)
    (before after : Derivation context type) : Prop :=
  registry.query before after = some (FibrantIso.identity type)

/-- Data needed to re-emit the existing scoped syntax. The position
and face witnesses tie a spelling to the actual pulled geometry.
Every conversion choice is a query of the original checker. -/
inductive QuotePlan (registry : Conversions) :
    {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {type : Small context} → {member : Section type} → NativeJudgement false scope member → Type 1
  | supplied {context : Presheaf.{0}} {scope : Telescope context count} {type : Small context}
      (form : Derivation context type) (member : Section type) :
      QuotePlan registry (.supplied (scope := scope) form member)
  | variable {context : Presheaf.{0}} (scope : Telescope context count) (index : Fin count) :
      QuotePlan registry (.variable scope index)
  | lambda {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} {body : Section bodyType}
      (form : Derivation context domain) {premise : NativeJudgement false (.term scope domain) body} :
      QuotePlan registry premise → QuotePlan registry (.lambda form premise)
  | apply {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} {function : Section (domain.pi bodyType)} {argument : Section domain}
      (form : Derivation domain.family.total bodyType) {fn : NativeJudgement false scope function}
      {arg : NativeJudgement false scope argument} :
      QuotePlan registry fn → QuotePlan registry arg →
      IdentityQuery registry fn.formation (.pi arg.formation form) →
      IdentityQuery registry arg.formation arg.formation →
      QuotePlan registry (.apply form fn arg)
  | pair {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} {left : Section domain} {right : Section (bodyType.reindex left.member)}
      (form : Derivation domain.family.total bodyType) {first : NativeJudgement false scope left}
      {second : NativeJudgement false scope right} :
      QuotePlan registry first → QuotePlan registry second →
      IdentityQuery registry first.formation first.formation →
      IdentityQuery registry second.formation (.pull form left.member) →
      QuotePlan registry (.pair form first second)
  | first {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} {pair : Section (domain.sigma bodyType)}
      (form : Derivation context domain) (tail : Derivation domain.family.total bodyType)
      {operand : NativeJudgement false scope pair} :
      QuotePlan registry operand → IdentityQuery registry operand.formation (.sigma form tail) →
      QuotePlan registry (.first form operand)
  | second {context : Presheaf.{0}} {scope : Telescope context count} {domain : Small context}
      {bodyType : Small domain.family.total} {pair : Section (domain.sigma bodyType)}
      (head : Derivation context domain) (form : Derivation domain.family.total bodyType)
      {operand : NativeJudgement false scope pair} :
      QuotePlan registry operand → IdentityQuery registry operand.formation (.sigma head form) →
      QuotePlan registry (.second form operand)
  | convert {context : Presheaf.{0}} {scope : Telescope context count} {before after : Small context}
      {member : Section before} (form : Derivation context after) (iso : FibrantIso before after)
      {premise : NativeJudgement false scope member} :
      QuotePlan registry premise → registry.query premise.formation form = some iso →
      QuotePlan registry (.convert form iso premise)
  | path {context : Presheaf.{0}} {scope : Telescope context count} {ambient : DependentPaths.Ambient context}
      {body : Section ambient} {premise : NativeJudgement false (.dimension scope) body} :
      QuotePlan registry premise → QuotePlan registry (.path premise)
  | pathAt {context : Presheaf.{0}} {scope : Telescope context count} {ambient : DependentPaths.Ambient context}
      {body : Section ambient} {ends : DependentPaths.Endpoints ambient}
      {boundary : ∀ side, NativeJudgement false scope (ends side)}
      {premise : NativeJudgement false (.dimension scope) body}
      (fits : DependentPaths.BoundaryMatches body ends) (test : DependentPaths.BoundaryCheck ambient) :
      (∀ side, QuotePlan registry (boundary side)) → QuotePlan registry premise →
      (∀ side, IdentityQuery registry (boundary side).formation
        (.pull premise.formation (DependentPaths.endpointSite context side))) →
      IdentityQuery registry premise.formation premise.formation →
      QuotePlan registry (.pathAt boundary premise fits)
  | pathApply {context lineContext : Presheaf.{0}} {scope : Telescope context count}
      {family : Small lineContext} (form : Derivation lineContext family)
      (line : PathLine context family.family.projection)
      {path : Section (line.fibrant family.kan)} {premise : NativeJudgement false scope path}
      {position : Map context DependentPaths.Interval} (written : Dimension scope.dimensionCount)
      (spelling : DependentPaths.scopedPosition scope written = position) :
      QuotePlan registry premise → IdentityQuery registry premise.formation (.path form line) →
      QuotePlan registry (.pathApply form line premise position)
  | glue {context : Presheaf.{0}} {scope : Telescope context count}
      (formed : DependentGlue.Formation context)
      {base : Section formed.input.base} {part : Section formed.input.part}
      {baseProof : NativeJudgement false scope base}
      {partProof : NativeJudgement false (.face scope formed.input.face) part}
      (fits : DependentGlue.Compatible formed.input base part) (test : DependentGlue.BoundaryCheck formed.input) :
      QuotePlan registry baseProof → QuotePlan registry partProof →
      IdentityQuery registry baseProof.formation formed.base → IdentityQuery registry partProof.formation formed.part →
      QuotePlan registry (.glue formed baseProof partProof fits)
  | unglue {context : Presheaf.{0}} {scope : Telescope context count}
      (formed : DependentGlue.Formation context) {member : Section formed.type}
      {premise : NativeJudgement false scope member} :
      QuotePlan registry premise → IdentityQuery registry premise.formation formed.tree →
      QuotePlan registry (.unglue formed premise)
  | russell {context : Presheaf.{0}} {scope : Telescope context count} {carrier : Small context}
      (meaning : Map carrier.family.total russellUniverse.{0}) {code : Section carrier}
      {codeProof : NativeJudgement false scope code} {value : Section (DependentRussell.selected code meaning)}
      {valueProof : NativeJudgement false scope value} :
      QuotePlan registry codeProof → QuotePlan registry valueProof →
      IdentityQuery registry codeProof.formation codeProof.formation →
      IdentityQuery registry valueProof.formation (DependentRussell.selectedFormation code meaning) →
      QuotePlan registry (.russell meaning codeProof valueProof)
  | kan {context : Presheaf.{0}} {scope : Telescope context count} {arity : Nat}
      (written : WrittenComposition scope arity)
      {base : Section written.capType} {sides : DependentKan.Sides written.faces written.ambient}
      {cap : NativeJudgement false scope base}
      {walls : ∀ i, NativeJudgement false (written.sideScope i) (sides i)}
      (fits : DependentKan.Valid written.faces base sides) :
      QuotePlan registry cap → (∀ i, QuotePlan registry (walls i)) →
      IdentityQuery registry cap.formation written.capFormation →
      (∀ i, IdentityQuery registry (walls i).formation (written.sideFormation i)) →
      QuotePlan registry (.kan written.faces written.formed cap walls fits)

structure Quoted {context : Presheaf.{0}} {scope : Telescope context count} (registry : Conversions)
    {type : Small context} {member : Section type} (original : NativeJudgement false scope member) where
  term : Raw scope
  derivation : Judgement scope member
  formation : derivation.formation = original.formation
  checked : Elaborates registry term ⟨type, ⟨member, derivation⟩⟩
  cutFree : term.CutFreeSyntax
  tree : term.ruleTree = original.tree

namespace Quoted

variable {context : Presheaf.{0}} {scope : Telescope context count} {registry : Conversions}
variable {type : Small context} {member : Section type} {original : NativeJudgement false scope member}

def typed (quoted : Quoted registry original) : Typed scope := ⟨type, ⟨member, quoted.derivation⟩⟩

theorem recheck (quoted : Quoted registry original) :
    quoted.term.infer registry = some quoted.typed :=
  (Raw.infer_iff _ _ _).mpr quoted.checked

theorem reading (quoted : Quoted registry original) :
    quoted.typed.inferredMember = ⟨type, member, original.formation⟩ :=
  congrArg (InferredMember.mk type member) quoted.formation

private theorem conversion {after : Small context} (quoted : Quoted registry original)
    (form : Derivation context after) (iso : FibrantIso type after)
    (query : registry.query original.formation form = some iso) :
    quoted.typed.coerceTo registry form =
      some ⟨DependentPiSigma.convert iso member, .convert form iso quoted.derivation⟩ := by
  change (registry.query quoted.derivation.formation form).map _ = _
  rw [quoted.formation, query]
  rfl

private def atIdentity (quoted : Quoted registry original) (form : Derivation context type) : TypedAt scope type :=
  ⟨member, .convert form (FibrantIso.identity type) quoted.derivation⟩

private theorem identity_choice (quoted : Quoted registry original) (form : Derivation context type)
    (query : IdentityQuery registry original.formation form) :
    quoted.typed.coerceTo registry form = some (quoted.atIdentity form) :=
  quoted.conversion form (FibrantIso.identity type) query

end Quoted

private theorem stated_path_eq {context : Presheaf.{0}} {scope : Telescope context count}
    {ambient : DependentPaths.Ambient context} (form : Derivation _ ambient) (body : Section ambient)
    {written intended : DependentPaths.Endpoints ambient} (same : written = intended)
    (left : DependentPaths.BoundaryMatches body written) (right : DependentPaths.BoundaryMatches body intended) :
    (Typed.given (scope := scope) (DependentPaths.formPath form written) (DependentPaths.abstractAt body written left)) =
      (Typed.given (scope := scope) (DependentPaths.formPath form intended) (DependentPaths.abstractAt body intended right)) := by
  subst intended
  rfl

namespace QuotePlan

/-- Emit the original annotated raw syntax, carrying a proof from
the original elaboration relation rather than a reconstructed reader. -/
def emit {registry : Conversions} :
    {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {type : Small context} → {member : Section type} → {original : NativeJudgement false scope member} →
    QuotePlan registry original → Quoted registry original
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
      ⟨fn.cutFree, arg.cutFree⟩, by simp only [Raw.ruleTree, tree, fn.tree, arg.tree]⟩
  | _, _, _, _, _, _, .pair (first := prior) tail leftPlan rightPlan firstQuery secondQuery =>
    let left := leftPlan.emit
    let right := rightPlan.emit
    let head := prior.formation
    let leftAt := left.atIdentity head
    let rightAt := right.atIdentity (.pull tail leftAt.member.member)
    ⟨.pair head tail left.term right.term, .pair tail leftAt.derivation rightAt.derivation, rfl,
      .pair head tail left.checked right.checked (left.identity_choice _ firstQuery)
        (right.identity_choice _ secondQuery),
      ⟨left.cutFree, right.cutFree⟩, by simp only [Raw.ruleTree, tree, left.tree, right.tree]⟩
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
    have reads := Elaborates.pathAbstractAt written lower.checked upper.checked body.checked
      (lower.identity_choice _ (endpointQueries false)) (upper.identity_choice _ (endpointQueries true))
      (body.identity_choice _ bodyQuery) ready
    have output : Typed.pathAbstractAt written lowAt highAt bodyAt ready =
        Typed.given (scope := scope) (DependentPaths.formPath sourceProof.formation ends)
          (DependentPaths.abstractAt sourceBody ends fits) :=
      stated_path_eq sourceProof.formation sourceBody sameEnds ((test.exact _ _).mp ready) fits
    have checked : Elaborates registry (.pathAbstractAt written lower.term upper.term body.term)
        (Typed.given (scope := scope) (DependentPaths.formPath sourceProof.formation ends)
          (DependentPaths.abstractAt sourceBody ends fits)) := by
      rw [← output]
      exact reads
    refine ⟨.pathAbstractAt written lower.term upper.term body.term,
      .supplied (DependentPaths.formPath sourceProof.formation ends) _, rfl, checked,
      ⟨lower.cutFree, upper.cutFree, body.cutFree⟩, ?_⟩
    simp only [Raw.ruleTree, tree, lower.tree, upper.tree, body.tree]
  | _, _, scope, _, _, _, .pathApply (position := actual) form line written spelling premise query => by
    subst actual
    let child := premise.emit
    let head := Derivation.path form line
    let arg := child.atIdentity head
    have annotated := Elaborates.ascribe head child.checked (child.identity_choice head query)
    refine ⟨.pathApply (.ascribe head child.term) written,
      .supplied (.pull form (DependentPaths.evaluationSite line (DependentPaths.scopedPosition scope written))) _, rfl,
      .pathApply written annotated rfl, child.cutFree, ?_⟩
    exact congrArg (fun prior => RuleTree.node .pathApply [prior]) child.tree
  | _, _, _, _, _, _, .glue formed fits test left right baseQuery partQuery =>
    let base := left.emit
    let part := right.emit
    let baseAt := base.atIdentity formed.base
    let partAt := part.atIdentity formed.part
    let ready := (test.exact baseAt.member partAt.member).mpr fits
    ⟨.glue formed test base.term part.term, .supplied formed.tree _, rfl,
      .glue formed test base.checked part.checked (base.identity_choice _ baseQuery)
        (part.identity_choice _ partQuery) ready,
      ⟨base.cutFree, part.cutFree⟩, by simp only [Raw.ruleTree, tree, base.tree, part.tree]⟩
  | _, _, _, _, _, _, .unglue formed premise query =>
    let part := premise.emit
    let annotated := Elaborates.ascribe formed.tree part.checked (part.identity_choice _ query)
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
      ⟨code.cutFree, value.cutFree⟩, by simp only [Raw.ruleTree, tree, code.tree, value.tree]⟩
  | _, _, _, _, _, _, .kan written fits capPlan wallPlans capQuery wallQueries => by
    let cap := capPlan.emit
    let walls := fun i => (wallPlans i).emit
    let bottom := cap.atIdentity written.capFormation
    let sides := fun i => (walls i).atIdentity (written.sideFormation i)
    let ready := (written.boundary.exact bottom.member (fun i => (sides i).member)).mpr fits
    refine ⟨.compose written cap.term (fun i => (walls i).term), .supplied written.resultFormation _, rfl,
      .compose written cap.checked (fun i => (walls i).checked) (cap.identity_choice _ capQuery)
        (fun i => (walls i).identity_choice _ (wallQueries i)) ready,
      ⟨cap.cutFree, fun i => (walls i).cutFree⟩, ?_⟩
    simp only [Raw.ruleTree, tree, cap.tree]
    exact congrArg (fun rows => RuleTree.node .kan (_ :: List.ofFn rows)) (funext (fun i => (walls i).tree))

end QuotePlan

section CodedGeometry

variable {context : Presheaf.{0}} {scope : Telescope context count} {registry : Conversions}

/-- An arbitrary actual position can be emitted in the parameter-code
interface while its child is emitted in the original term grammar. -/
theorem quoteCodedPath {lineContext : Presheaf.{0}} {family : Small lineContext}
    (form : Derivation lineContext family) (line : PathLine context family.family.projection)
    {pathValue : Section (line.fibrant family.kan)} {premise : NativeJudgement false scope pathValue}
    (child : QuotePlan registry premise) (position : Map context DependentPaths.Interval)
    (choice : IdentityQuery registry premise.formation (.path form line)) :
    let argument := Raw.ascribe (.path form line) child.emit.term
    argument.CutFreeSyntax ∧ argument.ruleTree = premise.tree ∧
      Raw.inferWrittenPath registry argument (WrittenPosition.reflect scope position) =
        some (Typed.given (.pull form (DependentPaths.evaluationSite line position))
          (DependentPaths.applyHead line pathValue position)) := by
  let head := Derivation.path form line
  let emitted := child.emit
  let argAt := emitted.atIdentity head
  have compiled : (Raw.ascribe head emitted.term).infer registry =
      some (⟨_, argAt⟩ : Typed scope) :=
    (Raw.infer_iff _ _ _).mpr (.ascribe head emitted.checked (emitted.identity_choice head choice))
  refine ⟨emitted.cutFree, emitted.tree, ?_⟩
  change Raw.inferWrittenPath registry (.ascribe head emitted.term) _ = _
  rw [Raw.inferWrittenPath, compiled, Option.bind_some]
  simp only [Typed.pathApplyWritten, head, argAt, Quoted.atIdentity,
    Judgement.formation, Typed.readPathAt]
  exact congrArg (fun coordinate => some (Typed.given (scope := scope)
    (.pull form (DependentPaths.evaluationSite line coordinate))
    (DependentPaths.applyHead line pathValue coordinate))) (WrittenPosition.interpret_reflect scope position)

/-- With coded exterior heads, re-emit the written cap and all wall
operands at their actual scopes. The face equality is supplied by
reflection for every original exterior family. -/
theorem quoteCodedKan {arity : Nat} (written : CodedComposition scope arity)
    {originalFaces : Fin arity → DependentKan.Exterior context} (faces : written.faces = originalFaces)
    {cap : Section written.capType} {walls : DependentKan.Sides originalFaces written.ambient}
    {capProof : NativeJudgement false scope cap}
    {wallProofs : ∀ i, NativeJudgement false (.dimension (.face scope (originalFaces i).face)) (walls i)}
    (fits : DependentKan.Valid originalFaces cap walls)
    (base : QuotePlan registry capProof) (sides : ∀ i, QuotePlan registry (wallProofs i))
    (baseQuery : IdentityQuery registry capProof.formation written.capFormation)
    (wallQueries : ∀ i, IdentityQuery registry (wallProofs i).formation
      (.pull written.formed (originalFaces i).includeInterval)) :
    ∃ writtenCap : Raw scope, ∃ writtenWalls : ∀ i, Raw (written.sideScope i),
      writtenCap.CutFreeSyntax ∧ (∀ i, (writtenWalls i).CutFreeSyntax) ∧
      writtenCap.ruleTree = capProof.tree ∧ (∀ i, (writtenWalls i).ruleTree = (wallProofs i).tree) ∧
      written.infer registry writtenCap writtenWalls =
        some (Typed.given written.resultFormation (DependentKan.compose fits)) := by
  subst originalFaces
  let bottom := base.emit
  let whole := fun i => (sides i).emit
  let inputs : written.Inputs registry bottom.term (fun i => (whole i).term) :=
    ⟨⟨bottom.typed, bottom.atIdentity written.capFormation, bottom.checked,
      bottom.identity_choice _ baseQuery⟩,
      fun i => ⟨(whole i).typed, (whole i).atIdentity (written.sideFormation i), (whole i).checked,
        (whole i).identity_choice _ (wallQueries i)⟩,
      (written.boundary.exact _ _).mpr fits⟩
  exact ⟨bottom.term, fun i => (whole i).term, bottom.cutFree, fun i => (whole i).cutFree,
    bottom.tree, fun i => (whole i).tree, (written.infer_exact _ _ _ _).mpr ⟨inputs, rfl⟩⟩

end CodedGeometry

namespace ScopedQuotationExample

open PresheafNat (terminal fibrantNat)
open Russell.UATransport (intervalProduct)

private abbrev context := intervalProduct terminal
private abbrev scope := Telescope.dimension (Telescope.empty terminal)
private abbrev ambient : DependentPaths.Ambient context :=
  fibrantNat.reindex ((forgetDimension context).thenMap (forgetDimension terminal))

private def bodyValue : Section ambient :=
  ⟨⟨fun site => ⟨site, (6 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def body : NativeJudgement false (.dimension scope) bodyValue :=
  .supplied (.given ambient) bodyValue

private def path : NativeJudgement false scope (DependentPaths.abstract bodyValue) := .path body
private def written : Dimension 1 := .literal (0 : Fin 1) false

private def argument := DependentPaths.scopedPosition scope written
private def line := DependentPaths.line (DependentPaths.computedEndpoints bodyValue)

private def application : NativeJudgement false scope
    (DependentPaths.applyHead line (DependentPaths.abstract bodyValue) argument) :=
  .pathApply (.given ambient) line path argument

private noncomputable def identityRegistry : Conversions where
  query {context} {before after} _ _ := by
    classical
    exact if same : before = after then some (same ▸ FibrantIso.identity before) else none

private theorem registered {context : Presheaf.{0}} {type : Small context} (before after : Derivation context type) :
    IdentityQuery identityRegistry before after := by
  classical
  change (if same : type = type then some (same ▸ FibrantIso.identity type) else none) = _
  rw [dite_eq_left rfl]

private def plan : QuotePlan identityRegistry application :=
  .pathApply (.given ambient) line written rfl (.path (.supplied (.given ambient) bodyValue)) (registered _ _)

/-- Actual signed application read back into the existing parser,
with both native rules still present. -/
theorem signed_path_rechecks :
    let result := plan.emit
    result.term.CutFreeSyntax ∧ result.term.infer identityRegistry = some result.typed ∧
      result.term.ruleTree = .node .pathApply [.node .path [.node .leaf []]] :=
  ⟨plan.emit.cutFree, plan.emit.recheck, plan.emit.tree⟩

end ScopedQuotationExample

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.NativeJudgement

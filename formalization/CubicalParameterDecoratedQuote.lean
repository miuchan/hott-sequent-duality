import CubicalParameterDecorated
import CubicalParameterQuoteConstruction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)

namespace NativeJudgement

/-- Reify all native rules, including their actual conversions. Written
geometric data are generated at the scope of the rebuilt rule. The
native boundary proofs become certificates at the resulting operands. -/
def quoteDecorated :
    {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} →
    {type : Small context} → {member : Section type} →
    NativeJudgement false scope member → ParameterDecorated scope member
  | _, _, _, _, _, .supplied form member => .given form member
  | _, _, _, _, _, .variable scope index => .variable scope index
  | _, _, _, _, _, .lambda form body => .lambda form body.quoteDecorated
  | _, _, _, _, _, .apply form fn arg => .apply form fn.quoteDecorated arg.quoteDecorated
  | _, _, _, _, _, .pair form left right => .pair form left.quoteDecorated right.quoteDecorated
  | _, _, _, _, _, .first form term => .first form term.quoteDecorated
  | _, _, _, _, _, .second form term => .second form term.quoteDecorated
  | _, _, _, _, _, .substitute impossible _ _ => nomatch impossible
  | _, _, _, _, _, .convert form certificate term => .convert form certificate term.quoteDecorated
  | _, _, _, _, _, .path term => .pathAbstract term.quoteDecorated
  | _, _, _, _, _, .pathAt ends term checked =>
    .pathAbstractAt (fun side => (ends side).quoteDecorated) term.quoteDecorated checked
  | _, _, scope, _, _, .pathApply form line term position =>
    .pathApply form line term.quoteDecorated (WrittenPosition.reflect scope position) position
      (WrittenPosition.interpret_reflect scope position)
  | _, _, scope, _, _, .kan faces form cap walls checked =>
    .compose faces (fun i => WrittenFace.reflect scope (faces i))
      (funext fun i => WrittenFace.interpret_reflect scope (faces i))
      form cap.quoteDecorated (fun i => (walls i).quoteDecorated) checked
  | _, _, _, _, _, .glue formed base part checked =>
    .glue formed base.quoteDecorated part.quoteDecorated checked
  | _, _, _, _, _, .unglue formed term => .unglue formed term.quoteDecorated
  | _, _, _, _, _, .russell meaning code value =>
    .ascribeRussell meaning code.quoteDecorated value.quoteDecorated

private theorem quoteDecorated_read_aux {context : Presheaf.{0}} {scope : Telescope context count}
    {type : Small context} {member : Section type} (proof : NativeJudgement cuts scope member) :
    ∀ same : cuts = false,
      ((same ▸ proof : NativeJudgement false scope member).quoteDecorated).read = (same ▸ proof) := by
  induction proof <;> intro same <;> try subst cuts
  all_goals simp_all [quoteDecorated, ParameterDecorated.read]
  case substitute => contradiction
  case pathAt ends body checked endpoint bodyIH =>
    funext side
    cases side
    · exact endpoint.1
    · exact endpoint.2

/-- Round trip of the full native derivation, including the actual
fibrant isomorphism at every explicit conversion node. -/
theorem quoteDecorated_read {context : Presheaf.{0}} {scope : Telescope context count}
    {type : Small context} {member : Section type} (proof : NativeJudgement false scope member) :
    proof.quoteDecorated.read = proof :=
  quoteDecorated_read_aux proof rfl

theorem quoteDecorated_tree {context : Presheaf.{0}} {scope : Telescope context count}
    {type : Small context} {member : Section type} (proof : NativeJudgement false scope member) :
    proof.quoteDecorated.ruleTree = proof.tree := by
  rw [← ParameterDecorated.read_tree, quoteDecorated_read]

theorem quoteDecorated_member {context : Presheaf.{0}} {scope : Telescope context count}
    {type : Small context} {member : Section type} (proof : NativeJudgement false scope member) :
    proof.quoteDecorated.inferredMember = ⟨type, member, proof.formation⟩ := by
  rw [ParameterDecorated.inferredMember, quoteDecorated_read]

/-- Eliminate the cuts of an already checked proof and reify its local
certificates. The result may be read without a conversion registry. -/
def eliminateDecorated {context : Presheaf.{0}} {scope : Telescope context count}
    {type : Small context} {member : Section type} (proof : NativeJudgement cuts scope member) :
    ParameterDecorated scope member :=
  proof.eliminate.quoteDecorated

theorem eliminateDecorated_read {context : Presheaf.{0}} {scope : Telescope context count}
    {type : Small context} {member : Section type} (proof : NativeJudgement cuts scope member) :
    proof.eliminateDecorated.read = proof.eliminate :=
  proof.eliminate.quoteDecorated_read

/-- Mixed elimination returns a decorated term indexed by the literally
pulled section. New geometric spellings are formed at the target. -/
def eliminateDecoratedAlong {context new : Presheaf.{0}} {scope : Telescope context count}
    {type : Small context} {member : Section type} (proof : NativeJudgement cuts scope member)
    (target : Telescope new newCount) (change : Map new context) : ParameterDecorated target (member.pull change) :=
  (proof.eliminateAlong target change).quoteDecorated

theorem eliminateDecoratedAlong_read {context new : Presheaf.{0}} {scope : Telescope context count}
    {type : Small context} {member : Section type} (proof : NativeJudgement cuts scope member)
    (target : Telescope new newCount) (change : Map new context) :
    (proof.eliminateDecoratedAlong target change).read = proof.eliminateAlong target change :=
  (proof.eliminateAlong target change).quoteDecorated_read

end NativeJudgement

namespace ParameterRaw

/-- Accepted original syntax always has a cut-free quotation in the
decorated syntax, with identical inferred member, formation, and tree.
The output may be read under any registry. -/
theorem infer_quoteDecorated {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {term : ParameterRaw scope} {typed : Typed scope} (accepted : term.infer registry = some typed) :
    ∃ target : ParameterDecorated scope typed.checked.member,
      (∀ registry', (ParameterSurface.decorated target).infer registry' = some typed.inferredMember) ∧
        target.ruleTree = term.ruleTree := by
  obtain ⟨output, formation, tree⟩ := infer_cutFree accepted
  exact ⟨output.quoteDecorated, fun _ => congrArg some
    (output.quoteDecorated_member.trans (congrArg (InferredMember.mk typed.type typed.checked.member) formation)),
    output.quoteDecorated_tree.trans tree⟩

/-- Mixed elimination followed by decorated quotation. The comparison
isomorphism generated during mixed elimination is carried by the
output at its freshly formed, literal pullback endpoint. -/
theorem infer_quoteDecoratedAlong {context new : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {term : ParameterRaw scope} {typed : Typed scope} (accepted : term.infer registry = some typed)
    (target : Telescope new newCount) (change : Map new context) :
    ∃ result : ParameterDecorated target (typed.checked.member.pull change),
      (∀ registry', (ParameterSurface.decorated result).infer registry' =
        some ⟨typed.type.reindex change, typed.checked.member.pull change, .pull typed.checked.derivation.formation change⟩) ∧
          result.ruleTree = term.ruleTree := by
  obtain ⟨output, formation, tree⟩ := infer_cutFreeAlong accepted target change
  exact ⟨output.quoteDecorated, fun _ => congrArg some
    (output.quoteDecorated_member.trans (congrArg (InferredMember.mk (typed.type.reindex change) _) formation)),
    output.quoteDecorated_tree.trans tree⟩

end ParameterRaw

namespace ParameterCutQuotationObstruction

/-- The rejecting-registry lambda remains a counterexample for the
original branch. Its new quotation rechecks in that same registry
through the checked conversion constructor. -/
theorem exact_decorated_replacement :
    ∃ target : ParameterSurface (.empty PresheafNat.terminal),
      target.CutFreeSyntax ∧ target.infer reject = some sourceReading.inferredMember ∧
        target.ruleTree = source.ruleTree := by
  obtain ⟨target, checked, tree⟩ := ParameterRaw.infer_quoteDecorated accepted
  exact ⟨.decorated target, True.intro, checked reject, tree⟩

end ParameterCutQuotationObstruction

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

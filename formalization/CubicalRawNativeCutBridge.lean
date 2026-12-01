import CubicalRawNativeHeads
import CubicalNativeCutElimination
import CubicalRawUnifiedReduction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open ScheduledRussellProducts (Small)
open FormationCompiler (Derivation)
open NativeJudgement (RuleTree)

namespace Raw

/-- Written logical and cubical nodes, ignoring administrative
substitutions and ascriptions. Leaf variable reads may become supplied
leaves when a cut enters their context. -/
def ruleTree : {context : Presheaf.{0}} → {count : Nat} → {scope : Telescope context count} → Raw scope → RuleTree
  | _, _, _, .given _ _ | _, _, _, .variable _ _ => .node .leaf []
  | _, _, _, .lambda _ body => .node .lambda [body.ruleTree]
  | _, _, _, .apply _ _ fn arg => .node .apply [fn.ruleTree, arg.ruleTree]
  | _, _, _, .pair _ _ left right => .node .pair [left.ruleTree, right.ruleTree]
  | _, _, _, .first _ _ q => .node .first [q.ruleTree]
  | _, _, _, .second _ _ q => .node .second [q.ruleTree]
  | _, _, _, .substitute _ _ q | _, _, _, .ascribe _ q => q.ruleTree
  | _, _, _, .pathAbstract body => .node .path [body.ruleTree]
  | _, _, _, .pathAbstractAt _ lower upper body => .node .pathAt [lower.ruleTree, upper.ruleTree, body.ruleTree]
  | _, _, _, .pathApply path _ => .node .pathApply [path.ruleTree]
  | _, _, _, .glue _ _ base part => .node .glue [base.ruleTree, part.ruleTree]
  | _, _, _, .unglue value => .node .unglue [value.ruleTree]
  | _, _, _, .ascribeRussell _ _ code value => .node .russell [code.ruleTree, value.ruleTree]
  | _, _, _, .compose _ cap walls => .node .kan (cap.ruleTree :: List.ofFn (fun i => (walls i).ruleTree))

end Raw

private theorem chosen_formation {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {input : Typed scope} {type : Small context}
    {form : Derivation context type} {output : TypedAt scope type}
    (choice : input.coerceTo registry form = some output) :
    output.derivation.formation = form := by
  obtain ⟨_, _, rfl⟩ := (input.coerceTo_exact registry form output).mp choice
  rfl

private theorem finiteWitnessTable {n : Nat} {Item : Fin n → Type u}
    (holds : (i : Fin n) → Item i → Prop)
    (available : ∀ i, ∃ value, holds i value) : ∃ values : (i : Fin n) → Item i, ∀ i, holds i (values i) := by
  induction n with
  | zero => exact ⟨fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨first, firstValid⟩ := available 0
    obtain ⟨rest, restValid⟩ := ih (fun i => holds i.succ) (fun i => available i.succ)
    exact ⟨Fin.cases first rest, fun i => Fin.cases firstValid restValid i⟩

namespace Elaborates

/-- The existing accepted annotated syntax supplies a native checked
derivation, with every cubical root and its typed premises retained. -/
theorem nativeReading {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {term : Raw scope} {typed : Typed scope}
    (checked : Elaborates registry term typed) :
    ∃ result : NativeReading typed, result.proof.tree = term.ruleTree := by
  induction checked with
  | given form member => exact ⟨⟨.supplied form member, rfl⟩, rfl⟩
  | «variable» scope index => exact ⟨⟨.variable scope index, rfl⟩, rfl⟩
  | lambda form checked child =>
    obtain ⟨body, same⟩ := child
    exact ⟨⟨.lambda form body.proof, congrArg (Derivation.pi form) body.formation⟩, by
      simp only [NativeJudgement.tree, Raw.ruleTree, same]⟩
  | apply head tail _ _ fnFits argFits fnIH argIH =>
    obtain ⟨fn, fnTree⟩ := fnIH
    obtain ⟨arg, argTree⟩ := argIH
    obtain ⟨fnActual, fnCast⟩ := fn.coerce fnFits
    obtain ⟨argActual, argCast⟩ := arg.coerce argFits
    exact ⟨⟨.apply tail fnActual.proof argActual.proof, rfl⟩, by
      simp only [NativeJudgement.tree, Raw.ruleTree, fnCast, argCast, fnTree, argTree]⟩
  | pair head tail _ _ leftFits rightFits leftIH rightIH =>
    obtain ⟨left, leftTree⟩ := leftIH
    obtain ⟨right, rightTree⟩ := rightIH
    obtain ⟨leftActual, leftCast⟩ := left.coerce leftFits
    obtain ⟨rightActual, rightCast⟩ := right.coerce rightFits
    exact ⟨⟨.pair tail leftActual.proof rightActual.proof,
      congrArg (fun form => Derivation.sigma form tail) leftActual.formation⟩, by
        simp only [NativeJudgement.tree, Raw.ruleTree, leftCast, rightCast, leftTree, rightTree]⟩
  | first head tail _ fits ih =>
    obtain ⟨pair, tree⟩ := ih
    obtain ⟨actual, castTree⟩ := pair.coerce fits
    exact ⟨⟨.first head actual.proof, rfl⟩,
      congrArg (fun prior => RuleTree.node .first [prior]) (castTree.trans tree)⟩
  | second head tail _ fits ih =>
    obtain ⟨pair, tree⟩ := ih
    obtain ⟨actual, castTree⟩ := pair.coerce fits
    exact ⟨⟨.second tail actual.proof, rfl⟩, by simp only [NativeJudgement.tree, Raw.ruleTree, castTree, tree]⟩
  | substitute target written _ ih =>
    obtain ⟨body, tree⟩ := ih
    exact ⟨⟨.substitute rfl written body.proof, congrArg (fun form => Derivation.pull form _) body.formation⟩, tree⟩
  | ascribe form _ fits ih =>
    obtain ⟨member, tree⟩ := ih
    obtain ⟨actual, castTree⟩ := member.coerce fits
    exact ⟨actual, castTree.trans tree⟩
  | pathAbstract _ ih =>
    obtain ⟨body, same⟩ := ih
    exact ⟨⟨.path body.proof, congrArg (fun form => DependentPaths.formPath form _) body.formation⟩, by
      simp only [NativeJudgement.tree, Raw.ruleTree, same]⟩
  | pathAbstractAt written lowerRead upperRead bodyRead lowerFits upperFits bodyFits boundary lowerIH upperIH bodyIH =>
    rename_i lowerRaw upperRaw bodyRaw rawLower rawUpper rawBody lowerChecked upperChecked bodyChecked
    obtain ⟨lower, lowerTree⟩ := lowerIH
    obtain ⟨upper, upperTree⟩ := upperIH
    obtain ⟨body, bodyTree⟩ := bodyIH
    obtain ⟨lowerActual, lowerCast⟩ := lower.coerce lowerFits
    obtain ⟨upperActual, upperCast⟩ := upper.coerce upperFits
    obtain ⟨bodyActual, bodyCast⟩ := body.coerce bodyFits
    let ends := written.endpoints lowerChecked.member upperChecked.member
    have fit := (written.boundary.exact _ _).mp boundary
    let assembled := NativeJudgement.pathAt (ends := ends)
      (fun side => match side with | false => lowerActual.proof | true => upperActual.proof)
      bodyActual.proof fit
    exact ⟨⟨assembled,
      congrArg (fun form => DependentPaths.formPath form ends)
        (bodyActual.formation.trans (chosen_formation bodyFits))⟩, by
      change RuleTree.node .pathAt [lowerActual.proof.tree, upperActual.proof.tree, bodyActual.proof.tree] =
        RuleTree.node .pathAt [lowerRaw.ruleTree, upperRaw.ruleTree, bodyRaw.ruleTree]
      rw [lowerCast.trans lowerTree, upperCast.trans upperTree, bodyCast.trans bodyTree]⟩
  | pathApply position _ selected ih =>
    obtain ⟨operand, same⟩ := ih
    obtain ⟨result, rebuilt⟩ := operand.pathApply position selected
    exact ⟨result, rebuilt.trans (congrArg (fun prior => RuleTree.node .pathApply [prior]) same)⟩
  | glue formed agreement _ _ baseFits partFits agrees baseIH partIH =>
    obtain ⟨base, baseTree⟩ := baseIH
    obtain ⟨part, partTree⟩ := partIH
    obtain ⟨baseActual, baseCast⟩ := base.coerce baseFits
    obtain ⟨partActual, partCast⟩ := part.coerce partFits
    exact ⟨⟨.glue formed baseActual.proof partActual.proof ((agreement.exact _ _).mp agrees), rfl⟩, by
      simp only [NativeJudgement.tree, Raw.ruleTree, baseCast, partCast, baseTree, partTree]⟩
  | unglue _ selected ih =>
    obtain ⟨operand, same⟩ := ih
    obtain ⟨result, rebuilt⟩ := operand.unglue selected
    exact ⟨result, rebuilt.trans (congrArg (fun prior => RuleTree.node .unglue [prior]) same)⟩
  | ascribeRussell form meaning _ _ codeFits selected codeIH valueIH =>
    obtain ⟨code, codeTree⟩ := codeIH
    obtain ⟨value, valueTree⟩ := valueIH
    obtain ⟨codeActual, codeCast⟩ := code.coerce codeFits
    unfold Typed.ascribeDecoded at selected
    obtain ⟨actual, valueFits, rfl⟩ := Option.map_eq_some_iff.mp selected
    obtain ⟨valueActual, valueCast⟩ := value.coerce valueFits
    exact ⟨⟨.russell meaning codeActual.proof valueActual.proof, (chosen_formation valueFits).symm⟩, by
      simp only [NativeJudgement.tree, Raw.ruleTree, codeCast, valueCast, codeTree, valueTree]⟩
  | compose written capRead wallReads capFits wallFits boundary capIH wallIH =>
    rename_i capTerm walls rawCap capChecked rawWalls wallChecks
    obtain ⟨cap, capTree⟩ := capIH
    obtain ⟨capActual, capCast⟩ := cap.coerce capFits
    have each : ∀ i, ∃ row : NativeReading (⟨written.sideType i, wallChecks i⟩ : Typed (written.sideScope i)),
        row.proof.tree = (walls i).ruleTree := by
      intro i
      obtain ⟨source, rule⟩ := wallIH i
      obtain ⟨checked, same⟩ := source.coerce (wallFits i)
      exact ⟨checked, same.trans rule⟩
    obtain ⟨wallProofs, wallTree⟩ := finiteWitnessTable _ each
    let fitted := (written.boundary.exact _ _).mp boundary
    exact ⟨⟨.kan written.faces written.formed capActual.proof (fun i => (wallProofs i).proof) fitted, rfl⟩, by
      simp only [NativeJudgement.tree, Raw.ruleTree, capCast, capTree]
      exact congrArg (fun rows => RuleTree.node .kan (capTerm.ruleTree :: List.ofFn rows))
        (funext wallTree)⟩

end Elaborates

namespace Raw

/-- Successful inference in the original raw grammar gives a native
cut-free judgement at the identical section and formation. -/
theorem infer_cutFree {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {term : Raw scope} {typed : Typed scope}
    (accepted : term.infer registry = some typed) :
    ∃ result : NativeJudgement false scope typed.checked.member,
      result.formation = typed.checked.derivation.formation ∧ result.tree = term.ruleTree := by
  obtain ⟨source, tree⟩ := (infer_sound accepted).nativeReading
  exact ⟨source.proof.eliminate, source.proof.eliminate_formation.trans source.formation,
    source.proof.eliminate_tree.trans tree⟩

/-- The same checked source can be rebuilt over an arbitrary mixed map.
The original rule tree survives, even at positions and faces that
need parameters beyond the new telescope's written names. -/
theorem infer_cutFreeAlong {context new : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {term : Raw scope} {typed : Typed scope} (accepted : term.infer registry = some typed)
    (target : Telescope new newCount) (change : Map new context) :
    ∃ result : NativeJudgement false target (typed.checked.member.pull change),
      result.formation = .pull typed.checked.derivation.formation change ∧ result.tree = term.ruleTree := by
  obtain ⟨source, tree⟩ := (infer_sound accepted).nativeReading
  exact ⟨source.proof.eliminateAlong target change,
    (source.proof.eliminateAlong_formation target change).trans
      (congrArg (fun form => Derivation.pull form change) source.formation),
    (source.proof.eliminateAlong_tree target change).trans tree⟩

/-- The terminating principal reducer and the structural cut
eliminator retain the same checked reading when run in sequence. -/
theorem normalizeWith_cutFree {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} (selector : ReductionSelector scope registry)
    {term : Raw scope} {input : Typed scope} (accepted : term.infer registry = some input) :
    ∃ typed : Typed scope, (normalizeWith selector term).normal.infer registry = some typed ∧
      typed.inferredMember = input.inferredMember ∧
      ∃ result : NativeJudgement false scope typed.checked.member,
        result.formation = typed.checked.derivation.formation ∧ result.tree = (normalizeWith selector term).normal.ruleTree :=
  by
    obtain ⟨found, read, same⟩ := normalizeWith_recheck selector accepted
    exact ⟨found, read, same.symm, infer_cutFree read⟩

private theorem terminal_reachable {context : Presheaf.{0}} (scope : Telescope context count)
    (registry : Conversions) (start : Raw scope) :
    ∃ normal, UnifiedSteps registry start normal ∧ UnifiedTerminal registry normal := by
  classical
  induction start using (unified_stronglyNormalizing scope registry).induction with
  | h source smaller =>
    by_cases moves : ∃ next, UnifiedStep registry source next
    · obtain ⟨next, one⟩ := moves
      obtain ⟨normal, tail, finished⟩ := smaller next one
      exact ⟨normal, .more one tail, finished⟩
    · exact ⟨source, .refl source, fun next one => moves ⟨next, one⟩⟩

theorem terminal_cutFree_exists {context : Presheaf.{0}} {scope : Telescope context count}
    {registry : Conversions} {term : Raw scope} {input : Typed scope} (accepted : term.infer registry = some input) :
    ∃ normal, UnifiedSteps registry term normal ∧ UnifiedTerminal registry normal ∧
      ∃ typed : Typed scope, normal.infer registry = some typed ∧ typed.inferredMember = input.inferredMember ∧
        ∃ result : NativeJudgement false scope typed.checked.member,
          result.formation = typed.checked.derivation.formation ∧ result.tree = normal.ruleTree := by
  obtain ⟨normal, path, finished⟩ := terminal_reachable scope registry term
  obtain ⟨typed, read, same⟩ := UnifiedSteps.recheck path accepted
  exact ⟨normal, path, finished, typed, read, same.symm, infer_cutFree read⟩

end Raw

namespace NativeBridgeExample

open PresheafNat (terminal fibrantNat)

private abbrev outer := Telescope.empty terminal
private abbrev withDimension := Telescope.dimension outer
private abbrev family := fibrantNat.reindex (forgetDimension terminal)

private def body : Section family :=
  ⟨⟨fun site => ⟨site, (5 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩

private def written : Raw withDimension :=
  .pathApply (.substitute withDimension (.parameters (forgetDimension terminal))
    (.pathAbstract (.given (.given family) body))) (.literal (0 : Fin 1) false)

private def registry : Conversions := ⟨fun _ _ => none⟩

/-- The written substitution hides a genuine Path head. Signed
application re-exposes it and its whole introduction proof survives. -/
theorem signed_fallback_remains_native :
    ∃ output : Typed withDimension, written.infer registry = some output ∧
      ∃ normalized : NativeJudgement false withDimension output.checked.member,
        normalized.formation = output.checked.derivation.formation ∧
        normalized.tree = .node .pathApply [.node .path [.node .leaf []]] := by
  have accepted : (written.infer registry).isSome = true := by decide +kernel
  obtain ⟨output, read⟩ := Option.isSome_iff_exists.mp accepted
  obtain ⟨normalized, formation, rules⟩ := Raw.infer_cutFree read
  exact ⟨output, read, normalized, formation, rules⟩

end NativeBridgeExample

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

import CubicalParameterDecoratedOrdinaryEta

namespace NatCubical.Glue.Sections

open ScheduledRussellProducts (Small)
open FormationCompiler (Comparison Derivation)

namespace FormationCompiler

/-- Ordinary introduction structure determined by a formation.
A pull may change dependent indices, but not this structure. -/
inductive OrdinaryEtaShape where
  | opaqueHead
  | function (body : OrdinaryEtaShape)
  | pair (left right : OrdinaryEtaShape)

namespace OrdinaryEtaShape

def rank : OrdinaryEtaShape → Nat
  | .opaqueHead => 0
  | .function body => body.rank + 1
  | .pair left right => left.rank + right.rank + 1

def tree : OrdinaryEtaShape → ReflectedTelescope.DependentPiSigma.NativeJudgement.RuleTree
  | .opaqueHead => .node .leaf []
  | .function body => .node .lambda [body.tree]
  | .pair left right => .node .pair [left.tree, right.tree]

end OrdinaryEtaShape

def Derivation.ordinaryEtaShape : {context : Presheaf.{0}} → {type : Small context} →
    Derivation context type → OrdinaryEtaShape
  | _, _, .pi _ body => .function body.ordinaryEtaShape
  | _, _, .sigma head tail => .pair head.ordinaryEtaShape tail.ordinaryEtaShape
  | _, _, .pull form _ => form.ordinaryEtaShape
  | _, _, _ => .opaqueHead

theorem Derivation.rebuild_ordinaryEtaShape {context : Presheaf.{0}} {type : Small context}
    (form : Derivation context type) :
    ∀ {new : Presheaf.{0}} (change : Map new context),
      (form.rebuild change).tree.ordinaryEtaShape = form.ordinaryEtaShape := by
  induction form with
  | pi head tail _ tailIH =>
    intro new change
    simp only [Derivation.rebuild, Derivation.ordinaryEtaShape, tailIH]
  | sigma head tail headIH tailIH =>
    intro new change
    simp only [Derivation.rebuild, Derivation.ordinaryEtaShape, headIH, tailIH]
  | pull source before ih =>
    intro new change
    exact ih (change.thenMap before)
  | _ =>
    intro new change
    rfl

end FormationCompiler

namespace ReflectedTelescope.DependentPiSigma.ParameterDecorated

open FormationCompiler (OrdinaryEtaShape)

structure OrdinaryEtaReadback {context : Presheaf.{0}} (scope : Telescope context count)
    {type : Small context} (form : Derivation context type) (member : Section type) where
  term : ParameterDecorated scope member
  formation : term.read.formation = form
  tree : term.ruleTree = form.ordinaryEtaShape.tree

private def OrdinaryEtaReadback.changeSection {context : Presheaf.{0}} {scope : Telescope context count}
    {type : Small context} {form : Derivation context type} {first next : Section type}
    (source : OrdinaryEtaReadback scope form first) (same : first = next) : OrdinaryEtaReadback scope form next :=
  same ▸ source

private def reifyHead {context : Presheaf.{0}} (scope : Telescope context count)
    {type : Small context} (form : Derivation context type) (member : Section type)
    (exposed : form.leafPulls)
    (recur : ∀ {base : Presheaf.{0}} {count : Nat} (localScope : Telescope base count) {selected : Small base}
      (next : Derivation base selected) (actual : Section selected),
      next.ordinaryEtaShape.rank < form.ordinaryEtaShape.rank → OrdinaryEtaReadback localScope next actual) :
    OrdinaryEtaReadback scope form member := by
  cases form with
  | pi head tail =>
    let body := recur (.term scope _) tail (openBody member) (by
      simp only [Derivation.ordinaryEtaShape, OrdinaryEtaShape.rank]
      omega)
    let reified : OrdinaryEtaReadback scope (.pi head tail) (DependentPiSigma.lambda (openBody member)) :=
      ⟨.lambda head body.term,
        congrArg (Derivation.pi head) body.formation,
        congrArg (fun tree => NativeJudgement.RuleTree.node .lambda [tree]) body.tree⟩
    exact reified.changeSection (section_eq_of_member (pi_eta member))
  | sigma head tail =>
    let left := recur scope head (sigmaFirst member) (by
      simp only [Derivation.ordinaryEtaShape, OrdinaryEtaShape.rank]
      omega)
    let right := recur scope (.pull tail (sigmaFirst member).member) (sigmaSecond member) (by
      simp only [Derivation.ordinaryEtaShape, OrdinaryEtaShape.rank]
      omega)
    let reified : OrdinaryEtaReadback scope (.sigma head tail)
        (pairTerm (sigmaFirst member) (sigmaSecond member)) :=
      ⟨.pair tail left.term right.term,
        congrArg (fun first => Derivation.sigma first tail) left.formation,
        by simp only [ParameterDecorated.ruleTree, Derivation.ordinaryEtaShape,
          OrdinaryEtaShape.tree, left.tree, right.tree]⟩
    exact reified.changeSection (section_eq_of_member (sigma_eta member))
  | pull prior change =>
    cases prior <;> first | exact ⟨.given (.pull (.given _) change) member, rfl, rfl⟩ | cases exposed
  | given _ => exact ⟨.given (.given _) member, rfl, rfl⟩
  | universeTerm value => exact ⟨.given (.universeTerm value) member, rfl, rfl⟩
  | path ambient line => exact ⟨.given (.path ambient line) member, rfl, rfl⟩
  | glue base part extension => exact ⟨.given (.glue base part extension) member, rfl, rfl⟩

private theorem localize_roundtrip {context : Presheaf.{0}} {first next : Small context}
    (comparison : Comparison first next (Map.identityMap context)) (original : Section next) :
    DependentPiSigma.convert comparison.identityIso (CutFreeJudgement.localize comparison original) = original := by
  apply section_eq_of_member
  apply Map.equal_of_apply_eq
  intro d site
  exact CutFreeJudgement.localize_compares comparison original site

/-- Rebuild the formation at the actual scope, then consume one ordinary
constructor before recursing. A dependent second projection may add a
pull at a smaller rank, so the bound continues to decrease. -/
private def reifyBounded :
    (bound : Nat) → {context : Presheaf.{0}} → {count : Nat} → (scope : Telescope context count) →
    {type : Small context} → (form : Derivation context type) → (member : Section type) →
    form.ordinaryEtaShape.rank < bound → OrdinaryEtaReadback scope form member
  | 0, _, _, _, _, _, _, impossible => False.elim (Nat.not_lt_zero _ impossible)
  | fuel + 1, context, _, scope, _, form, member, within =>
    let exposed := form.rebuild (Map.identityMap context)
    have sameShape := form.rebuild_ordinaryEtaShape (Map.identityMap context)
    let localMember := CutFreeJudgement.localize exposed.comparison member
    let body := reifyHead scope exposed.tree localMember exposed.leaves
      (fun {_base} {_localCount} localScope {_selected} next actual smaller =>
        reifyBounded fuel localScope next actual (by
          change next.ordinaryEtaShape.rank < (form.rebuild (Map.identityMap context)).tree.ordinaryEtaShape.rank at smaller
          rw [sameShape] at smaller
          omega))
    let restored : OrdinaryEtaReadback scope form
        (DependentPiSigma.convert exposed.comparison.identityIso localMember) :=
      ⟨.convert form exposed.comparison.identityIso body.term, rfl,
        body.tree.trans (congrArg OrdinaryEtaShape.tree sameShape)⟩
    restored.changeSection (localize_roundtrip exposed.comparison member)

/-- Complete ordinary eta expansion at the given formation, including
products and sums exposed by reindexing. The output uses the original
section and formation, with a recursively specified introduction tree. -/
def reifyOrdinary {context : Presheaf.{0}} (scope : Telescope context count)
    {type : Small context} (form : Derivation context type) (member : Section type) :
    OrdinaryEtaReadback scope form member :=
  reifyBounded (form.ordinaryEtaShape.rank + 1) scope form member (Nat.lt_succ_self _)

theorem reifyOrdinary_reading {context : Presheaf.{0}} {scope : Telescope context count}
    {type : Small context} {member : Section type} (term : ParameterDecorated scope member) :
    (reifyOrdinary scope term.read.formation member).term.inferredMember = term.inferredMember :=
  congrArg (InferredMember.mk type member) (reifyOrdinary scope term.read.formation member).formation

/-- Reification commutes with a genuine mixed pullback on the exact
inferred reading and on the entire ordinary introduction tree. -/
theorem reifyOrdinary_pull {context new : Presheaf.{0}} {scope : Telescope context count}
    {type : Small context} (form : Derivation context type) (member : Section type)
    (target : Telescope new newCount) (change : Map new context) :
    let left := (reifyOrdinary scope form member).term.pull target change
    let right := (reifyOrdinary target (.pull form change) (member.pull change)).term
    left.inferredMember = right.inferredMember ∧ left.ruleTree = right.ruleTree := by
  let original := reifyOrdinary scope form member
  let pulled := reifyOrdinary target (.pull form change) (member.pull change)
  change (original.term.pull target change).inferredMember = pulled.term.inferredMember ∧
    (original.term.pull target change).ruleTree = pulled.term.ruleTree
  constructor
  · apply congrArg (InferredMember.mk _ (member.pull change))
    rw [pull_formation, original.formation, pulled.formation]
  · have pullTree : (original.term.pull target change).ruleTree = original.term.ruleTree := by
      rw [← read_tree, pull, NativeJudgement.eliminateDecoratedAlong_read, NativeJudgement.eliminateAlong_tree, read_tree]
    exact pullTree.trans (original.tree.trans pulled.tree.symm)

namespace OrdinaryEtaExample

open PresheafNat (terminal naturals fibrantNat discreteMotive)

private abbrev scope := Telescope.empty terminal
private def numeral : Map fibrantNat.family.total naturals :=
  ⟨fun site => site.2, fun _ _ => rfl⟩
private def indexed : Small fibrantNat.family.total :=
  (discreteMotive fun n => Fin (n + 1)).reindex numeral
private def indexedSection : Section indexed :=
  ⟨⟨fun site => ⟨site, Fin.last site.2⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
private def suppliedFunction : ParameterDecorated scope (DependentPiSigma.lambda indexedSection) :=
  .given (.pi (.given fibrantNat) (.given indexed)) _

private def freshEvaluation (n : Nat) : Nat :=
  let reified := applyToFresh (.given fibrantNat) (.given indexed) suppliedFunction
  ((reified.inferredMember.member.member.apply (d := 0) ⟨(), n⟩).2 : Fin (n + 1)).val

#guard freshEvaluation 4 == 4
#guard freshEvaluation 1 == 1

private abbrev fibreDomain := fibrantNat.reindex fibrantNat.family.projection
private abbrev fibreCodomain := indexed.reindex fibreDomain.family.projection
private def selectedFirst : Section fibrantNat :=
  ⟨⟨fun site => ⟨site, (6 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
private def innerFunction : Section (fibreDomain.pi fibreCodomain) :=
  DependentPiSigma.lambda (indexedSection.pull fibreDomain.family.projection)
private def exampleForm : Derivation terminal (fibrantNat.sigma (fibreDomain.pi fibreCodomain)) :=
  .sigma (.given fibrantNat) (.pi (.given fibreDomain) (.given fibreCodomain))
private def suppliedPair := pairTerm selectedFirst (innerFunction.pull selectedFirst.member)

/-- The selected second component begins under a dependent pull.
The executable readback still exposes the function introduction. -/
theorem dependent_pair_expands_below_its_pull :
    (reifyOrdinary scope exampleForm suppliedPair).term.ruleTree =
      .node .pair [.node .leaf [], .node .lambda [.node .leaf []]] :=
  (reifyOrdinary scope exampleForm suppliedPair).tree

#guard match (reifyOrdinary scope exampleForm suppliedPair).term.ruleTree with
  | .node .pair [.node .leaf [], .node .lambda [.node .leaf []]] => true
  | _ => false

end OrdinaryEtaExample

end ReflectedTelescope.DependentPiSigma.ParameterDecorated

end NatCubical.Glue.Sections

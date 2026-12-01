import CubicalSignatureCountableUnion
import CubicalSignatureOrderedAppend

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.CountableUnion

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open BoundSides (CubeSub)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {catalogue : Catalogue J} (written : Written catalogue)

section Definedness

variable {Y : Diagram.{m,m,m} J} (records : catalogue.UnionRows C Y)
  (full : FullTarget records (written.unionDomains.templates C))
  (typed : ∀ n, ConsequentLaws.Typed (C := C) (written.presentationAt n))

private def DefinedAtRows {i d} (eqn : Signature.Equation catalogue.signature i d) : Prop :=
  ∀ row : records.Row eqn.op,
    ∃ value, DemandTerm.Eval records (fun slot => records.input row slot) (eqn.result.lower C) value

include full typed in
/-- Each RHS is defined on every assigned row of the union, using
    the original typing derivation at the prefix where it is written. -/
theorem right_defined_at_rows {i d} (law : written.union.Law i d) :
    DefinedAtRows records (written.union.equation law) :=
  OrderedUnion.right_defined_at_rows written records full typed law

include full typed in
/-- The canonical semantic theory observes the original laws. Prefix
    definedness supplies exactly the missing RHS evaluation at each row. -/
theorem rows_of_where_defined
    (model : ((written.union.lower C).compile (written.unionDomains.templates C)).WhereDefined records) :
    written.union.RowsCompute records :=
  OrderedUnion.rows_of_where_defined written records full typed model

include full typed in
theorem rows_compute_iff :
    written.union.RowsCompute records ↔
      ((written.union.lower C).compile (written.unionDomains.templates C)).withDefinedPremises.Models records :=
  OrderedUnion.rows_compute_iff written records full typed

end Definedness

section Seed

variable {X Y : Diagram.{m,m,m} J} (original : catalogue.AtRows C 0 X)

/-- One-shot initialization keeps all assigned rows of the original
    prefix, with empty row types for every later birth. -/
def seedRows (original : catalogue.AtRows C 0 X) : catalogue.UnionRows C X:=
  OrderedUnion.seedRows original

theorem seed_empty_later (op : catalogue.signature.Operation) (later : 0 < catalogue.birth op) :
    (seedRows original).Row op = PEmpty :=
  OrderedUnion.seed_empty_later original op (Nat.not_le_of_gt later)

theorem restrict_seedRows : Catalogue.restrict 0 (seedRows original) = original :=
  OrderedUnion.restrict_seedRows original

def seedRowsMap {records : catalogue.UnionRows C Y} {f : DiagramMap X Y}
    (old : DemandInterpretation.Map original (Catalogue.restrict 0 records) f) :
    DemandInterpretation.Map (seedRows original) records f:=
  OrderedUnion.seedRowsMap original old

end Seed

section Relative

variable {X Y : Diagram.{m,m,m} J} (original : catalogue.AtRows C 0 X)

def seed : State (catalogue.signature.profile C):=
  OrderedUnion.seed written original

noncomputable abbrev Free :=
  OrderedUnion.Free written original
noncomputable abbrev rows :=
  OrderedUnion.rows written original
noncomputable def unit : DiagramMap X (Free written original) :=
  OrderedUnion.unit written original

noncomputable def unitRows : DemandInterpretation.Map original (Catalogue.restrict 0 (rows written original)) (unit written original) :=
  OrderedUnion.unitRows written original

theorem full : FullTarget (rows written original) (written.unionDomains.templates C) :=
  OrderedUnion.full written original

variable (typed : ∀ n, ConsequentLaws.Typed (C := C) (written.presentationAt n))

include typed in
theorem computes : written.union.RowsCompute (rows written original) :=
  OrderedUnion.computes written original typed

include typed in
/-- Completing the original rows in the union yields full models at
    every exact prefix, on the common completed carrier. -/
theorem full_at_every_prefix (n : Nat) :
    FullTarget (Catalogue.restrict n (rows written original)) ((written.prefixDomains n).templates C) ∧
      (written.presentationAt n).RowsCompute (Catalogue.restrict n (rows written original)) :=
  OrderedUnion.full_at_every_prefix written original typed n

include typed in
theorem initial (target : catalogue.UnionRows C Y)
    (targetFull : FullTarget target (written.unionDomains.templates C)) (targetLaws : written.union.RowsCompute target)
    (base : DiagramMap X Y) (legacy : DemandInterpretation.Map original (Catalogue.restrict 0 target) base) :
    ∃ lift : DiagramMap (Free written original) Y,
      Nonempty (DemandInterpretation.Map (rows written original) target lift) ∧
      composeMap (unit written original) lift = base ∧
      ∀ other, DemandInterpretation.Map (rows written original) target other →
        composeMap (unit written original) other = base → other = lift :=
  OrderedUnion.initial written original typed target targetFull targetLaws base legacy

include typed in
/-- The relative model of the countable union is initial for all
    compatible full prefix models on any common target diagram. Strict
    preservation is equivalent to preservation at every actual prefix. -/
theorem initial_over_prefixes (target : CoherentRows catalogue C Y)
    (complete : ∀ n, FullTarget (target.atPrefix n) ((written.prefixDomains n).templates C) ∧
      (written.presentationAt n).RowsCompute (target.atPrefix n))
    (base : DiagramMap X Y) (legacy : DemandInterpretation.Map original (target.atPrefix 0) base) :
    ∃ lift : DiagramMap (Free written original) Y,
      (∀ n, Nonempty (DemandInterpretation.Map (Catalogue.restrict n (rows written original)) (target.atPrefix n) lift)) ∧
      composeMap (unit written original) lift = base ∧
      ∀ other, (∀ n, Nonempty (DemandInterpretation.Map (Catalogue.restrict n (rows written original)) (target.atPrefix n) other)) →
        composeMap (unit written original) other = base → other = lift :=
  OrderedUnion.initial_over_prefixes written original typed target complete base legacy

end Relative

namespace PrefixFree

open PresentationEquivalence

variable {X Y : Diagram.{m,m,m} J} (original : catalogue.AtRows C 0 X)
  (typed : ∀ n, ConsequentLaws.Typed (C := C) (written.presentationAt n))

noncomputable abbrev freeAt (n : Nat) :=
  OrderedUnion.PrefixFree.freeAt written original n
noncomputable abbrev rowsAt (n : Nat) :=
  OrderedUnion.PrefixFree.rowsAt written original n
noncomputable abbrev unitAt (n : Nat) :=
  OrderedUnion.PrefixFree.unitAt written original n

abbrev Factor (n : Nat) (target : catalogue.AtRows C n Y) (base : DiagramMap X Y) :=
  OrderedUnion.PrefixFree.Factor written original n target base

namespace Factor
export OrderedUnion.PrefixFree.Factor (mk)

variable {n : Nat} {target : catalogue.AtRows C n Y} {base : DiagramMap X Y}
  (comparison : Factor written original n target base)

abbrev map := OrderedUnion.PrefixFree.Factor.map comparison
abbrev strict := OrderedUnion.PrefixFree.Factor.strict comparison
abbrev agrees := OrderedUnion.PrefixFree.Factor.agrees comparison
end Factor

variable {n : Nat} (target : catalogue.AtRows C n Y)
  (targetFull : FullTarget target ((written.prefixDomains n).templates C))
  (targetLaws : (written.presentationAt n).RowsCompute target)
  (base : DiagramMap X Y) (given : DemandInterpretation.Map (Catalogue.restrict n (seedRows original)) target base)

noncomputable def factor : Factor written original n target base :=
  OrderedUnion.PrefixFree.factor written original typed target targetFull targetLaws base given

theorem factor_unique (other : Factor written original n target base) :
    other.map = (factor written original typed target targetFull targetLaws base given).map :=
  OrderedUnion.PrefixFree.factor_unique written original typed target targetFull targetLaws base given other

variable {written original}

/-- Between canonical completions of two prefixes, restrict the later
    model along the actual constructor inclusion. -/
noncomputable def transition {k : Nat} (le : n ≤ k) :
    Factor written original n (Catalogue.restrictAlong le (rowsAt written original k)) (unitAt written original k) :=
  OrderedUnion.PrefixFree.transition (written := written) (original := original) typed le

/-- Each independently canonical prefix model maps strictly into the
    corresponding restriction of the canonical union model. -/
noncomputable def comparison (n : Nat) :
    Factor written original n (Catalogue.restrict n (rows written original)) (unit written original) :=
  OrderedUnion.PrefixFree.comparison (written := written) (original := original) typed n

theorem transition_compose {k l : Nat} (first : n ≤ k) (next : k ≤ l) :
    composeMap (transition (written := written) (original := original) typed first).map
      (transition (written := written) (original := original) typed next).map =
      (transition (written := written) (original := original) typed (Nat.le_trans first next)).map :=
  OrderedUnion.PrefixFree.transition_compose (written := written) (original := original) typed first next

theorem comparison_commutes {k : Nat} (le : n ≤ k) :
    composeMap (transition (written := written) (original := original) typed le).map
      (comparison (written := written) (original := original) typed k).map =
      (comparison (written := written) (original := original) typed n).map :=
  OrderedUnion.PrefixFree.comparison_commutes (written := written) (original := original) typed le

end PrefixFree

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.CountableUnion

import CubicalSignatureOrderedUnion

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.CountableUnion

universe m

/-- Natural-number specialization of the ordered signature catalogue. -/
abbrev Catalogue (J : SortCategory.{m,m}) := OrderedUnion.Catalogue Nat J

namespace Catalogue

export OrderedUnion.Catalogue (mk)

variable {J : SortCategory.{m,m}} (catalogue : Catalogue J)

abbrev Root := OrderedUnion.Catalogue.Root catalogue
abbrev declare := OrderedUnion.Catalogue.declare catalogue

abbrev signature := OrderedUnion.Catalogue.signature catalogue
abbrev Visible (n : Nat) := OrderedUnion.Catalogue.Visible catalogue n
abbrev signatureAt (n : Nat) := OrderedUnion.Catalogue.signatureAt catalogue n
abbrev includeRoot {n k : Nat} (le : n ≤ k) := OrderedUnion.Catalogue.includeRoot catalogue le
abbrev includeOperation {n k : Nat} (le : n ≤ k) := OrderedUnion.Catalogue.includeOperation catalogue le
abbrev intoUnion {n : Nat} := OrderedUnion.Catalogue.intoUnion catalogue (n := n)
abbrev birth := OrderedUnion.Catalogue.birth catalogue
abbrev atBirth := OrderedUnion.Catalogue.atBirth catalogue

abbrev forget_birth (op : catalogue.signature.Operation) := OrderedUnion.Catalogue.forget_birth catalogue op
abbrev include_birth {n : Nat} (op : (catalogue.signatureAt n).Operation) := OrderedUnion.Catalogue.include_birth catalogue op

variable {S : DirectedStages.{m}} (C : DiagramChain.{m,m,m,m} S J)

abbrev UnionRows (X : Diagram.{m,m,m} J) := OrderedUnion.Catalogue.UnionRows catalogue C X
abbrev AtRows (n : Nat) (X : Diagram.{m,m,m} J) := OrderedUnion.Catalogue.AtRows catalogue C n X

export OrderedUnion.Catalogue (restrict restrictAlong restrict_coherent restrict_trans restrictMap restrictMapAlong)

end Catalogue

export OrderedUnion (Rules)
namespace Rules
export OrderedUnion.Rules (mk IndexLaw index Cell cell dimension path)
end Rules

abbrev Written {J : SortCategory.{m,m}} (catalogue : Catalogue J) := OrderedUnion.Written catalogue

namespace Written

open Signature LedgerIteration
export OrderedUnion.Written (mk liftPath liftPathTo)

variable {J : SortCategory.{m,m}} {catalogue : Catalogue J} (written : Written catalogue)

abbrev domains := OrderedUnion.Written.domains written
abbrev introduced := OrderedUnion.Written.introduced written
abbrev unionDomains := OrderedUnion.Written.unionDomains written
abbrev prefixDomains (n : Nat) := OrderedUnion.Written.prefixDomains written n
abbrev union := OrderedUnion.Written.union written
abbrev presentationAt (n : Nat) := OrderedUnion.Written.presentationAt written n

abbrev domains_exact (n : Nat) (op : (catalogue.signatureAt n).Operation) :=
  OrderedUnion.Written.domains_exact written n op
abbrev domains_along {n k : Nat} (le : n ≤ k) (op : (catalogue.signatureAt n).Operation) :=
  OrderedUnion.Written.domains_along written le op
abbrev law_in_union (n : Nat) {i d} (law : (written.presentationAt n).Law i d) :=
  OrderedUnion.Written.law_in_union written n law
abbrev law_from_prefix {i d} (law : written.union.Law i d) :=
  OrderedUnion.Written.law_from_prefix written law
abbrev law_in_later_prefix {n k : Nat} (le : n ≤ k) {i d} (law : (written.presentationAt n).Law i d) :=
  OrderedUnion.Written.law_in_later_prefix written le law

variable {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J} {X : Diagram.{m,m,m} J}
  (model : catalogue.UnionRows C X)

abbrev full_at (full : FullTarget model (written.unionDomains.templates C)) (n : Nat) :=
  OrderedUnion.Written.full_at written model full n
abbrev full_along {n k : Nat} (le : n ≤ k) (target : catalogue.AtRows C k X)
    (full : FullTarget target ((written.prefixDomains k).templates C)) :=
  OrderedUnion.Written.full_along written le target full
abbrev rows_along {n k : Nat} (le : n ≤ k) (target : catalogue.AtRows C k X)
    (computes : (written.presentationAt k).RowsCompute target) :
    (written.presentationAt n).RowsCompute (Catalogue.restrictAlong le target) :=
  OrderedUnion.Written.rows_along written le target computes
abbrev full_of_all (every : ∀ n, FullTarget (Catalogue.restrict n model) ((written.prefixDomains n).templates C)) :=
  OrderedUnion.Written.full_of_all written model every
abbrev rows_compute_iff := OrderedUnion.Written.rows_compute_iff written model
abbrev models_iff := OrderedUnion.Written.models_iff written model

end Written

abbrev CoherentRows {J : SortCategory.{m,m}} (catalogue : Catalogue J)
    {S : DirectedStages.{m}} (C : DiagramChain.{m,m,m,m} S J) (X : Diagram.{m,m,m} J) :=
  OrderedUnion.CoherentRows catalogue C X

namespace CoherentRows

export OrderedUnion.CoherentRows (mk ofUnion AtHead rowData data_ext glue_ofUnion)

variable {J : SortCategory.{m,m}} {catalogue : Catalogue J} {S : DirectedStages.{m}}
  {C : DiagramChain.{m,m,m,m} S J} {X Y : Diagram.{m,m,m} J} (family : CoherentRows catalogue C X)

abbrev atPrefix (n : Nat) := OrderedUnion.CoherentRows.atPrefix family n
abbrev coherent {n k : Nat} (le : n ≤ k) := OrderedUnion.CoherentRows.coherent family le
abbrev glue := OrderedUnion.CoherentRows.glue family
abbrev restrict_glue (n : Nat) := OrderedUnion.CoherentRows.restrict_glue family n
abbrev glueMap {other : CoherentRows catalogue C Y} {map : DiagramMap X Y}
    (carries : ∀ n, DemandInterpretation.Map (family.atPrefix n) (other.atPrefix n) map) :=
  OrderedUnion.CoherentRows.glueMap family (other := other) carries
abbrev maps_iff {other : CoherentRows catalogue C Y} (map : DiagramMap X Y) :=
  OrderedUnion.CoherentRows.maps_iff family (other := other) map

namespace AtHead
export OrderedUnion.CoherentRows.AtHead (mk Row input output)
end AtHead
end CoherentRows

abbrev Written.glue_models_iff {J : SortCategory.{m,m}} {catalogue : Catalogue J}
    (written : Written catalogue) {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
    {X : Diagram.{m,m,m} J} (family : CoherentRows catalogue C X) :=
  OrderedUnion.Written.glue_models_iff written family

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.CountableUnion

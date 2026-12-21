import CubicalSignatureNativeCheckedTorusSingleBranchMatching
import CubicalSignatureAdaptiveRoofNerves

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusOrdinalMatching

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDiagramMatching (Shape)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open SignatureNativeCheckedTorusSingleBranchMatching (Through OutgoingInitial NoOutgoing)

universe u

noncomputable section

/-- Raise the usual finite ordinal to the universe of the native diagram. -/
abbrev ordinal (n : Nat) : SortCategory.{u+1,u+1} where
  Obj := ULift.{u+1,0} (Nerve.ordinal n).Obj
  Hom i j := ULift.{u+1,0} ((Nerve.ordinal n).Hom i.down j.down)
  id i := ⟨(Nerve.ordinal n).id i.down⟩
  thenDo f g := ⟨(Nerve.ordinal n).thenDo f.down g.down⟩
  id_then _ := Subsingleton.elim _ _
  then_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _

/-- The proper transitions of the finite ordinal lower remaining rank. -/
def ranked (n : Nat) : Shape (ordinal.{u} n) where
  Node := (ordinal.{u} n).Obj
  sort := id
  rank i := n - i.down.val
  Edge i j := ULift.{u+1,0} (PLift (i.down.val < j.down.val))
  arrow f := ⟨⟨Nat.le_of_lt f.down.down⟩⟩
  compose first next := ⟨⟨Nat.lt_trans first.down.down next.down.down⟩⟩
  arrow_compose _ _ := Subsingleton.elim _ _
  descends {i j} edge := by
    have grows := edge.down.down
    have last := j.down.isLt
    omega

theorem rank_bound (n : Nat) (i : (ranked.{u} n).Node) : (ranked.{u} n).rank i < n+1 :=
  Nat.lt_succ_of_le (Nat.sub_le n i.down.val)

variable (n : Nat) (i : (ranked.{u} n).Node)

/-- The unique immediate branch of a nonterminal vertex. -/
def successor (before : i.down.val < n) : (ranked.{u} n).Node :=
  ⟨⟨i.down.val + 1, Nat.succ_lt_succ before⟩⟩

def successorEdge (before : i.down.val < n) : (ranked.{u} n).Edge i (successor n i before) :=
  ⟨⟨Nat.lt_succ_self i.down.val⟩⟩

private theorem edge_eq {i j : (ranked.{u} n).Node} (first next : (ranked.{u} n).Edge i j) : first = next := by
  change ULift.{u+1,0} (PLift (i.down.val < j.down.val)) at first next
  exact Subsingleton.elim first next

private def factor (before : i.down.val < n) {j : (ranked.{u} n).Node} (edge : (ranked.{u} n).Edge i j) :
    Through (ranked.{u} n) (successorEdge n i before) edge := by
  by_cases same : successor n i before = j
  · subst j
    have eq : successorEdge n i before = edge := edge_eq n _ _
    exact eq ▸ Through.head
  · have grows := edge.down.down
    have different : i.down.val + 1 ≠ j.down.val := fun eq => same (congrArg ULift.up (Fin.ext eq))
    have proper : i.down.val + 1 < j.down.val := by omega
    let next : (ranked.{u} n).Edge (successor n i before) j := ⟨⟨proper⟩⟩
    have eq : (ranked.{u} n).compose (successorEdge n i before) next = edge := edge_eq n _ _
    exact eq ▸ Through.tail next

/-- Every proper branch factors coherently through the successor. -/
def initial (before : i.down.val < n) : OutgoingInitial (ranked.{u} n) i where
  next := successor n i before
  edge := successorEdge n i before
  factor := factor n i before
  identity := Subsingleton.elim _ _
  composition _ _ := Subsingleton.elim _ _

theorem empty (last : ¬ i.down.val < n) : NoOutgoing (ranked.{u} n) i := by
  intro j edge
  have grows := edge.down.down
  have limit := j.down.isLt
  omega

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusOrdinalMatching

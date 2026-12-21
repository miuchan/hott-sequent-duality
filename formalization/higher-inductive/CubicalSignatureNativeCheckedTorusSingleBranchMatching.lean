import CubicalSignatureNativeCheckedTorusRelativeRankSelection
import CubicalSignatureNativeCheckedTorusJointMarked

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusSingleBranchMatching

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open PrincipalMatching (SortCategory)
open SignatureNativeCheckedTorusFifthStrict (Diagram)
open SignatureNativeCheckedTorusHornReplacement (Q)
open SignatureNativeCheckedTorusRelativeRankSelection (displays joint)
open SignatureNativeJointMappingPathFactorization (matchLeft)
open SignatureNativeTorusCheckedFillers (ambient)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)
open BrownDiagramMatching (Shape matching)
open BrownDenominators (UniformFillers)

universe u

noncomputable section

section Factors

variable {J : SortCategory.{u+1,u+1}} (shape : Shape J) {i next : shape.Node} (initial : shape.Edge i next)

/-- A path factors through the designated branch either at its own
    target or by one further proper arrow. -/
inductive Through : {j : shape.Node} → shape.Edge i j → Type (u+1)
  | head : Through initial
  | tail {j : shape.Node} (further : shape.Edge next j) : Through (shape.compose initial further)

def Through.arrow {j : shape.Node} {edge : shape.Edge i j} :
    Through shape initial edge → J.Hom (shape.sort next) (shape.sort j)
  | .head => J.id _
  | .tail further => shape.arrow further

theorem Through.factorization {j : shape.Node} {edge : shape.Edge i j} (through : Through shape initial edge) :
    shape.arrow edge = J.thenDo (shape.arrow initial) (through.arrow shape initial) := by
  cases through with
  | head => exact (J.then_id _).symm
  | tail further => exact shape.arrow_compose initial further

end Factors

variable {J : SortCategory.{u+1,u+1}} (shape : Shape J) (i : shape.Node)

/-- The actual proper outgoing diagram has a designated initial branch.
    Its factor maps retain the triangle for every further arrow. -/
structure OutgoingInitial where
  next : shape.Node
  edge : shape.Edge i next
  factor : ∀ {j}, (arrow : shape.Edge i j) → Through shape edge arrow
  identity : (factor edge).arrow shape edge = J.id (shape.sort next)
  composition : ∀ {j k} (before : shape.Edge i j) (after : shape.Edge j k),
    J.thenDo ((factor before).arrow shape edge) (shape.arrow after) = (factor (shape.compose before after)).arrow shape edge

abbrev NoOutgoing := ∀ {j}, shape.Edge i j → False

variable (D : Diagram.{u,u+1,u+1} J)

private abbrev checked (j : shape.Node) := D.object (shape.sort j)
private abbrev space (j : shape.Node) := Q (checked shape D j)
private abbrev projection (j : shape.Node) := (checked shape D j).projection
private abbrev changes {j : shape.Node} (edge : shape.Edge i j) := D.base (shape.arrow edge)
private abbrev jointTarget := SignatureNativeCheckedTorusRelativeMatching.Relative shape (displays D) i
  (checked shape D i) (space shape D) (projection shape D) (@changes J shape i D)

variable (initial : OutgoingInitial shape i)

private def assembled : Map (checked shape D initial.next).E (matching shape (displays D) i) where
  apply point := ⟨fun edge => ((D.family ((initial.factor edge).arrow shape initial.edge)).value).apply point,
    fun edge further =>
      ((displays D).compose ((initial.factor edge).arrow shape initial.edge) (shape.arrow further) point).trans
        (congrArg (fun arrow => ((D.family arrow).value).apply point) (initial.composition edge further))⟩
  natural point sub := Subtype.ext (funext fun _ => funext fun edge =>
    ((D.family ((initial.factor edge).arrow shape initial.edge)).value).natural point sub)

private theorem assemble_head {d : Nat} (point : (checked shape D initial.next).E.At d) :
    ((assembled shape i D initial).apply point).val initial.edge = point :=
  (congrArg (fun arrow => (D.family arrow).value.apply point) initial.identity).trans ((displays D).identity point)

private theorem factor_reads {next j : shape.Node} (first : shape.Edge i next) {edge : shape.Edge i j}
    (through : Through shape first edge) {d : Nat} (value : (matching shape (displays D) i).At d) :
    (D.family (through.arrow shape first)).value.apply (value.val first) = value.val edge := by
  cases through with
  | head => exact (displays D).identity _
  | tail further => exact value.property first further

private abbrev unary := (changes shape i D initial.edge).pullback (projection shape D initial.next)

private theorem indexed {d : Nat} (p : (unary shape i D initial).At d) {j : shape.Node} (edge : shape.Edge i j) :
    (changes shape i D edge).apply p.val.2 =
      (projection shape D j).apply (((assembled shape i D initial).apply p.val.1).val edge) :=
  (((D.family ((initial.factor edge).arrow shape initial.edge)).over p.val.1).trans
    ((congrArg (D.base ((initial.factor edge).arrow shape initial.edge)).apply p.property.symm).trans
      (congrArg (fun map => map.apply p.val.2)
        (((congrArg (fun arrow => D.base arrow) ((initial.factor edge).factorization shape initial.edge)).trans
          (D.base_comp (shape.arrow initial.edge) ((initial.factor edge).arrow shape initial.edge))).symm)))).symm

/-- Full relative matching at this node is exactly the relative test
    of the designated branch, including the original source arity. -/
def singleBranchIso : Iso (jointTarget shape i D) (unary shape i D initial) where
  forward := ⟨fun p => ⟨(p.val.1.val initial.edge, p.val.2), congrFun p.property ⟨initial.next, initial.edge⟩⟩,
    fun _ _ => Subtype.ext rfl⟩
  backward := ⟨fun p => ⟨((assembled shape i D initial).apply p.val.1, p.val.2),
      funext fun slot => indexed shape i D initial p slot.2⟩,
    fun p sub => Subtype.ext (Prod.ext ((assembled shape i D initial).natural p.val.1 sub) rfl)⟩
  backward_forward p := Subtype.ext (Prod.ext (Subtype.ext (funext fun _ => funext fun edge =>
    factor_reads shape i D initial.edge (initial.factor edge) p.val.1)) rfl)
  forward_backward p := Subtype.ext (Prod.ext (assemble_head shape i D initial p.val.1) rfl)

theorem joint_reads : (joint D shape i).thenMap (singleBranchIso shape i D initial).forward =
    matchLeft (D.family (shape.arrow initial.edge)) := rfl

variable (empty : NoOutgoing shape i)

private def emptyMatching {d : Nat} : (matching shape (displays D) i).At d :=
  ⟨fun edge => False.elim (empty edge), fun edge _ => False.elim (empty edge)⟩

/-- At a leaf the relative matching datum is just the original arity. -/
def leafIso : Iso (jointTarget shape i D) (space shape D i) where
  forward := SignatureNativeCheckedTorusRelativeMatching.parameter shape (displays D) i
    (checked shape D i) (space shape D) (projection shape D) (@changes J shape i D)
  backward := ⟨fun p => ⟨(emptyMatching shape i D (@empty), p), funext fun slot => False.elim (empty slot.2)⟩,
    fun _ _ => Subtype.ext (Prod.ext (Subtype.ext (funext fun _ => funext fun edge => False.elim (empty edge))) rfl)⟩
  backward_forward _ := Subtype.ext (Prod.ext (Subtype.ext (funext fun _ => funext fun edge => False.elim (empty edge))) rfl)
  forward_backward _ := rfl

theorem leaf_reads : (joint D shape i).thenMap (leafIso shape i D (@empty)).forward = (checked shape D i).projection := rfl

private def isoUniform {A B : Context.{u}} (iso : Iso A B) :
    UniformFillers (over := iso.forward) Cofibrations.original :=
  UniformFillers.retract (larger := Map.identityMap B) {
    intoDomain := iso.forward
    backDomain := iso.backward
    intoBase := Map.identityMap B
    backBase := Map.identityMap B
    intoSquare _ := rfl
    backSquare := iso.forward_backward
    domainCancel := iso.backward_forward
    baseCancel _ := rfl }
    (UniformFillers.identity B Cofibrations.original)

private def beforeIso {E A B : Context.{u}} (over : Map E A) (iso : Iso A B)
    (kan : Kan Cofibrations.original (over.thenMap iso.forward)) : Kan Cofibrations.original over :=
  let cancel : (over.thenMap iso.forward).thenMap iso.backward = over :=
    Map.equal_of_apply_eq fun p => iso.backward_forward (over.apply p)
  cancel ▸ DependentSum.composedKan (isoUniform iso.symm).kan kan

/-- Chosen matching lifts at the designated branch give chosen lifts
    for the entire relative matching map. -/
def singleBranchKan (kan : Kan Cofibrations.original (matchLeft (D.family (shape.arrow initial.edge)))) :
    Kan Cofibrations.original (joint D shape i) :=
  beforeIso (joint D shape i) (singleBranchIso shape i D initial) ((joint_reads shape i D initial).symm ▸ kan)

/-- The actual ambient checker Kan operation supplies matching at a leaf. -/
def leafKan : Kan Cofibrations.original (joint D shape i) :=
  beforeIso (joint D shape i) (leafIso shape i D (@empty)) ((leaf_reads shape i D (@empty)).symm ▸ ambient (checked shape D i).reader)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusSingleBranchMatching

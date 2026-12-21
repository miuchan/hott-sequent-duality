import CubicalSignatureNativeGuardedChoiceNerve
import CubicalSignatureNativeGuardedRoofChoiceChains
import CubicalSignatureNativeGuardedRefinementMatching

namespace NatCubical.Glue.Sections.SignatureNativeGuardedChoiceSimplexFibres

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixGuardedEndpoints (Rule Model EarlierRoof Choices)
open SignatureNativeGuardedRefinementChoices (inputMap earlier later Compatible ofCompatible read_ofCompatible reads_refinement)
open SignatureNativeGuardedChoiceNerve (Object Refinement category forget nerve)
open SignatureNativeGuardedRoofChoiceChains (Chain Family head RelativeFills projection)
open SignatureAlgebraMapCubes (time)
open SignatureNativeGuardedCellCorners (onePoint)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.ExternalBranchTransport (ChoiceIso)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open BrownDenominators (ContractedFibres UniformFillers)
open RoofLocalization (Functor)
open RoofNerves
open CubicalMaps (Iso)

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {D : Shape old.paths} {entry : Endpoint D} {motion : Motions entry}
  {rule : Rule entry motion} {source target : Model rule}

private abbrev Earlier (source target : Model rule) := Cocycle.category (D := old.models) old.Marked source.old target.old

/-- A lift of one old ordinal diagram is determined by its actual
    field cubes at the vertices. Compatibility names every old arrow. -/
structure Assignment {length : Nat} (old : Nerve.Simplex (Earlier source target) length) (rank : Nat) where
  value : ∀ i, (Choices source target (old.obj i)).At rank
  compatible : ∀ {i j} (e : (Nerve.ordinal length).Hom i j),
    (value i).val.2.thenMap (entry.change (old.map e).value).value = (inputMap (old.map e) rank).thenMap (value j).val.2

namespace Assignment

variable {length rank : Nat} {simplex : Nerve.Simplex (Earlier source target) length}

theorem ext {one next : Assignment simplex rank} (same : one.value = next.value) : one = next := by
  cases one
  cases next
  cases same
  rfl

def lift (chosen : Assignment simplex rank) : Nerve.Simplex (category source target rank) length where
  obj i := ⟨simplex.obj i, chosen.value i⟩
  map e := ⟨simplex.map e, chosen.compatible e⟩
  map_id i := Refinement.ext (congrArg Cocycle.Refinement.value (simplex.map_id i))
  map_comp a b := Refinement.ext (congrArg Cocycle.Refinement.value (simplex.map_comp a b))

theorem reads (chosen : Assignment simplex rank) : Nerve.map (forget (source := source) (target := target) rank) chosen.lift = simplex :=
  Functor.ext_pointwise (fun _ => rfl) (fun _ => HEq.rfl)

private def onImage (actual : Nerve.Simplex (category source target rank) length) :
    Assignment (Nerve.map (forget (source := source) (target := target) rank) actual) rank where
  value i := (actual.obj i).2
  compatible e := (actual.map e).preserves

abbrev Fibre (simplex : Nerve.Simplex (Earlier source target) length) (rank : Nat) :=
  {actual : Nerve.Simplex (category source target rank) length //
    Nerve.map (forget (source := source) (target := target) rank) actual = simplex}

def fromFibre (actual : Fibre simplex rank) : Assignment simplex rank :=
  actual.property ▸ onImage actual.val

def toFibre (chosen : Assignment simplex rank) : Fibre simplex rank :=
  ⟨chosen.lift, chosen.reads⟩

theorem toFibre_fromFibre (lifted : Fibre simplex rank) : toFibre (fromFibre lifted) = lifted := by
  rcases lifted with ⟨actual, same⟩
  cases same
  apply Subtype.ext
  apply Functor.ext_pointwise (fun _ => rfl)
  intro a b e
  exact heq_of_eq (Refinement.ext rfl)

theorem fromFibre_toFibre (chosen : Assignment simplex rank) : fromFibre (toFibre chosen) = chosen := by
  have actual : Nerve.map (forget (source := source) (target := target) rank) chosen.lift = simplex := chosen.reads
  have strict : Nerve.map (forget (source := source) (target := target) rank) chosen.lift = simplex := by
    cases simplex
    rfl
  apply Assignment.ext
  have checks : chosen.reads = strict := Subsingleton.elim _ _
  change (chosen.reads ▸ onImage chosen.lift : Assignment simplex rank).value = chosen.value
  rw [checks]
  cases simplex
  rfl

def fibreEquiv : ChoiceIso (Assignment simplex rank) (Fibre simplex rank) :=
  ⟨toFibre, fromFibre, fromFibre_toFibre, toFibre_fromFibre⟩

def restrict {nextRank : Nat} (chosen : Assignment simplex rank) (sub : CubeSub rank nextRank) :
    Assignment simplex nextRank where
  value i := (Choices source target (simplex.obj i)).restrict (chosen.value i) sub
  compatible {i _j} e := congrArg (time (rule.input.space (simplex.obj i).apex) sub).thenMap (chosen.compatible e)

def restrictLift {nextRank : Nat} (lifted : Fibre simplex rank) (sub : CubeSub rank nextRank) :
    Fibre simplex nextRank :=
  ⟨(nerve source target length).restrict lifted.val sub, lifted.property⟩

theorem fromFibre_restrict {nextRank : Nat} (lifted : Fibre simplex rank) (sub : CubeSub rank nextRank) :
    fromFibre (restrictLift lifted sub) = (fromFibre lifted).restrict sub := by
  rcases lifted with ⟨actual, projected⟩
  cases projected
  rfl

/-- The actual fibres of the ranked nerve projection inherit exterior
    restrictions from the original complete field cubes. -/
def fibreSpace (simplex : Nerve.Simplex (Earlier source target) length) : Context.{u} where
  At rank := Fibre simplex rank
  restrict lifted sub := restrictLift lifted sub
  identity lifted := Subtype.ext ((nerve source target length).identity lifted.val)
  compose lifted first next := Subtype.ext ((nerve source target length).compose lifted.val first next)
  congruent := by
    intro r s lifted f g same
    exact Subtype.ext ((nerve source target length).congruent lifted.val same)

end Assignment

section Ordinal

private def shift (length : Nat) : Nerve.OrdinalMap length (length+1) where
  value := Fin.succ
  mono {_ _} h := Nat.succ_le_succ h

private abbrev tail {length : Nat} (simplex : Nerve.Simplex (Earlier source target) (length+1)) :=
  Nerve.restrict simplex (shift length)

private def edge {length : Nat} (simplex : Nerve.Simplex (Earlier source target) (length+1)) :
    Cocycle.Refinement old.Marked (simplex.obj 0) ((tail simplex).obj 0) :=
  simplex.map ⟨Nat.zero_le _⟩

def chain {length : Nat} (simplex : Nerve.Simplex (Earlier source target) length) : Chain (simplex.obj 0) :=
  match length with
  | 0 => .single _
  | _+1 => .prepend (edge simplex) (chain (tail simplex))

private def tailAssignment {length rank : Nat} {simplex : Nerve.Simplex (Earlier source target) (length+1)}
    (assigned : Assignment simplex rank) : Assignment (tail simplex) rank where
  value i := assigned.value i.succ
  compatible e := assigned.compatible ((shift length).functor.map e)

/-- All vertices and proper refinements of a lift can be stored as the
    literal finite chain of adjacent compatible field choices. The first
    field reads back exactly, preserving the original roof indexing. -/
def assignmentToChain {length rank : Nat} {simplex : Nerve.Simplex (Earlier source target) length}
    (assigned : Assignment simplex rank) : {data : (Family (chain simplex)).At rank //
      (head (chain simplex)).apply data = assigned.value 0} :=
  match length with
  | 0 => ⟨assigned.value 0, rfl⟩
  | n+1 => by
    let rest := assignmentToChain (tailAssignment assigned)
    let chose := ofCompatible (edge simplex) (⟨(assigned.value 0, (tailAssignment assigned).value 0), assigned.compatible ⟨Nat.zero_le _⟩⟩ : Compatible (edge simplex) rank)
    refine ⟨⟨(rest.val, chose), rest.property.symm⟩, ?_⟩
    exact congrArg (fun chosen => chosen.val.1) (read_ofCompatible (step := edge simplex)
      (⟨(assigned.value 0, (tailAssignment assigned).value 0), assigned.compatible ⟨Nat.zero_le _⟩⟩ : Compatible (edge simplex) rank))

private theorem id_compatible {length rank : Nat} (simplex : Nerve.Simplex (Earlier source target) length) (i : Fin (length+1))
    (chosen : (Choices source target (simplex.obj i)).At rank) (e : (Nerve.ordinal length).Hom i i) :
    chosen.val.2.thenMap (entry.change (simplex.map e).value).value = (inputMap (simplex.map e) rank).thenMap chosen.val.2 := by
  have equal : simplex.map e = (Earlier source target).id (simplex.obj i) :=
    (congrArg simplex.map (Subsingleton.elim e ((Nerve.ordinal length).id i))).trans (simplex.map_id i)
  rw [equal]
  exact (Refinement.id ⟨simplex.obj i, chosen⟩).preserves

private theorem fin_one (i : Fin 1) : i = 0 := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.zero_le _))

/-- Adjacent refinements determine the full labelled ordinal diagram.
    The zero-to-later composites retain the literal earlier arrows. -/
def assignmentFromChain {length rank : Nat} {simplex : Nerve.Simplex (Earlier source target) length}
    (data : (Family (chain simplex)).At rank) : {assigned : Assignment simplex rank //
      assigned.value 0 = (head (chain simplex)).apply data} :=
  match length with
  | 0 => by
    let vals (i : Fin 1) : (Choices source target (simplex.obj i)).At rank :=
      (congrArg (fun j => (Choices source target (simplex.obj j)).At rank) (fin_one i).symm) ▸ data
    refine ⟨⟨vals, ?_⟩, rfl⟩
    intro i j e
    have zero₁ := fin_one i
    have zero₂ := fin_one j
    subst i
    subst j
    exact id_compatible simplex 0 data e
  | n+1 => by
    let rest := assignmentFromChain (simplex := tail simplex) data.val.1
    let step := edge simplex
    let first := (earlier step).apply data.val.2
    let values (position : Fin (n+2)) : (Choices source target (simplex.obj position)).At rank :=
      Fin.cases (motive := fun i => (Choices source target (simplex.obj i)).At rank) first rest.val.value position
    refine ⟨⟨values, ?_⟩, rfl⟩
    intro i j e
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact id_compatible simplex _ first e
      | succ j =>
        let laterEdge : (Nerve.ordinal n).Hom 0 j := ⟨Nat.zero_le _⟩
        let ofHead : (Nerve.ordinal (n+1)).Hom 0 (Fin.succ 0) := ⟨Nat.zero_le _⟩
        let afterHead := (shift n).functor.map laterEdge
        have same : simplex.map e = (Earlier source target).thenDo step ((tail simplex).map laterEdge) :=
          (congrArg simplex.map (Subsingleton.elim e ((Nerve.ordinal (n+1)).thenDo ofHead afterHead))).trans
            (simplex.map_comp ofHead afterHead)
        let leading : Refinement (⟨simplex.obj 0, first⟩ : Object source target rank)
            ⟨(tail simplex).obj 0, rest.val.value 0⟩ :=
          ⟨step, (reads_refinement step data.val.2).trans
            (congrArg (fun value => (inputMap step rank).thenMap value.val.2) (data.property.trans rest.property.symm))⟩
        let suffix : Refinement (⟨(tail simplex).obj 0, rest.val.value 0⟩ : Object source target rank)
            ⟨(tail simplex).obj j, rest.val.value j⟩ := ⟨(tail simplex).map laterEdge, rest.val.compatible laterEdge⟩
        have together := (Refinement.compose leading suffix).preserves
        rw [same]
        change first.val.2.thenMap (entry.change (Cocycle.Refinement.compose old.Marked step ((tail simplex).map laterEdge)).value).value =
          (inputMap (Cocycle.Refinement.compose old.Marked step ((tail simplex).map laterEdge)) rank).thenMap (rest.val.value j).val.2
        simpa only [Refinement.compose, leading, suffix] using together
    | succ i =>
      cases j using Fin.cases with
      | zero => exact False.elim (Nat.not_succ_le_zero i.val e.down)
      | succ j => exact rest.val.compatible ⟨Nat.le_of_succ_le_succ e.down⟩

theorem from_to {length rank : Nat} {simplex : Nerve.Simplex (Earlier source target) length}
    (assigned : Assignment simplex rank) :
    (assignmentFromChain (assignmentToChain assigned).val).val = assigned := by
  induction length with
  | zero =>
    apply Assignment.ext
    funext i
    have eq := fin_one i
    subst i
    exact (assignmentFromChain (assignmentToChain assigned).val).property.trans (assignmentToChain assigned).property
  | succ n recurse =>
    apply Assignment.ext
    funext i
    cases i using Fin.cases with
    | zero => exact (assignmentFromChain (assignmentToChain assigned).val).property.trans (assignmentToChain assigned).property
    | succ i =>
      change (assignmentFromChain (assignmentToChain (tailAssignment assigned)).val).val.value i =
        (tailAssignment assigned).value i
      exact congrArg (fun data => data.value i) (recurse (tailAssignment assigned))

theorem to_from {length rank : Nat} {simplex : Nerve.Simplex (Earlier source target) length}
    (data : (Family (chain simplex)).At rank) :
    (assignmentToChain (assignmentFromChain data).val).val = data := by
  induction length with
  | zero => exact (assignmentFromChain data).property
  | succ n recurse =>
    let step := edge simplex
    let left := (assignmentFromChain data).val
    let linked : Compatible step rank := ⟨(left.value 0, (tailAssignment left).value 0), left.compatible ⟨Nat.zero_le _⟩⟩
    have before : left.value 0 = (earlier step).apply data.val.2 := (assignmentFromChain data).property
    have after : (tailAssignment left).value 0 = (later step).apply data.val.2 :=
      (assignmentFromChain (simplex := tail simplex) data.val.1).property.trans data.property.symm
    have rest : tailAssignment left = (assignmentFromChain (simplex := tail simplex) data.val.1).val := by
      apply Assignment.ext
      rfl
    have pair : linked = SignatureNativeGuardedRefinementChoices.readCompatible step data.val.2 :=
      Subtype.ext (Prod.ext before after)
    change (⟨((assignmentToChain (tailAssignment left)).val, ofCompatible step linked), _⟩ : (Family (chain simplex)).At rank) = data
    apply Subtype.ext
    exact Prod.ext ((congrArg (fun assigned => (assignmentToChain assigned).val) rest).trans (recurse data.val.1))
      ((congrArg (ofCompatible step) pair).trans (SignatureNativeGuardedRefinementChoices.ofCompatible_read step data.val.2))

/-- A literal lifted ordinal simplex is classified by the full family
    of compatible choices along its actual adjacent chain. -/
def chainEquiv {length rank : Nat} (simplex : Nerve.Simplex (Earlier source target) length) :
    ChoiceIso (Assignment.Fibre simplex rank) ((Family (chain simplex)).At rank) where
  forward lifted := (assignmentToChain (Assignment.fromFibre lifted)).val
  backward lifted := Assignment.toFibre (assignmentFromChain lifted).val
  back_forward lifted := (congrArg Assignment.toFibre (from_to (Assignment.fromFibre lifted))).trans
    (Assignment.toFibre_fromFibre lifted)
  forward_back lifted := (congrArg (fun chosen => (assignmentToChain chosen).val)
    (Assignment.fromFibre_toFibre (assignmentFromChain lifted).val)).trans (to_from lifted)

theorem assignmentToChain_restrict {length rank nextRank : Nat} {simplex : Nerve.Simplex (Earlier source target) length}
    (chosen : Assignment simplex rank) (sub : CubeSub rank nextRank) :
    (assignmentToChain (chosen.restrict sub)).val = (Family (chain simplex)).restrict (assignmentToChain chosen).val sub := by
  induction length with
  | zero => rfl
  | succ n rec =>
    apply Subtype.ext
    exact Prod.ext (rec (tailAssignment chosen)) rfl

/-- The comparison is natural in the entire exterior cube, not merely
    a degreewise bijection. It identifies the literal nerve projection
    fibre with the actual chain of compatible field choices. -/
def chainIso {length : Nat} (simplex : Nerve.Simplex (Earlier source target) length) :
    CubicalMaps.Iso (Assignment.fibreSpace simplex) (Family (chain simplex)) where
  forward := ⟨fun value => (chainEquiv simplex).forward value, fun lifted sub =>
    ((congrArg (fun chosen => (assignmentToChain chosen).val) (Assignment.fromFibre_restrict lifted sub)).trans
      (assignmentToChain_restrict (Assignment.fromFibre lifted) sub)).symm⟩
  backward := ⟨fun value => (chainEquiv simplex).backward value, by
    intro d e value sub
    let before : (Assignment.fibreSpace simplex).At d := (chainEquiv simplex).backward value
    let left := (Assignment.fibreSpace simplex).restrict before sub
    let after := (Family (chain simplex)).restrict value sub
    have natural : (chainEquiv simplex).forward left = after :=
      ((congrArg (fun chosen => (assignmentToChain chosen).val) (Assignment.fromFibre_restrict before sub)).trans
        (assignmentToChain_restrict (Assignment.fromFibre before) sub)).trans
        (congrArg (fun selected => (Family (chain simplex)).restrict selected sub) ((chainEquiv simplex).forward_back value))
    exact ((chainEquiv simplex).back_forward left).symm.trans (congrArg (chainEquiv simplex).backward natural)⟩
  backward_forward := (chainEquiv simplex).back_forward
  forward_backward := (chainEquiv simplex).forward_back

private abbrev terminal (Z : Context.{u}) : Map Z onePoint.{u+1} := ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩

private def transport {A B : Context.{u}} (chart : Iso A B) (witness : ContractedFibres (terminal B)) :
    ContractedFibres (terminal A) where
  centre := witness.centre.thenMap chart.backward
  sectionAt := fun {_} point => by cases point; rfl
  line point := chart.backward.apply (witness.line (chart.forward.apply point))
  overLine _ := rfl
  lower point := (chart.backward.natural (witness.line (chart.forward.apply point)) (CubeSub.close false)).trans
    (congrArg chart.backward.apply (witness.lower (chart.forward.apply point)))
  upper point := (chart.backward.natural (witness.line (chart.forward.apply point)) (CubeSub.close true)).trans
    ((congrArg chart.backward.apply (witness.upper (chart.forward.apply point))).trans (chart.backward_forward point))
  natural point sub := (chart.backward.natural (witness.line (chart.forward.apply point)) sub.lift).trans
    ((congrArg chart.backward.apply (witness.natural (chart.forward.apply point) sub)).trans
      (congrArg (fun value => chart.backward.apply (witness.line value)) (chart.forward.natural point sub)))

/-- Under the relative geometry along a finite old chain, the actual
    cubical fibre of the ranked nerve over that whole simplex contracts.
    No compatibility normalization or demanded uniqueness is used. -/
def fibreContracted {length : Nat} (simplex : Nerve.Simplex (Earlier source target) length)
    (chosen : RelativeFills (chain simplex))
    (finish : UniformFillers (over := terminal (Choices source target (SignatureNativeGuardedRoofChoiceChains.final (chain simplex))))
      Cofibrations.original) : ContractedFibres (terminal (Assignment.fibreSpace simplex)) :=
  transport (chainIso simplex) (SignatureNativeGuardedRoofChoiceChains.contracted (chain simplex) chosen finish)

end Ordinal

end
end NatCubical.Glue.Sections.SignatureNativeGuardedChoiceSimplexFibres

import CubicalSignatureNativeArityMotionTables
import CubicalSignatureNativeArityMotionPullbacks
import CubicalSignatureNativeGuardedRuleCompilation
import CubicalPresheafLineExtension

namespace NatCubical.Glue.Sections.SignatureNativeVaryingTableRule

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeDependentSorts (Model Arrow)
open SignatureNativeDependentMappingPaths (model)
open SignatureNativeArityMotions (Shape Morphism indices totals projection constant)
open SignatureNativeArityMotionTables (tabulate tabulateParameter mapTables motionTables parameter readSlot)
open SignatureNativeArityMotionPullbacks (product productProjection productLift)
open SignatureNativeGuardedCellFilling (faceContext inclusion)
open DependentProduct (Section)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths applyPaths)

universe u

noncomputable section

variable {B K Q : Context.{u}} (q : Map Q K)

private def parts (S : Shape B) (K : Context.{u}) (side : ULift.{u} Bool) : Shape B :=
  if side.down then constant B K else S

private abbrev pair (S : Shape B) (K : Context.{u}) := product (parts S K)

private def first (S : Shape B) (K : Context.{u}) : Morphism (pair S K) S :=
  productProjection (parts S K) ⟨false⟩

private def second (S : Shape B) (K : Context.{u}) : Morphism (pair S K) (constant B K) :=
  productProjection (parts S K) ⟨true⟩

private def pairLift {R S : Shape B} {K : Context.{u}}
    (v : Morphism R S) (p : Morphism R (constant B K)) : Morphism R (pair S K) :=
  productLift (parts S K) fun ⟨s⟩ => match s with
    | false => v
    | true => p

private abbrev outputAtSlot := pair (totals B) Q
private abbrev indexAtSlot := pair (indices B) Q
private abbrev atParameter := pair (indices B) K

private def forgetValue : Morphism (outputAtSlot (B := B) (Q := Q)) (indexAtSlot (B := B) (Q := Q)) :=
  pairLift ((first (totals B) Q).thenMap (projection B)) (second (totals B) Q)

private abbrev totalTable := tabulate q (second (totals B) Q)
private abbrev indexTable := tabulate q (second (indices B) Q)

/-- Project every actual output in the table to its result index. -/
private def tableIndices : Morphism (totalTable (B := B) q) (indexTable (B := B) q) where
  map X := mapTables q ((forgetValue (B := B) (Q := Q)).map X) rfl
  natural {X Y} f := by
    apply Map.equal_of_apply_eq
    intro d table
    refine Sigma.ext rfl (heq_of_eq (Section.ext ?_))
    intro e sub slot named
    exact congrArg (fun move => move.apply (table.2.apply sub slot named)) (forgetValue.natural f)
  preserves {X Y} f := by
    apply Map.equal_of_apply_eq
    intro d table
    refine Sigma.ext rfl (heq_of_eq (Section.ext ?_))
    intro e sub slot named
    let entry := table.2.apply (CubeSub.weaken.thenDo sub) slot
      (named.trans (K.compose table.1 CubeSub.weaken sub))
    let atClock := NatCubical.DependentVectors.pathArgument (sub 0)
    change ((indexAtSlot (B := B) (Q := Q)).space Y).restrict
      (((indexAtSlot (B := B) (Q := Q)).motion f).apply ((forgetValue.map (model f)).apply entry)) atClock =
      (forgetValue.map Y).apply (((outputAtSlot (B := B) (Q := Q)).space Y).restrict
        (((outputAtSlot (B := B) (Q := Q)).motion f).apply entry) atClock)
    exact (congrArg (fun value => ((indexAtSlot (B := B) (Q := Q)).space Y).restrict value atClock)
      (congrArg (fun move => move.apply entry) (forgetValue.preserves f))).trans
        ((forgetValue.map Y).natural (((outputAtSlot (B := B) (Q := Q)).motion f).apply entry) atClock)

private def repeatSection {X : Model B} {d : Nat} (a : X.index.family.total.At d) (k : K.At d) :
    Section q ((second (indices B) Q).map X) k where
  apply sub slot _ side := match side with
    | ⟨false⟩ => X.index.family.total.restrict a sub
    | ⟨true⟩ => slot
  atArgument _ _ _ := rfl
  natural sub _ _ next _ := funext fun ⟨side⟩ => match side with
    | false => X.index.family.total.compose a sub next
    | true => rfl
  congruent same _ _ _ := funext fun ⟨side⟩ => match side with
    | false => X.index.family.total.congruent a same
    | true => rfl

private def repeatMap (X : Model B) : Map ((atParameter (B := B) (K := K)).space X) ((indexTable q).space X) where
  apply entry := ⟨entry ⟨true⟩, repeatSection q (entry ⟨false⟩) (entry ⟨true⟩)⟩
  natural entry sub := Sigma.ext rfl (heq_of_eq (Section.ext fun probe _ _ =>
    funext fun ⟨side⟩ => match side with
      | false => (X.index.family.total.compose (entry ⟨false⟩) sub probe).symm
      | true => rfl))

/-- Repeat the common native index at every actual external slot. -/
private def repeatIndex : Morphism (atParameter (B := B) (K := K)) (indexTable q) where
  map := repeatMap q
  natural {X Y} f := by
    apply Map.equal_of_apply_eq
    intro d entry
    refine Sigma.ext rfl (heq_of_eq (Section.ext ?_))
    intro e probe slot named
    exact funext fun ⟨side⟩ => match side with
      | false => (f.index.value.natural (entry ⟨false⟩) probe).symm
      | true => rfl
  preserves {X Y} f := by
    apply Map.equal_of_apply_eq
    intro d entry
    refine Sigma.ext rfl (heq_of_eq (Section.ext ?_))
    intro e probe slot named
    refine funext fun ⟨side⟩ => ?_
    cases side
    · let a := entry ⟨false⟩
      let value := (SignatureNativeDependentMappingPaths.indexTrajectory f).apply a
      let old := CubeSub.weaken.thenDo probe
      let clock := NatCubical.DependentVectors.pathArgument (probe 0)
      change Y.index.family.total.restrict
          ((SignatureNativeDependentMappingPaths.indexTrajectory f).apply
            ((SignatureNativeDependentMappingPaths.index f).family.total.restrict a old)) clock =
        Y.index.family.total.restrict value probe
      have sub : old.lift.thenDo clock = probe := FibreAxes.lift_specialize_exterior probe
      exact (congrArg (fun point => Y.index.family.total.restrict point clock)
          ((SignatureNativeDependentMappingPaths.indexTrajectory f).natural a old).symm).trans
        ((Y.index.family.total.compose value old.lift clock).trans
          (congrArg (Y.index.family.total.restrict value) sub))
    · exact (Q.compose slot CubeSub.weaken (NatCubical.DependentVectors.pathArgument (probe 0))).trans
        (Q.identity slot)

open SignatureNativeGuardedRuleCompilation (guardShape guardInclusion)
open SignatureNativeArityMotionPullbacks (pullback left right square)

/-- At a generalized external parameter retain an index and a whole table
    whose indices equal the repeated index over every actual slot. -/
def input (B : Context.{u}) : Shape B := pullback (tableIndices (B := B) q) (repeatIndex q)

private def tableValue : Morphism (input q B) (totalTable (B := B) q) :=
  left (tableIndices q) (repeatIndex q)

private def pairValue : Morphism (input q B) (atParameter (B := B) (K := K)) :=
  right (tableIndices q) (repeatIndex q)

def externalParameter : Morphism (input q B) (constant B K) :=
  (tableValue q).thenMap (tabulateParameter q (second (totals B) Q))

def result : Morphism (input q B) (indices B) :=
  (pairValue q).thenMap (first (indices B) K)

private theorem commonTable {X : Model B} {d : Nat} (point : ((input q B).space X).At d) :
    ((tableIndices q).map X).apply (((tableValue q).map X).apply point) =
      ((repeatIndex q).map X).apply (((pairValue q).map X).apply point) :=
  congrArg (fun move => move.apply point) (square (tableIndices q) (repeatIndex q) X)

private theorem probe_congruent {U : Presheaf.{u+1}} {coordinate : Map U Q} {d e : Nat}
    {first next : (SignatureNativeArityMotionTables.Tables q coordinate).At d} (same : first = next)
    (sub : CubeSub d e) (slot : Q.At e)
    (before : q.apply slot = K.restrict first.1 sub) (after : q.apply slot = K.restrict next.1 sub) :
    first.2.apply sub slot before = next.2.apply sub slot after := by
  subst next
  rfl

/-- Read any actual output at a generalized slot in the variable external fibre. -/
def operandAt {X : Model B} {d e : Nat} (point : ((input q B).space X).At d) (sub : CubeSub d e)
    (slot : Q.At e) (named : q.apply slot = K.restrict (((externalParameter q).map X).apply point) sub) :
    X.total.family.total.At e :=
  (((tableValue q).map X).apply point).2.apply sub slot named ⟨false⟩

theorem operand_index {X : Model B} {d e : Nat} (point : ((input q B).space X).At d) (sub : CubeSub d e)
    (slot : Q.At e) (named : q.apply slot = K.restrict (((externalParameter q).map X).apply point) sub) :
    X.projection.value.apply (operandAt q point sub slot named) =
      X.index.family.total.restrict (((result q).map X).apply point) sub :=
  congrArg (fun entry => entry ⟨false⟩) (probe_congruent q (commonTable q point) sub slot named
    (named.trans (congrArg (fun names => K.restrict names.1 sub) (commonTable q point))))

variable (face : CofibrantParameterFace Cofibrations.original K)

private abbrev onGuard := guardShape (input q B) (externalParameter q) face
private abbrev guardInput := guardInclusion (input q B) (externalParameter q) face

private def guardParameter : Morphism (onGuard (B := B) q face)
    (constant B (faceContext face)) where
  map X := ⟨fun point => ⟨((externalParameter q).map X).apply point.val, point.property⟩,
    fun point sub => Subtype.ext (((externalParameter q).map X).natural point.val sub)⟩
  natural f := Map.equal_of_apply_eq fun point => Subtype.ext
    (congrArg (fun move => move.apply point.val) ((externalParameter q).natural f))
  preserves f := Map.equal_of_apply_eq fun point => Subtype.ext
    (congrArg (fun move => move.apply point.val) ((externalParameter q).preserves f))

variable (select : Map (faceContext face) Q) (selects : select.thenMap q = inclusion face)

private def asConstant {V W : Context.{u}} (map : Map V W) :
    Morphism (constant B V) (constant B W) where
  map _ := map
  natural _ := rfl
  preserves _ := Map.equal_of_apply_eq fun point => map.natural point CubeSub.weaken

private def chosen : Morphism (onGuard (B := B) q face) (constant B Q) :=
  (guardParameter q face).thenMap (asConstant select)

private def guardTable : Morphism (onGuard (B := B) q face) (totalTable (B := B) q) :=
  (guardInput q face).thenMap (tableValue q)

include selects in
private theorem chosen_at (X : Model B) :
    ((chosen q face select).map X).thenMap q =
      ((guardTable q face).map X).thenMap (parameter q) :=
  congrArg ((guardParameter q face).map X).thenMap selects

/-- The boundary reads the actually chosen external slot of the table. -/
def boundary : Morphism (onGuard (B := B) q face) (totals B) :=
  (readSlot q (second (totals B) Q) (guardTable q face) (chosen q face select)
    (chosen_at q face select selects)).thenMap (first (totals B) Q)

theorem boundary_over (X : Model B) :
    ((boundary q face select selects).map X).thenMap X.projection.value =
      ((guardInput q face).map X).thenMap ((result q).map X) := by
  apply Map.equal_of_apply_eq
  intro d point
  let slot := ((chosen q face select).map X).apply point
  let tab := ((guardTable q face).map X).apply point
  have slotAt : q.apply slot = tab.1 :=
    congrArg (fun move => move.apply point) (chosen_at q face select selects X)
  exact (operand_index q point.val CubeSub.identity slot (slotAt.trans (K.identity tab.1).symm)).trans
    (X.index.family.total.identity (((result q).map X).apply point.val))

/-- The compiled native rule for variable dependent external tables. -/
def rule : SignatureNativeGuardedCellModels.Rule
    (SignatureNativeGuardedCellModelsPullbacks.nativeCarrier B) :=
  SignatureNativeGuardedRuleCompilation.compile (input q B) (externalParameter q) face (result q)
    (boundary q face select selects) (boundary_over q face select selects)

/-- Its native map-path comparison follows from actual section motion and
    the checked guard selection, for every strict dependent-prefix map. -/
def pathEvaluation {X Y : Model B} (f : Arrow X Y) :
    SignatureNativeGuardedMappingPaths.PathEvaluation (rule q face select selects) f :=
  SignatureNativeGuardedRuleCompilation.pathEvaluation (input q B) (externalParameter q) face f (result q)
    (boundary q face select selects) (boundary_over q face select selects)

end
end NatCubical.Glue.Sections.SignatureNativeVaryingTableRule

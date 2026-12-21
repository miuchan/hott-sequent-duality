import CubicalSignatureNativeCompiledTableTower
import CubicalSignatureNativePrefixArityContinuity

namespace NatCubical.Glue.Sections.SignatureNativeCompiledFiniteTableTower

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeDependentSorts (Model)
open SignatureNativeCompiledTableTower (Index entry motions)
open SignatureNativeCompiledAttachmentTower (FirstStageChart)
open SignatureNativeGuardedCellFilling (faceContext)
open SignatureNativePrefixRecursiveCellTower (Object Move Endofunctor)
open SignatureNativePrefixRecursiveCellTower.Directed (Diagram)
open SignatureNativePrefixGuardedRawTableRule (rawSignature)
open SignatureNativePrefixRelativeMapSpaces (Product snd tensor)
open SignatureNativeArityMotionTables (Tables mapTables_evaluate)
open PrincipalMatching (DirectedStages OrdinalShape)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)
open DependentProduct (Section evaluate evaluate_natural evaluate_eq)

universe u

noncomputable section

/-- Constant external slot names. No restriction creates a new slot. -/
def Discrete (J : Type u) : Context.{u} where
  At _ := ULift.{u+1,u} J
  restrict value _ := value
  identity _ := rfl
  compose _ _ _ := rfl
  congruent _ _ _ _ := rfl

/-- A family of independent cubes of the original carrier, indexed by
    the written external slots. -/
def Values (J : Type u) (X : Context.{u}) : Context.{u} where
  At d := J → X.At d
  restrict value sub j := X.restrict (value j) sub
  identity _ := funext fun _ => X.identity _
  compose _ _ _ := funext fun _ => X.compose _ _ _
  congruent _ _ _ same := funext fun _ => X.congruent _ same

def mapValues {J : Type u} {X Y : Context.{u}} (move : Map X Y) : Map (Values J X) (Values J Y) :=
  ⟨fun value j => move.apply (value j), fun value sub => funext fun j => move.natural (value j) sub⟩

private theorem index_eq {d : Nat} (first next : Index.{u}.At d) : first = next := by
  cases first
  cases next
  rfl

variable {J : Type u} {K : Context.{u}} (face : CofibrantParameterFace Cofibrations.original K)
  (pick : Map (faceContext face) (Discrete J))

abbrev slots (J : Type u) (K : Context.{u}) := Product (Discrete J) K
abbrev clock : Map (slots J K) K := snd (Discrete J) K

def selection : Map (faceContext face) (slots J K) :=
  ⟨fun point => (pick.apply point, point.val), fun point sub => Prod.ext (pick.natural point sub) rfl⟩

abbrev theory := rawSignature (A := Index) clock face (selection face pick) rfl

variable (X : Object Index.{u})

private abbrev Arity := ((theory face pick).input.obj X).total
private abbrev Guard := ((theory face pick).guard.obj X).total
private abbrev Inputs := Values J X.total
private abbrev InputClock := Product (Inputs (J := J) X) K
private abbrev GuardClock := Product (Inputs (J := J) X) (faceContext face)
private abbrev Entries := Tables clock (snd X.total (slots J K))

private def top {d : Nat} (table : (Entries (J := J) (K := K) X).At d) (slot : J) : X.total.At d :=
  (evaluate table (⟨slot⟩, table.1) rfl).1

private theorem top_natural {d e : Nat} (table : (Entries (J := J) (K := K) X).At d) (slot : J) (sub : CubeSub d e) :
    X.total.restrict (top X table slot) sub = top X ((Entries (J := J) (K := K) X).restrict table sub) slot :=
  congrArg Prod.fst (evaluate_natural table (⟨slot⟩, table.1) rfl sub rfl)

private def pack : Map (Arity face pick X) (InputClock (J := J) (K := K) X) where
  apply point := (top X point.val.2, point.val.1.2)
  natural point sub := Prod.ext (funext fun slot => top_natural X point.val.2 slot sub) rfl

private def tableOf {d : Nat} (values : (Inputs (J := J) X).At d) (name : K.At d) : (Entries (J := J) (K := K) X).At d :=
  ⟨name, {
    apply sub slot _ := (X.total.restrict (values slot.1.down) sub, slot)
    atArgument _ _ _ := rfl
    natural sub slot _ next _ := Prod.ext (X.total.compose (values slot.1.down) sub next) rfl
    congruent same slot _ _ := Prod.ext (X.total.congruent (values slot.1.down) same) rfl }⟩

private theorem tableOf_restrict {d e : Nat} (values : (Inputs (J := J) X).At d) (name : K.At d) (sub : CubeSub d e) :
    (Entries (J := J) (K := K) X).restrict (tableOf X values name) sub =
      tableOf X ((Inputs (J := J) X).restrict values sub) (K.restrict name sub) := by
  refine Sigma.ext rfl (heq_of_eq (Section.ext ?_))
  intro f probe slot named
  exact Prod.ext (X.total.compose (values slot.1.down) sub probe).symm rfl

private def unpack : Map (InputClock (J := J) (K := K) X) (Arity face pick X) where
  apply point := ⟨((PUnit.unit, point.2), tableOf X point.1 point.2),
    Sigma.ext rfl (heq_of_eq (Section.ext fun _ _ _ => Prod.ext (index_eq _ _) rfl))⟩
  natural point sub := Subtype.ext (Prod.ext rfl (tableOf_restrict X point.1 point.2 sub))

private theorem unpack_pack {d : Nat} (point : (Arity face pick X).At d) :
    (unpack face pick X).apply ((pack face pick X).apply point) = point := by
  have time : point.val.1.2 = point.val.2.1 := (congrArg Sigma.fst point.property).symm
  apply Subtype.ext
  refine Prod.ext (Prod.ext (index_eq _ _) rfl) (Sigma.ext time (Section.dependent_ext time ?_))
  intro e probe slot before after
  let table := point.val.2
  let atTop : (slots J K).At d := (slot.1, table.1)
  have named : clock.apply atTop = K.restrict table.1 CubeSub.identity := (K.identity table.1).symm
  have key : (slots J K).restrict atTop probe = slot := Prod.ext rfl after.symm
  have witness : clock.apply ((slots J K).restrict atTop probe) = K.restrict table.1 (CubeSub.identity.thenDo probe) := rfl
  have step := table.2.natural CubeSub.identity atTop named probe witness
  have sameSub : CubeEquivalent (CubeSub.identity.thenDo probe) probe := fun axis valuation =>
    congrArg (fun (sub : CubeSub d e) => (sub axis).erase.eval valuation) (cube_left_identity probe)
  have moved := step.trans ((table.2.congruent sameSub ((slots J K).restrict atTop probe) witness rfl).trans
    (table.2.apply_arg_eq probe key rfl after))
  refine Prod.ext ?_ (table.2.atArgument probe slot after).symm
  change X.total.restrict (top X table slot.1.down) probe = (table.2.apply probe slot after).1
  have topReads : top X table slot.1.down = (table.2.apply CubeSub.identity atTop named).1 := by
    rcases slot with ⟨⟨value⟩, parameter⟩
    rfl
  exact (congrArg (fun cube => X.total.restrict cube probe) topReads).trans
    (congrArg (fun value : (Product X.total (slots J K)).At e => value.1) moved)

private theorem pack_unpack {d : Nat} (point : (InputClock (J := J) (K := K) X).At d) :
    (pack face pick X).apply ((unpack face pick X).apply point) = point :=
  Prod.ext (funext fun slot => X.total.identity (point.1 slot)) rfl

/-- Every generalized table entry is determined by the top evaluation
    of its slot and the actual cube substitution. -/
def arityIso : Iso (Arity face pick X) (InputClock (J := J) (K := K) X) :=
  ⟨pack face pick X, unpack face pick X, unpack_pack face pick X, pack_unpack face pick X⟩

def guardIso : Iso (Guard face pick X) (GuardClock face (J := J) X) where
  forward := ⟨fun point => (((pack face pick X).apply point.val).1, ⟨point.val.val.1.2, point.property⟩),
    fun point sub => Prod.ext (congrArg (fun value : (InputClock (J := J) (K := K) X).At _ => value.1)
      ((pack face pick X).natural point.val sub)) (Subtype.ext rfl)⟩
  backward := ⟨fun point => ⟨(unpack face pick X).apply (point.1, point.2.val), point.2.property⟩,
    fun point sub => Subtype.ext ((unpack face pick X).natural (point.1, point.2.val) sub)⟩
  backward_forward point := Subtype.ext (unpack_pack face pick X point.val)
  forward_backward point := Prod.ext
    (congrArg (fun value : (InputClock (J := J) (K := K) X).At _ => value.1) (pack_unpack face pick X (point.1, point.2.val)))
    (Subtype.ext rfl)

theorem boundary_reads {d : Nat} (point : (Guard face pick X).At d) :
    ((theory face pick).boundary X).val.apply point =
      ((guardIso face pick X).forward.apply point).1
        (pick.apply ((guardIso face pick X).forward.apply point).2).down := by
  let table := point.val.val.2
  have time : point.val.val.1.2 = table.1 := (congrArg Sigma.fst point.val.property).symm
  let chosen := pick.apply ⟨point.val.val.1.2, point.property⟩
  let first : (slots J K).At d := (chosen, point.val.val.1.2)
  let next : (slots J K).At d := (chosen, table.1)
  have atSlot : clock.apply first = table.1 := time
  have same : first = next := Prod.ext rfl time
  exact congrArg (fun value : (Product X.total (slots J K)).At d => value.1)
    (evaluate_eq (first := table) (next := table) rfl same atSlot rfl)

variable {X} {Y : Object Index.{u}} (move : Move X Y)

private theorem evaluate_change {d : Nat} (point : (Arity face pick X).At d) (slot : J) :
    top Y (((theory face pick).input.map move).val.apply point).val.2 slot =
      move.val.apply (top X point.val.2 slot) :=
  congrArg (fun value : (Product Y.total (slots J K)).At d => value.1)
    (mapTables_evaluate clock (tensor move.val (Map.identityMap (slots J K)))
      (show (tensor move.val (Map.identityMap (slots J K))).thenMap (snd Y.total (slots J K)) =
        snd X.total (slots J K) from rfl)
      point.val.2 (⟨slot⟩, point.val.2.1) rfl)

theorem arityIso_change : ((theory face pick).input.map move).val.thenMap (arityIso face pick Y).forward =
    (arityIso face pick X).forward.thenMap (tensor (mapValues move.val) (Map.identityMap K)) :=
  Map.equal_of_apply_eq fun point => Prod.ext (funext fun slot => evaluate_change face pick move point slot) rfl

theorem guardIso_change : ((theory face pick).guard.map move).val.thenMap (guardIso face pick Y).forward =
    (guardIso face pick X).forward.thenMap (tensor (mapValues move.val) (Map.identityMap (faceContext face))) :=
  Map.equal_of_apply_eq fun point => Prod.ext (funext fun slot => evaluate_change face pick move point.val slot) (Subtype.ext rfl)

section Continuity

variable {I : DirectedStages.{u}} (system : Diagram Index.{u} I)

private theorem chart_continuity {J : Type u} {P : Context.{u}} (F : Endofunctor Index.{u})
    (bounded : I.HasCommonBound J)
    (chart : ∀ X, Iso (F.obj X).total (Product (Values J X.total) P))
    (naturality : ∀ {X Y} (move : Move X Y), (F.map move).val.thenMap (chart Y).forward =
      (chart X).forward.thenMap (tensor (mapValues move.val) (Map.identityMap P))) :
    (system.cocone.map F).Pointwise := by
  have injective {X : Object Index.{u}} {d : Nat} : Function.Injective (@(chart X).forward.apply d) :=
    fun first next same => ((chart X).backward_forward first).symm.trans
      ((congrArg (chart X).backward.apply same).trans ((chart X).backward_forward next))
  have read {X Y : Object Index.{u}} {d : Nat} (move : Move X Y) (term : (F.obj X).total.At d) :=
    congrArg (fun map => map.apply term) (naturality move)
  constructor
  · intro d point
    let observed := (chart system.colimit).forward.apply point
    let represented (slot : J) := system.chain.represented (observed.1 slot)
    let owner (slot : J) : I.Stage := Classical.choose (represented slot)
    let entry (slot : J) : (system.objects (owner slot)).total.At d :=
      Classical.choose (Classical.choose_spec (represented slot))
    have retained (slot : J) : (system.leg (owner slot)).val.apply (entry slot) = observed.1 slot :=
      Classical.choose_spec (Classical.choose_spec (represented slot))
    obtain ⟨common, bound⟩ := bounded owner
    let atCommon : (Product (Values J (system.objects common).total) P).At d :=
      ⟨fun slot => (system.move (bound slot)).val.apply (entry slot), observed.2⟩
    refine ⟨common, (chart (system.objects common)).backward.apply atCommon, injective ?_⟩
    change (chart system.colimit).forward.apply ((F.map (system.leg common)).val.apply _) = observed
    have named : (tensor (mapValues (system.leg common).val) (Map.identityMap P)).apply atCommon = observed := by
      refine Prod.ext ?_ rfl
      exact funext fun slot =>
        (congrArg (fun map => map.val.apply (entry slot)) (system.leg_commutes (bound slot))).trans (retained slot)
    exact (read (system.leg common) _).trans
      ((congrArg (tensor (mapValues (system.leg common).val) (Map.identityMap P)).apply
        ((chart (system.objects common)).forward_backward atCommon)).trans named)
  · intro a b d first next same
    let firstRead := (chart (system.objects a)).forward.apply first
    let nextRead := (chart (system.objects b)).forward.apply next
    have readEq := (read (system.leg a) first).symm.trans
      ((congrArg (chart system.colimit).forward.apply same).trans (read (system.leg b) next))
    have clocks : firstRead.2 = nextRead.2 := congrArg Prod.snd readEq
    let witness (slot : J) := (system.chain.inclusion_equal_iff (firstRead.1 slot) (nextRead.1 slot)).mp
      (congrArg (fun point => point.1 slot) readEq)
    let commonOf (slot : J) : I.Stage := Classical.choose (witness slot)
    obtain ⟨common, joined⟩ := bounded commonOf
    obtain ⟨earlier, fromA, fromB⟩ := I.upper a b
    obtain ⟨later, fromEarlier, fromCommon⟩ := I.upper earlier common
    let advanceA := I.trans fromA fromEarlier
    let advanceB := I.trans fromB fromEarlier
    refine ⟨later, advanceA, advanceB, injective ?_⟩
    have matching : (tensor (mapValues (system.move advanceA).val) (Map.identityMap P)).apply firstRead =
        (tensor (mapValues (system.move advanceB).val) (Map.identityMap P)).apply nextRead := by
      apply Prod.ext _ clocks
      funext slot
      obtain ⟨liftA, liftB, sameAt⟩ := Classical.choose_spec (witness slot)
      let push := I.trans (joined slot) fromCommon
      exact (system.chain.compose liftA push (firstRead.1 slot)).symm.trans
        ((congrArg (system.move push).val.apply sameAt).trans (system.chain.compose liftB push (nextRead.1 slot)))
    exact (read (system.move advanceA) first).trans
      (matching.trans (read (system.move advanceB) next).symm)

theorem input_continuous (bounded : I.HasCommonBound J) : (system.cocone.map (theory face pick).input).Pointwise :=
  chart_continuity system (theory face pick).input bounded (arityIso face pick) (arityIso_change face pick)

theorem guard_continuous (bounded : I.HasCommonBound J) : (system.cocone.map (theory face pick).guard).Pointwise :=
  chart_continuity system (theory face pick).guard bounded (guardIso face pick) (guardIso_change face pick)

end Continuity

section Compiled

open SignatureNativePrefixArityContinuity (finiteBound)
open SignatureNativePrefixGuardedEndpoints (Rule)

abbrev compiled : Rule entry motions :=
  SignatureNativeCompiledTableTower.rule clock face (selection face pick) rfl

variable (model : Model Index.{u})

/-- The chosen finite table uses the exact original compiled seed,
    guard and evaluated boundary from the generalized chart. -/
def firstChart : FirstStageChart (compiled face pick) model (theory face pick) :=
  SignatureNativeCompiledTableTower.firstChart clock face (selection face pick) rfl model

variable {O : OrdinalShape.{u}} (start : O.Index) (noLast : ∀ stage, ∃ later, O.before stage later)

abbrev history := SignatureNativePrefixRecursiveCellTower.Ordinal.FromStage.history
  (O := O) (theory face pick) (firstChart face pick model).stage start

/-- An actual finite enumeration of the written constant slots gives
    the two raw continuity proofs and the completed compiled history. -/
def completion {n : Nat} (enumerate : Fin n → J) (covers : ∀ slot, ∃ i, enumerate i = slot) :
    (history face pick model start).Complete :=
  let before := (history face pick model start).before
  let bounded : (O.directed start).HasCommonBound J := finiteBound enumerate covers
  SignatureNativePrefixRecursiveCellTower.Ordinal.FromStage.completion
    (theory face pick) (firstChart face pick model).stage start noLast
    (input_continuous face pick before bounded) (guard_continuous face pick before bounded)

end Compiled

end
end NatCubical.Glue.Sections.SignatureNativeCompiledFiniteTableTower

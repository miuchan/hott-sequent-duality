import CubicalSignatureNativePrefixGuardedRawTableRule

namespace NatCubical.Glue.Sections.SignatureNativePrefixBinaryRawTable

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativePrefixRecursiveCellTower (Object Move Signature Stage)
open SignatureNativePrefixGuardedRawTableRule (rawSignature)
open SignatureNativePrefixRelativeMapSpaces (Product tensor snd)
open SignatureNativePrefixTestArities (Tests)
open SignatureNativePrefixLoopPairLifting (Mono)
open SignatureNativeGuardedCellFilling (faceContext inclusion)
open SignatureNativeArityMotionTables (Tables mapTables_evaluate)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)
open DependentProduct (Section evaluate evaluate_natural evaluate_eq)

universe u

noncomputable section

private abbrev Index : Context.{u} := onePoint.{u+1}

private theorem index_eq {d : Nat} (first next : Index.{u}.At d) : first = next := by
  cases first
  cases next
  rfl

private def Bits : Context.{u} where
  At _ := ULift Bool
  restrict value _ := value
  identity _ := rfl
  compose _ _ _ := rfl
  congruent _ _ _ _ := rfl

variable {K : Context.{u}} (face : CofibrantParameterFace Cofibrations.original K)

private abbrev q : Map (Product Bits.{u} K) K := snd Bits K

private def chosen : Map (faceContext face) (Product Bits.{u} K) :=
  ⟨fun point => (⟨false⟩, point.val), fun _ _ => rfl⟩

/-- The literal raw guarded-table signature with two external slots
    over each clock. Its original guard selects the first slot. -/
def theory : Signature Index.{u} := rawSignature q face (chosen face) rfl

variable (X : Object Index.{u})

private abbrev Arity := ((theory face).input.obj X).total
private abbrev Guard := ((theory face).guard.obj X).total
private abbrev Args := Product X.total X.total
private abbrev PairClock := Product (Args X) K
private abbrev PairGuard := Product (Args X) (faceContext face)
private abbrev Slots := Product Bits.{u} K
private abbrev Entries := Tables (q (K := K)) (snd X.total Slots)

private def evaluateAt {d : Nat} (table : (Entries (K := K) X).At d) (sign : Bool) : X.total.At d :=
  (evaluate table (⟨sign⟩, table.1) rfl).1

private theorem evaluateAt_natural {d e : Nat} (table : (Entries (K := K) X).At d) (sign : Bool) (sub : CubeSub d e) :
    X.total.restrict (evaluateAt X table sign) sub = evaluateAt X ((Entries X).restrict table sub) sign :=
  congrArg Prod.fst (evaluate_natural table (⟨sign⟩, table.1) rfl sub rfl)

private def pack : Map (Arity face X) (PairClock (K := K) X) where
  apply point := ((evaluateAt X point.val.2 false, evaluateAt X point.val.2 true), point.val.1.2)
  natural point sub := Prod.ext (Prod.ext (evaluateAt_natural X point.val.2 false sub)
    (evaluateAt_natural X point.val.2 true sub)) rfl

private def readBit {d : Nat} (pair : (Args X).At d) (side : Bool) : X.total.At d :=
  if side then pair.2 else pair.1

private def tableOf {d : Nat} (pair : (Args X).At d) (clock : K.At d) : (Entries (K := K) X).At d :=
  ⟨clock, {
    apply sub slot _ := (X.total.restrict (readBit X pair slot.1.down) sub, slot)
    atArgument _ _ _ := rfl
    natural sub slot _ next _ := Prod.ext (X.total.compose (readBit X pair slot.1.down) sub next) rfl
    congruent same slot _ _ := Prod.ext (X.total.congruent (readBit X pair slot.1.down) same) rfl }⟩


private theorem selectedBit {d : Nat} (table : (Entries (K := K) X).At d) (bit : ULift.{u+1} Bool) :
    (evaluate table (bit, table.1) rfl).1 = readBit X (evaluateAt X table false, evaluateAt X table true) bit.down := by
  rcases bit with ⟨side⟩
  cases side <;> rfl

private theorem tableOf_restrict {d e : Nat} (pair : (Args X).At d) (clock : K.At d) (sub : CubeSub d e) :
    (Entries (K := K) X).restrict (tableOf X pair clock) sub =
      tableOf X ((Args X).restrict pair sub) (K.restrict clock sub) := by
  refine Sigma.ext rfl (heq_of_eq (Section.ext ?_))
  intro f probe slot named
  exact Prod.ext ((X.total.compose (readBit X pair slot.1.down) sub probe).symm.trans
    (congrArg (fun item => X.total.restrict item probe) (by cases slot.1.down <;> rfl))) rfl

private def unpack : Map (PairClock (K := K) X) (Arity face X) where
  apply point := ⟨((PUnit.unit, point.2), tableOf X point.1 point.2),
    Sigma.ext rfl (heq_of_eq (Section.ext fun _ _ _ => Prod.ext (index_eq _ _) rfl))⟩
  natural point sub := Subtype.ext (Prod.ext rfl (tableOf_restrict X point.1 point.2 sub))

private theorem unpack_pack {d : Nat} (point : (Arity face X).At d) :
    (unpack face X).apply ((pack face X).apply point) = point := by
  have time : point.val.1.2 = point.val.2.1 := (congrArg Sigma.fst point.property).symm
  apply Subtype.ext
  refine Prod.ext (Prod.ext (index_eq _ _) rfl) (Sigma.ext time (Section.dependent_ext time ?_))
  intro e probe slot before after
  let table := point.val.2
  let top : Slots.At d := (slot.1, table.1)
  have named : q.apply top = K.restrict table.1 CubeSub.identity := (K.identity table.1).symm
  have key : Slots.restrict top probe = slot := Prod.ext rfl after.symm
  have witness : q.apply (Slots.restrict top probe) = K.restrict table.1 (CubeSub.identity.thenDo probe) := rfl
  have step := table.2.natural CubeSub.identity top named probe witness
  have sameSub : CubeEquivalent (CubeSub.identity.thenDo probe) probe := fun axis valuation =>
    congrArg (fun (sub : CubeSub d e) => (sub axis).erase.eval valuation) (cube_left_identity probe)
  have moved := step.trans ((table.2.congruent sameSub (Slots.restrict top probe) witness rfl).trans
    (table.2.apply_arg_eq probe key rfl after))
  apply Prod.ext
  · exact (congrArg (fun point => X.total.restrict point probe) (selectedBit X table slot.1)).symm.trans
      (congrArg (fun value : (Product X.total Slots).At e => value.1) moved)
  · exact (table.2.atArgument probe slot after).symm

private theorem pack_unpack {d : Nat} (point : (PairClock (K := K) X).At d) :
    (pack face X).apply ((unpack face X).apply point) = point :=
  Prod.ext (Prod.ext (X.total.identity point.1.1) (X.total.identity point.1.2)) rfl

/-- The checked dependent table is literally two freely selected inputs
    and the original clock, at every generalized cube. -/
def arityIso : Iso (Arity face X) (PairClock (K := K) X) :=
  ⟨pack face X, unpack face X, unpack_pack face X, pack_unpack face X⟩

/-- The same inspection identifies the actual fixed guard with two
    original inputs and the restricted original clock. -/
def guardIso : Iso (Guard face X) (PairGuard face X) where
  forward := ⟨fun point => (((pack face X).apply point.val).1, ⟨point.val.val.1.2, point.property⟩),
    fun point sub => Prod.ext (congrArg (fun value : (PairClock (K := K) X).At _ => value.1)
      ((pack face X).natural point.val sub)) (Subtype.ext rfl)⟩
  backward := ⟨fun point => ⟨(unpack face X).apply (point.1, point.2.val), point.2.property⟩,
    fun point sub => Subtype.ext ((unpack face X).natural (point.1, point.2.val) sub)⟩
  backward_forward point := Subtype.ext (unpack_pack face X point.val)
  forward_backward point := Prod.ext
    (congrArg (fun value : (PairClock (K := K) X).At _ => value.1) (pack_unpack face X (point.1, point.2.val)))
    (Subtype.ext rfl)

/-- The original attached boundary actually reads the first of the two operands. -/
theorem boundary_reads {d : Nat} (point : (Guard face X).At d) :
    ((theory face).boundary X).val.apply point = ((guardIso face X).forward.apply point).1.1 := by
  let table := point.val.val.2
  have time : point.val.val.1.2 = table.1 := (congrArg Sigma.fst point.val.property).symm
  let first : Slots.At d := (⟨false⟩, point.val.val.1.2)
  let next : Slots.At d := (⟨false⟩, table.1)
  have atSlot : q.apply first = table.1 := time
  have same : first = next := Prod.ext rfl time
  exact congrArg (fun value : (Product X.total Slots).At d => value.1)
    (evaluate_eq (first := table) (next := table) rfl same atSlot rfl)

variable {X} {Y : Object Index.{u}} (move : Move X Y)

private abbrev both := tensor move.val move.val

private theorem evaluate_change {d : Nat} (point : (Arity face X).At d) (side : Bool) :
    evaluateAt Y (((theory face).input.map move).val.apply point).val.2 side =
      move.val.apply (evaluateAt X point.val.2 side) :=
  congrArg (fun value : (Product Y.total Slots).At d => value.1)
    (mapTables_evaluate q (tensor move.val (Map.identityMap Slots))
      (show (tensor move.val (Map.identityMap Slots)).thenMap (snd Y.total Slots) = snd X.total Slots from rfl)
      point.val.2 (⟨side⟩, point.val.2.1) rfl)

theorem arityIso_change : ((theory face).input.map move).val.thenMap (arityIso face Y).forward =
    (arityIso face X).forward.thenMap (tensor (both move) (Map.identityMap K)) :=
  Map.equal_of_apply_eq fun point => Prod.ext (Prod.ext (evaluate_change face move point false)
    (evaluate_change face move point true)) rfl

theorem guardIso_change : ((theory face).guard.map move).val.thenMap (guardIso face Y).forward =
    (guardIso face X).forward.thenMap (tensor (both move) (Map.identityMap (faceContext face))) :=
  Map.equal_of_apply_eq fun point => Prod.ext (Prod.ext (evaluate_change face move point.val false)
    (evaluate_change face move point.val true)) (Subtype.ext rfl)


/-- Only composition, fixed Cartesian products, and literal change of
    chart are needed in the ambient weak-equivalence test. -/
structure Cartesian (test : Tests.{u}) where
  comp : ∀ {S T V : Context.{u}} (first : Map S T) (next : Map T V),
    test.weak first → test.weak next → test.weak (first.thenMap next)
  fixed : ∀ {S T : Context.{u}} (f : Map S T) (factor : Context.{u}),
    test.weak f → test.weak (tensor f (Map.identityMap factor))
  charts : ∀ {S T U V : Context.{u}} (f : Map S T) (g : Map U V) (before : Iso S U) (after : Iso T V),
    f.thenMap after.forward = before.forward.thenMap g → test.weak g → test.weak f

private def swap (S T : Context.{u}) : Iso (Product S T) (Product T S) where
  forward := ⟨fun point => (point.2, point.1), fun _ _ => rfl⟩
  backward := ⟨fun point => (point.2, point.1), fun _ _ => rfl⟩
  backward_forward _ := rfl
  forward_backward _ := rfl

variable {test : Tests.{u}} (laws : Cartesian test)

include laws in
private theorem fixedLeft {S T : Context.{u}} (f : Map S T) (factor : Context.{u}) (weak : test.weak f) :
    test.weak (tensor (Map.identityMap factor) f) :=
  laws.charts _ _ (swap factor S) (swap factor T) (Map.equal_of_apply_eq fun _ => rfl) (laws.fixed f factor weak)

include laws in
private theorem square_weak (weak : test.weak move.val) : test.weak (both move) := by
  let first := tensor move.val (Map.identityMap X.total)
  let second := tensor (Map.identityMap Y.total) move.val
  have same : first.thenMap second = both move := Map.equal_of_apply_eq fun _ => rfl
  exact same ▸ laws.comp first second (laws.fixed move.val X.total weak) (fixedLeft laws move.val Y.total weak)

include laws in
/-- Both actual raw attaching maps preserve every incoming test weak
    equivalence. No fibrancy of either stage is used. -/
theorem weak_changes (weak : test.weak move.val) :
    test.weak ((theory face).input.map move).val ∧ test.weak ((theory face).guard.map move).val := by
  have repeated := square_weak move laws weak
  exact ⟨laws.charts _ _ (arityIso face X) (arityIso face Y) (arityIso_change face move)
      (laws.fixed _ K repeated),
    laws.charts _ _ (guardIso face X) (guardIso face Y) (guardIso_change face move)
      (laws.fixed _ (faceContext face) repeated)⟩

include laws in
/-- The instantiated raw signature meets the actual recursive transfer's
    local preservation tests on all incoming trivial cofibrations. -/
theorem preserves : SignatureNativePrefixRecursiveCellAcyclic.Preserves (theory face) test.weak where
  input f _ weak := (weak_changes face f laws weak).1
  guard f _ weak := (weak_changes face f laws weak).2

include laws in
/-- Recursive successor attachment is a test trivial cofibration on
    arbitrary raw stages when the incoming map is a test trivial cofibration. -/
theorem advance_acyclic (ambient : SignatureNativePrefixRecursiveCellAcyclic.Laws test.weak)
    (stage : Stage (theory face)) (weak : test.weak stage.inclusion.val) :
    Mono stage.advance.inclusion.val ∧ test.weak stage.advance.inclusion.val :=
  SignatureNativePrefixRecursiveCellAcyclic.advance_preserves ambient (preserves face laws) stage weak

open SignatureNativePathInputRule (Clock clockGuard)

/-- A closed test case at both actual signed faces of the cubical clock. -/
abbrev signed : Signature Index.{u} := theory (K := Clock.{u}) clockGuard

end
end NatCubical.Glue.Sections.SignatureNativePrefixBinaryRawTable

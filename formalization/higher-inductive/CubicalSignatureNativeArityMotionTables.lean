import CubicalPresheafPiKan
import CubicalPresheafGlueKan
import CubicalDependentPaths
import CubicalSignatureNativeArityMotions

namespace NatCubical.Glue.Sections.SignatureNativeArityMotionTables

open BoundSides (CubeSub)
open DependentProduct (Section displayed)
open NatCubical.DependentVectors (pathArgument pathArgument_natural)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths endpoint applyPaths constant)

universe u

variable {K Q A D : Presheaf.{u}} (q : Map Q K) {a : Map A Q} {b : Map D Q}

/-- A table keeps a value above each actual generalized slot of the fixed
    external map, including every incoming cube and its restrictions. -/
abbrev Tables (q : Map Q K) (a : Map A Q) : Presheaf.{u} := (displayed q a).total

def parameter : Map (Tables q a) K := (displayed q a).projection

variable (map : Map A D) (over : map.thenMap b = a)

def mapSection {d : Nat} {k : K.At d} (table : Section q a k) : Section q b k where
  apply sub slot named := map.apply (table.apply sub slot named)
  atArgument sub slot named :=
    (congrArg (fun move => move.apply (table.apply sub slot named)) over).trans (table.atArgument sub slot named)
  natural sub slot named next after :=
    (map.natural (table.apply sub slot named) next).trans
      (congrArg map.apply (table.natural sub slot named next after))
  congruent same slot named after := congrArg map.apply (table.congruent same slot named after)

def mapTables : Map (Tables q a) (Tables q b) where
  apply table := ⟨table.1, mapSection q map over table.2⟩
  natural _ _ := Sigma.ext rfl
    (heq_of_eq (Section.ext fun _ _ _ => rfl))

theorem maps_equal {first next : Map A D} {firstOver : first.thenMap b = a} {nextOver : next.thenMap b = a}
    (same : first = next) : mapTables q first firstOver = mapTables q next nextOver := by
  subst next
  rfl

private abbrev older (sub : CubeSub (d+1) e) : CubeSub d e := CubeSub.weaken.thenDo sub
private abbrev clock (sub : CubeSub (d+1) e) : CubeSub (e+1) e := pathArgument (sub 0)

private theorem equivalent_of_eq {first next : CubeSub d e} (same : first = next) : CubeEquivalent first next := by
  subst next
  exact fun _ _ => rfl

private theorem clock_congruent {first next : CubeSub (d+1) e} (same : CubeEquivalent first next) :
    CubeEquivalent (clock first) (clock next) :=
  fun axis values => Fin.cases (same 0 values) (fun _ => rfl) axis

private theorem clock_close (side : Bool) (sub : CubeSub d e) :
    clock ((CubeSub.close side).thenDo sub) = CubeSub.close side := by
  cases side <;> rfl

private theorem clock_lift (sub : CubeSub d e) (probe : CubeSub (e+1) f) :
    clock (sub.lift.thenDo probe) = clock probe := rfl

private theorem older_close (side : Bool) (sub : CubeSub d e) :
    older ((CubeSub.close side).thenDo sub) = sub := by
  change CubeSub.weaken.thenDo ((CubeSub.close side).thenDo sub) = sub
  rw [← cube_compose, weaken_close, cube_left_identity]

private theorem older_lift (sub : CubeSub d e) (probe : CubeSub (e+1) f) :
    older (sub.lift.thenDo probe) = sub.thenDo (older probe) := by
  change CubeSub.weaken.thenDo (sub.lift.thenDo probe) = sub.thenDo (CubeSub.weaken.thenDo probe)
  rw [← cube_compose, weaken_lift, cube_compose]

private theorem older_then (sub : CubeSub (d+1) e) (next : CubeSub e f) :
    (older sub).thenDo next = older (sub.thenDo next) :=
  cube_compose _ _ _

private theorem clock_then (sub : CubeSub (d+1) e) (next : CubeSub e f) :
    (clock sub).thenDo next = next.lift.thenDo (clock (sub.thenDo next)) :=
  (pathArgument_natural (sub 0) next).symm

variable (motion : Map A (paths D))
  (fixed : motion.thenMap (applyPaths b) = a.thenMap (constant Q))

private theorem tableProbe {d : Nat} {k : K.At d} (sub : CubeSub (d+1) e) (slot : Q.At e)
    (named : q.apply slot = K.restrict (K.restrict k CubeSub.weaken) sub) :
    q.apply slot = K.restrict k (older sub) :=
  named.trans (K.compose k CubeSub.weaken sub)

private abbrev original {d : Nat} {k : K.At d} (table : Section q a k) (sub : CubeSub (d+1) e)
    (slot : Q.At e) (named : q.apply slot = K.restrict (K.restrict k CubeSub.weaken) sub) : A.At e :=
  table.apply (older sub) slot (tableProbe q sub slot named)

private abbrev value {d : Nat} {k : K.At d} (table : Section q a k) (sub : CubeSub (d+1) e)
    (slot : Q.At e) (named : q.apply slot = K.restrict (K.restrict k CubeSub.weaken) sub) : D.At e :=
  D.restrict (motion.apply (original q table sub slot named)) (clock sub)

include fixed in
private theorem value_coordinate {d : Nat} {k : K.At d} (table : Section q a k) (sub : CubeSub (d+1) e)
    (slot : Q.At e) (named : q.apply slot = K.restrict (K.restrict k CubeSub.weaken) sub) :
    b.apply (value q motion table sub slot named) = slot := by
  let x := original q table sub slot named
  have coordinate : b.apply (motion.apply x) = Q.restrict slot CubeSub.weaken :=
    (congrArg (fun move => move.apply x) fixed).trans
      (congrArg (fun point => Q.restrict point CubeSub.weaken) (table.atArgument (older sub) slot _))
  exact (b.natural (motion.apply x) (clock sub)).symm.trans
    ((congrArg (fun point => Q.restrict point (clock sub)) coordinate).trans
      ((Q.compose slot CubeSub.weaken (clock sub)).trans (Q.identity slot)))

private theorem value_natural {d : Nat} {k : K.At d} (table : Section q a k) (sub : CubeSub (d+1) e)
    (slot : Q.At e) (named : q.apply slot = K.restrict (K.restrict k CubeSub.weaken) sub)
    (next : CubeSub e f)
    (after : q.apply (Q.restrict slot next) = K.restrict (K.restrict k CubeSub.weaken) (sub.thenDo next)) :
    D.restrict (value q motion table sub slot named) next =
      value q motion table (sub.thenDo next) (Q.restrict slot next) after := by
  let x := original q table sub slot named
  have atNext : q.apply (Q.restrict slot next) = K.restrict k ((older sub).thenDo next) :=
    (tableProbe q (sub.thenDo next) (Q.restrict slot next) after).trans
      (congrArg (K.restrict k) (older_then sub next).symm)
  have restricts : A.restrict x next = original q table (sub.thenDo next) (Q.restrict slot next) after :=
    (table.natural (older sub) slot _ next atNext).trans
      (table.congruent (equivalent_of_eq (older_then sub next)) (Q.restrict slot next) atNext _)
  exact (D.compose (motion.apply x) (clock sub) next).trans
    ((congrArg (D.restrict (motion.apply x)) (clock_then sub next)).trans
      ((D.compose (motion.apply x) next.lift (clock (sub.thenDo next))).symm.trans
        (congrArg (fun point => D.restrict point (clock (sub.thenDo next)))
          ((motion.natural x next).trans (congrArg motion.apply restricts)))))

private theorem value_congruent {d : Nat} {k : K.At d} (table : Section q a k)
    {first next : CubeSub (d+1) e} (same : CubeEquivalent first next) (slot : Q.At e)
    (named : q.apply slot = K.restrict (K.restrict k CubeSub.weaken) first)
    (after : q.apply slot = K.restrict (K.restrict k CubeSub.weaken) next) :
    value q motion table first slot named = value q motion table next slot after :=
  (D.congruent (motion.apply (original q table first slot named)) (clock_congruent same)).trans
    (congrArg (fun point => D.restrict (motion.apply point) (clock next))
      (table.congruent (same.before CubeSub.weaken) slot _ _))

/-- Evaluate the whole motion of each old section value at the actual
    newest-axis term of each new probe. The external parameter stays fixed. -/
def motionSection {d : Nat} {k : K.At d} (table : Section q a k) :
    Section q b (K.restrict k CubeSub.weaken) where
  apply := value q motion table
  atArgument := value_coordinate q motion fixed table
  natural := value_natural q motion table
  congruent := value_congruent q motion table

def motionTables : Map (Tables q a) (paths (Tables q b)) where
  apply table := ⟨K.restrict table.1 CubeSub.weaken, motionSection q motion fixed table.2⟩
  natural table sub := Sigma.ext (restrict_weaken_lift K table.1 sub)
    (Section.dependent_ext (restrict_weaken_lift K table.1 sub) fun probe slot _ _ =>
      (congrArg (fun plug => D.restrict
          (motion.apply (table.2.apply (older (sub.lift.thenDo probe)) slot _)) plug)
          (clock_lift sub probe)).trans
        (congrArg (fun point => D.restrict (motion.apply point) (clock probe))
          (table.2.congruent (equivalent_of_eq (older_lift sub probe)) slot _ _)))

theorem motion_parameter :
    (motionTables q motion fixed).thenMap (applyPaths (parameter (a := b) q)) =
      (parameter (a := a) q).thenMap (constant K) :=
  Map.equal_of_apply_eq fun _ => rfl

theorem motion_endpoint (side : Bool) (compares : motion.thenMap (endpoint D side) = map) :
    (motionTables q motion fixed).thenMap (endpoint (Tables q b) side) = mapTables q map over := by
  apply Map.equal_of_apply_eq
  intro d table
  refine Sigma.ext (restrict_weaken_close K table.1 side) (Section.dependent_ext
    (restrict_weaken_close K table.1 side) ?_)
  intro e probe slot before after
  change value q motion table.2 ((CubeSub.close side).thenDo probe) slot _ =
    map.apply (table.2.apply probe slot after)
  unfold value original
  rw [clock_close]
  have beforeArg : q.apply slot = K.restrict table.1 (older ((CubeSub.close side).thenDo probe)) :=
    after.trans (congrArg (K.restrict table.1) (older_close side probe)).symm
  let first := table.2.apply (older ((CubeSub.close side).thenDo probe)) slot beforeArg
  exact (congrArg (fun move => move.apply first) compares).trans
    (congrArg map.apply
      (table.2.congruent (equivalent_of_eq (older_close side probe)) slot beforeArg after))

variable {C : Presheaf.{u}} {c : Map C Q} (graph : Map C A) (graphOver : graph.thenMap a = c)
  (constantMap : Map C D) (constantOver : constantMap.thenMap b = c)

theorem motion_graph (compares : graph.thenMap motion = constantMap.thenMap (constant D)) :
    (mapTables q graph graphOver).thenMap (motionTables q motion fixed) =
      (mapTables q constantMap constantOver).thenMap (constant (Tables q b)) := by
  apply Map.equal_of_apply_eq
  intro d table
  refine Sigma.ext rfl (heq_of_eq (Section.ext ?_))
  intro e probe slot named
  let x := table.2.apply (older probe) slot (tableProbe q probe slot named)
  change D.restrict (motion.apply (graph.apply x)) (clock probe) = constantMap.apply x
  exact (congrArg (fun point => D.restrict point (clock probe))
      (congrArg (fun move => move.apply x) compares)).trans
    ((D.compose (constantMap.apply x) CubeSub.weaken (clock probe)).trans (D.identity (constantMap.apply x)))

theorem mapTables_id :
    mapTables q (Map.identityMap A) (show (Map.identityMap A).thenMap a = a from rfl) =
      Map.identityMap (Tables q a) :=
  Map.equal_of_apply_eq fun _ => Sigma.ext rfl (heq_of_eq (Section.ext fun _ _ _ => rfl))

theorem mapTables_comp (next : Map D C) (nextOver : next.thenMap c = b)
    (compositeOver : (map.thenMap next).thenMap c = a) :
    mapTables q (map.thenMap next) compositeOver =
      (mapTables q map over).thenMap (mapTables q next nextOver) :=
  Map.equal_of_apply_eq fun _ => Sigma.ext rfl (heq_of_eq (Section.ext fun _ _ _ => rfl))

/-- Exact evaluation at the chosen external slot commutes with the whole
    motion, using the same slot weakened along the added axis. -/
theorem motion_evaluate {d : Nat} (table : (Tables q a).At d) (slot : Q.At d)
    (named : q.apply slot = table.1) :
    DependentProduct.evaluate ((motionTables q motion fixed).apply table)
      (Q.restrict slot CubeSub.weaken)
      ((q.natural slot CubeSub.weaken).symm.trans (congrArg (fun k => K.restrict k CubeSub.weaken) named)) =
        motion.apply (DependentProduct.evaluate table slot named) := by
  let lifted := Q.restrict slot CubeSub.weaken
  let tab := (Tables q a).restrict table CubeSub.weaken
  let old := DependentProduct.evaluate table slot named
  have atSlot : q.apply lifted = tab.1 :=
    (q.natural slot CubeSub.weaken).symm.trans (congrArg (fun k => K.restrict k CubeSub.weaken) named)
  have evalWeak := DependentProduct.evaluate_natural table slot named CubeSub.weaken atSlot
  let plug := clock (CubeSub.identity : CubeSub (d+1) (d+1))
  have deletes : (CubeSub.weaken : CubeSub d (d+1)).lift.thenDo plug = CubeSub.identity := by
    funext axis
    exact Fin.cases rfl (fun _ => rfl) axis
  change D.restrict (motion.apply (DependentProduct.evaluate tab lifted atSlot)) plug = motion.apply old
  rw [← evalWeak]
  exact (congrArg (fun value => D.restrict value plug) (motion.natural old CubeSub.weaken).symm).trans
    ((D.compose (motion.apply old) _ plug).trans
      ((congrArg (D.restrict (motion.apply old)) deletes).trans (D.identity (motion.apply old))))

theorem mapTables_evaluate {d : Nat} (table : (Tables q a).At d) (slot : Q.At d)
    (named : q.apply slot = table.1) :
    DependentProduct.evaluate ((mapTables q map over).apply table) slot named =
      map.apply (DependentProduct.evaluate table slot named) := rfl

section Shapes

open SignatureIdentityCompiler (Context)
open SignatureNativeDependentSorts (Model Arrow)
open SignatureNativeArityMotions (Shape Morphism)
open SignatureNativeDependentMappingPaths (model left right graph)

variable {B K Q : Context.{u}} (q : Map Q K) {S : Shape B}
  (coordinate : Morphism S (SignatureNativeArityMotions.constant B Q))

private theorem coordinate_change {X Y : Model B} (f : Arrow X Y) :
    (S.change f).thenMap (coordinate.map Y) = coordinate.map X :=
  (coordinate.natural f).symm

private theorem coordinate_change_comp {X Y Z : Model B} (first : Arrow X Y) (next : Arrow Y Z) :
    ((S.change first).thenMap (S.change next)).thenMap (coordinate.map Z) = coordinate.map X :=
  (congrArg (fun move => (S.change first).thenMap move) (coordinate_change coordinate next)).trans
    (coordinate_change coordinate first)

private theorem coordinate_motion {X Y : Model B} (f : Arrow X Y) :
    (S.motion f).thenMap (applyPaths (coordinate.map Y)) =
      (coordinate.map (model f)).thenMap (constant Q) :=
  (coordinate.preserves f).symm

/-- Generalized sections above the fixed external map form a path-evaluated
    arity, with its old parameter and each prescribed external slot retained. -/
def tabulate : Shape B where
  space X := Tables q (coordinate.map X)
  change f := mapTables q (S.change f) (coordinate_change coordinate f)
  change_id X :=
    (maps_equal q (S.change_id X)).trans (mapTables_id q)
  change_comp first next :=
    (maps_equal q (S.change_comp first next)).trans
      (mapTables_comp q (S.change first) (coordinate_change coordinate first)
        (S.change next) (coordinate_change coordinate next)
        (coordinate_change_comp coordinate first next))
  motion f := motionTables q (S.motion f) (coordinate_motion coordinate f)
  motion_lower f :=
    (motion_endpoint q _ (coordinate_change_comp coordinate (left f) f) _ _ false (S.motion_lower f)).trans
      (mapTables_comp q _ (coordinate_change coordinate (left f)) _
        (coordinate_change coordinate f) (coordinate_change_comp coordinate (left f) f))
  motion_upper f := motion_endpoint q _ _ _ _ true (S.motion_upper f)
  motion_graph f := motion_graph q _ _ _ _ _ _ (S.motion_graph f)

/-- Reading the actual parameter commutes with the whole motion. -/
def tabulateParameter : Morphism (tabulate q coordinate) (SignatureNativeArityMotions.constant B K) where
  map X := parameter (a := coordinate.map X) q
  natural _ := rfl
  preserves f := (motion_parameter q (S.motion f) (coordinate_motion coordinate f)).symm

section Evaluate

variable {T : Shape B}
  (table : Morphism T (tabulate q coordinate))
  (slot : Morphism T (SignatureNativeArityMotions.constant B Q))
  (fits : ∀ X, (slot.map X).thenMap q = (table.map X).thenMap (parameter q))

include fits in
private theorem slot_named {X : Model B} {d : Nat} (point : (T.space X).At d) :
    q.apply ((slot.map X).apply point) = ((table.map X).apply point).1 :=
  congrArg (fun move => move.apply point) (fits X)

private def readSlotMap (X : Model B) : Map (T.space X) (S.space X) where
  apply point := DependentProduct.evaluate ((table.map X).apply point) ((slot.map X).apply point)
    (slot_named q coordinate table slot fits point)
  natural point sub := by
    let value := (table.map X).apply point
    let namedSlot := (slot.map X).apply point
    let namedAt := slot_named q coordinate table slot fits point
    have after : q.apply (Q.restrict namedSlot sub) = ((Tables q (coordinate.map X)).restrict value sub).1 :=
      ((q.natural namedSlot sub).symm.trans (congrArg (fun k => K.restrict k sub) namedAt))
    exact (DependentProduct.evaluate_natural value namedSlot namedAt sub after).trans
      (DependentProduct.evaluate_eq ((table.map X).natural point sub) ((slot.map X).natural point sub)
        after (slot_named q coordinate table slot fits (T.space X |>.restrict point sub)))

/-- A compatible slot expression reads the actual value named by the table,
    with no loss of its whole motion. -/
def readSlot : Morphism T S where
  map := readSlotMap q coordinate table slot fits
  natural {X Y} f := by
    apply Map.equal_of_apply_eq
    intro d point
    let value := (table.map X).apply point
    let namedSlot := (slot.map X).apply point
    let namedAt := slot_named q coordinate table slot fits point
    let after := (T.change f).apply point
    exact (mapTables_evaluate q (S.change f) (coordinate_change coordinate f) value namedSlot namedAt).symm.trans
      (DependentProduct.evaluate_eq (congrArg (fun move => move.apply point) (table.natural f))
        (congrArg (fun move => move.apply point) (slot.natural f)) namedAt
        (slot_named q coordinate table slot fits after))
  preserves {X Y} f := by
    apply Map.equal_of_apply_eq
    intro d point
    let value := (table.map (model f)).apply point
    let namedSlot := (slot.map (model f)).apply point
    let namedAt := slot_named q coordinate table slot fits point
    let after := (T.motion f).apply point
    exact (motion_evaluate q (S.motion f) (coordinate_motion coordinate f) value namedSlot namedAt).symm.trans
      (DependentProduct.evaluate_eq (congrArg (fun move => move.apply point) (table.preserves f))
        (congrArg (fun move => move.apply point) (slot.preserves f)) _
        (slot_named q coordinate table slot fits after))

theorem readSlot_coordinate (X : Model B) :
    ((readSlot q coordinate table slot fits).map X).thenMap (coordinate.map X) = slot.map X :=
  Map.equal_of_apply_eq fun point =>
    DependentProduct.evaluate_at ((table.map X).apply point) ((slot.map X).apply point)
      (slot_named q coordinate table slot fits point)

end Evaluate

end Shapes

end NatCubical.Glue.Sections.SignatureNativeArityMotionTables

import CubicalSignatureAdaptiveCoverRoofs

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open RawPrefixRecovery.Models (Rows Full)
open DeclarativeRaw.Named (Names)
open DemandInterpretation.Pullback (liftRows)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts)
  {cof : Cofibrations} {X Y Z : Diagram.{m,m,m} J}
  {source : Rows (C := C) header.signature X} {middle : Rows (C := C) header.signature Y}
  {target : Rows (C := C) header.signature Z}

set_option hygiene false in
local notation "Written" => (stage (sortEq := sortEq) covers).written

section Lifts

variable {a a' : Span cof X Y} {b b' : Span cof Y Z}
  {first : Roof a Written source middle} {first' : Roof a' Written source middle}
  {next : Roof b Written middle target} {next' : Roof b' Written middle target}
  (left : Refinement covers first first') (right : Refinement covers next next')
  (functional : TargetEvaluation.Functional middle)

set_option hygiene false in
local notation "OutA" => DiagramPullback.left a.right b.left
set_option hygiene false in
local notation "OutB" => DiagramPullback.right a.right b.left

private theorem pull_square :
    composeMap (composeMap (OutA) left.value) a'.right =
      composeMap (composeMap (OutB) right.value) b'.left := by
  apply DiagramMap.ext_components
  intro i d point
  exact (congrArg (fun map : DiagramMap a.carrier Y => (map.component i).apply point.val.1) left.right).trans
    (point.property.symm.trans
      (congrArg (fun map : DiagramMap b.carrier Y => (map.component i).apply point.val.2) right.left).symm)

/-- The actual pullback map preserves both exterior legs, including
    the selected row in each leg. -/
noncomputable def Refinement.horizontal :
    Refinement covers (first.compose next functional) (first'.compose next' functional) where
  value := DiagramPullback.lift a'.right b'.left (composeMap (OutA) left.value) (composeMap (OutB) right.value)
    (pull_square covers left right)
  carries :=
    liftRows first'.right next'.left functional
      (composeRows (DemandInterpretation.Pullback.leftRows first.right next.left functional) left.carries)
      (composeRows (DemandInterpretation.Pullback.rightRows first.right next.left functional) right.carries)
      (pull_square covers left right)
  left := DiagramMap.ext_components fun i _ point =>
    congrArg (fun map : DiagramMap a.carrier X => (map.component i).apply point.val.1) left.left
  right := DiagramMap.ext_components fun i _ point =>
    congrArg (fun map : DiagramMap b.carrier Z => (map.component i).apply point.val.2) right.right
  leftRows op row := left.leftRows op row.left
  rightRows op row := right.rightRows op row.right

end Lifts

def Refinement.identity {a : Span cof X Y} (roof : Roof a Written source middle) : Refinement covers roof roof where
  value := CoverModels.identity a.carrier
  carries := ⟨id, fun _ _ => rfl, fun _ => rfl⟩
  left := rfl
  right := rfl
  leftRows _ _ := rfl
  rightRows _ _ := rfl

section Units

variable {a : Span cof X Y} (roof : Roof a Written source middle)

private def rowsIdentity {A : Diagram.{m,m,m} J} (rows : Rows (C := C) header.signature A) :
    DemandInterpretation.Map rows rows (CoverModels.identity A) :=
  ⟨id, fun _ _ => rfl, fun _ => rfl⟩

/-- Embed into the left-unit pullback by the specified left leg, so
    the actual row witness in the identity roof is supplied explicitly. -/
noncomputable def Refinement.intoLeftUnit (full : Full Written source) :
    Refinement covers roof ((Roof.identity full cof).compose roof full.1.functional) where
  value := DiagramPullback.lift (CoverModels.identity X) a.left a.left (CoverModels.identity a.carrier) rfl
  carries := liftRows (Roof.identity full cof).right roof.left full.1.functional roof.left (rowsIdentity roof.rows) rfl
  left := rfl
  right := rfl
  leftRows _ _ := rfl
  rightRows _ _ := rfl

noncomputable def Refinement.intoRightUnit (full : Full Written middle) :
    Refinement covers roof (roof.compose (Roof.identity full cof) full.1.functional) where
  value := DiagramPullback.lift a.right (CoverModels.identity Y) (CoverModels.identity a.carrier) a.right rfl
  carries := liftRows roof.right (Roof.identity full cof).left full.1.functional (rowsIdentity roof.rows) roof.right rfl
  left := rfl
  right := rfl
  leftRows _ _ := rfl
  rightRows _ _ := rfl

end Units

section Associativity

variable {W : Diagram.{m,m,m} J} {finish : Rows (C := C) header.signature W}
  {a : Span cof X Y} {b : Span cof Y Z} {c : Span cof Z W}
  (first : Roof a Written source middle) (next : Roof b Written middle target) (last : Roof c Written target finish)
  (atMiddle : TargetEvaluation.Functional middle) (atTarget : TargetEvaluation.Functional target)

/-- Rebracket the literal nested pullback. The strict refinement
    keeps the actual first and last rows chosen by the two legs. -/
noncomputable def Refinement.rebracket :
    Refinement covers ((first.compose next atMiddle).compose last atTarget)
      (first.compose (next.compose last atTarget) atMiddle) := by
  let ab := first.compose next atMiddle
  let bc := next.compose last atTarget
  let toPair := DiagramPullback.left (Roof.composeSpan a b).right c.left
  let toC := DiagramPullback.right (Roof.composeSpan a b).right c.left
  let toA := composeMap toPair (DiagramPullback.left a.right b.left)
  let toB := composeMap toPair (DiagramPullback.right a.right b.left)
  have pairBC : composeMap toB b.right = composeMap toC c.left :=
    DiagramPullback.commutes (Roof.composeSpan a b).right c.left
  let toBC := DiagramPullback.lift b.right c.left toB toC pairBC
  have pairABC : composeMap toA a.right = composeMap toBC (Roof.composeSpan b c).left := by
    apply DiagramMap.ext_components
    intro i d point
    exact ((toPair.component i).apply point).property.symm
  let toPairRows := DemandInterpretation.Pullback.leftRows ab.right last.left atTarget
  let toCRows := DemandInterpretation.Pullback.rightRows ab.right last.left atTarget
  let toARows := composeRows toPairRows (DemandInterpretation.Pullback.leftRows first.right next.left atMiddle)
  let toBRows := composeRows toPairRows (DemandInterpretation.Pullback.rightRows first.right next.left atMiddle)
  let toBCRows := liftRows next.right last.left atTarget toBRows toCRows pairBC
  exact
    { value := DiagramPullback.lift a.right (Roof.composeSpan b c).left toA toBC pairABC
      carries := liftRows first.right bc.left atMiddle toARows toBCRows pairABC
      left := rfl
      right := rfl
      leftRows _ _ := rfl
      rightRows _ _ := rfl }

end Associativity

section Quotient

variable (functional : TargetEvaluation.Functional middle)

set_option hygiene false in
local notation "Whole(" a "," b ")" => WholeRoof (sortEq := sortEq) covers cof a b
set_option hygiene false in
local notation "Classes(" a "," b ")" => WholeClasses (sortEq := sortEq) covers cof a b
set_option hygiene false in
local notation "Refines(" a "," b ")" => Refines (sortEq := sortEq) covers cof a b

noncomputable def composeRoofs (first : Whole(source,middle)) (next : Whole(middle,target)) : Whole(source,target) :=
  ⟨Roof.composeSpan first.1 next.1, first.2.compose next.2 functional⟩

theorem compose_refines {first first' : Whole(source,middle)} {next next' : Whole(middle,target)}
    (left : Refines(source,middle) first first') (right : Refines(middle,target) next next') :
    Refines(source,target) (composeRoofs covers functional first next) (composeRoofs covers functional first' next') :=
  left.elim (fun a => right.elim (fun b => ⟨Refinement.horizontal covers (left := a) (right := b) (functional := functional)⟩))

/-- Literal pullback composition descends under independent strict
    refinements in either argument. -/
noncomputable def composeClasses (a : Classes(source,middle)) (b : Classes(middle,target)) : Classes(source,target) :=
  Quot.lift (fun first => Quot.lift (fun next => Quot.mk _ (composeRoofs covers functional first next))
    (fun _ _ later => Quot.sound (later.map (composeRoofs covers functional first)
      (fun move => compose_refines covers functional ⟨Refinement.identity covers first.2⟩ move))) b)
    (fun first first' earlier => by
      induction b using Quot.ind with
      | mk next => exact Quot.sound (earlier.map (fun prior => composeRoofs covers functional prior next)
          (fun move => compose_refines covers functional move ⟨Refinement.identity covers next.2⟩))) a

noncomputable def identityClass (rows : Rows (C := C) header.signature X) (full : Full Written rows) :
    Classes(rows,rows) :=
  Quot.mk _ ⟨_, Roof.identity full cof⟩

theorem composeClasses_left_unit (full : Full Written source) (next : Classes(source,middle)) :
    composeClasses covers full.1.functional (identityClass (cof := cof) covers source full) next = next := by
  induction next using Quot.ind with
  | mk roof => exact Quot.sound (Zigzag.reverse (Zigzag.step ⟨Refinement.intoLeftUnit covers roof.2 full⟩))

theorem composeClasses_right_unit (full : Full Written middle) (first : Classes(source,middle)) :
    composeClasses covers full.1.functional first (identityClass (cof := cof) covers middle full) = first := by
  induction first using Quot.ind with
  | mk roof => exact Quot.sound (Zigzag.reverse (Zigzag.step ⟨Refinement.intoRightUnit covers roof.2 full⟩))

theorem composeClasses_assoc {W : Diagram.{m,m,m} J} {finish : Rows (C := C) header.signature W}
    (atTarget : TargetEvaluation.Functional target)
    (a : Classes(source,middle)) (b : Classes(middle,target)) (c : Classes(target,finish)) :
    composeClasses covers atTarget (composeClasses covers functional a b) c =
      composeClasses covers functional a (composeClasses covers atTarget b c) := by
  induction a using Quot.ind with
  | mk first =>
    induction b using Quot.ind with
    | mk next =>
      induction c using Quot.ind with
      | mk last =>
        exact Quot.sound (Zigzag.step
          ⟨Refinement.rebracket covers first.2 next.2 last.2 functional atTarget⟩)

end Quotient

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

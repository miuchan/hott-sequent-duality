import CubicalSignatureAdaptiveCoverLifting
import CubicalSignatureConsequentPullbacks

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

open BoundSides (CubeSub)
open Signature LedgerIteration ConstructorCharts ScheduledTarget
open RawPrefixRecovery.Models (Rows Full)
open DeclarativeRaw.Named (Names)

universe m

namespace CubeLifting

variable {A B T D : Presheaf.{m}} (map : Map A B)

def OnCube {d : Nat} (parameter : B.At d) {extent : Extent d} (boundary : Partial A extent) : Prop :=
  ∀ {e} (sub : CubeSub d e) (visible : extent.holds sub),
    map.apply (boundary.value sub visible) = B.restrict parameter sub

structure Fill {d : Nat} (parameter : B.At d) {extent : Extent d} (boundary : Partial A extent) where
  value : A.At d
  over : map.apply value = parameter
  agrees : ∀ {e} (sub : CubeSub d e) (visible : extent.holds sub),
    A.restrict value sub = boundary.value sub visible

/-- Chosen lifts for each allowed representable CCHM face of the
    underlying carrier map. The selection is made for each problem. -/
def HasFillers (cof : Cofibrations) :=
  ∀ {d : Nat} (extent : Extent d), cof.allows extent →
    ∀ (parameter : B.At d) (boundary : Partial A extent),
      OnCube map parameter boundary → Fill map parameter boundary

def mapPartial {d : Nat} {extent : Extent d} (boundary : Partial A extent) : Partial B extent where
  value sub visible := map.apply (boundary.value sub visible)
  natural sub next first last := (map.natural _ next).trans
    (congrArg map.apply (boundary.natural sub next first last))
  congruent same first last := congrArg map.apply (boundary.congruent same first last)

def identity (A : Presheaf.{m}) (cof : Cofibrations) : HasFillers (Map.identityMap A) cof :=
  fun _ _ parameter _ onCube => ⟨parameter, rfl, fun sub visible => (onCube sub visible).symm⟩

def compose {cof : Cofibrations} {first : Map A B} {next : Map B D}
    (left : HasFillers first cof) (right : HasFillers next cof) : HasFillers (first.thenMap next) cof :=
  fun extent allowed parameter boundary onCube =>
    let upper := right extent allowed parameter (mapPartial first boundary) onCube
    let lower := left extent allowed upper.value boundary (fun sub visible => (upper.agrees sub visible).symm)
    ⟨lower.value, (congrArg next.apply lower.over).trans upper.over, lower.agrees⟩

def pullback {cof : Cofibrations} {main : Map A B} (original : HasFillers main cof)
    (change : Map T B) : HasFillers (main.pullbackProjection change) cof := by
  intro d extent allowed parameter boundary onCube
  let underlying := mapPartial (main.pullbackForget change) boundary
  have exact : OnCube main (change.apply parameter) underlying := by
    intro e sub visible
    exact (boundary.value sub visible).property.trans
      ((congrArg change.apply (onCube sub visible)).trans (change.natural parameter sub).symm)
  let filled := original extent allowed (change.apply parameter) underlying exact
  refine ⟨⟨(parameter, filled.value), filled.over⟩, rfl, ?_⟩
  intro e sub visible
  exact Subtype.ext (Prod.ext (onCube sub visible).symm (filled.agrees sub visible))

end CubeLifting

section DiagramLifting

variable {J : SortCategory.{m,m}} {A B D : Diagram.{m,m,m} J}

/-- The left-leg certificate used below tests every sort and every
    allowed cubical face in its actual underlying diagram. -/
def LeftLeg (cof : Cofibrations) (map : DiagramMap A B) :=
  ∀ i : J.Obj, CubeLifting.HasFillers (map.component i) cof

def LeftLeg.compose {cof : Cofibrations} {first : DiagramMap A B} {next : DiagramMap B D}
    (left : LeftLeg cof first) (right : LeftLeg cof next) : LeftLeg cof (composeMap first next) :=
  fun i => CubeLifting.compose (left i) (right i)

def identity (A : Diagram.{m,m,m} J) : DiagramMap A A where
  component i := Map.identityMap (A.carrier i)
  commutes _ _ := rfl

def LeftLeg.identity (A : Diagram.{m,m,m} J) (cof : Cofibrations) : LeftLeg cof (identity A) :=
  fun i => CubeLifting.identity (A.carrier i) cof

def LeftLeg.pullback {cof : Cofibrations} {main : DiagramMap B D} (original : LeftLeg cof main)
    (change : DiagramMap A D) : LeftLeg cof (DiagramPullback.left change main) :=
  fun i => CubeLifting.pullback (original i) (change.component i)

end DiagramLifting

section Roofs

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J} {cof : Cofibrations} {X Y Z : Diagram.{m,m,m} J}

/-- The underlying diagram span and its actual relative lifting data
    remain fixed when we restrict or glue the operation records. -/
structure Span (cof : Cofibrations) (X Y : Diagram.{m,m,m} J) where
  carrier : Diagram.{m,m,m} J
  left : DiagramMap carrier X
  right : DiagramMap carrier Y
  lifting : LeftLeg cof left

structure Roof (spine : Span cof X Y) (written : Presentation sig)
    (source : Rows (C := C) sig X) (target : Rows (C := C) sig Y) where
  rows : Rows (C := C) sig spine.carrier
  full : Full written rows
  left : DemandInterpretation.Map rows source spine.left
  right : DemandInterpretation.Map rows target spine.right

namespace Roof

variable {written : Presentation sig} {source : Rows (C := C) sig X}
  {middle : Rows (C := C) sig Y} {target : Rows (C := C) sig Z}

def identity (full : Full written source) (cof : Cofibrations) :
    Roof ⟨X, CoverModels.identity X, CoverModels.identity X, LeftLeg.identity X cof⟩ written source source where
  rows := source
  full := full
  left := ⟨id, fun _ _ => rfl, fun _ => rfl⟩
  right := ⟨id, fun _ _ => rfl, fun _ => rfl⟩

variable {firstSpan : Span cof X Y} {nextSpan : Span cof Y Z}
  (first : Roof firstSpan written source middle) (next : Roof nextSpan written middle target)

/-- Composition uses the literal strict pullback of the middle span,
    so the new left leg still carries all the specified face lifts. -/
def composeSpan (first : Span cof X Y) (next : Span cof Y Z) : Span cof X Z where
  carrier := DiagramPullback.diagram first.right next.left
  left := composeMap (DiagramPullback.left first.right next.left) first.left
  right := composeMap (DiagramPullback.right first.right next.left) next.right
  lifting := (LeftLeg.pullback next.lifting first.right).compose first.lifting

def compose (hasRows : TargetEvaluation.Functional middle) :
    Roof (composeSpan firstSpan nextSpan) written source target where
  rows := DemandInterpretation.Pullback.records first.right next.left hasRows
  full := ⟨DemandInterpretation.Pullback.full first.right next.left hasRows first.full.1 next.full.1,
    ConsequentLaws.pullback_computes written first.right next.left hasRows first.full.2 next.full.2⟩
  left := composeRows (DemandInterpretation.Pullback.leftRows first.right next.left hasRows) first.left
  right := composeRows (DemandInterpretation.Pullback.rightRows first.right next.left hasRows) next.right

end Roof

end Roofs

section Cover

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts)
  {cof : Cofibrations} {X Y : Diagram.{m,m,m} J}
  {source : Rows (C := C) header.signature X} {target : Rows (C := C) header.signature Y}
  {spine : Span cof X Y}

set_option hygiene false in
local notation "Written" => (stage (sortEq := sortEq) covers).written
set_option hygiene false in
local notation "At(" level ")" => ((parts level).stage sortEq).written

/-- An overlapping roof gives full local middle rows and two strict
    families of leg maps. Both families use the declared common span. -/
structure LocalRoof (spine : Span cof X Y) (sortEq : DecidableEq J.Obj)
    (source : Rows (C := C) header.signature X) (target : Rows (C := C) header.signature Y) where
  middle : MatchingRows (parts := parts) spine.carrier
  full : ∀ level, Full (At(level)) (middle.atPiece level)
  left : MatchingMaps (parts := parts) (middle.glue covers) source spine.left
  right : MatchingMaps (parts := parts) (middle.glue covers) target spine.right

namespace LocalRoof

variable (pieces : LocalRoof covers spine sortEq source target)

noncomputable def assemble : Roof spine Written source target where
  rows := pieces.middle.glue covers
  full := pieces.middle.glue_full covers pieces.full
  left := pieces.left.glue covers
  right := pieces.right.glue covers

theorem rows_assemble (level : I) :
    restrictRows (parts := parts) level (pieces.assemble covers).rows = pieces.middle.atPiece level :=
  pieces.middle.restrict_glue covers level

theorem left_assemble (level : I) :
    restrictMap (parts := parts) level (pieces.assemble covers).left = pieces.left.atPiece level :=
  pieces.left.restrict_glue covers level

theorem right_assemble (level : I) :
    restrictMap (parts := parts) level (pieces.assemble covers).right = pieces.right.atPiece level :=
  pieces.right.restrict_glue covers level

private theorem glue_cast {W Z : Diagram.{m,m,m} J} {old next : Rows (C := C) header.signature W}
    {finish : Rows (C := C) header.signature Z} {map : DiagramMap W Z} (same : old = next)
    (witness : MatchingMaps (parts := parts) old finish map) :
    (same ▸ witness : MatchingMaps (parts := parts) next finish map).glue covers =
      (same ▸ witness.glue covers : DemandInterpretation.Map next finish map) := by
  cases same
  rfl

noncomputable def restrict (whole : Roof spine Written source target) : LocalRoof covers spine sortEq source target := by
  let middle := MatchingRows.restrict (parts := parts) whole.rows
  have agrees := MatchingRows.glue_restrict covers whole.rows
  exact ⟨middle, (full_iff covers whole.rows).mp whole.full,
    agrees.symm ▸ (MatchingMaps.restrict (parts := parts) whole.left),
    agrees.symm ▸ (MatchingMaps.restrict (parts := parts) whole.right)⟩

private theorem roof_ext {first next : Roof spine Written source target} (rows : first.rows = next.rows)
    (left : HEq first.left next.left) (right : HEq first.right next.right) : first = next := by
  cases first
  cases next
  cases rows
  cases left
  cases right
  rfl

private theorem local_ext {first next : LocalRoof covers spine sortEq source target} (middle : first.middle = next.middle)
    (left : HEq first.left next.left) (right : HEq first.right next.right) : first = next := by
  cases first
  cases next
  cases middle
  cases left
  cases right
  rfl

private theorem cast_heq' {W Z : Diagram.{m,m,m} J} {old next : Rows (C := C) header.signature W}
    {finish : Rows (C := C) header.signature Z} {map : DiagramMap W Z} (same : old = next)
    (witness : DemandInterpretation.Map old finish map) :
    HEq (same ▸ witness : DemandInterpretation.Map next finish map) witness := by
  cases same
  rfl

theorem assemble_restrict (whole : Roof spine Written source target) :
    (restrict covers whole).assemble covers = whole := by
  let exactRows := MatchingRows.glue_restrict covers whole.rows
  apply roof_ext covers exactRows
  · change HEq ((exactRows.symm ▸ MatchingMaps.restrict (parts := parts) whole.left :
      MatchingMaps (parts := parts) ((MatchingRows.restrict (parts := parts) whole.rows).glue covers) source spine.left).glue covers)
      whole.left
    let listed := MatchingMaps.restrict (parts := parts) whole.left
    exact (heq_of_eq (glue_cast covers exactRows.symm listed)).trans
      ((cast_heq' exactRows.symm (listed.glue covers)).trans (heq_of_eq (MatchingMaps.glue_restrict covers whole.left)))
  · change HEq ((exactRows.symm ▸ MatchingMaps.restrict (parts := parts) whole.right :
      MatchingMaps (parts := parts) ((MatchingRows.restrict (parts := parts) whole.rows).glue covers) target spine.right).glue covers)
      whole.right
    let listed := MatchingMaps.restrict (parts := parts) whole.right
    exact (heq_of_eq (glue_cast covers exactRows.symm listed)).trans
      ((cast_heq' exactRows.symm (listed.glue covers)).trans (heq_of_eq (MatchingMaps.glue_restrict covers whole.right)))

private theorem matchingRows_eq {W : Diagram.{m,m,m} J} {first next : MatchingRows (parts := parts) W}
    (same : first.atPiece = next.atPiece) : first = next := by
  cases first
  cases next
  cases same
  rfl

private theorem matchingMaps_eq {W Z : Diagram.{m,m,m} J} {start : Rows (C := C) header.signature W}
    {finish : Rows (C := C) header.signature Z} {map : DiagramMap W Z}
    {first next : MatchingMaps (parts := parts) start finish map} (same : first.atPiece = next.atPiece) : first = next := by
  cases first
  cases next
  cases same
  rfl

private theorem cast_matching_heq {W Z : Diagram.{m,m,m} J} {old next : Rows (C := C) header.signature W}
    {finish : Rows (C := C) header.signature Z} {map : DiagramMap W Z} (same : old = next)
    (witness : MatchingMaps (parts := parts) old finish map) :
    HEq (same ▸ witness : MatchingMaps (parts := parts) next finish map) witness := by
  cases same
  rfl

theorem restrict_assemble : restrict covers (pieces.assemble covers) = pieces := by
  have exactMiddle : MatchingRows.restrict (parts := parts) (pieces.middle.glue covers) = pieces.middle :=
    matchingRows_eq (funext (pieces.middle.restrict_glue covers))
  apply local_ext covers exactMiddle
  · apply (cast_matching_heq (MatchingRows.glue_restrict covers (pieces.assemble covers).rows).symm _).trans
    exact heq_of_eq (matchingMaps_eq (funext (pieces.left.restrict_glue covers)))
  · apply (cast_matching_heq (MatchingRows.glue_restrict covers (pieces.assemble covers).rows).symm _).trans
    exact heq_of_eq (matchingMaps_eq (funext (pieces.right.restrict_glue covers)))

end LocalRoof

section Refinements

variable {secondSpine : Span cof X Y}
    (first : Roof spine Written source target) (next : Roof secondSpine Written source target)

/-- A strict refinement commutes with both legs on their carriers
    and on their actual assigned rows. -/
structure Refinement where
  value : DiagramMap spine.carrier secondSpine.carrier
  carries : DemandInterpretation.Map first.rows next.rows value
  left : composeMap value secondSpine.left = spine.left
  right : composeMap value secondSpine.right = spine.right
  leftRows : ∀ op row, next.left.row (op := op) (carries.row (op := op) row) = first.left.row (op := op) row
  rightRows : ∀ op row, next.right.row (op := op) (carries.row (op := op) row) = first.right.row (op := op) row

structure LocalRefinement where
  value : DiagramMap spine.carrier secondSpine.carrier
  carries : MatchingMaps (parts := parts) first.rows next.rows value
  left : composeMap value secondSpine.left = spine.left
  right : composeMap value secondSpine.right = spine.right
  leftRows : ∀ level op row,
    (restrictMap (parts := parts) level next.left).row (op := op) ((carries.atPiece level).row (op := op) row) =
      (restrictMap (parts := parts) level first.left).row (op := op) row
  rightRows : ∀ level op row,
    (restrictMap (parts := parts) level next.right).row (op := op) ((carries.atPiece level).row (op := op) row) =
      (restrictMap (parts := parts) level first.right).row (op := op) row

def Refinement.restrict (move : Refinement covers first next) : LocalRefinement covers first next where
  value := move.value
  carries := MatchingMaps.restrict (parts := parts) move.carries
  left := move.left
  right := move.right
  leftRows level op row := move.leftRows (OperationReindex.operation header.signature (included (parts := parts) level) op) row
  rightRows level op row := move.rightRows (OperationReindex.operation header.signature (included (parts := parts) level) op) row

noncomputable def LocalRefinement.assemble (move : LocalRefinement covers first next) :
    Refinement covers first next where
  value := move.value
  carries := move.carries.glue covers
  left := move.left
  right := move.right
  leftRows op row := by
    obtain ⟨level, original, rfl⟩ := covers.operation op
    have alignment := congrArg (fun witness : LocalMap (parts := parts) level first.rows next.rows move.value =>
      witness.row (op := original) row) (move.carries.restrict_glue covers level)
    exact (congrArg (next.left.row (op := _)) alignment).trans (move.leftRows level original row)
  rightRows op row := by
    obtain ⟨level, original, rfl⟩ := covers.operation op
    have alignment := congrArg (fun witness : LocalMap (parts := parts) level first.rows next.rows move.value =>
      witness.row (op := original) row) (move.carries.restrict_glue covers level)
    exact (congrArg (next.right.row (op := _)) alignment).trans (move.rightRows level original row)

private theorem Refinement.ext {old new : Refinement covers first next} (map : old.value = new.value)
    (rows : HEq old.carries new.carries) : old = new := by
  cases old
  cases new
  cases map
  cases rows
  rfl

private theorem LocalRefinement.ext {old new : LocalRefinement covers first next}
    (map : old.value = new.value) (rows : HEq old.carries new.carries) : old = new := by
  cases old
  cases new
  cases map
  cases rows
  rfl

theorem Refinement.assemble_restrict (move : Refinement covers first next) :
    (move.restrict covers first next).assemble covers first next = move := by
  apply Refinement.ext covers first next rfl
  exact heq_of_eq (MatchingMaps.glue_restrict (parts := parts) covers move.carries)

theorem LocalRefinement.restrict_assemble (move : LocalRefinement covers first next) :
    ((move.assemble covers first next).restrict covers first next) = move := by
  refine LocalRefinement.ext covers first next (old := (move.assemble covers first next).restrict covers first next)
    (new := move) rfl ?_
  exact heq_of_eq (LocalRoof.matchingMaps_eq (funext (move.carries.restrict_glue covers)))

end Refinements



section Quotient

variable (sortEq cof source target)

abbrev WholeRoof := (span : Span cof X Y) × Roof span Written source target
abbrev OverlapRoof := (span : Span cof X Y) × LocalRoof covers span sortEq source target

set_option hygiene false in
local notation "Whole" => WholeRoof (sortEq := sortEq) covers cof source target
set_option hygiene false in
local notation "Pieces" => OverlapRoof (sortEq := sortEq) covers cof source target

noncomputable def restrictRoof (original : Whole) : Pieces :=
  ⟨original.1, LocalRoof.restrict covers original.2⟩

noncomputable def assembleRoof (pieces : Pieces) : Whole :=
  ⟨pieces.1, pieces.2.assemble covers⟩

theorem assemble_restrict_roof (original : Whole) :
    assembleRoof (sortEq := sortEq) covers cof source target (restrictRoof (sortEq := sortEq) covers cof source target original) = original :=
  congrArg (Sigma.mk original.1) (LocalRoof.assemble_restrict covers original.2)

theorem restrict_assemble_roof (pieces : Pieces) :
    restrictRoof (sortEq := sortEq) covers cof source target (assembleRoof (sortEq := sortEq) covers cof source target pieces) = pieces :=
  congrArg (Sigma.mk pieces.1) (pieces.2.restrict_assemble covers)

def Refines (first next : Whole) : Prop := Nonempty (Refinement covers first.2 next.2)

def RefinesOnPieces (first next : Pieces) : Prop :=
  Nonempty (LocalRefinement covers (first.2.assemble covers) (next.2.assemble covers))

set_option hygiene false in
local notation "View" => restrictRoof (sortEq := sortEq) covers cof source target
set_option hygiene false in
local notation "Realize" => assembleRoof (sortEq := sortEq) covers cof source target

theorem refines_restrict {first next : Whole} (refines : Refines (sortEq := sortEq) covers cof source target first next) :
    RefinesOnPieces (sortEq := sortEq) covers cof source target (View first) (View next) := by
  obtain ⟨move⟩ := refines
  have localMove := move.restrict covers first.2 next.2
  exact ⟨(LocalRoof.assemble_restrict covers first.2).symm ▸
    ((LocalRoof.assemble_restrict covers next.2).symm ▸ localMove)⟩

theorem refines_assemble {first next : Pieces} (refines : RefinesOnPieces (sortEq := sortEq) covers cof source target first next) :
    Refines (sortEq := sortEq) covers cof source target (Realize first) (Realize next) :=
  refines.elim (fun move => ⟨move.assemble covers _ _⟩)

/-- The equivalence generated by strict refinement arrows between
    certified roofs. No fraction calculus is required to form it. -/
inductive Zigzag {T : Type (m+1)} (edge : T → T → Prop) : T → T → Prop where
  | refl (x) : Zigzag edge x x
  | step {x y} : edge x y → Zigzag edge x y
  | reverse {x y} : Zigzag edge x y → Zigzag edge y x
  | trans {x y z} : Zigzag edge x y → Zigzag edge y z → Zigzag edge x z

theorem Zigzag.map {T U : Type (m+1)} {edge : T → T → Prop} {arrow : U → U → Prop}
    (f : T → U) (keeps : ∀ {x y}, edge x y → arrow (f x) (f y)) {x y : T} (path : Zigzag edge x y) :
    Zigzag arrow (f x) (f y) := by
  induction path with
  | refl => exact .refl _
  | step side => exact .step (keeps side)
  | reverse _ ih => exact .reverse ih
  | trans _ _ first next => exact .trans first next

abbrev WholeClasses := Quot (Zigzag (Refines (sortEq := sortEq) covers cof source target))
abbrev OverlapClasses := Quot (Zigzag (RefinesOnPieces (sortEq := sortEq) covers cof source target))

set_option hygiene false in
local notation "WholeQuotient" => WholeClasses (sortEq := sortEq) covers cof source target
set_option hygiene false in
local notation "OverlapQuotient" => OverlapClasses (sortEq := sortEq) covers cof source target

noncomputable def restrictClass : WholeQuotient → OverlapQuotient :=
  Quot.lift (fun roof => Quot.mk _ (View roof))
    (fun _ _ path => Quot.sound (path.map (View) (fun side => refines_restrict (sortEq := sortEq) covers cof source target side)))

noncomputable def assembleClass : OverlapQuotient → WholeQuotient :=
  Quot.lift (fun roof => Quot.mk _ (Realize roof))
    (fun _ _ path => Quot.sound (path.map (Realize) (fun side => refines_assemble (sortEq := sortEq) covers cof source target side)))

theorem assemble_restrict_class (original : WholeQuotient) :
    assembleClass (sortEq := sortEq) covers cof source target (restrictClass (sortEq := sortEq) covers cof source target original) = original := by
  induction original using Quot.ind with
  | mk roof => exact congrArg (Quot.mk _) (assemble_restrict_roof (sortEq := sortEq) covers cof source target roof)

theorem restrict_assemble_class (pieces : OverlapQuotient) :
    restrictClass (sortEq := sortEq) covers cof source target (assembleClass (sortEq := sortEq) covers cof source target pieces) = pieces := by
  induction pieces using Quot.ind with
  | mk roof => exact congrArg (Quot.mk _) (restrict_assemble_roof (sortEq := sortEq) covers cof source target roof)

end Quotient

end Cover

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

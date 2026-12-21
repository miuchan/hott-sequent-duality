import CubicalSignatureCertifiedRoofSourceChange

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CertifiedRoofEndpointChange

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open DeclarativeRaw.Named (Names)
open RoofLocalization (Model Strict Functor Transformation)
open ReflectedEndpointRoofs (mixedPullback mixedLift projectLeft projectRight mixed_square mixed_lift_unique)
open RoofNerves

universe m

namespace Target

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts) (cof : Cofibrations)

set_option hygiene false in
local notation "Models" => Model covers sortEq

set_option hygiene false in
local notation "ModelCat" => RoofLocalization.strictCategory covers sortEq

set_option hygiene false in
local infixl:70 " ≫ₘ " => (ModelCat).thenDo

variable {source lifted target : Models} (coverMap : (ModelCat).Hom lifted target)

set_option hygiene false in
local notation "Small" => wholeCategory covers cof source.rows lifted.rows sortEq

set_option hygiene false in
local notation "Big" => wholeCategory covers cof source.rows target.rows sortEq

private def apex {first last : Models} (roof : WholeRoof (sortEq := sortEq) covers cof first.rows last.rows) : Models :=
  ⟨roof.1.carrier,roof.2.rows,roof.2.full⟩

private def left {first last : Models} (roof : WholeRoof (sortEq := sortEq) covers cof first.rows last.rows) :
    (ModelCat).Hom (apex covers cof roof) first :=
  ⟨roof.1.left,roof.2.left⟩

private def right {first last : Models} (roof : WholeRoof (sortEq := sortEq) covers cof first.rows last.rows) :
    (ModelCat).Hom (apex covers cof roof) last :=
  ⟨roof.1.right,roof.2.right⟩

/-- Postcomposing the right leg changes only the target arrow
    and its actual row function. -/
def pushRoof (roof : (Small).Obj) : (Big).Obj :=
  let over := right covers cof roof ≫ₘ coverMap
  ⟨⟨roof.1.carrier,roof.1.left,over.carrier,roof.1.lifting⟩,
    ⟨roof.2.rows,roof.2.full,roof.2.left,over.rows⟩⟩

def pushArrow {first next : (Small).Obj} (move : (Small).Hom first next) :
    (Big).Hom (pushRoof covers cof coverMap first) (pushRoof covers cof coverMap next) where
  value := move.value
  carries := move.carries
  left := move.left
  right := congrArg (fun arrow => composeMap arrow coverMap.carrier) move.right
  leftRows := move.leftRows
  rightRows op row := congrArg (coverMap.rows.row (op := op)) (move.rightRows op row)

noncomputable def push : Functor (Small) (Big) where
  obj := pushRoof covers cof coverMap
  map := pushArrow covers cof coverMap
  map_id _ := rfl
  map_comp _ _ := rfl

variable (certifies : LeftLeg cof coverMap.carrier)

noncomputable def pullRoof (roof : (Big).Obj) : (Small).Obj :=
  let common := mixedPullback covers (right covers cof roof) coverMap
  let old := projectLeft covers (right covers cof roof) coverMap ≫ₘ left covers cof roof
  let keep := projectRight covers (right covers cof roof) coverMap
  ⟨⟨common.carrier,old.carrier,keep.carrier,
      (ReflectedEndpointRoofs.mixed_left_certified covers cof (right covers cof roof) coverMap certifies).compose roof.1.lifting⟩,
    ⟨common.rows,common.full,old.rows,keep.rows⟩⟩

variable (separated : RowSeparated target.rows)

set_option hygiene false in
local notation "Push" => push covers cof (source := source) coverMap

set_option hygiene false in
local notation "Pull(" roof ")" => pullRoof covers cof coverMap certifies roof

/-- The certified projection of a target pullback retains both
    exact endpoint triangles, including the actual row witnesses. -/
noncomputable def counitArrow (roof : (Big).Obj) : (Big).Hom ((Push).obj (Pull(roof))) roof where
  value := (projectLeft covers (right covers cof roof) coverMap).carrier
  carries := (projectLeft covers (right covers cof roof) coverMap).rows
  left := rfl
  right := congrArg Strict.carrier (mixed_square covers (right covers cof roof) coverMap separated)
  leftRows _ _ := rfl
  rightRows op row := congrArg (fun arrow => arrow.rows.row (op := op) row)
    (mixed_square covers (right covers cof roof) coverMap separated)

noncomputable def counit_certified (roof : (Big).Obj) :
    LeftLeg cof (counitArrow covers cof coverMap certifies separated roof).value :=
  ReflectedEndpointRoofs.mixed_left_certified covers cof (right covers cof roof) coverMap certifies

section HomBijection

variable {smallRoof : (Small).Obj} {bigRoof : (Big).Obj}

private theorem strict_right_square (move : (Big).Hom ((Push).obj smallRoof) bigRoof) :
    (⟨move.value,move.carries⟩ : (ModelCat).Hom (apex covers cof smallRoof) (apex covers cof bigRoof))
      ≫ₘ right covers cof bigRoof = right covers cof smallRoof ≫ₘ coverMap :=
  Strict.ext covers move.right move.rightRows

noncomputable def raise (move : (Big).Hom ((Push).obj smallRoof) bigRoof) :
    (Small).Hom smallRoof (Pull(bigRoof)) := by
  let paired := mixedLift covers (right covers cof bigRoof) coverMap
    (⟨move.value,move.carries⟩ : (ModelCat).Hom (apex covers cof smallRoof) (apex covers cof bigRoof))
    (right covers cof smallRoof) (strict_right_square covers cof coverMap move)
  exact ⟨paired.carrier,paired.rows,move.left,rfl,move.leftRows,fun _ _ => rfl⟩

noncomputable def lower (move : (Small).Hom smallRoof (Pull(bigRoof))) :
    (Big).Hom ((Push).obj smallRoof) bigRoof :=
  (Big).thenDo ((Push).map move) (counitArrow covers cof coverMap certifies separated bigRoof)

include separated in
theorem lower_raise (move : (Big).Hom ((Push).obj smallRoof) bigRoof) :
    lower covers cof coverMap certifies separated (raise covers cof coverMap certifies move) = move := by
  exact WholeHom.ext covers rfl (fun _ _ => rfl)

include separated in
theorem raise_lower (move : (Small).Hom smallRoof (Pull(bigRoof))) :
    raise covers cof coverMap certifies (lower covers cof coverMap certifies separated move) = move := by
  let original : (ModelCat).Hom (apex covers cof smallRoof) (mixedPullback covers (right covers cof bigRoof) coverMap) :=
    ⟨move.value,move.carries⟩
  let old := lower covers cof coverMap certifies separated move
  have same := mixed_lift_unique covers (right covers cof bigRoof) coverMap
    (⟨old.value,old.carries⟩ : (ModelCat).Hom (apex covers cof smallRoof) (apex covers cof bigRoof))
    (right covers cof smallRoof) (strict_right_square covers cof coverMap old) original rfl
    (Strict.ext covers move.right move.rightRows)
  exact WholeHom.ext covers (congrArg Strict.carrier same.symm)
    (fun op row => congrArg (fun arrow => arrow.rows.row (op := op) row) same.symm)

include separated in
theorem lower_injective {one two : (Small).Hom smallRoof (Pull(bigRoof))}
    (same : lower covers cof coverMap certifies separated one = lower covers cof coverMap certifies separated two) :
    one = two :=
  (raise_lower covers cof coverMap certifies separated one).symm.trans
    ((congrArg (raise covers cof coverMap certifies) same).trans (raise_lower covers cof coverMap certifies separated two))

/-- Every strict factorization into a given original target roof
    has a unique map to the actual pullback factorization. -/
theorem factorization_terminal (move : (Big).Hom ((Push).obj smallRoof) bigRoof) :
    ∃ chosen : (Small).Hom smallRoof (Pull(bigRoof)),
      lower covers cof coverMap certifies separated chosen = move ∧
      ∀ next : (Small).Hom smallRoof (Pull(bigRoof)),
        lower covers cof coverMap certifies separated next = move → next = chosen :=
  ⟨raise covers cof coverMap certifies move,lower_raise covers cof coverMap certifies separated move,
    fun _ same => lower_injective covers cof coverMap certifies separated
      (same.trans (lower_raise covers cof coverMap certifies separated move).symm)⟩

end HomBijection

section Adjunction

noncomputable def pullArrow {first next : (Big).Obj} (move : (Big).Hom first next) :
    (Small).Hom (Pull(first)) (Pull(next)) :=
  raise covers cof coverMap certifies ((Big).thenDo (counitArrow covers cof coverMap certifies separated first) move)

theorem lower_pullArrow {first next : (Big).Obj} (move : (Big).Hom first next) :
    lower covers cof coverMap certifies separated (pullArrow covers cof coverMap certifies separated move) =
      (Big).thenDo (counitArrow covers cof coverMap certifies separated first) move :=
  lower_raise covers cof coverMap certifies separated _

theorem lower_precompose {one two : (Small).Obj} {last : (Big).Obj}
    (first : (Small).Hom one two) (next : (Small).Hom two (Pull(last))) :
    lower covers cof coverMap certifies separated ((Small).thenDo first next) =
      (Big).thenDo ((Push).map first) (lower covers cof coverMap certifies separated next) :=
  rfl

theorem lower_postcompose {one : (Small).Obj} {two last : (Big).Obj}
    (first : (Small).Hom one (Pull(two))) (next : (Big).Hom two last) :
    lower covers cof coverMap certifies separated ((Small).thenDo first (pullArrow covers cof coverMap certifies separated next)) =
      (Big).thenDo (lower covers cof coverMap certifies separated first) next :=
  congrArg ((Big).thenDo ((Push).map first)) (lower_pullArrow covers cof coverMap certifies separated next)

/-- Actual pullback on roofs is the natural inverse to certified
    target change on their nerves. The functor uses no certificates
    for the refinement arrows themselves. -/
noncomputable def pull : Functor (Big) (Small) where
  obj := pullRoof covers cof coverMap certifies
  map := pullArrow covers cof coverMap certifies separated
  map_id roof := by
    apply lower_injective covers cof coverMap certifies separated
    exact lower_pullArrow covers cof coverMap certifies separated ((Big).id roof)
  map_comp first next := by
    apply lower_injective covers cof coverMap certifies separated
    exact (lower_pullArrow covers cof coverMap certifies separated ((Big).thenDo first next)).trans
      ((congrArg (fun arrow => (Big).thenDo arrow next)
        (lower_pullArrow covers cof coverMap certifies separated first).symm).trans
        (lower_postcompose covers cof coverMap certifies separated
          (pullArrow covers cof coverMap certifies separated first) next).symm)

set_option hygiene false in
local notation "Pullback" => pull covers cof coverMap certifies separated

/-- The strict comparison from pushforward of the pullback to the
    original roof. Its carriers have the given face fillers. -/
noncomputable def counit :
    Transformation ((Pullback).comp (Push)) (Nerve.identity (Big)) where
  component := counitArrow covers cof coverMap certifies separated
  natural arrow := lower_pullArrow covers cof coverMap certifies separated arrow

noncomputable def unitArrow (roof : (Small).Obj) :
    (Small).Hom roof (Pull((Push).obj roof)) :=
  raise covers cof coverMap certifies ((Big).id ((Push).obj roof))

theorem lower_unit (roof : (Small).Obj) :
    lower covers cof coverMap certifies separated (unitArrow covers cof coverMap certifies roof) =
      (Big).id ((Push).obj roof) :=
  lower_raise covers cof coverMap certifies separated _

noncomputable def unit :
    Transformation (Nerve.identity (Small)) ((Push).comp (Pullback)) where
  component := unitArrow covers cof coverMap certifies
  natural {first next} arrow := by
    apply lower_injective covers cof coverMap certifies separated
    exact (lower_precompose covers cof coverMap certifies separated arrow
      (unitArrow covers cof coverMap certifies next)).trans
      ((congrArg ((Big).thenDo ((Push).map arrow)) (lower_unit covers cof coverMap certifies separated next)).trans
        ((congrArg (fun prior => (Big).thenDo prior ((Push).map arrow))
          (lower_unit covers cof coverMap certifies separated first).symm).trans
          (lower_postcompose covers cof coverMap certifies separated
            (unitArrow covers cof coverMap certifies first) ((Push).map arrow)).symm))

theorem left_triangle (roof : (Small).Obj) :
    (Big).thenDo ((Push).map ((unit covers cof coverMap certifies separated).component roof))
      ((counit covers cof coverMap certifies separated).component ((Push).obj roof)) =
    (Big).id ((Push).obj roof) :=
  lower_unit covers cof coverMap certifies separated roof

theorem right_triangle (roof : (Big).Obj) :
    (Small).thenDo ((unit covers cof coverMap certifies separated).component ((Pullback).obj roof))
      ((Pullback).map ((counit covers cof coverMap certifies separated).component roof)) =
    (Small).id ((Pullback).obj roof) := by
  apply lower_injective covers cof coverMap certifies separated
  exact (lower_postcompose covers cof coverMap certifies separated
    (unitArrow covers cof coverMap certifies ((Pullback).obj roof))
    (counitArrow covers cof coverMap certifies separated roof)).trans
    (congrArg (fun move => (Big).thenDo move (counitArrow covers cof coverMap certifies separated roof))
      (lower_unit covers cof coverMap certifies separated ((Pullback).obj roof)))

/-- Both strict roof nerves compare in all simplicial dimensions,
    by the unit and counit of the actual full-model pullback. -/
noncomputable def unitHomotopy :
    Nerve.SimplicialHomotopy (Nerve.identity (Small)) ((Push).comp (Pullback)) :=
  Nerve.transformationHomotopy (unit covers cof coverMap certifies separated)

noncomputable def counitHomotopy :
    Nerve.SimplicialHomotopy ((Pullback).comp (Push)) (Nerve.identity (Big)) :=
  Nerve.transformationHomotopy (counit covers cof coverMap certifies separated)

end Adjunction

end Target

section StrictAdjunction

universe u v w x y z

/-- Exact inverse hom comparisons for the strict refinement
    categories, with both naturality equations. -/
structure StrictAdjunction {D : SortCategory.{u,v}} {E : SortCategory.{w,x}}
    (F : Functor D E) (G : Functor E D) where
  raise : ∀ {a b}, E.Hom (F.obj a) b → D.Hom a (G.obj b)
  lower : ∀ {a b}, D.Hom a (G.obj b) → E.Hom (F.obj a) b
  lower_raise : ∀ {a b} (arrow : E.Hom (F.obj a) b), lower (raise arrow) = arrow
  raise_lower : ∀ {a b} (arrow : D.Hom a (G.obj b)), raise (lower arrow) = arrow
  pre : ∀ {a a' b} (first : D.Hom a a') (next : D.Hom a' (G.obj b)),
    lower (D.thenDo first next) = E.thenDo (F.map first) (lower next)
  post : ∀ {a b b'} (first : D.Hom a (G.obj b)) (next : E.Hom b b'),
    lower (D.thenDo first (G.map next)) = E.thenDo (lower first) next

namespace StrictAdjunction

variable {D : SortCategory.{u,v}} {E : SortCategory.{w,x}} {K : SortCategory.{y,z}}
  {F : Functor D E} {G : Functor E D} {F' : Functor E K} {G' : Functor K E}

def compose (first : StrictAdjunction F G) (next : StrictAdjunction F' G') :
    StrictAdjunction (F.comp F') (G'.comp G) where
  raise move := first.raise (next.raise move)
  lower move := next.lower (first.lower move)
  lower_raise move :=
    (congrArg next.lower (first.lower_raise (next.raise move))).trans (next.lower_raise move)
  raise_lower move :=
    (congrArg first.raise (next.raise_lower (first.lower move))).trans (first.raise_lower move)
  pre left right :=
    (congrArg next.lower (first.pre left right)).trans (next.pre (F.map left) (first.lower right))
  post left right :=
    (congrArg next.lower (first.post left (G'.map right))).trans (next.post (first.lower left) right)

variable (first : StrictAdjunction F G)

theorem lower_injective {a b} {one two : D.Hom a (G.obj b)} (same : first.lower one = first.lower two) :
    one = two :=
  (first.raise_lower one).symm.trans ((congrArg first.raise same).trans (first.raise_lower two))

def counit (b : E.Obj) : E.Hom (F.obj (G.obj b)) b :=
  first.lower (D.id (G.obj b))

theorem counit_comp {b b' : E.Obj} (move : E.Hom b b') :
    E.thenDo (F.map (G.map move)) (first.counit b') = E.thenDo (first.counit b) move :=
  (first.pre (G.map move) (D.id (G.obj b'))).symm.trans
    ((congrArg first.lower (D.then_id (G.map move))).trans
      ((congrArg first.lower (D.id_then (G.map move)).symm).trans
        (first.post (D.id (G.obj b)) move)))

variable {Other : Functor E D} (next : StrictAdjunction F Other)

def compareAt (b : E.Obj) : D.Hom (G.obj b) (Other.obj b) :=
  next.raise (first.counit b)

theorem compare_lowers (b : E.Obj) :
    next.lower (first.compareAt next b) = first.counit b :=
  next.lower_raise _

/-- Two right adjoints to the same strict roof functor compare
    naturally, using their actual upper and lower maps. -/
def compare : Transformation G Other where
  component := first.compareAt next
  natural {b b'} move := by
    apply next.lower_injective
    exact (next.pre (G.map move) (first.compareAt next b')).trans
      ((congrArg (E.thenDo (F.map (G.map move))) (first.compare_lowers next b')).trans
        ((first.counit_comp move).trans
          ((congrArg (fun earlier => E.thenDo earlier move) (first.compare_lowers next b).symm).trans
            (next.post (first.compareAt next b) move).symm)))

theorem compare_inverse (b : E.Obj) :
    D.thenDo ((first.compare next).component b) ((next.compare first).component b) = D.id (G.obj b) := by
  apply first.lower_injective
  exact (first.pre (first.compareAt next b) (next.compareAt first b)).trans
    ((congrArg (E.thenDo (F.map (first.compareAt next b))) (next.compare_lowers first b)).trans
      ((next.pre (first.compareAt next b) (D.id (Other.obj b))).symm.trans
        ((congrArg next.lower (D.then_id (first.compareAt next b))).trans (first.compare_lowers next b))))

end StrictAdjunction
end StrictAdjunction

section BothEndpoints

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts) (cof : Cofibrations)

set_option hygiene false in
local notation "Models" => Model covers sortEq

set_option hygiene false in
local notation "ModelCat" => RoofLocalization.strictCategory covers sortEq

set_option hygiene false in
local notation "Roofs(" x "," y ")" => wholeCategory covers cof (Model.rows x) (Model.rows y) sortEq

variable {X X' Y Y' : Models}
  (sourceCover : (ModelCat).Hom X' X) (sourceLifts : LeftLeg cof sourceCover.carrier)
  (targetCover : (ModelCat).Hom Y' Y) (targetLifts : LeftLeg cof targetCover.carrier)

set_option hygiene false in
local notation "SourceUp(" y ")" => CertifiedRoofSourceChange.push covers cof (target := y) sourceCover sourceLifts

set_option hygiene false in
local notation "TargetUp(" x ")" => Target.push covers cof (source := x) targetCover

/-- The push functors commute strictly: they compose opposite
    endpoint legs and keep the very same full model rows. -/
theorem pushes_commute :
    (SourceUp(Y')).comp (TargetUp(X)) = (TargetUp(X')).comp (SourceUp(Y)) :=
  rfl

variable (sourceSeparated : RowSeparated X.rows) (targetSeparated : RowSeparated Y.rows)

set_option hygiene false in
local notation "SourceDown(" y ")" =>
  CertifiedRoofSourceChange.pull covers cof (target := y) sourceCover sourceLifts sourceSeparated

set_option hygiene false in
local notation "TargetDown(" x ")" =>
  Target.pull covers cof (source := x) targetCover targetLifts targetSeparated

noncomputable def sourceAdjunction (finish : Models) : StrictAdjunction (SourceUp(finish)) (SourceDown(finish)) where
  raise := CertifiedRoofSourceChange.raise covers cof sourceCover sourceLifts
  lower := CertifiedRoofSourceChange.lower covers cof sourceCover sourceLifts sourceSeparated
  lower_raise := CertifiedRoofSourceChange.lower_raise covers cof sourceCover sourceLifts sourceSeparated
  raise_lower := CertifiedRoofSourceChange.raise_lower covers cof sourceCover sourceLifts sourceSeparated
  pre := CertifiedRoofSourceChange.lower_precompose covers cof sourceCover sourceLifts sourceSeparated
  post := CertifiedRoofSourceChange.lower_postcompose covers cof sourceCover sourceLifts sourceSeparated

noncomputable def targetAdjunction (start : Models) : StrictAdjunction (TargetUp(start)) (TargetDown(start)) where
  raise := Target.raise covers cof targetCover targetLifts
  lower := Target.lower covers cof targetCover targetLifts targetSeparated
  lower_raise := Target.lower_raise covers cof targetCover targetLifts targetSeparated
  raise_lower := Target.raise_lower covers cof targetCover targetLifts targetSeparated
  pre := Target.lower_precompose covers cof targetCover targetLifts targetSeparated
  post := Target.lower_postcompose covers cof targetCover targetLifts targetSeparated

/-- Pull back toward the new target, and then toward the new source. -/
noncomputable def targetThenSource : Functor (Roofs(X,Y)) (Roofs(X',Y')) :=
  (TargetDown(X)).comp (SourceDown(Y'))

/-- Pull back toward the new source, and then toward the new target. -/
noncomputable def sourceThenTarget : Functor (Roofs(X,Y)) (Roofs(X',Y')) :=
  (SourceDown(Y)).comp (TargetDown(X'))

noncomputable def targetThenSourceAdjunction :
    StrictAdjunction ((SourceUp(Y')).comp (TargetUp(X)))
      (targetThenSource covers cof sourceCover sourceLifts targetCover targetLifts sourceSeparated targetSeparated) :=
  (sourceAdjunction covers cof sourceCover sourceLifts sourceSeparated Y').compose
    (targetAdjunction covers cof targetCover targetLifts targetSeparated X)

noncomputable def sourceThenTargetAdjunction :
    StrictAdjunction ((SourceUp(Y')).comp (TargetUp(X)))
      (sourceThenTarget covers cof sourceCover sourceLifts targetCover targetLifts sourceSeparated targetSeparated) :=
  (pushes_commute covers cof sourceCover sourceLifts targetCover).symm ▸
    ((targetAdjunction covers cof targetCover targetLifts targetSeparated X').compose
      (sourceAdjunction covers cof sourceCover sourceLifts sourceSeparated Y))

set_option hygiene false in
local notation "First" => targetThenSource covers cof sourceCover sourceLifts targetCover targetLifts sourceSeparated targetSeparated

set_option hygiene false in
local notation "Second" => sourceThenTarget covers cof sourceCover sourceLifts targetCover targetLifts sourceSeparated targetSeparated

set_option hygiene false in
local notation "FirstAdj" =>
  targetThenSourceAdjunction covers cof sourceCover sourceLifts targetCover targetLifts sourceSeparated targetSeparated

set_option hygiene false in
local notation "SecondAdj" =>
  sourceThenTargetAdjunction covers cof sourceCover sourceLifts targetCover targetLifts sourceSeparated targetSeparated

/-- The two actual full pullback routes have a strict natural
    comparison. Its components use the original paired-row lifts. -/
noncomputable def interchange : Transformation First Second :=
  (FirstAdj).compare (SecondAdj)

noncomputable def reverseInterchange : Transformation Second First :=
  (SecondAdj).compare (FirstAdj)

theorem interchange_inverse (roof : (Roofs(X,Y)).Obj) :
    (Roofs(X',Y')).thenDo
      ((interchange covers cof sourceCover sourceLifts targetCover targetLifts sourceSeparated targetSeparated).component roof)
      ((reverseInterchange covers cof sourceCover sourceLifts targetCover targetLifts sourceSeparated targetSeparated).component roof) =
    (Roofs(X',Y')).id ((First).obj roof) :=
  (FirstAdj).compare_inverse (SecondAdj) roof

theorem reverse_interchange_inverse (roof : (Roofs(X,Y)).Obj) :
    (Roofs(X',Y')).thenDo
      ((reverseInterchange covers cof sourceCover sourceLifts targetCover targetLifts sourceSeparated targetSeparated).component roof)
      ((interchange covers cof sourceCover sourceLifts targetCover targetLifts sourceSeparated targetSeparated).component roof) =
    (Roofs(X',Y')).id ((Second).obj roof) :=
  (SecondAdj).compare_inverse (FirstAdj) roof

/-- Lowering the comparison along the new route recovers the
    original composed counit on actual strict maps. -/
theorem interchange_keeps_original_roof (roof : (Roofs(X,Y)).Obj) :
    (SecondAdj).lower
      ((interchange covers cof sourceCover sourceLifts targetCover targetLifts sourceSeparated targetSeparated).component roof) =
    (FirstAdj).counit roof :=
  (FirstAdj).compare_lowers (SecondAdj) roof

private def certified_of_inverse {A B : Diagram.{m,m,m} J}
    (forward : DiagramMap A B) (backward : DiagramMap B A)
    (backForward : composeMap forward backward = CoverModels.identity A)
    (forwardBack : composeMap backward forward = CoverModels.identity B) : LeftLeg cof forward := by
  intro sort d _ _ parameter boundary over
  refine ⟨(backward.component sort).apply parameter, ?_, ?_⟩
  · exact congrArg (fun map : DiagramMap B B => (map.component sort).apply parameter) forwardBack
  · intro e sub included
    let original := boundary.value sub included
    exact ((backward.component sort).natural parameter sub).trans
      ((congrArg ((backward.component sort).apply (d := e)) (over sub included)).symm.trans
        (congrArg (fun map : DiagramMap A A => (map.component sort).apply original) backForward))

/-- Interchanging the two actual stages is itself certified on the
    common cube geometry since its strictly inverse maps retain it. -/
noncomputable def interchange_certified (roof : (Roofs(X,Y)).Obj) :
    LeftLeg cof ((interchange covers cof sourceCover sourceLifts targetCover targetLifts
      sourceSeparated targetSeparated).component roof).value :=
  certified_of_inverse cof _ _
    (congrArg (fun move => move.value) (interchange_inverse covers cof sourceCover sourceLifts
      targetCover targetLifts sourceSeparated targetSeparated roof))
    (congrArg (fun move => move.value) (reverse_interchange_inverse covers cof sourceCover sourceLifts
      targetCover targetLifts sourceSeparated targetSeparated roof))

noncomputable def interchangeHomotopy : Nerve.SimplicialHomotopy First Second :=
  Nerve.transformationHomotopy (interchange covers cof sourceCover sourceLifts targetCover targetLifts sourceSeparated targetSeparated)

end BothEndpoints

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CertifiedRoofEndpointChange

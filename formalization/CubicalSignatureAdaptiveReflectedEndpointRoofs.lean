import CubicalSignatureFullModelRowReflection

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.ReflectedEndpointRoofs

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open RoofLocalization (Model Strict imageModel collapse Functor Transformation)
open RoofNerves (WholeHom wholeCategory pullback_rows_agree imageModel_separated)
open DeclarativeRaw.Named (Names)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts) (cof : Cofibrations)

set_option hygiene false in
local notation "Models" => Model covers sortEq
set_option hygiene false in
local notation "Cat" => RoofLocalization.strictCategory covers sortEq
set_option hygiene false in
local notation "Written" => (stage (sortEq := sortEq) covers).written
set_option hygiene false in
local notation "Roof(" a "," b ")" => WholeRoof (sortEq := sortEq) covers cof (Model.rows a) (Model.rows b)
set_option hygiene false in
local notation "RoofCat(" a "," b ")" => wholeCategory covers cof (Model.rows a) (Model.rows b) sortEq
set_option hygiene false in
local notation "Image(" a ")" => imageModel covers a

section MixedPullback

variable {a b c : Models} (f : (Cat).Hom a c) (g : (Cat).Hom b c)

set_option hygiene false in
local notation "Functional" => (c.full.1.functional : TargetEvaluation.Functional c.rows)

noncomputable def mixedPullback : Models :=
  ⟨DiagramPullback.diagram f.carrier g.carrier, DemandInterpretation.Pullback.records f.rows g.rows (Functional),
    ⟨DemandInterpretation.Pullback.full f.rows g.rows (Functional) a.full.1 b.full.1,
      ConsequentLaws.pullback_computes (Written) f.rows g.rows (Functional) a.full.2 b.full.2⟩⟩

noncomputable def projectLeft : (Cat).Hom (mixedPullback covers f g) a :=
  ⟨DiagramPullback.left f.carrier g.carrier, DemandInterpretation.Pullback.leftRows f.rows g.rows (Functional)⟩

noncomputable def projectRight : (Cat).Hom (mixedPullback covers f g) b :=
  ⟨DiagramPullback.right f.carrier g.carrier, DemandInterpretation.Pullback.rightRows f.rows g.rows (Functional)⟩

/-- Only the common target of the pullback needs separated rows.
    The two domain models retain their full original row witnesses. -/
theorem mixed_square (separated : RoofNerves.RowSeparated c.rows) :
    (Cat).thenDo (projectLeft covers f g) f = (Cat).thenDo (projectRight covers f g) g :=
  Strict.ext covers (DiagramPullback.commutes f.carrier g.carrier)
    (fun _ row => pullback_rows_agree f.rows g.rows separated row)

noncomputable def mixed_left_certified (lift : LeftLeg cof g.carrier) :
    LeftLeg cof (projectLeft covers f g).carrier :=
  LeftLeg.pullback lift f.carrier

variable {d : Models} (p : (Cat).Hom d a) (q : (Cat).Hom d b)
  (square : (Cat).thenDo p f = (Cat).thenDo q g)

include square in
private theorem carrierSquare : composeMap p.carrier f.carrier = composeMap q.carrier g.carrier :=
  congrArg (fun arrow : (Cat).Hom d c => arrow.carrier) square

noncomputable def mixedLift : (Cat).Hom d (mixedPullback covers f g) :=
  ⟨DiagramPullback.lift f.carrier g.carrier p.carrier q.carrier (carrierSquare covers f g p q square),
    DemandInterpretation.Pullback.liftRows f.rows g.rows (Functional) p.rows q.rows (carrierSquare covers f g p q square)⟩

theorem mixed_lift_left : (Cat).thenDo (mixedLift covers f g p q square) (projectLeft covers f g) = p := rfl

theorem mixed_lift_right : (Cat).thenDo (mixedLift covers f g p q square) (projectRight covers f g) = q := rfl

private theorem mixed_row_eq {op : header.signature.Operation}
    {first next : DemandInterpretation.Pullback.Row (f := f.carrier) (g := g.carrier) (x := a.rows) (y := b.rows) op}
    (left : first.left = next.left) (right : first.right = next.right) : first = next := by
  cases first
  cases next
  cases left
  cases right
  rfl

theorem mixed_lift_unique (other : (Cat).Hom d (mixedPullback covers f g))
    (left : (Cat).thenDo other (projectLeft covers f g) = p)
    (right : (Cat).thenDo other (projectRight covers f g) = q) :
    other = mixedLift covers f g p q square := by
  apply Strict.ext covers
  · exact DiagramPullback.lift_unique f.carrier g.carrier (square := carrierSquare covers f g p q square) other.carrier
      (congrArg (fun arrow : (Cat).Hom d a => arrow.carrier) left)
      (congrArg (fun arrow : (Cat).Hom d b => arrow.carrier) right)
  · intro op entry
    exact mixed_row_eq covers f g
      (congrArg (fun arrow : (Cat).Hom d a => arrow.rows.row (op := op) entry) left)
      (congrArg (fun arrow : (Cat).Hom d b => arrow.rows.row (op := op) entry) right)

end MixedPullback

section Endpoints

variable {a b : Models}

private def apex (roof : Roof(a,b)) : Models := ⟨roof.1.carrier, roof.2.rows, roof.2.full⟩

private def leftLeg (roof : Roof(a,b)) : (Cat).Hom (apex covers cof roof) a := ⟨roof.1.left, roof.2.left⟩

private def rightLeg (roof : Roof(a,b)) : (Cat).Hom (apex covers cof roof) b := ⟨roof.1.right, roof.2.right⟩

/-- Postcompose both legs with the identity-carrier row projections. -/
noncomputable def pushRoof (roof : Roof(a,b)) : Roof(Image(a),Image(b)) :=
  ⟨⟨roof.1.carrier, roof.1.left, roof.1.right, roof.1.lifting⟩,
    ⟨roof.2.rows, roof.2.full, composeRows roof.2.left (collapse covers a).rows, composeRows roof.2.right (collapse covers b).rows⟩⟩

noncomputable def pushMap {first next : Roof(a,b)} (move : WholeHom covers cof a.rows b.rows first next) :
    WholeHom covers cof (Image(a)).rows (Image(b)).rows (pushRoof covers cof first) (pushRoof covers cof next) :=
  ⟨move.value, move.carries, move.left, move.right,
    fun op row => congrArg (collapse covers a).rows.row (move.leftRows op row),
    fun op row => congrArg (collapse covers b).rows.row (move.rightRows op row)⟩

noncomputable def push : Functor (RoofCat(a,b)) (RoofCat(Image(a),Image(b))) where
  obj := pushRoof covers cof
  map := pushMap covers cof
  map_id _ := rfl
  map_comp _ _ := rfl

section Restore

variable (roof : Roof(Image(a),Image(b)))

set_option hygiene false in
local notation "AX" => collapse covers a
set_option hygiene false in
local notation "BX" => collapse covers b
set_option hygiene false in
local notation "M" => apex covers cof roof
set_option hygiene false in
local notation "P" => leftLeg covers cof roof
set_option hygiene false in
local notation "Q" => rightLeg covers cof roof

private noncomputable def firstPullback : Models := mixedPullback covers AX P

private noncomputable def toA : (Cat).Hom (firstPullback covers cof roof) a := projectLeft covers AX P

private noncomputable def toM : (Cat).Hom (firstPullback covers cof roof) M := projectRight covers AX P

private noncomputable def toBImage : (Cat).Hom (firstPullback covers cof roof) (Image(b)) :=
  (Cat).thenDo (toM covers cof roof) Q

private noncomputable def secondPullback : Models := mixedPullback covers (toBImage covers cof roof) BX

private noncomputable def toFirstPullback : (Cat).Hom (secondPullback covers cof roof) (firstPullback covers cof roof) :=
  projectLeft covers (toBImage covers cof roof) BX

private noncomputable def toB : (Cat).Hom (secondPullback covers cof roof) b :=
  projectRight covers (toBImage covers cof roof) BX

private noncomputable def restoreLeft : (Cat).Hom (secondPullback covers cof roof) a :=
  (Cat).thenDo (toFirstPullback covers cof roof) (toA covers cof roof)

/-- Restore the original endpoint witness rows by the two mixed
    pullbacks. The map to the original source is still certified. -/
noncomputable def pullRoof : Roof(a,b) :=
  ⟨⟨(secondPullback covers cof roof).carrier, (restoreLeft covers cof roof).carrier, (toB covers cof roof).carrier,
      (mixed_left_certified covers cof (toBImage covers cof roof) BX (RoofLocalization.collapse_certified covers cof b)).compose
        (mixed_left_certified covers cof AX P roof.1.lifting)⟩,
    ⟨(secondPullback covers cof roof).rows, (secondPullback covers cof roof).full,
      (restoreLeft covers cof roof).rows, (toB covers cof roof).rows⟩⟩

private noncomputable def middleCoordinate : (Cat).Hom (secondPullback covers cof roof) M :=
  (Cat).thenDo (toFirstPullback covers cof roof) (toM covers cof roof)

private theorem left_square :
    (Cat).thenDo (middleCoordinate covers cof roof) P = (Cat).thenDo (restoreLeft covers cof roof) AX :=
  congrArg ((Cat).thenDo (toFirstPullback covers cof roof))
    (mixed_square covers AX P (imageModel_separated covers a)).symm

private theorem right_square :
    (Cat).thenDo (middleCoordinate covers cof roof) Q = (Cat).thenDo (toB covers cof roof) BX :=
  mixed_square covers (toBImage covers cof roof) BX (imageModel_separated covers b)

private theorem sameRows {x y : Models} {f g : (Cat).Hom x y} (same : f = g)
    (op : header.signature.Operation) (row : x.rows.Row op) : f.rows.row (op := op) row = g.rows.row (op := op) row :=
  congrArg (fun arrow => arrow.rows.row (op := op) row) same

/-- Forget the restored endpoint witnesses after pushing forward. -/
noncomputable def counitMap :
    WholeHom covers cof (Image(a)).rows (Image(b)).rows (pushRoof covers cof (pullRoof covers cof roof)) roof :=
  ⟨(middleCoordinate covers cof roof).carrier, (middleCoordinate covers cof roof).rows,
    congrArg Strict.carrier (left_square covers cof roof), congrArg Strict.carrier (right_square covers cof roof),
    sameRows covers (left_square covers cof roof), sameRows covers (right_square covers cof roof)⟩

section Lifts

variable {original : Roof(a,b)}
  (move : WholeHom covers cof (Image(a)).rows (Image(b)).rows (pushRoof covers cof original) roof)

set_option hygiene false in
local notation "Apex" => apex covers cof original
set_option hygiene false in
local notation "OrigLeft" => leftLeg covers cof original
set_option hygiene false in
local notation "OrigRight" => rightLeg covers cof original

private def originalMove : (Cat).Hom Apex M := ⟨move.value, move.carries⟩

private theorem move_left_square :
    (Cat).thenDo (originalMove covers cof roof move) P = (Cat).thenDo OrigLeft AX :=
  Strict.ext covers move.left move.leftRows

private theorem move_right_square :
    (Cat).thenDo (originalMove covers cof roof move) Q = (Cat).thenDo OrigRight BX :=
  Strict.ext covers move.right move.rightRows

private noncomputable def restoreFirst : (Cat).Hom Apex (firstPullback covers cof roof) :=
  mixedLift covers AX P OrigLeft (originalMove covers cof roof move) (move_left_square covers cof roof move).symm

private theorem restoreFirst_square :
    (Cat).thenDo (restoreFirst covers cof roof move) (toBImage covers cof roof) = (Cat).thenDo OrigRight BX :=
  (congrArg (fun arrow => (Cat).thenDo arrow Q)
    (mixed_lift_right covers AX P OrigLeft (originalMove covers cof roof move) (move_left_square covers cof roof move).symm)).trans
      (move_right_square covers cof roof move)

private noncomputable def restoreBoth : (Cat).Hom Apex (secondPullback covers cof roof) :=
  mixedLift covers (toBImage covers cof roof) BX (restoreFirst covers cof roof move) OrigRight
    (restoreFirst_square covers cof roof move)

private theorem restoreBoth_left :
    (Cat).thenDo (restoreBoth covers cof roof move) (restoreLeft covers cof roof) = OrigLeft :=
  (congrArg (fun arrow => (Cat).thenDo arrow (toA covers cof roof))
    (mixed_lift_left covers (toBImage covers cof roof) BX (restoreFirst covers cof roof move) OrigRight
      (restoreFirst_square covers cof roof move))).trans
        (mixed_lift_left covers AX P OrigLeft (originalMove covers cof roof move) (move_left_square covers cof roof move).symm)

private theorem restoreBoth_right :
    (Cat).thenDo (restoreBoth covers cof roof move) (toB covers cof roof) = OrigRight :=
  mixed_lift_right covers (toBImage covers cof roof) BX (restoreFirst covers cof roof move) OrigRight
    (restoreFirst_square covers cof roof move)

/-- Lift a strict refinement to the original endpoints by supplying
    its actual two original leg row functions to the mixed pullbacks. -/
noncomputable def liftMap : WholeHom covers cof a.rows b.rows original (pullRoof covers cof roof) :=
  ⟨(restoreBoth covers cof roof move).carrier, (restoreBoth covers cof roof move).rows,
    congrArg Strict.carrier (restoreBoth_left covers cof roof move), congrArg Strict.carrier (restoreBoth_right covers cof roof move),
    sameRows covers (restoreBoth_left covers cof roof move), sameRows covers (restoreBoth_right covers cof roof move)⟩

end Lifts

section Projection

variable {original : Roof(a,b)}

noncomputable def projectMap (move : WholeHom covers cof a.rows b.rows original (pullRoof covers cof roof)) :
    WholeHom covers cof (Image(a)).rows (Image(b)).rows (pushRoof covers cof original) roof :=
  WholeHom.comp covers (pushMap covers cof move) (counitMap covers cof roof)

theorem project_lift
    (move : WholeHom covers cof (Image(a)).rows (Image(b)).rows (pushRoof covers cof original) roof) :
    projectMap covers cof roof (liftMap covers cof roof move) = move :=
  rfl

/-- The mixed pullback comparison remembers all three actual row
    witnesses, so restoring a projected refinement reads it back exactly. -/
theorem lift_project (move : WholeHom covers cof a.rows b.rows original (pullRoof covers cof roof)) :
    liftMap covers cof roof (projectMap covers cof roof move) = move := by
  apply WholeHom.ext covers
  · apply DiagramMap.ext_components
    intro i d point
    exact Subtype.ext (Prod.ext
      (Subtype.ext (Prod.ext
        (congrArg (fun arrow : DiagramMap original.1.carrier a.carrier => (arrow.component i).apply point) move.left).symm rfl))
      (congrArg (fun arrow : DiagramMap original.1.carrier b.carrier => (arrow.component i).apply point) move.right).symm)
  · intro op row
    exact mixed_row_eq covers (toBImage covers cof roof) BX
      (mixed_row_eq covers AX P (move.leftRows op row).symm rfl) (move.rightRows op row).symm

theorem project_injective {first next : WholeHom covers cof a.rows b.rows original (pullRoof covers cof roof)}
    (same : projectMap covers cof roof first = projectMap covers cof roof next) : first = next :=
  (lift_project covers cof roof first).symm.trans
    ((congrArg (liftMap covers cof roof) same).trans (lift_project covers cof roof next))

end Projection

end Restore
section Adjunction

variable (a b : Models)

set_option hygiene false in
local notation "OrigCat" => RoofCat(a,b)
set_option hygiene false in
local notation "ImageCat" => RoofCat(Image(a),Image(b))
set_option hygiene false in
local notation "Push" => push (sortEq := sortEq) covers cof (a := a) (b := b)

noncomputable def pullMap {first next : (ImageCat).Obj} (move : (ImageCat).Hom first next) :
    (OrigCat).Hom (pullRoof covers cof first) (pullRoof covers cof next) :=
  liftMap covers cof next ((ImageCat).thenDo (counitMap covers cof first) move)

theorem counit_natural {first next : (ImageCat).Obj} (move : (ImageCat).Hom first next) :
    (ImageCat).thenDo (pushMap covers cof (pullMap covers cof a b move)) (counitMap covers cof next) =
      (ImageCat).thenDo (counitMap covers cof first) move :=
  project_lift covers cof next _

noncomputable def pull : Functor ImageCat OrigCat where
  obj := pullRoof covers cof
  map := pullMap covers cof a b
  map_id roof := lift_project covers cof roof ((OrigCat).id (pullRoof covers cof roof))
  map_comp {_ middle target} first next := by
    apply project_injective covers cof target
    exact (counit_natural covers cof a b ((ImageCat).thenDo first next)).trans
      ((congrArg (fun edge => (ImageCat).thenDo edge next) (counit_natural covers cof a b first).symm).trans
        (congrArg ((ImageCat).thenDo (pushMap covers cof (pullMap covers cof a b first)))
          (counit_natural covers cof a b next).symm))

set_option hygiene false in
local notation "Pull" => pull (sortEq := sortEq) covers cof a b

noncomputable def unitMap (roof : (OrigCat).Obj) :
    (OrigCat).Hom roof (pullRoof covers cof (pushRoof covers cof roof)) :=
  liftMap covers cof (pushRoof covers cof roof) ((ImageCat).id (pushRoof covers cof roof))

theorem unit_natural {first next : (OrigCat).Obj} (move : (OrigCat).Hom first next) :
    (OrigCat).thenDo move (unitMap covers cof a b next) =
      (OrigCat).thenDo (unitMap covers cof a b first) (pullMap covers cof a b (pushMap covers cof move)) := by
  apply project_injective covers cof (pushRoof covers cof next)
  have firstUnit : projectMap covers cof (pushRoof covers cof first) (unitMap covers cof a b first) =
      (ImageCat).id (pushRoof covers cof first) := project_lift covers cof _ _
  have nextUnit : projectMap covers cof (pushRoof covers cof next) (unitMap covers cof a b next) =
      (ImageCat).id (pushRoof covers cof next) := project_lift covers cof _ _
  exact (congrArg ((ImageCat).thenDo (pushMap covers cof move)) nextUnit).trans
    ((congrArg (fun edge => (ImageCat).thenDo (pushMap covers cof (unitMap covers cof a b first)) edge)
      (counit_natural covers cof a b (pushMap covers cof move))).trans
       (congrArg (fun edge => (ImageCat).thenDo edge (pushMap covers cof move)) firstUnit)).symm

noncomputable def unit : Transformation (RoofNerves.Nerve.identity OrigCat) ((Push).comp (Pull)) where
  component := unitMap covers cof a b
  natural := unit_natural covers cof a b

noncomputable def counit : Transformation ((Pull).comp (Push)) (RoofNerves.Nerve.identity ImageCat) where
  component := counitMap covers cof
  natural := counit_natural covers cof a b

/-- The original roof nerve and the roof nerve with reflected
    endpoints are simplicial homotopy equivalents. -/
noncomputable def originalHomotopy :
    RoofNerves.Nerve.SimplicialHomotopy (RoofNerves.Nerve.identity OrigCat) ((Push).comp (Pull)) :=
  RoofNerves.Nerve.transformationHomotopy (unit covers cof a b)

noncomputable def reflectedHomotopy :
    RoofNerves.Nerve.SimplicialHomotopy ((Pull).comp (Push)) (RoofNerves.Nerve.identity ImageCat) :=
  RoofNerves.Nerve.transformationHomotopy (counit covers cof a b)

theorem push_unit_counit (roof : (OrigCat).Obj) :
    (ImageCat).thenDo (pushMap covers cof (unitMap covers cof a b roof))
      (counitMap covers cof (pushRoof covers cof roof)) = (ImageCat).id (pushRoof covers cof roof) :=
  project_lift covers cof (pushRoof covers cof roof) _

theorem unit_pull_counit (roof : (ImageCat).Obj) :
    (OrigCat).thenDo (unitMap covers cof a b (pullRoof covers cof roof))
      (pullMap covers cof a b (counitMap covers cof roof)) = (OrigCat).id (pullRoof covers cof roof) := by
  apply project_injective covers cof roof
  exact (congrArg ((ImageCat).thenDo (pushMap covers cof (unitMap covers cof a b (pullRoof covers cof roof))))
      (counit_natural covers cof a b (counitMap covers cof roof))).trans
    (congrArg (fun arrow => (ImageCat).thenDo arrow (counitMap covers cof roof))
      (push_unit_counit covers cof a b (pullRoof covers cof roof)))

end Adjunction

section Certification

private noncomputable def certifyCarrierIso {left right : Diagram.{m,m,m} J}
    (f : DiagramMap left right) (g : DiagramMap right left)
    (forward : composeMap f g = CoverModels.identity left)
    (backward : composeMap g f = CoverModels.identity right) : LeftLeg cof f := by
  intro i d extent allowed parameter boundary onCube
  refine ⟨(g.component i).apply parameter,
    congrArg (fun map : DiagramMap right right => (map.component i).apply parameter) backward, ?_⟩
  intro e sub visible
  exact ((g.component i).natural parameter sub).trans
    ((congrArg (g.component i).apply (onCube sub visible).symm).trans
      (congrArg (fun map : DiagramMap left left => (map.component i).apply (boundary.value sub visible)) forward))

variable (roof : Roof(Image(a),Image(b)))

private noncomputable def carrierSection : DiagramMap roof.1.carrier (pullRoof covers cof roof).1.carrier :=
  let first := DiagramPullback.lift (collapse covers a).carrier roof.1.left roof.1.left
    (CoverModels.identity roof.1.carrier) rfl
  DiagramPullback.lift (toBImage covers cof roof).carrier (collapse covers b).carrier
    first roof.1.right rfl

private theorem carrierSection_counit :
    composeMap (carrierSection covers cof roof) (counitMap covers cof roof).value =
      CoverModels.identity roof.1.carrier :=
  rfl

private theorem counit_carrierSection :
    composeMap (counitMap covers cof roof).value (carrierSection covers cof roof) =
      CoverModels.identity (pullRoof covers cof roof).1.carrier := by
  apply DiagramMap.ext_components
  intro i d point
  exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext point.val.1.property rfl)) point.property.symm)

/-- The counit is a carrier isomorphism and therefore has actual
    certified lifts, even though it can erase duplicate row witnesses. -/
noncomputable def counitCertified : LeftLeg cof (counitMap covers cof roof).value :=
  certifyCarrierIso cof (counitMap covers cof roof).value (carrierSection covers cof roof)
    (counit_carrierSection covers cof roof) (carrierSection_counit covers cof roof)

noncomputable def unitCertified (original : Roof(a,b)) :
    LeftLeg cof (unitMap covers cof a b original).value :=
  certifyCarrierIso cof (carrierSection covers cof (pushRoof covers cof original))
    (counitMap covers cof (pushRoof covers cof original)).value
    (carrierSection_counit covers cof (pushRoof covers cof original))
    (counit_carrierSection covers cof (pushRoof covers cof original))

end Certification

end Endpoints

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.ReflectedEndpointRoofs

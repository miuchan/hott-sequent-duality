import CubicalSignatureRelativeSeedSlices
import CubicalSignatureAdaptiveReflectedEndpointRoofs

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.RelativeSeedSlices.RoofFibres

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open ProfileCompiler (Table)
open ProfileCompiler.Independent
open PrefixLimits
open CoverModels
open RoofNerves (WholeHom wholeCategory)
open RoofLocalization (Functor Model)
open DeclarativeRaw.Named (Names)
open RowImage (Strict)

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts) (cof : Cofibrations) {small : Signature J} {X : Diagram.{m,m,m} J}
  (reduct : Restriction C small header.signature) (seed : RowImage.Rows (small.profile C) X)

set_option hygiene false in
local notation "Written" => (stage (sortEq := sortEq) covers).written
set_option hygiene false in
local notation "Models" => Model covers sortEq
set_option hygiene false in
local notation "Seeds" => Object reduct Written seed
set_option hygiene false in
local notation "BaseCat" => RoofLocalization.strictCategory covers sortEq

def forgetModel (model : Seeds) : Models := ⟨model.carrier, model.rows, model.full⟩

/-- Codomain projection keeps the actual full rows and the underlying
    strict comparison map. It therefore preserves row separation and
    every chosen certified lift of a carrier map. -/
def codomain : Functor (fullCategory reduct Written seed) (BaseCat) where
  obj := forgetModel covers reduct seed
  map move := ⟨move.val.1, move.val.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def codomain_certified {a b : Seeds} (move : Object.Hom a b) (lifting : LeftLeg cof move.val.1) :
    LeftLeg cof ((codomain covers reduct seed).map move).carrier :=
  lifting

private theorem strict_eq {P Q : Diagram.{m,m,m} J} {profile : SupportBoundRowChain.{m,m,m,m,m,m,m} C}
    {one : RowImage.Rows profile P} {two : RowImage.Rows profile Q} {first next : Strict one two}
    (carrier : first.1 = next.1)
    (rows : ∀ op row, first.2.row (op := op) row = next.2.row (op := op) row) : first = next := by
  cases first with
  | mk f rowF =>
    cases next with
    | mk g rowG =>
      change f = g at carrier
      subst g
      cases rowF with
      | mk inputs firstIn firstOut =>
        cases rowG with
        | mk outputs nextIn nextOut =>
          have same : @inputs = @outputs := funext fun op => funext (rows op)
          cases same
          rfl

section FixedEndpoints

variable (a b : Seeds)

set_option hygiene false in
local notation "Base" => wholeCategory covers cof a.rows b.rows sortEq

private def leftMap (roof : (Base).Obj) : Strict roof.2.rows a.rows :=
  ⟨roof.1.left, roof.2.left⟩

private def rightMap (roof : (Base).Obj) : Strict roof.2.rows b.rows :=
  ⟨roof.1.right, roof.2.right⟩

private def apexMap {first next : (Base).Obj} (move : (Base).Hom first next) :
    Strict first.2.rows next.2.rows :=
  ⟨move.value, move.carries⟩

private theorem left_triangle {first next : (Base).Obj} (move : (Base).Hom first next) :
    (apexMap covers cof reduct seed a b move).thenMap (leftMap covers cof reduct seed a b next) =
      leftMap covers cof reduct seed a b first :=
  strict_eq move.left move.leftRows

private theorem right_triangle {first next : (Base).Obj} (move : (Base).Hom first next) :
    (apexMap covers cof reduct seed a b move).thenMap (rightMap covers cof reduct seed a b next) =
      rightMap covers cof reduct seed a b first :=
  strict_eq move.right move.rightRows

/-- The literal fibre of a roof over two given seed arrows.
    Each seed assignment is an actual strict map into the reduct. -/
structure Lift (roof : (Base).Obj) where
  unit : Strict seed (reduct.rows roof.2.rows)
  left : unit.thenMap (reduct.strict (leftMap covers cof reduct seed a b roof)) = a.unit
  right : unit.thenMap (reduct.strict (rightMap covers cof reduct seed a b roof)) = b.unit

namespace Lift

variable {first next last : (Base).Obj}

private theorem ext {p q : Lift covers cof reduct seed a b first} (same : p.unit = q.unit) : p = q := by
  cases p
  cases q
  cases same
  rfl

noncomputable def push (move : (Base).Hom first next) (old : Lift covers cof reduct seed a b first) :
    Lift covers cof reduct seed a b next where
  unit := old.unit.thenMap (reduct.strict (apexMap covers cof reduct seed a b move))
  left :=
    (congrArg old.unit.thenMap ((reduct.strict_comp _ _).symm.trans
      (congrArg reduct.strict (left_triangle covers cof reduct seed a b move)))).trans old.left
  right :=
    (congrArg old.unit.thenMap ((reduct.strict_comp _ _).symm.trans
      (congrArg reduct.strict (right_triangle covers cof reduct seed a b move)))).trans old.right

theorem push_id (old : Lift covers cof reduct seed a b first) :
    push covers cof reduct seed a b ((Base).id first) old = old := by
  apply ext covers cof reduct seed a b
  exact congrArg old.unit.thenMap (reduct.strict_id first.2.rows)

theorem push_comp (one : (Base).Hom first next) (two : (Base).Hom next last)
    (old : Lift covers cof reduct seed a b first) :
    push covers cof reduct seed a b ((Base).thenDo one two) old =
      push covers cof reduct seed a b two (push covers cof reduct seed a b one old) := by
  apply ext covers cof reduct seed a b
  exact congrArg old.unit.thenMap (reduct.strict_comp (apexMap covers cof reduct seed a b one) (apexMap covers cof reduct seed a b two))

end Lift

/-- The category of elements of the literal seed lift family. -/
noncomputable def elements : SortCategory.{m+1,m} where
  Obj := (roof : (Base).Obj) × Lift covers cof reduct seed a b roof
  Hom first next := {move : (Base).Hom first.1 next.1 // Lift.push covers cof reduct seed a b move first.2 = next.2}
  id first := ⟨(Base).id first.1, Lift.push_id covers cof reduct seed a b first.2⟩
  thenDo one two := ⟨(Base).thenDo one.val two.val,
    (Lift.push_comp covers cof reduct seed a b one.val two.val _).trans
      ((congrArg (Lift.push covers cof reduct seed a b two.val) one.property).trans two.property)⟩
  id_then _ := Subtype.ext rfl
  then_id _ := Subtype.ext rfl
  assoc _ _ _ := Subtype.ext rfl

set_option hygiene false in
local notation "Elements" => elements (sortEq := sortEq) covers cof reduct seed a b

noncomputable def project : Functor (Elements) (Base) where
  obj := Sigma.fst
  map := Subtype.val
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Each actual refinement lifts uniquely from a specified source
    seed lift. This is the discrete opfibration over the ambient roofs. -/
noncomputable def opcartesian (source : (Elements).Obj) {target : (Base).Obj} (move : (Base).Hom source.1 target) :
    (Elements).Hom source ⟨target, Lift.push covers cof reduct seed a b move source.2⟩ :=
  ⟨move, rfl⟩

theorem unique_forward_lift {source : (Elements).Obj} {target : (Base).Obj}
    (move : (Base).Hom source.1 target) (other : Lift covers cof reduct seed a b target)
    (lifted : (Elements).Hom source ⟨target, other⟩) (underlying : lifted.val = move) :
    other = Lift.push covers cof reduct seed a b move source.2 :=
  underlying ▸ lifted.property.symm

theorem unique_lift_map {first next : (Elements).Obj} {f g : (Elements).Hom first next}
    (same : f.val = g.val) : f = g :=
  Subtype.ext same

/-- Over the identity refinement the strict fibre is discrete and
    distinguishes even the choice of actual seed row map. -/
theorem equal_iff_identity_fibre {roof : (Base).Obj} (p q : Lift covers cof reduct seed a b roof) :
    p = q ↔ ∃ move : (Elements).Hom ⟨roof,p⟩ ⟨roof,q⟩, move.val = (Base).id roof := by
  constructor
  · intro same
    subst q
    exact ⟨(Elements).id ⟨roof,p⟩, rfl⟩
  · rintro ⟨move, same⟩
    exact (Lift.push_id covers cof reduct seed a b p).symm.trans ((congrArg (fun arrow =>
      Lift.push covers cof reduct seed a b arrow p) same.symm).trans move.property)

section Cartesian

variable {first next : (Base).Obj} (move : (Base).Hom first next)

set_option hygiene false in
local notation "Through" => reduct.strict (apexMap covers cof reduct seed a b move)

/-- A comparison lifts seed maps uniquely when its action on all
    actual strict maps from the original seed has an inverse. -/
structure SeedBijection where
  inverse : Strict seed (reduct.rows next.2.rows) → Strict seed (reduct.rows first.2.rows)
  push_inverse : ∀ fromNext, (inverse fromNext).thenMap (Through) = fromNext
  inverse_push : ∀ fromFirst, inverse (fromFirst.thenMap (Through)) = fromFirst

variable (bijection : SeedBijection covers cof reduct seed a b move)

noncomputable def pull (assigned : Lift covers cof reduct seed a b next) : Lift covers cof reduct seed a b first where
  unit := bijection.inverse assigned.unit
  left :=
    (congrArg (bijection.inverse assigned.unit).thenMap
      ((congrArg reduct.strict (left_triangle covers cof reduct seed a b move)).symm.trans (reduct.strict_comp _ _))).trans
      ((congrArg (fun maps => maps.thenMap (reduct.strict (leftMap covers cof reduct seed a b next)))
        (bijection.push_inverse assigned.unit)).trans assigned.left)
  right :=
    (congrArg (bijection.inverse assigned.unit).thenMap
      ((congrArg reduct.strict (right_triangle covers cof reduct seed a b move)).symm.trans (reduct.strict_comp _ _))).trans
      ((congrArg (fun maps => maps.thenMap (reduct.strict (rightMap covers cof reduct seed a b next)))
        (bijection.push_inverse assigned.unit)).trans assigned.right)

theorem push_pull (assigned : Lift covers cof reduct seed a b next) :
    Lift.push covers cof reduct seed a b move (pull covers cof reduct seed a b move bijection assigned) = assigned :=
  Lift.ext covers cof reduct seed a b (bijection.push_inverse assigned.unit)

theorem pull_push (assigned : Lift covers cof reduct seed a b first) :
    pull covers cof reduct seed a b move bijection (Lift.push covers cof reduct seed a b move assigned) = assigned :=
  Lift.ext covers cof reduct seed a b (bijection.inverse_push assigned.unit)

noncomputable def cartesian (assigned : Lift covers cof reduct seed a b next) :
    (Elements).Hom ⟨first, pull covers cof reduct seed a b move bijection assigned⟩ ⟨next,assigned⟩ :=
  ⟨move, push_pull covers cof reduct seed a b move bijection assigned⟩

/-- Under this exact bijection hypothesis, the specified backward lift
    enjoys the cartesian factorization property over every base arrow. -/
theorem cartesian_factor {source : (Elements).Obj} (assigned : Lift covers cof reduct seed a b next)
    (earlier : (Base).Hom source.1 first) (lifted : (Elements).Hom source ⟨next,assigned⟩)
    (triangle : (Base).thenDo earlier move = lifted.val) :
    ∃ factor : (Elements).Hom source ⟨first, pull covers cof reduct seed a b move bijection assigned⟩,
      factor.val = earlier ∧ (Elements).thenDo factor (cartesian covers cof reduct seed a b move bijection assigned) = lifted ∧
      ∀ other : (Elements).Hom source ⟨first, pull covers cof reduct seed a b move bijection assigned⟩,
        other.val = earlier → other = factor := by
  have pushed : Lift.push covers cof reduct seed a b move (Lift.push covers cof reduct seed a b earlier source.2) = assigned :=
    (Lift.push_comp covers cof reduct seed a b earlier move source.2).symm.trans
      ((congrArg (fun arrow => Lift.push covers cof reduct seed a b arrow source.2) triangle).trans lifted.property)
  have chosen : Lift.push covers cof reduct seed a b earlier source.2 =
      pull covers cof reduct seed a b move bijection assigned :=
    (pull_push covers cof reduct seed a b move bijection _).symm.trans
      (congrArg (pull covers cof reduct seed a b move bijection) pushed)
  exact ⟨⟨earlier,chosen⟩, rfl, Subtype.ext triangle, fun _ same => Subtype.ext same⟩

end Cartesian

/-- The usual seeded roof before forgetting any witness or chosen lift. -/
structure DirectRoof where
  apex : Seeds
  left : Object.Hom apex a
  right : Object.Hom apex b
  certified : LeftLeg cof left.val.1

noncomputable def encode (roof : DirectRoof covers cof reduct seed a b) : (Elements).Obj :=
  ⟨⟨⟨roof.apex.carrier, roof.left.val.1, roof.right.val.1, roof.certified⟩,
      ⟨roof.apex.rows, roof.apex.full, roof.left.val.2, roof.right.val.2⟩⟩,
    ⟨roof.apex.unit, roof.left.property, roof.right.property⟩⟩

noncomputable def decode (element : (Elements).Obj) : DirectRoof covers cof reduct seed a b where
  apex := ⟨element.1.1.carrier, element.1.2.rows, element.1.2.full, element.2.unit⟩
  left := ⟨leftMap covers cof reduct seed a b element.1, element.2.left⟩
  right := ⟨rightMap covers cof reduct seed a b element.1, element.2.right⟩
  certified := element.1.1.lifting

theorem encode_decode (element : (Elements).Obj) :
    encode covers cof reduct seed a b (decode covers cof reduct seed a b element) = element := rfl

theorem decode_encode (roof : DirectRoof covers cof reduct seed a b) :
    decode covers cof reduct seed a b (encode covers cof reduct seed a b roof) = roof := rfl

structure DirectRefinement (first next : DirectRoof covers cof reduct seed a b) where
  arrow : Object.Hom first.apex next.apex
  left : Object.compose arrow next.left = first.left
  right : Object.compose arrow next.right = first.right

variable {first next : DirectRoof covers cof reduct seed a b}

noncomputable def encode_refinement (move : DirectRefinement covers cof reduct seed a b first next) :
    (Elements).Hom (encode covers cof reduct seed a b first) (encode covers cof reduct seed a b next) := by
  let left := congrArg Subtype.val move.left
  let right := congrArg Subtype.val move.right
  refine ⟨⟨move.arrow.val.1, move.arrow.val.2, congrArg Sigma.fst left, congrArg Sigma.fst right, ?_, ?_⟩, ?_⟩
  · intro op row
    exact congrArg (fun map : Strict first.apex.rows a.rows => map.2.row (op := op) row) left
  · intro op row
    exact congrArg (fun map : Strict first.apex.rows b.rows => map.2.row (op := op) row) right
  · exact Lift.ext covers cof reduct seed a b move.arrow.property

noncomputable def decode_refinement
    (move : (Elements).Hom (encode covers cof reduct seed a b first) (encode covers cof reduct seed a b next)) :
    DirectRefinement covers cof reduct seed a b first next where
  arrow := ⟨apexMap covers cof reduct seed a b move.val, congrArg Lift.unit move.property⟩
  left := Subtype.ext (left_triangle covers cof reduct seed a b move.val)
  right := Subtype.ext (right_triangle covers cof reduct seed a b move.val)

/-- Morphisms in the element category are exactly the original
    strict seeded roof refinements, retaining both row triangles. -/
theorem encode_decode_refinement
    (move : (Elements).Hom (encode covers cof reduct seed a b first) (encode covers cof reduct seed a b next)) :
    encode_refinement covers cof reduct seed a b (decode_refinement covers cof reduct seed a b move) = move := rfl

theorem decode_encode_refinement (move : DirectRefinement covers cof reduct seed a b first next) :
    decode_refinement covers cof reduct seed a b (encode_refinement covers cof reduct seed a b move) = move := rfl

noncomputable def directCategory (sortEq : DecidableEq J.Obj)
    (a b : Seeds) : SortCategory.{m+1,m} where
  Obj := DirectRoof covers cof reduct seed a b
  Hom := DirectRefinement covers cof reduct seed a b
  id roof := ⟨Object.identity roof.apex, rfl, rfl⟩
  thenDo first next :=
    ⟨Object.compose first.arrow next.arrow,
      (congrArg (Object.compose first.arrow) next.left).trans first.left,
      (congrArg (Object.compose first.arrow) next.right).trans first.right⟩
  id_then _ := rfl
  then_id _ := rfl
  assoc _ _ _ := rfl

noncomputable def directToElements : Functor (directCategory covers cof reduct seed sortEq a b) (Elements) where
  obj := encode covers cof reduct seed a b
  map := encode_refinement covers cof reduct seed a b
  map_id _ := rfl
  map_comp _ _ := rfl

noncomputable def elementsToDirect : Functor (Elements) (directCategory covers cof reduct seed sortEq a b) where
  obj := decode covers cof reduct seed a b
  map {first next} arrow := decode_refinement covers cof reduct seed a b
    (first := decode covers cof reduct seed a b first) (next := decode covers cof reduct seed a b next) arrow
  map_id _ := rfl
  map_comp _ _ := rfl

theorem direct_roundtrip :
    (directToElements (sortEq := sortEq) covers cof reduct seed a b).comp
      (elementsToDirect (sortEq := sortEq) covers cof reduct seed a b) =
      RoofNerves.Nerve.identity (directCategory covers cof reduct seed sortEq a b) := rfl

theorem elements_roundtrip :
    (elementsToDirect (sortEq := sortEq) covers cof reduct seed a b).comp
      (directToElements (sortEq := sortEq) covers cof reduct seed a b) =
      RoofNerves.Nerve.identity (Elements) := rfl

end FixedEndpoints

section IndexedPullback

open ReflectedEndpointRoofs (mixedPullback mixed_square mixed_left_certified projectLeft projectRight mixedLift mixed_lift_left
  mixed_lift_right mixed_lift_unique)

variable {Label : Type m} (lookup : Label → header.signature.Constructor)
  (original : RowImage.Rows ((OperationReindex.indexed header.signature lookup).profile C) X)

set_option hygiene false in
local notation "Restriction" => RelativeSeedSlices.Restriction.indexed (C := C) (big := header.signature) lookup
set_option hygiene false in
local notation "SeedObj" => Object (Restriction) Written original

variable {p q r : SeedObj} (f : Object.Hom p r) (g : Object.Hom q r)

set_option hygiene false in
local notation "First" => (codomain covers (Restriction) original).map f
set_option hygiene false in
local notation "Next" => (codomain covers (Restriction) original).map g
set_option hygiene false in
local notation "Joined" => mixedPullback covers (First) (Next)

private theorem seed_carrier_square :
    composeMap p.unit.1 f.val.1 = composeMap q.unit.1 g.val.1 :=
  congrArg Sigma.fst (f.property.trans g.property.symm)

/-- Each retained operation reads the actual pair of endpoint rows.
    No finite arity or enumeration is needed for the indexed reduct. -/
noncomputable def pairedUnit : Strict original ((Restriction).rows (Joined).rows) where
  fst := DiagramPullback.lift f.val.1 g.val.1 p.unit.1 q.unit.1 (seed_carrier_square covers lookup original f g)
  snd := {
    row {op} row :=
      ⟨p.unit.2.row (op := op) row, q.unit.2.row (op := op) row, fun slot => by
        have left := congrArg (f.val.1.component _).apply (p.unit.2.input row slot)
        have right := congrArg (g.val.1.component _).apply (q.unit.2.input row slot)
        have agrees := congrArg (fun map : DiagramMap X r.carrier => (map.component _).apply (original.input row slot))
          (seed_carrier_square covers lookup original f g)
        exact left.trans (agrees.trans right.symm)⟩
    input row slot := Subtype.ext (Prod.ext (p.unit.2.input row slot) (q.unit.2.input row slot))
    output row := Subtype.ext (Prod.ext (p.unit.2.output row) (q.unit.2.output row)) }

noncomputable def pullbackObject : SeedObj :=
  ⟨(Joined).carrier, (Joined).rows, (Joined).full, pairedUnit covers lookup original f g⟩

noncomputable def pullbackLeft : Object.Hom (pullbackObject covers lookup original f g) p :=
  ⟨⟨(projectLeft covers (First) (Next)).carrier, (projectLeft covers (First) (Next)).rows⟩, rfl⟩

noncomputable def pullbackRight : Object.Hom (pullbackObject covers lookup original f g) q :=
  ⟨⟨(projectRight covers (First) (Next)).carrier, (projectRight covers (First) (Next)).rows⟩, rfl⟩

theorem forget_pullback : forgetModel covers (Restriction) original (pullbackObject covers lookup original f g) = Joined :=
  rfl

theorem pullback_square (separated : RowImage.Separated r.rows) :
    Object.compose (pullbackLeft covers lookup original f g) f =
      Object.compose (pullbackRight covers lookup original f g) g := by
  apply Subtype.ext
  have agrees := mixed_square covers (First) (Next) separated
  exact congrArg (fun map => (⟨map.carrier, map.rows⟩ : Strict (Joined).rows r.rows)) agrees

noncomputable def pullback_certified (lifting : LeftLeg cof g.val.1) :
    LeftLeg cof (pullbackLeft covers lookup original f g).val.1 :=
  mixed_left_certified covers cof (First) (Next) lifting

private theorem pair_eq {op : header.signature.Operation}
    {first next : DemandInterpretation.Pullback.Row (f := f.val.1) (g := g.val.1) (x := p.rows) (y := q.rows) op}
    (sameLeft : first.left = next.left) (sameRight : first.right = next.right) : first = next := by
  cases first
  cases next
  cases sameLeft
  cases sameRight
  rfl

theorem pullback_separated (left : RowImage.Separated p.rows) (right : RowImage.Separated q.rows) :
    RowImage.Separated (pullbackObject covers lookup original f g).rows := by
  intro op first next same
  apply pair_eq covers lookup original f g
  · exact left first.left next.left (fun slot => congrArg (fun pair => pair.val.1) (same slot))
  · exact right first.right next.right (fun slot => congrArg (fun pair => pair.val.2) (same slot))

section Universal

variable {walk : SeedObj} (toLeft : Object.Hom walk p) (toRight : Object.Hom walk q)
  (agrees : Object.compose toLeft f = Object.compose toRight g)

set_option hygiene false in
local notation "ToLeft" => (codomain covers (Restriction) original).map toLeft
set_option hygiene false in
local notation "ToRight" => (codomain covers (Restriction) original).map toRight

include agrees in
private theorem base_triangle :
    (BaseCat).thenDo (ToLeft) (First) = (BaseCat).thenDo (ToRight) (Next) :=
  congrArg ((codomain covers (Restriction) original).map) agrees

private noncomputable def ambientLift : (BaseCat).Hom (forgetModel covers (Restriction) original walk) (Joined) :=
  mixedLift covers (First) (Next) (ToLeft) (ToRight) (base_triangle covers lookup original f g toLeft toRight agrees)

/-- A strict commuting cone into the two seeded models lifts to the
    ambient pullback and carries its original seed map strictly. -/
noncomputable def pullbackLift (left : RowImage.Separated p.rows) (right : RowImage.Separated q.rows) :
    Object.Hom walk (pullbackObject covers lookup original f g) where
  val := ⟨(ambientLift covers lookup original f g toLeft toRight agrees).carrier,
    (ambientLift covers lookup original f g toLeft toRight agrees).rows⟩
  property := by
    apply Strict.ext ((Restriction).separated _ (pullback_separated covers lookup original f g left right))
    let lift := ambientLift covers lookup original f g toLeft toRight agrees
    let projectionL := projectLeft covers (First) (Next)
    let projectionR := projectRight covers (First) (Next)
    have pairedLeft : (BaseCat).thenDo lift projectionL = ToLeft :=
      mixed_lift_left covers (First) (Next) (ToLeft) (ToRight) (base_triangle covers lookup original f g toLeft toRight agrees)
    have pairedRight : (BaseCat).thenDo lift projectionR = ToRight :=
      mixed_lift_right covers (First) (Next) (ToLeft) (ToRight) (base_triangle covers lookup original f g toLeft toRight agrees)
    exact DiagramPullback.lift_unique f.val.1 g.val.1 (square := seed_carrier_square covers lookup original f g)
      (composeMap walk.unit.1 lift.carrier)
      ((congrArg (fun arrow : (BaseCat).Hom (forgetModel covers (Restriction) original walk)
        (forgetModel covers (Restriction) original p) => composeMap walk.unit.1 arrow.carrier) pairedLeft).trans
          (congrArg Sigma.fst toLeft.property))
      ((congrArg (fun arrow : (BaseCat).Hom (forgetModel covers (Restriction) original walk)
        (forgetModel covers (Restriction) original q) => composeMap walk.unit.1 arrow.carrier) pairedRight).trans
          (congrArg Sigma.fst toRight.property))

theorem pullback_lift_left (left : RowImage.Separated p.rows) (right : RowImage.Separated q.rows) :
    Object.compose (pullbackLift covers lookup original f g toLeft toRight agrees left right)
      (pullbackLeft covers lookup original f g) = toLeft := rfl

theorem pullback_lift_right (left : RowImage.Separated p.rows) (right : RowImage.Separated q.rows) :
    Object.compose (pullbackLift covers lookup original f g toLeft toRight agrees left right)
      (pullbackRight covers lookup original f g) = toRight := rfl

/-- The seeded pullback is created by codomain: the ambient factor
    uniquely preserves the literal seed arrow. -/
theorem pullback_lift_unique (left : RowImage.Separated p.rows) (right : RowImage.Separated q.rows)
    (other : Object.Hom walk (pullbackObject covers lookup original f g))
    (keepsLeft : Object.compose other (pullbackLeft covers lookup original f g) = toLeft)
    (keepsRight : Object.compose other (pullbackRight covers lookup original f g) = toRight) :
    other = pullbackLift covers lookup original f g toLeft toRight agrees left right := by
  apply Subtype.ext
  have unique := mixed_lift_unique covers (First) (Next) (ToLeft) (ToRight)
    (base_triangle covers lookup original f g toLeft toRight agrees)
    ((codomain covers (Restriction) original).map other)
    (congrArg ((codomain covers (Restriction) original).map) keepsLeft)
    (congrArg ((codomain covers (Restriction) original).map) keepsRight)
  exact congrArg (fun arrow => (⟨arrow.carrier, arrow.rows⟩ : Strict walk.rows (Joined).rows)) unique

end Universal

end IndexedPullback

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.RelativeSeedSlices.RoofFibres

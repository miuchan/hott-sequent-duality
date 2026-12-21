import CubicalSignatureAdaptiveRoofInversion

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open RawPrefixRecovery.Models (Rows Full)
open DeclarativeRaw.Named (Names)

universe m u v w x z k

structure Functor (D : SortCategory.{u,v}) (E : SortCategory.{w,x}) where
  obj : D.Obj → E.Obj
  map : ∀ {a b}, D.Hom a b → E.Hom (obj a) (obj b)
  map_id : ∀ a, map (D.id a) = E.id (obj a)
  map_comp : ∀ {a b c} (first : D.Hom a b) (next : D.Hom b c),
    map (D.thenDo first next) = E.thenDo (map first) (map next)

namespace Functor

def comp {D : SortCategory.{u,v}} {E : SortCategory.{w,x}} {T : SortCategory.{z,k}}
    (first : Functor D E) (next : Functor E T) : Functor D T where
  obj := next.obj ∘ first.obj
  map arrow := next.map (first.map arrow)
  map_id a := (congrArg next.map (first.map_id a)).trans (next.map_id (first.obj a))
  map_comp f g := (congrArg next.map (first.map_comp f g)).trans (next.map_comp (first.map f) (first.map g))

theorem ext {D : SortCategory.{u,v}} {E : SortCategory.{w,x}} {first next : Functor D E}
    (objects : first.obj = next.obj) (arrows : HEq (@first.map) (@next.map)) : first = next := by
  cases first
  cases next
  cases objects
  cases arrows
  rfl

theorem ext_pointwise {D : SortCategory.{u,v}} {E : SortCategory.{w,x}} {first next : Functor D E}
    (objects : ∀ i, first.obj i = next.obj i)
    (arrows : ∀ {i j} (arrow : D.Hom i j), HEq (first.map arrow) (next.map arrow)) : first = next := by
  cases first with
  | mk sourceObj sourceMap sourceId sourceComp =>
    cases next with
    | mk targetObj targetMap targetId targetComp =>
      have same : sourceObj = targetObj := funext objects
      cases same
      have maps : @sourceMap = @targetMap := by
        funext i j arrow
        exact eq_of_heq (arrows arrow)
      cases maps
      rfl

end Functor

structure Inverse {E : SortCategory.{w,x}} {a b : E.Obj} (arrow : E.Hom a b) where
  inv : E.Hom b a
  forward_inv : E.thenDo arrow inv = E.id a
  inv_forward : E.thenDo inv arrow = E.id b

namespace Inverse

variable {E : SortCategory.{w,x}}

theorem unique {a b : E.Obj} {arrow : E.Hom a b} (first next : Inverse arrow) : first.inv = next.inv := by
  calc
    first.inv = E.thenDo first.inv (E.id a) := (E.then_id _).symm
    _ = E.thenDo first.inv (E.thenDo arrow next.inv) := congrArg (E.thenDo first.inv) next.forward_inv.symm
    _ = E.thenDo (E.thenDo first.inv arrow) next.inv := (E.assoc _ _ _).symm
    _ = E.thenDo (E.id b) next.inv := congrArg (fun f => E.thenDo f next.inv) first.inv_forward
    _ = next.inv := E.id_then _

theorem cancel_right {a b c : E.Obj} {f g : E.Hom a b} {arrow : E.Hom b c}
    (inverse : Inverse arrow) (same : E.thenDo f arrow = E.thenDo g arrow) : f = g := by
  have reduce (f : E.Hom a b) : E.thenDo (E.thenDo f arrow) inverse.inv = f :=
    (E.assoc _ _ _).trans ((congrArg (E.thenDo f) inverse.forward_inv).trans (E.then_id _))
  exact (reduce f).symm.trans ((congrArg (fun h => E.thenDo h inverse.inv) same).trans (reduce g))

theorem cancel_left {a b c : E.Obj} {f g : E.Hom b c} {arrow : E.Hom a b}
    (inverse : Inverse arrow) (same : E.thenDo arrow f = E.thenDo arrow g) : f = g := by
  have reduce (f : E.Hom b c) : E.thenDo inverse.inv (E.thenDo arrow f) = f :=
    (E.assoc _ _ _).symm.trans ((congrArg (fun h => E.thenDo h f) inverse.inv_forward).trans (E.id_then _))
  exact (reduce f).symm.trans ((congrArg (E.thenDo inverse.inv) same).trans (reduce g))

theorem inverse_comp {a b c : E.Obj} {first : E.Hom a b} {next : E.Hom b c} {combined : E.Hom a c}
    (inverseFirst : Inverse first) (inverseNext : Inverse next) (inverseCombined : Inverse combined)
    (same : E.thenDo first next = combined) :
    inverseCombined.inv = E.thenDo inverseNext.inv inverseFirst.inv := by
  apply cancel_right inverseCombined
  calc
    E.thenDo inverseCombined.inv combined = E.id c := inverseCombined.inv_forward
    _ = E.thenDo inverseNext.inv next := inverseNext.inv_forward.symm
    _ = E.thenDo (E.thenDo inverseNext.inv (E.id b)) next := congrArg (fun g => E.thenDo g next) (E.then_id _).symm
    _ = E.thenDo (E.thenDo inverseNext.inv (E.thenDo inverseFirst.inv first)) next :=
      congrArg (fun g => E.thenDo (E.thenDo inverseNext.inv g) next) inverseFirst.inv_forward.symm
    _ = E.thenDo (E.thenDo (E.thenDo inverseNext.inv inverseFirst.inv) first) next :=
      congrArg (fun g => E.thenDo g next) (E.assoc _ _ _).symm
    _ = E.thenDo (E.thenDo inverseNext.inv inverseFirst.inv) combined :=
      (E.assoc _ _ _).trans (congrArg (E.thenDo (E.thenDo inverseNext.inv inverseFirst.inv)) same)

theorem inv_of_id {a : E.Obj} {arrow : E.Hom a a} (inverse : Inverse arrow) (same : arrow = E.id a) :
    inverse.inv = E.id a :=
  (E.then_id _).symm.trans ((congrArg (E.thenDo inverse.inv) same.symm).trans inverse.inv_forward)

end Inverse

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts) (cof : Cofibrations)

set_option hygiene false in
local notation "Written" => (stage (sortEq := sortEq) covers).written

structure Model (sortEq : DecidableEq J.Obj) where
  carrier : Diagram.{m,m,m} J
  rows : Rows (C := C) header.signature carrier
  full : Full Written rows

set_option hygiene false in
local notation "Models" => Model covers sortEq

structure Strict (a b : Models) where
  carrier : DiagramMap a.carrier b.carrier
  rows : DemandInterpretation.Map a.rows b.rows carrier

namespace Strict

variable {a b c : Models}

def identity (model : Models) : Strict covers model model :=
  ⟨CoverModels.identity model.carrier, ⟨id, fun _ _ => rfl, fun _ => rfl⟩⟩

def compose (first : Strict covers a b) (next : Strict covers b c) : Strict covers a c :=
  ⟨composeMap first.carrier next.carrier, composeRows first.rows next.rows⟩

theorem ext {first next : Strict covers a b} (carrier : first.carrier = next.carrier)
    (rows : ∀ op row, first.rows.row (op := op) row = next.rows.row (op := op) row) : first = next := by
  cases first with
  | mk f handles =>
    cases next with
    | mk g other =>
      change f = g at carrier
      subst g
      cases handles with
      | mk first firstInputs firstOutputs =>
        cases other with
        | mk next nextInputs nextOutputs =>
          have same : @first = @next := funext fun op => funext (rows op)
          cases same
          rfl

end Strict

def strictCategory (sortEq : DecidableEq J.Obj) : SortCategory.{m+1,m} where
  Obj := Models
  Hom := Strict covers
  id := Strict.identity covers
  thenDo := Strict.compose covers
  id_then _ := rfl
  then_id _ := rfl
  assoc _ _ _ := rfl

noncomputable def roofCategory (sortEq : DecidableEq J.Obj) (cof : Cofibrations) : SortCategory.{m+1,m+1} where
  Obj := Models
  Hom a b := WholeClasses (sortEq := sortEq) covers cof a.rows b.rows
  id a := identityClass (cof := cof) covers a.rows a.full
  thenDo {_ b _} := composeClasses covers b.full.1.functional
  id_then {a _} arrow := composeClasses_left_unit covers a.full arrow
  then_id {_ b} _ := composeClasses_right_unit covers b.full _
  assoc {_ b c _} a' b' c' := composeClasses_assoc covers b.full.1.functional c.full.1.functional a' b' c'

section RowImage

variable (a : Models)

private def ImageData (op : header.signature.Operation) :=
  ((header.signature.head op).inputs.scope.Env a.carrier) ×
    (a.carrier.carrier (header.signature.head op).sort).At (header.signature.head op).cube

private def imageData {op : header.signature.Operation} (entry : a.rows.Row op) : ImageData covers a op :=
  ⟨a.rows.input entry, a.rows.output entry⟩

private def imageRows : Rows (C := C) header.signature a.carrier where
  Row op := {entry : ImageData covers a op // ∃ old, imageData covers a old = entry}
  input entry slot := entry.val.1 slot
  output entry := entry.val.2

private def toImage :
    DemandInterpretation.Map a.rows (imageRows covers a) (CoverModels.identity a.carrier) where
  row entry := ⟨imageData covers a entry, ⟨entry, rfl⟩⟩
  input _ _ := rfl
  output _ := rfl

private noncomputable def fromImage :
    DemandInterpretation.Map (imageRows covers a) a.rows (CoverModels.identity a.carrier) where
  row entry := Classical.choose entry.property
  input entry slot :=
    congrArg (fun coordinates : ImageData covers a _ => coordinates.1 slot) (Classical.choose_spec entry.property)
  output entry := congrArg Prod.snd (Classical.choose_spec entry.property)

private theorem image_full : Full Written (imageRows covers a) := by
  let sectionMap := fromImage covers a
  let collapse := toImage covers a
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro op first next inputs
    exact (sectionMap.output first).symm.trans
      ((a.full.1.functional (sectionMap.row first) (sectionMap.row next)
        (fun slot => (sectionMap.input first slot).trans ((inputs slot).trans (sectionMap.input next slot).symm))).trans
          (sectionMap.output next))
  · intro op env checks
    obtain ⟨entry, data⟩ := a.full.1.eligible env (fun guard => DemandTest.holds_map sectionMap (checks guard))
    exact ⟨collapse.row entry, data⟩
  · intro op entry guard
    have holds := (DemandTest.holds_map collapse (a.full.1.reverse (sectionMap.row entry) guard))
    let test := ((Written).domains.context op).test C guard
    change test.Holds (imageRows covers a) (fun slot => a.rows.input (sectionMap.row entry) slot) at holds
    exact Eq.mp (congrArg (test.Holds (imageRows covers a)) (funext (sectionMap.input entry))) holds
  · intro i d law
    dsimp only
    intro entry
    let eqn := (Written).equation law
    have holds := (a.full.2 law (sectionMap.row entry)).map collapse
    change DemandTerm.Eval (imageRows covers a) (fun slot => a.rows.input (sectionMap.row entry) slot)
      (eqn.result.lower C) ((eqn.lower C).observe (a.rows.output (sectionMap.row entry))) at holds
    have atInput := funext (sectionMap.input entry)
    have atOutput := congrArg (eqn.lower C).observe (sectionMap.output entry)
    exact atOutput ▸ (atInput ▸ holds)

/-- Collapse only duplicate witnesses of the exact same row; all domains
    and computations on the original carrier are retained. -/
def imageModel : Models :=
  ⟨a.carrier, imageRows covers a, image_full covers a⟩

def collapse : Strict covers a (imageModel covers a) :=
  ⟨CoverModels.identity a.carrier, toImage covers a⟩

def collapse_certified : LeftLeg cof (collapse covers a).carrier :=
  LeftLeg.identity a.carrier cof

end RowImage

theorem collapse_equal {a b : Models} {first next : Strict covers a b} (same : first.carrier = next.carrier) :
    Strict.compose covers first (collapse covers b) = Strict.compose covers next (collapse covers b) := by
  apply Strict.ext
  · exact congrArg (fun carrier => composeMap carrier (CoverModels.identity b.carrier)) same
  · intro op entry
    apply Subtype.ext
    apply Prod.ext
    · funext slot
      exact (first.rows.input entry slot).trans ((congrArg (fun map : DiagramMap a.carrier b.carrier =>
        (map.component _).apply (a.rows.input entry slot)) same).trans (next.rows.input entry slot).symm)
    · exact (first.rows.output entry).trans ((congrArg (fun map : DiagramMap a.carrier b.carrier =>
        (map.component _).apply (a.rows.output entry)) same).trans (next.rows.output entry).symm)

set_option hygiene false in
local notation "SourceCat" => strictCategory covers sortEq
set_option hygiene false in
local notation "RoofCat" => roofCategory covers sortEq cof

private def graph_comparison {a b c : Models} (first : Strict covers a b) (next : Strict covers b c) :
    Refinement covers (graphRoof (cof := cof) covers (first.compose covers next).rows a.full).2
      (composeRoofs covers b.full.1.functional (graphRoof (cof := cof) covers first.rows a.full)
        (graphRoof (cof := cof) covers next.rows b.full)).2 where
  value := DiagramPullback.lift first.carrier (CoverModels.identity b.carrier)
    (CoverModels.identity a.carrier) first.carrier rfl
  carries := DemandInterpretation.Pullback.liftRows first.rows (Strict.identity covers b).rows b.full.1.functional
    (Strict.identity covers a).rows first.rows rfl
  left := rfl
  right := rfl
  leftRows _ _ := rfl
  rightRows _ _ := rfl

/-- The canonical functor into the roof quotient is identity on full
    models and sends each strict map to its graph roof. -/
noncomputable def graph : Functor SourceCat RoofCat where
  obj := id
  map {a _} arrow := graphClass (cof := cof) covers arrow.rows a.full
  map_id _ := rfl
  map_comp f g := Quot.sound (.step ⟨graph_comparison covers (cof := cof) f g⟩)

noncomputable def graph_inverts {a b : Models} (arrow : Strict covers a b) (lifts : LeftLeg cof arrow.carrier) :
    Inverse ((graph covers cof).map arrow) where
  inv := reversedGraphClass covers arrow.rows a.full lifts
  forward_inv := compose_graph_reversedGraph covers arrow.rows a.full lifts b.full
  inv_forward := compose_reversedGraph_graph covers arrow.rows a.full lifts b.full

variable {E : SortCategory.{w,x}}

abbrev Inverts (F : Functor SourceCat E) :=
  ∀ {a b : Models} (arrow : Strict covers a b), LeftLeg cof arrow.carrier → Inverse (F.map arrow)

theorem ignores_witnesses {F : Functor SourceCat E} (inverts : Inverts covers cof F)
    {a b : Models} {first next : Strict covers a b} (same : first.carrier = next.carrier) :
    F.map first = F.map next := by
  let reduce := collapse covers b
  have equal := congrArg F.map (collapse_equal covers same)
  have post := (F.map_comp first reduce).symm.trans (equal.trans (F.map_comp next reduce))
  exact Inverse.cancel_right (inverts reduce (collapse_certified covers cof b)) post

section Fractions

set_option hygiene false in
local notation "Roofs(" a "," b ")" => WholeRoof (sortEq := sortEq) covers cof (Model.rows a) (Model.rows b)

variable {a b c : Models}

private def apex (roof : Roofs(a,b)) : Models :=
  ⟨roof.1.carrier, roof.2.rows, roof.2.full⟩

private def leftLeg (roof : Roofs(a,b)) : Strict covers (apex covers cof roof) a :=
  ⟨roof.1.left, roof.2.left⟩

private def rightLeg (roof : Roofs(a,b)) : Strict covers (apex covers cof roof) b :=
  ⟨roof.1.right, roof.2.right⟩

variable (F : Functor SourceCat E) (inverts : Inverts covers cof F)

private def inverseLeft (roof : Roofs(a,b)) : Inverse (F.map (leftLeg covers cof roof)) :=
  inverts (leftLeg covers cof roof) roof.1.lifting

def fraction (roof : Roofs(a,b)) : E.Hom (F.obj a) (F.obj b) :=
  E.thenDo (inverseLeft covers cof F inverts roof).inv (F.map (rightLeg covers cof roof))

theorem fraction_choices {alternate : Inverts covers cof F} (roof : Roofs(a,b)) :
    fraction covers cof F inverts roof = fraction covers cof F alternate roof :=
  congrArg (fun left => E.thenDo left (F.map (rightLeg covers cof roof)))
    (Inverse.unique (inverseLeft covers cof F inverts roof) (inverseLeft covers cof F alternate roof))

theorem fraction_refines {first next : Roofs(a,b)} (move : Refinement covers first.2 next.2) :
    fraction covers cof F inverts first = fraction covers cof F inverts next := by
  let axis : Strict covers (apex covers cof first) (apex covers cof next) := ⟨move.value, move.carries⟩
  let p := leftLeg covers cof first
  let q := rightLeg covers cof first
  let p' := leftLeg covers cof next
  let q' := rightLeg covers cof next
  let firstInv := inverseLeft covers cof F inverts first
  let nextInv := inverseLeft covers cof F inverts next
  have leftTriangle : (SourceCat).thenDo axis p' = p := Strict.ext covers move.left move.leftRows
  have rightTriangle : (SourceCat).thenDo axis q' = q := Strict.ext covers move.right move.rightRows
  have leftImage : E.thenDo (F.map axis) (F.map p') = F.map p :=
    (F.map_comp axis p').symm.trans (congrArg F.map leftTriangle)
  have rightImage : E.thenDo (F.map axis) (F.map q') = F.map q :=
    (F.map_comp axis q').symm.trans (congrArg F.map rightTriangle)
  have factors : E.thenDo firstInv.inv (F.map axis) = nextInv.inv := by
    apply Inverse.cancel_right nextInv
    exact (E.assoc _ _ _).trans ((congrArg (E.thenDo firstInv.inv) leftImage).trans
      (firstInv.inv_forward.trans nextInv.inv_forward.symm))
  calc
    fraction covers cof F inverts first = E.thenDo firstInv.inv (F.map q) := rfl
    _ = E.thenDo firstInv.inv (E.thenDo (F.map axis) (F.map q')) := congrArg (E.thenDo firstInv.inv) rightImage.symm
    _ = E.thenDo (E.thenDo firstInv.inv (F.map axis)) (F.map q') := (E.assoc _ _ _).symm
    _ = fraction covers cof F inverts next := congrArg (fun left => E.thenDo left (F.map q')) factors

theorem fraction_zigzag {first next : Roofs(a,b)}
    (same : Zigzag (Refines (sortEq := sortEq) covers cof a.rows b.rows) first next) :
    fraction covers cof F inverts first = fraction covers cof F inverts next := by
  induction same with
  | refl => rfl
  | step move => exact move.elim (fraction_refines covers cof F inverts)
  | reverse _ ih => exact ih.symm
  | trans _ _ first next => exact first.trans next

private theorem exchange {a b c d e : E.Obj}
    (first : E.Hom a b) (next : E.Hom b c) (last : E.Hom c d) (endMap : E.Hom d e) :
    E.thenDo (E.thenDo first next) (E.thenDo last endMap) =
      E.thenDo (E.thenDo first (E.thenDo next last)) endMap :=
  (E.assoc _ _ _).symm.trans (congrArg (fun arrow => E.thenDo arrow endMap) (E.assoc _ _ _))

/-- The pullback comparison commutes on inputs and carriers. Its
    effect under an inverting functor is a strict commutative square
    because coincident carrier maps have coincident images. -/
theorem fraction_comp (first : Roofs(a,b)) (next : Roofs(b,c)) :
    fraction covers cof F inverts (composeRoofs covers b.full.1.functional first next) =
      E.thenDo (fraction covers cof F inverts first) (fraction covers cof F inverts next) := by
  let composed := composeRoofs covers b.full.1.functional first next
  let p := leftLeg covers cof first
  let q := rightLeg covers cof first
  let r := leftLeg covers cof next
  let s := rightLeg covers cof next
  let pInv := inverseLeft covers cof F inverts first
  let rInv := inverseLeft covers cof F inverts next
  let onLeft : Strict covers (apex covers cof composed) (apex covers cof first) :=
    ⟨DiagramPullback.left first.1.right next.1.left,
      DemandInterpretation.Pullback.leftRows first.2.right next.2.left b.full.1.functional⟩
  let onRight : Strict covers (apex covers cof composed) (apex covers cof next) :=
    ⟨DiagramPullback.right first.1.right next.1.left,
      DemandInterpretation.Pullback.rightRows first.2.right next.2.left b.full.1.functional⟩
  let leftInv := inverts onLeft (LeftLeg.pullback next.1.lifting first.1.right)
  let compositeInv := inverseLeft covers cof F inverts composed
  have invProduct : compositeInv.inv = E.thenDo pInv.inv leftInv.inv :=
    Inverse.inverse_comp leftInv pInv compositeInv (F.map_comp onLeft p).symm
  have rightProduct : F.map (rightLeg covers cof composed) = E.thenDo (F.map onRight) (F.map s) :=
    F.map_comp onRight s
  have square : E.thenDo (F.map onLeft) (F.map q) = E.thenDo (F.map onRight) (F.map r) :=
    (F.map_comp onLeft q).symm.trans
      ((ignores_witnesses covers cof inverts
        (first := (SourceCat).thenDo onLeft q) (next := (SourceCat).thenDo onRight r)
        (DiagramPullback.commutes first.1.right next.1.left)).trans (F.map_comp onRight r))
  have interchange : E.thenDo leftInv.inv (F.map onRight) = E.thenDo (F.map q) rInv.inv := by
    apply Inverse.cancel_left leftInv
    calc
      E.thenDo (F.map onLeft) (E.thenDo leftInv.inv (F.map onRight)) =
          E.thenDo (E.thenDo (F.map onLeft) leftInv.inv) (F.map onRight) := (E.assoc _ _ _).symm
      _ = F.map onRight := (congrArg (fun f => E.thenDo f (F.map onRight)) leftInv.forward_inv).trans (E.id_then _)
      _ = E.thenDo (F.map onRight) (E.id _) := (E.then_id _).symm
      _ = E.thenDo (F.map onRight) (E.thenDo (F.map r) rInv.inv) := congrArg (E.thenDo (F.map onRight)) rInv.forward_inv.symm
      _ = E.thenDo (E.thenDo (F.map onRight) (F.map r)) rInv.inv := (E.assoc _ _ _).symm
      _ = E.thenDo (E.thenDo (F.map onLeft) (F.map q)) rInv.inv := congrArg (fun f => E.thenDo f rInv.inv) square.symm
      _ = E.thenDo (F.map onLeft) (E.thenDo (F.map q) rInv.inv) := E.assoc _ _ _
  have rewriteLeft :
      fraction covers cof F inverts composed = E.thenDo (E.thenDo pInv.inv leftInv.inv) (E.thenDo (F.map onRight) (F.map s)) :=
    (congrArg (fun arrow => E.thenDo arrow (F.map (rightLeg covers cof composed))) invProduct).trans
      (congrArg (E.thenDo (E.thenDo pInv.inv leftInv.inv)) rightProduct)
  exact rewriteLeft.trans ((exchange pInv.inv leftInv.inv (F.map onRight) (F.map s)).trans
    ((congrArg (fun change => E.thenDo (E.thenDo pInv.inv change) (F.map s)) interchange).trans
      (exchange pInv.inv (F.map q) rInv.inv (F.map s)).symm))

theorem fraction_graph (arrow : Strict covers a b) :
    fraction covers cof F inverts (graphRoof (cof := cof) covers arrow.rows a.full) = F.map arrow := by
  let identityInv := inverseLeft covers cof F inverts (graphRoof (cof := cof) covers arrow.rows a.full)
  have identityProof := Inverse.inv_of_id identityInv (F.map_id a)
  exact (congrArg (fun tag => E.thenDo tag (F.map arrow)) identityProof).trans (E.id_then _)

private def extendMap : WholeClasses (sortEq := sortEq) covers cof a.rows b.rows → E.Hom (F.obj a) (F.obj b) :=
  Quot.lift (fraction covers cof F inverts) (fun _ _ equal => fraction_zigzag covers cof F inverts equal)

/-- A functor which inverts all certified left legs extends to the
    roof category by sending each roof to its fraction. -/
noncomputable def extend : Functor RoofCat E where
  obj := F.obj
  map := extendMap covers cof F inverts
  map_id a := (fraction_graph covers cof F inverts (Strict.identity covers a)).trans (F.map_id a)
  map_comp first next := by
    induction first using Quot.ind with
    | mk f =>
      induction next using Quot.ind with
      | mk g => exact fraction_comp covers cof F inverts f g

theorem extend_graph : (graph covers cof).comp (extend covers cof F inverts) = F := by
  refine Functor.ext (first := (graph covers cof).comp (extend covers cof F inverts)) (next := F) rfl ?_
  apply heq_of_eq
  funext a b arrow
  exact fraction_graph covers cof F inverts arrow

end Fractions

section Universal

variable (F : Functor SourceCat E) (inverts : Inverts covers cof F)

theorem extend_unique (G : Functor RoofCat E) (same : (graph covers cof).comp G = F) :
    G = extend covers cof F inverts := by
  subst F
  refine Functor.ext (first := G) (next := extend covers cof ((graph covers cof).comp G) inverts) rfl ?_
  apply heq_of_eq
  funext a b arrow
  induction arrow using Quot.ind with
  | mk roof =>
    let p : Strict covers (apex covers cof roof) a := leftLeg covers cof roof
    let q : Strict covers (apex covers cof roof) b := rightLeg covers cof roof
    let reverse : (RoofCat).Hom a (apex covers cof roof) :=
      reversedGraphClass covers roof.2.left roof.2.full roof.1.lifting
    let forward : (RoofCat).Hom (apex covers cof roof) b :=
      graphClass (cof := cof) covers roof.2.right roof.2.full
    let inGraph := graph_inverts covers cof p roof.1.lifting
    let asInverse : Inverse (((graph covers cof).comp G).map p) :=
      ⟨G.map reverse,
        (G.map_comp ((graph covers cof).map p) reverse).symm.trans
          ((congrArg G.map inGraph.forward_inv).trans (G.map_id _)),
        (G.map_comp reverse ((graph covers cof).map p)).symm.trans
          ((congrArg G.map inGraph.inv_forward).trans (G.map_id _))⟩
    have factorization := congrArg G.map (roofClass_eq_fraction covers roof)
    exact factorization.trans ((G.map_comp reverse forward).trans
      (congrArg (fun tag => E.thenDo tag (((graph covers cof).comp G).map q))
        (Inverse.unique asInverse (inverts p roof.1.lifting))))

include inverts in
/-- The graph functor is an ordinary localization at the certified
    left legs. The factorizing functor is unique as a functor. -/
theorem universal :
    ∃ lifted : Functor RoofCat E, (graph covers cof).comp lifted = F ∧
      ∀ other : Functor RoofCat E, (graph covers cof).comp other = F → other = lifted :=
  ⟨extend covers cof F inverts, extend_graph covers cof F inverts, extend_unique covers cof F inverts⟩

/-- A functor inverts a certified arrow when some inverse exists.
    Its witness remains a proposition in the packaged type. -/
def SendsToIsomorphisms (F : Functor SourceCat E) : Prop :=
  ∀ {a b : Models} (arrow : Strict covers a b), LeftLeg cof arrow.carrier → Nonempty (Inverse (F.map arrow))

abbrev InvertingFunctor (E : SortCategory.{w,x}) :=
  {F : Functor SourceCat E // SendsToIsomorphisms covers cof F}

private def Functor.mapInverse {D : SortCategory.{u,v}} {E : SortCategory.{w,x}} (G : Functor D E)
    {a b : D.Obj} {arrow : D.Hom a b} (inverse : Inverse arrow) : Inverse (G.map arrow) :=
  ⟨G.map inverse.inv,
    (G.map_comp arrow inverse.inv).symm.trans ((congrArg G.map inverse.forward_inv).trans (G.map_id a)),
    (G.map_comp inverse.inv arrow).symm.trans ((congrArg G.map inverse.inv_forward).trans (G.map_id b))⟩

noncomputable def restrictFunctor (lifted : Functor RoofCat E) : InvertingFunctor (sortEq := sortEq) covers cof E :=
  ⟨(graph covers cof).comp lifted, fun arrow lifts => ⟨lifted.mapInverse (graph_inverts covers cof arrow lifts)⟩⟩

noncomputable def liftFunctor (original : InvertingFunctor (sortEq := sortEq) covers cof E) : Functor RoofCat E :=
  extend covers cof original.val (fun arrow lifts => Classical.choice (original.property arrow lifts))

theorem restrict_liftFunctor (original : InvertingFunctor (sortEq := sortEq) covers cof E) :
    restrictFunctor (sortEq := sortEq) covers cof (liftFunctor (sortEq := sortEq) covers cof original) = original :=
  Subtype.ext (extend_graph covers cof original.val (fun arrow lifts => Classical.choice (original.property arrow lifts)))

theorem lift_restrictFunctor (lifted : Functor RoofCat E) :
    liftFunctor (sortEq := sortEq) covers cof (restrictFunctor (sortEq := sortEq) covers cof lifted) = lifted :=
  (extend_unique covers cof ((graph covers cof).comp lifted)
    (fun arrow lifts => Classical.choice ((restrictFunctor (sortEq := sortEq) covers cof lifted).property arrow lifts)) lifted rfl).symm

end Universal

section Transformations

structure Transformation {D : SortCategory.{u,v}} {E : SortCategory.{w,x}}
    (F G : Functor D E) where
  component : ∀ a, E.Hom (F.obj a) (G.obj a)
  natural : ∀ {a b} (arrow : D.Hom a b),
    E.thenDo (F.map arrow) (component b) = E.thenDo (component a) (G.map arrow)

private theorem inverse_naturality {a b c d : E.Obj}
    {f : E.Hom a b} {g : E.Hom c d} (left : Inverse f) (right : Inverse g)
    (start : E.Hom a c) (finish : E.Hom b d)
    (commutes : E.thenDo f finish = E.thenDo start g) :
    E.thenDo left.inv start = E.thenDo finish right.inv := by
  apply Inverse.cancel_left left
  calc
    E.thenDo f (E.thenDo left.inv start) = E.thenDo (E.thenDo f left.inv) start := (E.assoc _ _ _).symm
    _ = start := (congrArg (fun arrow => E.thenDo arrow start) left.forward_inv).trans (E.id_then _)
    _ = E.thenDo start (E.id _) := (E.then_id _).symm
    _ = E.thenDo start (E.thenDo g right.inv) := congrArg (E.thenDo start) right.forward_inv.symm
    _ = E.thenDo (E.thenDo start g) right.inv := (E.assoc _ _ _).symm
    _ = E.thenDo (E.thenDo f finish) right.inv := congrArg (fun arrow => E.thenDo arrow right.inv) commutes.symm
    _ = E.thenDo f (E.thenDo finish right.inv) := E.assoc _ _ _

variable {F G : Functor RoofCat E}

def restrictTransformation (change : Transformation F G) :
    Transformation ((graph covers cof).comp F) ((graph covers cof).comp G) :=
  ⟨change.component, fun arrow => change.natural ((graph covers cof).map arrow)⟩

/-- Naturality on graph arrows implies naturality on all roofs,
    since an inverse of a graph also satisfies the naturality square. -/
noncomputable def liftTransformation
    (change : Transformation ((graph covers cof).comp F) ((graph covers cof).comp G)) : Transformation F G where
  component := change.component
  natural {a b} arrow := by
    induction arrow using Quot.ind with
    | mk roof =>
      let vertex := apex covers cof roof
      let p := leftLeg covers cof roof
      let q := rightLeg covers cof roof
      let graphP : (RoofCat).Hom vertex a := (graph covers cof).map p
      let graphQ : (RoofCat).Hom vertex b := (graph covers cof).map q
      let inverse := graph_inverts covers cof p roof.1.lifting
      let rev : (RoofCat).Hom a vertex := inverse.inv
      have fraction : (Quot.mk _ roof : (RoofCat).Hom a b) = (RoofCat).thenDo rev graphQ :=
        roofClass_eq_fraction covers roof
      have left : F.map (Quot.mk _ roof) = E.thenDo (F.map rev) (F.map graphQ) :=
        (congrArg F.map fraction).trans (F.map_comp rev graphQ)
      have right : G.map (Quot.mk _ roof) = E.thenDo (G.map rev) (G.map graphQ) :=
        (congrArg G.map fraction).trans (G.map_comp rev graphQ)
      have inverseSquare : E.thenDo (F.map rev) (change.component vertex) =
          E.thenDo (change.component a) (G.map rev) :=
        inverse_naturality (F.mapInverse (arrow := graphP) inverse) (G.mapInverse (arrow := graphP) inverse)
          (change.component vertex) (change.component a) (change.natural p)
      have forwardSquare : E.thenDo (F.map graphQ) (change.component b) =
          E.thenDo (change.component vertex) (G.map graphQ) := change.natural q
      let first := F.map rev
      let next := F.map graphQ
      let otherFirst := G.map rev
      let otherNext := G.map graphQ
      let atA := change.component a
      let atB := change.component b
      let atVertex := change.component vertex
      have moveRight : E.thenDo first (E.thenDo next atB) =
          E.thenDo first (E.thenDo atVertex otherNext) :=
        congrArg (fun argument : E.Hom (F.obj vertex) (G.obj b) => E.thenDo first argument) forwardSquare
      have moveLeft : E.thenDo (E.thenDo first atVertex) otherNext =
          E.thenDo (E.thenDo atA otherFirst) otherNext :=
        congrArg (fun argument => E.thenDo argument otherNext) inverseSquare
      have rearrange : E.thenDo (E.thenDo first next) atB = E.thenDo atA (E.thenDo otherFirst otherNext) :=
        (E.assoc first next atB).trans (moveRight.trans
          ((E.assoc first atVertex otherNext).symm.trans (moveLeft.trans (E.assoc atA otherFirst otherNext))))
      exact (congrArg (fun result => E.thenDo result atB) left).trans
        (rearrange.trans (congrArg (E.thenDo atA) right.symm))

theorem restrict_liftTransformation
    (change : Transformation ((graph covers cof).comp F) ((graph covers cof).comp G)) :
    restrictTransformation covers cof (liftTransformation covers cof change) = change := by
  cases change
  rfl

theorem lift_restrictTransformation (change : Transformation F G) :
    liftTransformation covers cof (restrictTransformation covers cof change) = change := by
  cases change
  rfl

end Transformations

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization

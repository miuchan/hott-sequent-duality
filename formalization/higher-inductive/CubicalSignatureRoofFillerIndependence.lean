import CubicalSignatureAdaptiveRoofRowImage

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofFillerIndependence

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open DeclarativeRaw.Named (Names)
open RoofLocalization (Model Strict Functor Transformation)
open RoofNerves

universe m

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

variable (source target : Models)

/-- A full roof keeping its actual apex, endpoint row maps and
    the mere existence of relative face fillers for its left leg. -/
structure BareRoof where
  apex : Models
  left : (ModelCat).Hom apex source
  right : (ModelCat).Hom apex target
  certified : Nonempty (LeftLeg cof left.carrier)

variable {source target}

namespace BareRoof

structure Arrow (first next : BareRoof covers cof source target) where
  value : (ModelCat).Hom first.apex next.apex
  left : value ≫ₘ next.left = first.left
  right : value ≫ₘ next.right = first.right

namespace Arrow

variable {first next last : BareRoof covers cof source target}

def identity (roof : BareRoof covers cof source target) : Arrow covers cof roof roof :=
  ⟨(ModelCat).id roof.apex,rfl,rfl⟩

def comp (firstMove : Arrow covers cof first next) (nextMove : Arrow covers cof next last) :
    Arrow covers cof first last where
  value := firstMove.value ≫ₘ nextMove.value
  left := (congrArg ((ModelCat).thenDo firstMove.value) nextMove.left).trans firstMove.left
  right := (congrArg ((ModelCat).thenDo firstMove.value) nextMove.right).trans firstMove.right

theorem ext {one two : Arrow covers cof first next} (same : one.value = two.value) : one = two := by
  cases one
  cases two
  cases same
  rfl

end Arrow

variable (source target)

def category : SortCategory.{m+1,m} where
  Obj := BareRoof covers cof source target
  Hom := Arrow covers cof
  id := Arrow.identity covers cof
  thenDo := Arrow.comp covers cof
  id_then _ := rfl
  then_id _ := rfl
  assoc _ _ _ := rfl

end BareRoof

variable (source target)

set_option hygiene false in
local notation "Chosen" => wholeCategory covers cof source.rows target.rows sortEq

set_option hygiene false in
local notation "Bare" => BareRoof.category covers cof source target

def forgetRoof (roof : (Chosen).Obj) : (Bare).Obj where
  apex := ⟨roof.1.carrier,roof.2.rows,roof.2.full⟩
  left := ⟨roof.1.left,roof.2.left⟩
  right := ⟨roof.1.right,roof.2.right⟩
  certified := ⟨roof.1.lifting⟩

def forgetArrow {first next : (Chosen).Obj} (move : (Chosen).Hom first next) :
    (Bare).Hom (forgetRoof covers cof source target first) (forgetRoof covers cof source target next) :=
  ⟨⟨move.value,move.carries⟩,Strict.ext covers move.left move.leftRows,Strict.ext covers move.right move.rightRows⟩

/-- A strict map of undecorated roofs already gives the strict map
    of roofs equipped with any of their chosen witnesses. -/
def rememberArrow {first next : (Chosen).Obj}
    (move : (Bare).Hom (forgetRoof covers cof source target first) (forgetRoof covers cof source target next)) :
    (Chosen).Hom first next where
  value := move.value.carrier
  carries := move.value.rows
  left := congrArg Strict.carrier move.left
  right := congrArg Strict.carrier move.right
  leftRows op row := congrArg (fun arrow => arrow.rows.row (op := op) row) move.left
  rightRows op row := congrArg (fun arrow => arrow.rows.row (op := op) row) move.right

theorem remember_forget {first next : (Chosen).Obj} (move : (Chosen).Hom first next) :
    rememberArrow covers cof source target (forgetArrow covers cof source target move) = move :=
  rfl

theorem forget_remember {first next : (Chosen).Obj}
    (move : (Bare).Hom (forgetRoof covers cof source target first) (forgetRoof covers cof source target next)) :
    forgetArrow covers cof source target (rememberArrow covers cof source target move) = move :=
  rfl

noncomputable def forget : Functor (Chosen) (Bare) where
  obj := forgetRoof covers cof source target
  map := forgetArrow covers cof source target
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Choosing fillers is needed only to make a section on objects. -/
abbrev Decoration :=
  ∀ roof : (Bare).Obj, LeftLeg cof roof.left.carrier

noncomputable def chooseDecoration : Decoration covers cof source target :=
  fun roof => Classical.choice roof.certified

def decorateRoof (roof : (Bare).Obj) (lifts : LeftLeg cof roof.left.carrier) : (Chosen).Obj :=
  ⟨⟨roof.apex.carrier,roof.left.carrier,roof.right.carrier,lifts⟩,
    ⟨roof.apex.rows,roof.apex.full,roof.left.rows,roof.right.rows⟩⟩

variable (choose : Decoration covers cof source target)

def decorateArrow {first next : (Bare).Obj} (move : (Bare).Hom first next) :
    (Chosen).Hom (decorateRoof covers cof source target first (choose first))
      (decorateRoof covers cof source target next (choose next)) where
  value := move.value.carrier
  carries := move.value.rows
  left := congrArg Strict.carrier move.left
  right := congrArg Strict.carrier move.right
  leftRows op row := congrArg (fun arrow => arrow.rows.row (op := op) row) move.left
  rightRows op row := congrArg (fun arrow => arrow.rows.row (op := op) row) move.right

noncomputable def decorate : Functor (Bare) (Chosen) where
  obj roof := decorateRoof covers cof source target roof (choose roof)
  map := decorateArrow covers cof source target choose
  map_id _ := rfl
  map_comp _ _ := rfl

theorem forget_decorate : (decorate covers cof source target choose).comp (forget covers cof source target) =
    Nerve.identity (Bare) :=
  rfl

set_option hygiene false in
local notation "Redecorated(" roof ")" => ((forget covers cof source target).comp (decorate covers cof source target choose)).obj roof

/-- This strict comparison reads the identity cube map and the
    actual identity row map. It imposes no equality of the choices. -/
def keepOriginal (roof : (Chosen).Obj) : (Chosen).Hom (Redecorated(roof)) roof :=
  ⟨CoverModels.identity roof.1.carrier,⟨id,fun _ _ => rfl,fun _ => rfl⟩,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩

def keepRedecorated (roof : (Chosen).Obj) : (Chosen).Hom roof (Redecorated(roof)) :=
  ⟨CoverModels.identity roof.1.carrier,⟨id,fun _ _ => rfl,fun _ => rfl⟩,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩

noncomputable def restore :
    Transformation ((forget covers cof source target).comp (decorate covers cof source target choose)) (Nerve.identity (Chosen)) where
  component := keepOriginal covers cof source target choose
  natural _ := rfl

noncomputable def comparison :
    Transformation (Nerve.identity (Chosen)) ((forget covers cof source target).comp (decorate covers cof source target choose)) where
  component := keepRedecorated covers cof source target choose
  natural _ := rfl

theorem restore_inverse (roof : (Chosen).Obj) :
    (Chosen).thenDo (keepOriginal covers cof source target choose roof) (keepRedecorated covers cof source target choose roof) =
      (Chosen).id (Redecorated(roof)) :=
  rfl

theorem comparison_inverse (roof : (Chosen).Obj) :
    (Chosen).thenDo (keepRedecorated covers cof source target choose roof) (keepOriginal covers cof source target choose roof) =
      (Chosen).id roof :=
  rfl

/-- Any selection of certificates gives the same comparison on
    actual simplices, via genuine identity-row refinements. -/
noncomputable def restoreHomotopy :
    Nerve.SimplicialHomotopy ((forget covers cof source target).comp (decorate covers cof source target choose))
      (Nerve.identity (Chosen)) :=
  Nerve.transformationHomotopy (restore covers cof source target choose)


section RoofClasses

abbrev BareRefines (first next : (Bare).Obj) : Prop :=
  Nonempty ((Bare).Hom first next)

abbrev BareClasses :=
  Quot (Zigzag (BareRefines covers cof source target))

private abbrev ChosenClasses :=
  WholeClasses (sortEq := sortEq) covers cof source.rows target.rows

def forgetClass : ChosenClasses covers cof source target → BareClasses covers cof source target :=
  Quot.lift (fun roof => Quot.mk _ (forgetRoof covers cof source target roof))
    (fun _ _ trace => Quot.sound (trace.map (forgetRoof covers cof source target)
      (fun ⟨move⟩ => ⟨forgetArrow covers cof source target move⟩)))

def decorateClass : BareClasses covers cof source target → ChosenClasses covers cof source target :=
  Quot.lift (fun roof => Quot.mk _ (decorateRoof covers cof source target roof (choose roof)))
    (fun _ _ trace => Quot.sound (trace.map (fun roof => decorateRoof covers cof source target roof (choose roof))
      (fun ⟨move⟩ => ⟨decorateArrow covers cof source target choose move⟩)))

theorem forget_decorate_class (roof : BareClasses covers cof source target) :
    forgetClass covers cof source target (decorateClass covers cof source target choose roof) = roof := by
  induction roof using Quot.ind
  rfl

theorem decorate_forget_class (roof : ChosenClasses covers cof source target) :
    decorateClass covers cof source target choose (forgetClass covers cof source target roof) = roof := by
  induction roof using Quot.ind with
  | mk roof => exact Quot.sound (.step ⟨keepOriginal covers cof source target choose roof⟩)

end RoofClasses

section Composition

variable {source target} {middle : Models}

def bareGraph (arrow : (ModelCat).Hom source target) : BareRoof covers cof source target :=
  ⟨source,(ModelCat).id source,arrow,⟨LeftLeg.identity source.carrier cof⟩⟩

theorem graph_exact (arrow : (ModelCat).Hom source target) :
    forgetRoof covers cof source target (graphRoof (cof := cof) covers arrow.rows source.full) =
      bareGraph covers cof arrow :=
  rfl

/-- Compose bare roofs by the actual paired-row pullback. The
    existence proof for relative fills is separate from the data
    of the apex and never affects any of its row witnesses. -/
def composeBare (first : BareRoof covers cof source middle) (next : BareRoof covers cof middle target) :
    BareRoof covers cof source target := by
  let functional : TargetEvaluation.Functional middle.rows := middle.full.1.functional
  let rowMap := first.right.rows
  let nextMap := next.left.rows
  let carrier := DiagramPullback.diagram first.right.carrier next.left.carrier
  let rows := DemandInterpretation.Pullback.records rowMap nextMap functional
  let apex : Models := ⟨carrier,rows,
    ⟨DemandInterpretation.Pullback.full rowMap nextMap functional first.apex.full.1 next.apex.full.1,
      ConsequentLaws.pullback_computes _ rowMap nextMap functional first.apex.full.2 next.apex.full.2⟩⟩
  let left : (ModelCat).Hom apex first.apex :=
    ⟨DiagramPullback.left first.right.carrier next.left.carrier,
      DemandInterpretation.Pullback.leftRows rowMap nextMap functional⟩
  let right : (ModelCat).Hom apex next.apex :=
    ⟨DiagramPullback.right first.right.carrier next.left.carrier,
      DemandInterpretation.Pullback.rightRows rowMap nextMap functional⟩
  refine ⟨apex,left ≫ₘ first.left,right ≫ₘ next.right,?_⟩
  obtain ⟨firstLifts⟩ := first.certified
  obtain ⟨nextLifts⟩ := next.certified
  exact ⟨(LeftLeg.pullback nextLifts first.right.carrier).compose firstLifts⟩

theorem compose_exact
    (first : WholeRoof (sortEq := sortEq) covers cof source.rows middle.rows)
    (next : WholeRoof (sortEq := sortEq) covers cof middle.rows target.rows) :
    forgetRoof covers cof source target (composeRoofs covers middle.full.1.functional first next) =
      composeBare covers cof (forgetRoof covers cof source middle first) (forgetRoof covers cof middle target next) :=
  rfl

/-- Compute a bare composite using the original roof quotient.
    The result on representatives is the bare paired-row product. -/
noncomputable def composeBareClasses
    (first : BareClasses covers cof source middle) (next : BareClasses covers cof middle target) :
    BareClasses covers cof source target :=
  forgetClass covers cof source target
    (composeClasses covers middle.full.1.functional
      (decorateClass covers cof source middle (chooseDecoration covers cof source middle) first)
      (decorateClass covers cof middle target (chooseDecoration covers cof middle target) next))

theorem compose_bare_representatives (first : BareRoof covers cof source middle)
    (next : BareRoof covers cof middle target) :
    composeBareClasses covers cof (Quot.mk _ first) (Quot.mk _ next) = Quot.mk _ (composeBare covers cof first next) :=
  rfl

/-- Every selection of proof-producing certificate data computes
    the same bare composite, not just the selected section. -/
theorem composition_independent
    (firstChoice : Decoration covers cof source middle) (nextChoice : Decoration covers cof middle target)
    (first : BareClasses covers cof source middle) (next : BareClasses covers cof middle target) :
    forgetClass covers cof source target (composeClasses covers middle.full.1.functional
      (decorateClass covers cof source middle firstChoice first)
      (decorateClass covers cof middle target nextChoice next)) =
        composeBareClasses covers cof first next := by
  induction first using Quot.ind
  induction next using Quot.ind
  rfl

end Composition


section Localization

variable {source target}

set_option hygiene false in
local notation "WithFillers" => RoofLocalization.roofCategory covers sortEq cof

private def bareIdentity (model : Models) : BareClasses covers cof model model :=
  Quot.mk _ (bareGraph covers cof ((ModelCat).id model))

private noncomputable def chosenClass {A B : Models} :
    BareClasses covers cof A B → (WithFillers).Hom A B :=
  decorateClass covers cof A B (chooseDecoration covers cof A B)

private theorem chosen_identity (model : Models) :
    chosenClass covers cof (bareIdentity covers cof model) = (WithFillers).id model :=
  decorate_forget_class covers cof model model (chooseDecoration covers cof model model) ((WithFillers).id model)

private theorem chosen_composition {A B D : Models}
    (first : BareClasses covers cof A B) (next : BareClasses covers cof B D) :
    chosenClass covers cof (composeBareClasses covers cof first next) =
      (WithFillers).thenDo (chosenClass covers cof first) (chosenClass covers cof next) :=
  decorate_forget_class covers cof A D (chooseDecoration covers cof A D) _

private theorem chosen_injective {A B : Models} {first next : BareClasses covers cof A B}
    (same : chosenClass covers cof first = chosenClass covers cof next) : first = next :=
  (forget_decorate_class covers cof A B (chooseDecoration covers cof A B) first).symm.trans
    ((congrArg (forgetClass covers cof A B) same).trans
      (forget_decorate_class covers cof A B (chooseDecoration covers cof A B) next))

/-- The ordinary localization can be presented by the bare roofs.
    Its representative composition is the actual choice-free bare
    pullback, with only existence of fillers stored. -/
noncomputable def bareLocalization : SortCategory.{m+1,m+1} where
  Obj := Models
  Hom A B := BareClasses covers cof A B
  id := bareIdentity covers cof
  thenDo := composeBareClasses covers cof
  id_then {A _} arrow := by
    apply chosen_injective covers cof
    exact (chosen_composition covers cof (bareIdentity covers cof A) arrow).trans
      ((congrArg (fun f => (WithFillers).thenDo f (chosenClass covers cof arrow)) (chosen_identity covers cof A)).trans
        ((WithFillers).id_then _))
  then_id {_ B} arrow := by
    apply chosen_injective covers cof
    exact (chosen_composition covers cof arrow (bareIdentity covers cof B)).trans
      ((congrArg ((WithFillers).thenDo (chosenClass covers cof arrow)) (chosen_identity covers cof B)).trans
        ((WithFillers).then_id _))
  assoc first next last := by
    apply chosen_injective covers cof
    let a := chosenClass covers cof first
    let b := chosenClass covers cof next
    let c := chosenClass covers cof last
    exact (chosen_composition covers cof (composeBareClasses covers cof first next) last).trans
      ((congrArg (fun mark => (WithFillers).thenDo mark c) (chosen_composition covers cof first next)).trans
        (((WithFillers).assoc a b c).trans
          ((congrArg ((WithFillers).thenDo a) (chosen_composition covers cof next last).symm).trans
            (chosen_composition covers cof first (composeBareClasses covers cof next last)).symm)))

set_option hygiene false in
local notation "WithoutFillers" => bareLocalization (sortEq := sortEq) covers cof

noncomputable def toChosenLocalization : Functor (WithoutFillers) (WithFillers) where
  obj := id
  map := chosenClass covers cof
  map_id := chosen_identity covers cof
  map_comp := chosen_composition covers cof

noncomputable def toBareLocalization : Functor (WithFillers) (WithoutFillers) where
  obj := id
  map {A B} := forgetClass covers cof A B
  map_id _ := rfl
  map_comp {A B D} first next := by
    change forgetClass covers cof A D ((WithFillers).thenDo first next) =
      forgetClass covers cof A D ((WithFillers).thenDo
        (chosenClass covers cof (forgetClass covers cof A B first))
        (chosenClass covers cof (forgetClass covers cof B D next)))
    exact congrArg (forgetClass covers cof A D)
      (congr ((congrArg (WithFillers).thenDo
        (decorate_forget_class covers cof A B (chooseDecoration covers cof A B) first).symm))
        (decorate_forget_class covers cof B D (chooseDecoration covers cof B D) next).symm)

theorem bare_chosen_roundtrip :
    (toChosenLocalization (sortEq := sortEq) covers cof).comp (toBareLocalization covers cof) = Nerve.identity (WithoutFillers) := by
  refine Functor.ext
    (first := (toChosenLocalization (sortEq := sortEq) covers cof).comp (toBareLocalization covers cof))
    (next := Nerve.identity (WithoutFillers)) rfl ?_
  apply heq_of_eq
  funext A B move
  exact forget_decorate_class covers cof A B (chooseDecoration covers cof A B) move

theorem chosen_bare_roundtrip :
    (toBareLocalization (sortEq := sortEq) covers cof).comp (toChosenLocalization covers cof) = Nerve.identity (WithFillers) := by
  refine Functor.ext
    (first := (toBareLocalization (sortEq := sortEq) covers cof).comp (toChosenLocalization covers cof))
    (next := Nerve.identity (WithFillers)) rfl ?_
  apply heq_of_eq
  funext A B move
  exact decorate_forget_class covers cof A B (chooseDecoration covers cof A B) move

/-- The original strict graph factors via the isomorphism of
    localization categories. On graphs this is the literal bare roof. -/
noncomputable def bareLocalizationGraph : Functor (ModelCat) (WithoutFillers) :=
  (RoofLocalization.graph covers cof).comp (toBareLocalization covers cof)

theorem bare_localization_graph_exact {A B : Models} (arrow : (ModelCat).Hom A B) :
    (bareLocalizationGraph (sortEq := sortEq) covers cof).map arrow = Quot.mk _ (bareGraph covers cof arrow) :=
  rfl

theorem bare_graph_inverts {A B : Models} (arrow : (ModelCat).Hom A B)
    (certified : Nonempty (LeftLeg cof arrow.carrier)) :
    Nonempty (RoofLocalization.Inverse ((bareLocalizationGraph (sortEq := sortEq) covers cof).map arrow)) := by
  obtain ⟨lifts⟩ := certified
  let original := RoofLocalization.graph_inverts covers cof arrow lifts
  let forget := toBareLocalization (sortEq := sortEq) covers cof
  exact ⟨⟨forget.map original.inv,
    (forget.map_comp _ _).symm.trans ((congrArg forget.map original.forward_inv).trans (forget.map_id A)),
    (forget.map_comp _ _).symm.trans ((congrArg forget.map original.inv_forward).trans (forget.map_id B))⟩⟩

universe u v

/-- Bare roof localization has the ordinary universal property at
    strict arrows for which CCHM fillers merely exist. -/
theorem bare_universal {E : SortCategory.{u,v}} (F : Functor (ModelCat) E)
    (inverts : ∀ {A B : Models} (arrow : (ModelCat).Hom A B), Nonempty (LeftLeg cof arrow.carrier) →
      Nonempty (RoofLocalization.Inverse (F.map arrow))) :
    ∃ lifted : Functor (WithoutFillers) E, (bareLocalizationGraph covers cof).comp lifted = F ∧
      ∀ other : Functor (WithoutFillers) E, (bareLocalizationGraph covers cof).comp other = F → other = lifted := by
  classical
  obtain ⟨chosen,chosenComputes,unique⟩ :=
    RoofLocalization.universal covers cof F (fun arrow lifts => Classical.choice (inverts arrow ⟨lifts⟩))
  let toChosen := toChosenLocalization (sortEq := sortEq) covers cof
  let toBare := toBareLocalization (sortEq := sortEq) covers cof
  let graph := RoofLocalization.graph (sortEq := sortEq) covers cof
  refine ⟨toChosen.comp chosen,?_,?_⟩
  · exact (congrArg (fun change => graph.comp (change.comp chosen))
      (chosen_bare_roundtrip (sortEq := sortEq) covers cof)).trans chosenComputes
  · intro other computes
    have forced := unique (toBare.comp other) computes
    exact (congrArg (fun change => change.comp other) (bare_chosen_roundtrip (sortEq := sortEq) covers cof)).symm.trans
      (congrArg toChosen.comp forced)

end Localization

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofFillerIndependence

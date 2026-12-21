import CubicalSignatureCarrierAdjointification

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection

open CarrierAdjointification (NaturalPath NaturalZigzag WeakInverse)
open RoofLocalization (Functor Inverse)
open BrownDenominators (UniformFillers)

universe m u v w x

namespace Carrier

variable {A B C : Presheaf.{m}}

def reverse : ∀ {first next : Map A B}, NaturalZigzag first next → NaturalZigzag next first
  | _, _, .refl map => .refl map
  | _, _, .forward path => .backward path
  | _, _, .backward path => .forward path
  | _, _, .thenPath first next => .thenPath (reverse next) (reverse first)

def after (change : Map B C) :
    ∀ {first next : Map A B}, NaturalZigzag first next → NaturalZigzag (first.thenMap change) (next.thenMap change)
  | _, _, .refl map => .refl (map.thenMap change)
  | _, _, .forward path => .forward (path.post change)
  | _, _, .backward path => .backward (path.post change)
  | _, _, .thenPath first next => .thenPath (after change first) (after change next)

def before (change : Map C A) :
    ∀ {first next : Map A B}, NaturalZigzag first next → NaturalZigzag (change.thenMap first) (change.thenMap next)
  | _, _, .refl map => .refl (change.thenMap map)
  | _, _, .forward path => .forward (path.pre change)
  | _, _, .backward path => .backward (path.pre change)
  | _, _, .thenPath first next => .thenPath (before change first) (before change next)

def homotopySetoid (A B : Presheaf.{m}) : Setoid (Map A B) where
  r first next := Nonempty (NaturalZigzag first next)
  iseqv := ⟨fun map => ⟨.refl map⟩, fun ⟨trace⟩ => ⟨reverse trace⟩,
    fun ⟨first⟩ ⟨next⟩ => ⟨.thenPath first next⟩⟩

abbrev Hom (A B : Presheaf.{m}) := Quotient (homotopySetoid A B)

def graph (map : Map A B) : Hom A B :=
  Quotient.mk _ map

theorem graph_eq_iff {first next : Map A B} :
    graph first = graph next ↔ Nonempty (NaturalZigzag first next) :=
  ⟨Quotient.exact (s := homotopySetoid A B), Quotient.sound (s := homotopySetoid A B)⟩

def thenDo (first : Hom A B) (next : Hom B C) : Hom A C :=
  Quotient.liftOn₂ first next (fun first next => graph (first.thenMap next)) (by
    rintro first next first' next' ⟨prior⟩ ⟨later⟩
    exact Quotient.sound (s := homotopySetoid A C) ⟨.thenPath (after next prior) (before first' later)⟩)

/-- The actual homotopy category of cubical presheaves, with arrows
quotiented by finite natural cubical homotopies. -/
def category : SortCategory.{m+1,m} where
  Obj := Presheaf
  Hom := Hom
  id object := graph (Map.identityMap object)
  thenDo := thenDo
  id_then := by
    intro A B map
    obtain ⟨original, rfl⟩ := Quotient.exists_rep map
    rfl
  then_id := by
    intro A B map
    obtain ⟨original, rfl⟩ := Quotient.exists_rep map
    rfl
  assoc := by
    intro A B C D first next last
    obtain ⟨a, rfl⟩ := Quotient.exists_rep first
    obtain ⟨b, rfl⟩ := Quotient.exists_rep next
    obtain ⟨c, rfl⟩ := Quotient.exists_rep last
    rfl

/-- Invertibility in this category is equivalent to actual maps in
both directions and finite natural inverse homotopies. -/
theorem inverse_iff_weak (map : Map A B) :
    Nonempty (Inverse (E := category) (graph map)) ↔ Nonempty (WeakInverse map) := by
  constructor
  · rintro ⟨inv⟩
    obtain ⟨representative, underlying⟩ := Quotient.exists_rep inv.inv
    have first : graph (map.thenMap representative) = graph (Map.identityMap A) :=
      (congrArg (thenDo (graph map)) underlying).trans inv.forward_inv
    have next : graph (representative.thenMap map) = graph (Map.identityMap B) :=
      (congrArg (fun value => thenDo value (graph map)) underlying).trans inv.inv_forward
    obtain ⟨unit⟩ := graph_eq_iff.mp first
    obtain ⟨counit⟩ := graph_eq_iff.mp next
    exact ⟨representative,unit,counit⟩
  · rintro ⟨weak⟩
    exact ⟨graph weak.inverse, graph_eq_iff.mpr ⟨weak.unit⟩, graph_eq_iff.mpr ⟨weak.counit⟩⟩

/-- The chosen centre of a uniform map is a strict section and its
natural fibre contraction gives the second inverse homotopy. -/
def inverseOfUniform (map : Map A B) (uniform : UniformFillers (over := map) Cofibrations.original) :
    Inverse (E := category) (graph map) :=
  let fibres := uniform.contractedFibres
  ⟨graph fibres.centre, graph_eq_iff.mpr ⟨.forward ⟨fibres.line,fibres.natural,fibres.lower,fibres.upper⟩⟩,
    congrArg graph (Map.equal_of_apply_eq fun {_} point => fibres.sectionAt point)⟩

end Carrier

section FunctorInverse

variable {D : SortCategory.{u,v}} {E : SortCategory.{w,x}}
  (F : Functor D E) {a b : D.Obj} {arrow : D.Hom a b}

def mapInverse (inverse : Inverse (E := D) arrow) : Inverse (F.map arrow) where
  inv := F.map inverse.inv
  forward_inv := (F.map_comp arrow inverse.inv).symm.trans
    ((congrArg F.map inverse.forward_inv).trans (F.map_id a))
  inv_forward := (F.map_comp inverse.inv arrow).symm.trans
    ((congrArg F.map inverse.inv_forward).trans (F.map_id b))

def inverseOfSection {D : SortCategory.{u,v}} {a b : D.Obj}
    {projection : D.Hom b a} {entry : D.Hom a b} (inverse : Inverse projection)
    (split : D.thenDo entry projection = D.id a) : Inverse entry where
  inv := projection
  forward_inv := split
  inv_forward :=
    (congrArg (D.thenDo projection) (Inverse.cancel_right inverse (split.trans inverse.inv_forward.symm))).trans
      inverse.forward_inv

def composeInverse {D : SortCategory.{u,v}} {a b c : D.Obj}
    {first : D.Hom a b} {next : D.Hom b c} (lower : Inverse first) (higher : Inverse next) :
    Inverse (D.thenDo first next) where
  inv := D.thenDo higher.inv lower.inv
  forward_inv := by
    calc
      D.thenDo (D.thenDo first next) (D.thenDo higher.inv lower.inv) =
          D.thenDo first (D.thenDo next (D.thenDo higher.inv lower.inv)) := D.assoc _ _ _
      _ = D.thenDo first (D.thenDo (D.thenDo next higher.inv) lower.inv) :=
        congrArg (D.thenDo first) (D.assoc next higher.inv lower.inv).symm
      _ = D.thenDo first (D.thenDo (D.id b) lower.inv) :=
        congrArg (fun f => D.thenDo first (D.thenDo f lower.inv)) higher.forward_inv
      _ = D.thenDo first lower.inv := congrArg (D.thenDo first) (D.id_then _)
      _ = D.id a := lower.forward_inv
  inv_forward := by
    calc
      D.thenDo (D.thenDo higher.inv lower.inv) (D.thenDo first next) =
          D.thenDo higher.inv (D.thenDo lower.inv (D.thenDo first next)) := D.assoc _ _ _
      _ = D.thenDo higher.inv (D.thenDo (D.thenDo lower.inv first) next) :=
        congrArg (D.thenDo higher.inv) (D.assoc lower.inv first next).symm
      _ = D.thenDo higher.inv (D.thenDo (D.id b) next) :=
        congrArg (fun f => D.thenDo higher.inv (D.thenDo f next)) lower.inv_forward
      _ = D.thenDo higher.inv next := congrArg (D.thenDo higher.inv) (D.id_then _)
      _ = D.id c := higher.inv_forward

end FunctorInverse

namespace Localization

variable {D : SortCategory.{u,v}} (weak : ∀ {a b}, D.Hom a b → Prop)

/-- Typed words in the actual category and formal backwards arrows
only for maps satisfying the indicated denominator predicate. -/
inductive Word : D.Obj → D.Obj → Type (max u v)
  | id (a : D.Obj) : Word a a
  | send {a b} (arrow : D.Hom a b) : Word a b
  | undo {a b} (arrow : D.Hom a b) (certified : weak arrow) : Word b a
  | append {a b c} (first : Word a b) (next : Word b c) : Word a c

/-- The congruence imposes exactly category laws, the original
composition, and two inverse equations for each guarded denominator. -/
inductive Equation : ∀ {a b}, Word weak a b → Word weak a b → Prop
  | refl {a b} (word : Word weak a b) : Equation word word
  | symm {a b} {first next : Word weak a b} : Equation first next → Equation next first
  | trans {a b} {first middle next : Word weak a b} :
      Equation first middle → Equation middle next → Equation first next
  | append {a b c} {first first' : Word weak a b} {next next' : Word weak b c} :
      Equation first first' → Equation next next' → Equation (.append first next) (.append first' next')
  | idBefore {a b} (word : Word weak a b) : Equation (.append (.id a) word) word
  | idAfter {a b} (word : Word weak a b) : Equation (.append word (.id b)) word
  | assoc {a b c e} (first : Word weak a b) (next : Word weak b c) (last : Word weak c e) :
      Equation (.append (.append first next) last) (.append first (.append next last))
  | originalId (a : D.Obj) : Equation (.send (D.id a)) (.id a)
  | originalComp {a b c} (first : D.Hom a b) (next : D.Hom b c) :
      Equation (.send (D.thenDo first next)) (.append (.send first) (.send next))
  | inverseAfter {a b} (arrow : D.Hom a b) (certified : weak arrow) :
      Equation (.append (.send arrow) (.undo arrow certified)) (.id a)
  | inverseBefore {a b} (arrow : D.Hom a b) (certified : weak arrow) :
      Equation (.append (.undo arrow certified) (.send arrow)) (.id b)

def words (a b : D.Obj) : Setoid (Word weak a b) where
  r := Equation weak
  iseqv := ⟨.refl, .symm, .trans⟩

abbrev Classes (a b : D.Obj) := Quotient (words weak a b)

def read {a b : D.Obj} (word : Word weak a b) : Classes weak a b :=
  Quotient.mk _ word

private def compose {a b c : D.Obj} (first : Classes weak a b) (next : Classes weak b c) : Classes weak a c :=
  Quotient.liftOn₂ first next (fun first next => read weak (.append first next))
    (fun _ _ _ _ first next => Quotient.sound (s := words weak a c) (.append first next))

/-- Ordinary localization by the specified denominator arrows. -/
def category : SortCategory.{u,max u v} where
  Obj := D.Obj
  Hom := Classes weak
  id a := read weak (.id a)
  thenDo := compose weak
  id_then := by
    intro a b arrow
    obtain ⟨word, rfl⟩ := Quotient.exists_rep arrow
    exact Quotient.sound (s := words weak a b) (.idBefore word)
  then_id := by
    intro a b arrow
    obtain ⟨word, rfl⟩ := Quotient.exists_rep arrow
    exact Quotient.sound (s := words weak a b) (.idAfter word)
  assoc := by
    intro a b c d first next final
    obtain ⟨first, rfl⟩ := Quotient.exists_rep first
    obtain ⟨next, rfl⟩ := Quotient.exists_rep next
    obtain ⟨final, rfl⟩ := Quotient.exists_rep final
    exact Quotient.sound (s := words weak a d) (.assoc first next final)

def includeMaps : Functor D (category weak) where
  obj := id
  map arrow := read weak (.send arrow)
  map_id a := Quotient.sound (s := words weak a a) (.originalId a)
  map_comp first next := Quotient.sound (.originalComp first next)

def inverts {a b : D.Obj} (arrow : D.Hom a b) (certified : weak arrow) :
    Inverse (E := category weak) ((includeMaps weak).map arrow) :=
  ⟨read weak (.undo arrow certified), Quotient.sound (.inverseAfter arrow certified),
    Quotient.sound (.inverseBefore arrow certified)⟩

section Universal

variable {E : SortCategory.{w,x}} (F : Functor D E)
  (chosen : ∀ {a b} (arrow : D.Hom a b), weak arrow → Inverse (F.map arrow))

private def evaluate : ∀ {a b}, Word weak a b → E.Hom (F.obj a) (F.obj b)
  | _, _, .id a => E.id (F.obj a)
  | _, _, .send arrow => F.map arrow
  | _, _, .undo arrow certified => (chosen arrow certified).inv
  | _, _, .append first next => E.thenDo (evaluate first) (evaluate next)

private theorem composite_congr {a b c : E.Obj}
    {first left : E.Hom a b} {next right : E.Hom b c} (lower : first = left) (upper : next = right) :
    E.thenDo first next = E.thenDo left right :=
  (congrArg (fun arrow => E.thenDo arrow next) lower).trans (congrArg (E.thenDo left) upper)

private theorem equivalent {a b : D.Obj} {first next : Word weak a b} (proof : Equation weak first next) :
    evaluate weak F chosen first = evaluate weak F chosen next := by
  induction proof with
  | refl _ => rfl
  | symm _ earlier => exact earlier.symm
  | trans _ _ earlier later => exact earlier.trans later
  | append _ _ earlier later => exact composite_congr earlier later
  | idBefore word => exact E.id_then _
  | idAfter word => exact E.then_id _
  | assoc first next final => exact E.assoc _ _ _
  | originalId a => exact F.map_id a
  | originalComp first next => exact F.map_comp first next
  | inverseAfter arrow certified => exact (chosen arrow certified).forward_inv
  | inverseBefore arrow certified => exact (chosen arrow certified).inv_forward

def descend : Functor (category weak) E where
  obj := F.obj
  map := Quotient.lift (evaluate weak F chosen) (fun _ _ agrees => equivalent weak F chosen agrees)
  map_id _ := rfl
  map_comp := by
    intro a b c first next
    obtain ⟨first, rfl⟩ := Quotient.exists_rep first
    obtain ⟨next, rfl⟩ := Quotient.exists_rep next
    rfl

theorem descend_graph : (includeMaps weak).comp (descend weak F chosen) = F :=
  Functor.ext rfl (heq_of_eq rfl)

theorem descend_unique (other : Functor (category weak) E)
    (agrees : (includeMaps weak).comp other = F) :
    other = descend weak F chosen := by
  subst F
  refine Functor.ext (first := other) (next := descend weak ((includeMaps weak).comp other) chosen) rfl ?_
  apply heq_of_eq
  funext a b arrow
  obtain ⟨word, rfl⟩ := Quotient.exists_rep arrow
  induction word with
  | id a => exact other.map_id a
  | send arrow => rfl
  | undo arrow certified => exact Inverse.unique (mapInverse other (inverts weak arrow certified)) (chosen arrow certified)
  | append first next firstEq nextEq =>
    exact (other.map_comp (read weak first) (read weak next)).trans (composite_congr firstEq nextEq)

end Universal

end Localization

section GuardedModels

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open DeclarativeRaw.Named (Names)
open RoofLocalization (Model Strict)
open GuardedRoofComposition (Denominator)

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts) (sortEq : DecidableEq J.Obj)

set_option hygiene false in
local notation "ModelCat" => RoofLocalization.strictCategory covers sortEq

set_option hygiene false in
local notation "Models" => Model covers sortEq

abbrev guardedLocalization := Localization.category (D := ModelCat) (Denominator covers)
def localize : Functor ModelCat (guardedLocalization covers sortEq) :=
  Localization.includeMaps (Denominator covers)

def sortwise (Index : Type m) : SortCategory.{m+1,m} where
  Obj := Index → Presheaf.{m}
  Hom first next := ∀ sort, Carrier.Hom (first sort) (next sort)
  id model sort := (Carrier.category).id (model sort)
  thenDo first next sort := Carrier.thenDo (first sort) (next sort)
  id_then move := funext fun sort => (Carrier.category).id_then (move sort)
  then_id move := funext fun sort => (Carrier.category).then_id (move sort)
  assoc first next last := funext fun sort => (Carrier.category).assoc (first sort) (next sort) (last sort)

def strictCarrier : Functor ModelCat (sortwise J.Obj) where
  obj model := model.carrier.carrier
  map arrow sort := Carrier.graph (arrow.carrier.component sort)
  map_id _ := rfl
  map_comp _ _ := rfl

noncomputable def invertDenominator {A B : Models} (arrow : (ModelCat).Hom A B)
    (certified : Denominator covers arrow) : Inverse ((strictCarrier covers sortEq).map arrow) := by
  let fills := Classical.choice certified.uniform
  let inverses := fun sort => Carrier.inverseOfUniform (arrow.carrier.component sort) (fills sort)
  exact ⟨fun sort => (inverses sort).inv, funext fun sort => (inverses sort).forward_inv,
    funext fun sort => (inverses sort).inv_forward⟩

/-- The sortwise carrier homotopy functor descends along the ordinary
localization of the actual guarded denominator class. -/
noncomputable def localizedCarrier : Functor (guardedLocalization covers sortEq) (sortwise J.Obj) :=
  Localization.descend (Denominator covers) (strictCarrier covers sortEq) (invertDenominator covers sortEq)

theorem localizedCarrier_graph :
    (localize covers sortEq).comp (localizedCarrier covers sortEq) = strictCarrier covers sortEq :=
  Localization.descend_graph _ _ _

variable {A B : Models} (arrow : (ModelCat).Hom A B)

/-- A strict arrow made invertible by ordinary guarded localization
is an actual cubical homotopy equivalence on each carrier sort. -/
theorem localizedInverse_reflects_weak
    (inverted : Inverse ((localize covers sortEq).map arrow)) :
    ∀ sort, Nonempty (WeakInverse (arrow.carrier.component sort)) := by
  intro sort
  let hasInverse := mapInverse (localizedCarrier covers sortEq) inverted
  exact (Carrier.inverse_iff_weak (arrow.carrier.component sort)).mp
    ⟨⟨hasInverse.inv sort, congrFun hasInverse.forward_inv sort, congrFun hasInverse.inv_forward sort⟩⟩

/-- Even an arbitrary isomorphism in the localization gives carrier
homotopy equivalences represented by actual cubical maps. -/
theorem localizedObjectInverse_has_carrierEquivalence
    (underlying : (guardedLocalization covers sortEq).Hom A B) (inverted : Inverse underlying) :
    ∀ sort, ∃ map : Map (A.carrier.carrier sort) (B.carrier.carrier sort), Nonempty (WeakInverse map) := by
  intro sort
  let carrier := localizedCarrier covers sortEq
  let inverse := mapInverse carrier inverted
  obtain ⟨map, reads⟩ := Quotient.exists_rep ((carrier.map underlying) sort)
  have carrierInverse : Inverse (E := Carrier.category) ((carrier.map underlying) sort) :=
    ⟨inverse.inv sort, congrFun inverse.forward_inv sort, congrFun inverse.inv_forward sort⟩
  have equal : Carrier.graph map = (carrier.map underlying) sort := reads
  have witness : Inverse (E := Carrier.category) (Carrier.graph map) :=
    Eq.mp (congrArg (fun line : Carrier.Hom (A.carrier.carrier sort) (B.carrier.carrier sort) =>
      Inverse (E := Carrier.category) line) equal.symm) carrierInverse
  exact ⟨map, (Carrier.inverse_iff_weak map).mp ⟨witness⟩⟩

section ActualRoofs

set_option hygiene false in
local notation "Localized" => guardedLocalization covers sortEq

set_option hygiene false in
local notation "Roofs(" a "," b ")" => ComponentRoofNerves.roofCategory covers a b

set_option hygiene false in
local infixl:70 " ≫ₗ " => (Localized).thenDo

/-- Strict maps with identical carrier maps become equal after the
guarded localization cancels the codomain row-witness projection. -/
theorem localized_eq_of_carrier {first next : (ModelCat).Hom A B}
    (same : first.carrier = next.carrier) :
    (localize covers sortEq).map first = (localize covers sortEq).map next := by
  let graph := localize covers sortEq
  let collapse := RoofLocalization.collapse covers B
  have onRows := RoofLocalization.collapse_equal covers same
  have common : graph.map first ≫ₗ graph.map collapse = graph.map next ≫ₗ graph.map collapse :=
    (graph.map_comp first collapse).symm.trans ((congrArg graph.map onRows).trans (graph.map_comp next collapse))
  exact Inverse.cancel_right
    (Localization.inverts (Denominator covers) collapse (GuardedRoofComposition.collapse_denominator covers B)) common

private theorem roofDenominator (roof : (Roofs(A,B)).Obj) : Denominator covers roof.val.val.left :=
  ⟨roof.val.property, roof.property⟩

/-- Interpret an actual guarded roof using the formal inverse of its
guarded left leg and the original strict right leg. -/
def roofFraction (roof : (Roofs(A,B)).Obj) : (Localized).Hom A B :=
  let graph := localize covers sortEq
  (Localization.inverts (Denominator covers) roof.val.val.left (roofDenominator covers sortEq roof)).inv ≫ₗ
    graph.map roof.val.val.right

theorem roofFraction_graph (arrow : (ModelCat).Hom A B) :
    roofFraction covers sortEq (GuardedRoofComposition.graphRoof covers arrow) =
      (localize covers sortEq).map arrow := by
  let graph := localize covers sortEq
  let roof := GuardedRoofComposition.graphRoof covers arrow
  let inverse := Localization.inverts (Denominator covers) roof.val.val.left (roofDenominator covers sortEq roof)
  have identity : inverse.inv = (Localized).id A := Inverse.inv_of_id inverse (graph.map_id A)
  exact (congrArg (fun left => left ≫ₗ graph.map arrow) identity).trans ((Localized).id_then (graph.map arrow))

/-- A strict refinement of guarded roofs gives exactly the same
fraction, without any weak-equivalence hypothesis on the refinement. -/
theorem roofFraction_refines {first next : (Roofs(A,B)).Obj} (refinement : (Roofs(A,B)).Hom first next) :
    roofFraction covers sortEq first = roofFraction covers sortEq next := by
  let graph := localize covers sortEq
  let left := graph.map first.val.val.left
  let nextLeft := graph.map next.val.val.left
  let right := graph.map first.val.val.right
  let nextRight := graph.map next.val.val.right
  let compare := graph.map refinement.value
  let sourceInverse := Localization.inverts (Denominator covers) first.val.val.left (roofDenominator covers sortEq first)
  let targetInverse := Localization.inverts (Denominator covers) next.val.val.left (roofDenominator covers sortEq next)
  have leftTriangle : compare ≫ₗ nextLeft = left :=
    (graph.map_comp refinement.value next.val.val.left).symm.trans (congrArg graph.map refinement.left)
  have rightTriangle : compare ≫ₗ nextRight = right :=
    (graph.map_comp refinement.value next.val.val.right).symm.trans (congrArg graph.map refinement.right)
  apply Inverse.cancel_left sourceInverse
  change left ≫ₗ (sourceInverse.inv ≫ₗ right) = left ≫ₗ (targetInverse.inv ≫ₗ nextRight)
  calc
    left ≫ₗ (sourceInverse.inv ≫ₗ right) = (left ≫ₗ sourceInverse.inv) ≫ₗ right := ((Localized).assoc _ _ _).symm
    _ = (Localized).id _ ≫ₗ right := congrArg (fun map => map ≫ₗ right) sourceInverse.forward_inv
    _ = right := (Localized).id_then _
    _ = compare ≫ₗ nextRight := rightTriangle.symm
    _ = (compare ≫ₗ (Localized).id _) ≫ₗ nextRight :=
      congrArg (fun map => map ≫ₗ nextRight) ((Localized).then_id compare).symm
    _ = (compare ≫ₗ (nextLeft ≫ₗ targetInverse.inv)) ≫ₗ nextRight :=
      congrArg (fun map => (compare ≫ₗ map) ≫ₗ nextRight) targetInverse.forward_inv.symm
    _ = ((compare ≫ₗ nextLeft) ≫ₗ targetInverse.inv) ≫ₗ nextRight :=
      congrArg (fun map => map ≫ₗ nextRight) ((Localized).assoc _ _ _).symm
    _ = (left ≫ₗ targetInverse.inv) ≫ₗ nextRight :=
      congrArg (fun map => (map ≫ₗ targetInverse.inv) ≫ₗ nextRight) leftTriangle
    _ = left ≫ₗ (targetInverse.inv ≫ₗ nextRight) := (Localized).assoc _ _ _

theorem roofFraction_zigzag {first next : (Roofs(A,B)).Obj}
    (path : RoofNerves.Nerve.EdgePath (Roofs(A,B)) first next) :
    roofFraction covers sortEq first = roofFraction covers sortEq next := by
  induction path with
  | constant _ => rfl
  | edge refinement => exact roofFraction_refines covers sortEq refinement
  | backward refinement => exact (roofFraction_refines covers sortEq refinement).symm
  | thenPath _ _ initial final => exact initial.trans final

private theorem cancel_fraction {X Y Z W : (Localized).Obj}
    (first : (Localized).Hom X Y) {projection : (Localized).Hom Y Z}
    (inverse : Inverse (E := Localized) projection) (last : (Localized).Hom Y W) :
    (first ≫ₗ projection) ≫ₗ (inverse.inv ≫ₗ last) = first ≫ₗ last := by
  calc
    (first ≫ₗ projection) ≫ₗ (inverse.inv ≫ₗ last) =
        first ≫ₗ (projection ≫ₗ (inverse.inv ≫ₗ last)) := (Localized).assoc _ _ _
    _ = first ≫ₗ ((projection ≫ₗ inverse.inv) ≫ₗ last) :=
      congrArg ((Localized).thenDo first) ((Localized).assoc _ _ _).symm
    _ = first ≫ₗ ((Localized).id Y ≫ₗ last) :=
      congrArg (fun move => first ≫ₗ (move ≫ₗ last)) inverse.forward_inv
    _ = first ≫ₗ last := congrArg ((Localized).thenDo first) ((Localized).id_then last)

/-- This comparison respects the actual guarded paired-row
composition. The carrier pullback square becomes a strict equality
in the localization by cancelling the common row projection. -/
theorem roofFraction_compose {D : Models} (first : (Roofs(A,B)).Obj) (next : (Roofs(B,D)).Obj) :
    roofFraction covers sortEq (GuardedRoofComposition.composeRoof covers first next) =
      roofFraction covers sortEq first ≫ₗ roofFraction covers sortEq next := by
  let graph := localize covers sortEq
  let joined := GuardedRoofComposition.composeRoof covers first next
  let p := first.val.val.left
  let q := first.val.val.right
  let r := next.val.val.left
  let s := next.val.val.right
  let u := ReflectedEndpointRoofs.projectLeft covers q r
  let v := ReflectedEndpointRoofs.projectRight covers q r
  let ip := Localization.inverts (Denominator covers) p (roofDenominator covers sortEq first)
  let ir := Localization.inverts (Denominator covers) r (roofDenominator covers sortEq next)
  let ij := Localization.inverts (Denominator covers) joined.val.val.left (roofDenominator covers sortEq joined)
  have left : graph.map joined.val.val.left = graph.map u ≫ₗ graph.map p := graph.map_comp u p
  have right : graph.map joined.val.val.right = graph.map v ≫ₗ graph.map s := graph.map_comp v s
  have common : graph.map u ≫ₗ graph.map q = graph.map v ≫ₗ graph.map r :=
    (graph.map_comp u q).symm.trans ((localized_eq_of_carrier covers sortEq
      (DiagramPullback.commutes q.carrier r.carrier)).trans (graph.map_comp v r))
  let one := graph.map joined.val.val.left
  apply Inverse.cancel_left ij
  change one ≫ₗ (ij.inv ≫ₗ graph.map joined.val.val.right) =
    one ≫ₗ ((ip.inv ≫ₗ graph.map q) ≫ₗ (ir.inv ≫ₗ graph.map s))
  have nativeRight : one ≫ₗ (ij.inv ≫ₗ graph.map joined.val.val.right) = graph.map joined.val.val.right :=
    ((Localized).assoc one ij.inv (graph.map joined.val.val.right)).symm.trans
      ((congrArg (fun move => move ≫ₗ graph.map joined.val.val.right) ij.forward_inv).trans
        ((Localized).id_then (graph.map joined.val.val.right)))
  let tail := ir.inv ≫ₗ graph.map s
  let head := ip.inv ≫ₗ graph.map q
  have following : (graph.map v ≫ₗ graph.map r) ≫ₗ tail = graph.map v ≫ₗ graph.map s :=
    cancel_fraction covers sortEq (graph.map v) ir (graph.map s)
  have initial : (graph.map u ≫ₗ graph.map p) ≫ₗ head = graph.map u ≫ₗ graph.map q :=
    cancel_fraction covers sortEq (graph.map u) ip (graph.map q)
  have through : one ≫ₗ (head ≫ₗ tail) = graph.map v ≫ₗ graph.map s :=
    (congrArg (fun move => move ≫ₗ (head ≫ₗ tail)) left).trans
      (((Localized).assoc (graph.map u ≫ₗ graph.map p) head tail).symm.trans
        ((congrArg (fun move => move ≫ₗ tail) initial).trans
          ((congrArg (fun move => move ≫ₗ tail) common).trans following)))
  exact nativeRight.trans (right.trans through.symm)

/-- Witnessed inverse guarded roof paths reflect to actual inverse
carrier homotopies of the strict graph. -/
theorem graphRoof_inverse_reflects_weak (arrow : (ModelCat).Hom A B) (inverse : (Roofs(B,A)).Obj)
    (unit : RoofNerves.Nerve.EdgePath (Roofs(A,A))
      (GuardedRoofComposition.composeRoof covers (GuardedRoofComposition.graphRoof covers arrow) inverse)
      (GuardedRoofComposition.graphRoof covers ((ModelCat).id A)))
    (counit : RoofNerves.Nerve.EdgePath (Roofs(B,B))
      (GuardedRoofComposition.composeRoof covers inverse (GuardedRoofComposition.graphRoof covers arrow))
      (GuardedRoofComposition.graphRoof covers ((ModelCat).id B))) :
    ∀ sort, Nonempty (WeakInverse (arrow.carrier.component sort)) := by
  let graph := localize covers sortEq
  let original := GuardedRoofComposition.graphRoof covers arrow
  let inver := roofFraction covers sortEq inverse
  have first := (congrArg (fun move => move ≫ₗ inver) (roofFraction_graph covers sortEq arrow).symm).trans
    ((roofFraction_compose covers sortEq original inverse).symm.trans
      ((roofFraction_zigzag covers sortEq unit).trans
        ((roofFraction_graph covers sortEq ((ModelCat).id A)).trans (graph.map_id A))))
  have next := (congrArg ((Localized).thenDo inver) (roofFraction_graph covers sortEq arrow).symm).trans
    ((roofFraction_compose covers sortEq inverse original).symm.trans
      ((roofFraction_zigzag covers sortEq counit).trans
        ((roofFraction_graph covers sortEq ((ModelCat).id B)).trans (graph.map_id B))))
  exact localizedInverse_reflects_weak covers sortEq arrow ⟨inver,first,next⟩

end ActualRoofs

section CheckedFactorization

open BrownMappingPaths (CheckedPathRows)
open BrownMappingPathDenominators (CarrierKan strictLeftDenominator)
open CarrierAdjointification (strictRightDenominatorOfWeakInverse)
open BrownWellFoundedMatching (RootedChart matchingCone)
open ComponentRoofNerves (CoversRows)

set_option hygiene false in
local notation "Guarded" => guardedLocalization covers sortEq

set_option hygiene false in
local infixl:70 " ≫ₘ " => (ModelCat).thenDo

variable (checked : CheckedPathRows covers B)

include checked in
/-- For a strict arrow with the indicated checked mapping-path model,
fibrancy and row coverage supply the reverse implication of carrier
reflection. The proof inverts the two actual guarded legs. -/
theorem localizedInverse_iff_weak_of_mappingPath
    (sourceKan : ∀ sort, CarrierKan (A.carrier.carrier sort))
    (targetKan : ∀ sort, CarrierKan (B.carrier.carrier sort))
    (charts : ∀ sort, RootedChart J sort)
    (matchingKan : ∀ sort (node : (charts sort).shape.Node),
      Kan Cofibrations.original (matchingCone (charts sort).shape B.carrier node))
    (rows : CoversRows covers arrow) :
    Nonempty (Inverse ((localize covers sortEq).map arrow)) ↔
      ∀ sort, Nonempty (WeakInverse (arrow.carrier.component sort)) := by
  constructor
  · rintro ⟨inverted⟩
    exact localizedInverse_reflects_weak covers sortEq arrow inverted
  · intro weak
    let graph := localize covers sortEq
    let left := checked.project covers arrow
    let sectionMap := checked.sectionMap covers arrow
    let right := checked.value covers arrow
    have firstDenominator : Denominator covers left := strictLeftDenominator covers checked arrow charts matchingKan
    have rightDenominator : Denominator covers right :=
      strictRightDenominatorOfWeakInverse covers checked arrow sourceKan targetKan
        (fun sort => Classical.choice (weak sort)) rows
    have split : (Guarded).thenDo (graph.map sectionMap) (graph.map left) = (Guarded).id A :=
      (graph.map_comp sectionMap left).symm.trans
        ((congrArg graph.map (checked.section_project covers arrow)).trans (graph.map_id A))
    let sourceInverse := inverseOfSection (Localization.inverts (Denominator covers) left firstDenominator) split
    let rightInverse := Localization.inverts (Denominator covers) right rightDenominator
    have factor : (Guarded).thenDo (graph.map sectionMap) (graph.map right) = graph.map arrow :=
      (graph.map_comp sectionMap right).symm.trans (congrArg graph.map (checked.section_value covers arrow))
    exact ⟨factor ▸ composeInverse sourceInverse rightInverse⟩

end CheckedFactorization

end GuardedModels

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection

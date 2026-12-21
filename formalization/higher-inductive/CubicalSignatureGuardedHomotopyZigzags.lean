import CubicalSignatureGuardedHomotopyInversion

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedHomotopyZigzags

open Signature LedgerIteration ConstructorCharts ScheduledTarget
open DeclarativeRaw.Named (Names)
open RoofLocalization (Model Strict Functor Transformation Inverse)
open GuardedRoofComposition (Denominator graphRoof composeRoof composeMove composeMove_id composeMove_comp)
open GuardedHomotopyInversion (GuardedHomotopy post)
open ReflectedEndpointRoofs (mixedLift mixed_lift_unique projectLeft projectRight)
open RoofFillerIndependence (BareRoof)
open RoofNerves

universe m u v w z r s

/-- A finite chain of simplicial homotopies in either direction.
    Each generating homotopy retains all its degreewise maps. -/
inductive SimplicialZigzag {P : SortCategory.{u,v}} {Q : SortCategory.{w,z}} :
    Functor P Q → Functor P Q → Prop where
  | refl (functor : Functor P Q) : SimplicialZigzag functor functor
  | step {f g : Functor P Q} : Nerve.SimplicialHomotopy f g → SimplicialZigzag f g
  | reverse {f g : Functor P Q} : SimplicialZigzag f g → SimplicialZigzag g f
  | trans {f g h : Functor P Q} : SimplicialZigzag f g → SimplicialZigzag g h → SimplicialZigzag f h

namespace SimplicialZigzag

variable {P : SortCategory.{u,v}} {Q : SortCategory.{w,z}} {R : SortCategory.{r,s}}

/-- Each homotopy in the finite zigzag can be precomposed with a
    functor without changing its simplicial indexing. -/
theorem whiskerBefore {f g : Functor Q R} (path : SimplicialZigzag f g) (before : Functor P Q) :
    SimplicialZigzag (before.comp f) (before.comp g) := by
  induction path with
  | refl _ => exact .refl _
  | step proof =>
    exact .step {
      value simplex time := proof.value (Nerve.map before simplex) time
      atZero simplex := proof.atZero (Nerve.map before simplex)
      atOne simplex := proof.atOne (Nerve.map before simplex)
      natural simplex time shape := proof.natural (Nerve.map before simplex) time shape }
  | reverse _ ih => exact .reverse ih
  | trans _ _ left right => exact .trans left right

theorem whiskerAfter {f g : Functor P Q} (path : SimplicialZigzag f g) (after : Functor Q R) :
    SimplicialZigzag (f.comp after) (g.comp after) := by
  induction path with
  | refl _ => exact .refl _
  | step proof =>
    exact .step {
      value simplex time := Nerve.map after (proof.value simplex time)
      atZero simplex := congrArg (Nerve.map after) (proof.atZero simplex)
      atOne simplex := congrArg (Nerve.map after) (proof.atOne simplex)
      natural simplex time shape := congrArg (Nerve.map after) (proof.natural simplex time shape) }
  | reverse _ ih => exact .reverse ih
  | trans _ _ left right => exact .trans left right

end SimplicialZigzag

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {SortLabel VarLabel Token Root Label : Type m} {sorts : Names SortLabel J.Obj} {sortEq : DecidableEq J.Obj}
  {table : Table SortLabel VarLabel Token Root Label} {header : Table.Checked sorts table}
  {body : Body (J := J) table} {I : Type m} {parts : I → Prefix (C := C) header body}
  (covers : Cover header body parts)

set_option hygiene false in
local notation "Models" => Model covers sortEq
set_option hygiene false in
local notation "Cat" => RoofLocalization.strictCategory covers sortEq
set_option hygiene false in
local notation "Faces" => Cofibrations.original
set_option hygiene false in
local notation "Roofs(" a "," b ")" => ComponentRoofNerves.roofCategory covers a b
set_option hygiene false in
local infixl:70 " ≫ₘ " => (Cat).thenDo

variable {A B D T : Models}

section Precomposition

/-- Left composition uses the actual paired-row pullback and retains
    the endpoint and guard certificates of the composed roofs. -/
noncomputable def prepend (head : (Roofs(A,B)).Obj) (finish : Models) :
    Functor (Roofs(B,finish)) (Roofs(A,finish)) where
  obj last := composeRoof covers head last
  map move := composeMove covers ((Roofs(A,B)).id head) move
  map_id _ := composeMove_id covers _ _
  map_comp first next :=
    composeMove_comp covers ((Roofs(A,B)).id head) ((Roofs(A,B)).id head) first next

/-- A refinement in a fixed preceding column acts naturally on all
    subsequent roof refinements. -/
noncomputable def prependComparison {first next : (Roofs(A,B)).Obj}
    (change : (Roofs(A,B)).Hom first next) (finish : Models) :
    Transformation (prepend covers first finish) (prepend covers next finish) where
  component last := composeMove covers change ((Roofs(B,finish)).id last)
  natural {old new} move :=
    (composeMove_comp covers ((Roofs(A,B)).id first) change move ((Roofs(B,finish)).id new)).symm.trans
      (composeMove_comp covers change ((Roofs(A,B)).id next) ((Roofs(B,finish)).id old) move)

noncomputable def pre (arrow : (Cat).Hom A B) (finish : Models) :
    Functor (Roofs(B,finish)) (Roofs(A,finish)) :=
  prepend covers (GuardedRoofComposition.graphRoof covers arrow) finish

private noncomputable def identityInsertion (roof : (Roofs(A,T)).Obj) :
    (Roofs(A,T)).Hom roof ((pre covers ((Cat).id A) T).obj roof) :=
  ⟨mixedLift covers ((Cat).id A) roof.val.val.left roof.val.val.left ((Cat).id roof.val.val.apex) rfl,rfl,rfl⟩

/-- Insert the literal diagonal into precomposition by identity.
    The inserted first witness is the actual row selected by the
    original left leg. -/
noncomputable def preIdentityComparison (finish : Models) :
    Transformation (Nerve.identity (Roofs(A,finish))) (pre covers ((Cat).id A) finish) where
  component := identityInsertion covers
  natural {first next} move := by
    apply BareRoof.Arrow.ext covers Faces
    let p := next.val.val.left
    let old := first.val.val.left
    let one := move.value ≫ₘ (identityInsertion covers next).value
    let two := (identityInsertion covers first).value ≫ₘ ((pre covers ((Cat).id A) finish).map move).value
    have fitted : old ≫ₘ (Cat).id A = move.value ≫ₘ p := move.left.symm
    have left : one ≫ₘ projectLeft covers ((Cat).id A) p = old := move.left
    exact (mixed_lift_unique covers ((Cat).id A) p old move.value fitted one left rfl).trans
      (mixed_lift_unique covers ((Cat).id A) p old move.value fitted two rfl rfl).symm

/-- The roof for a composite graph refines to the actual paired
    graph, using the strict map on the second coordinate. -/
private noncomputable def graphPair (f : (Cat).Hom A B) (g : (Cat).Hom B D) :
    (Roofs(A,D)).Hom (GuardedRoofComposition.graphRoof covers (f ≫ₘ g))
      (composeRoof covers (GuardedRoofComposition.graphRoof covers f) (GuardedRoofComposition.graphRoof covers g)) :=
  ⟨mixedLift covers f ((Cat).id B) ((Cat).id A) f rfl,rfl,rfl⟩

private noncomputable def decorated {X Y : Models} (roof : (Roofs(X,Y)).Obj) :
    WholeRoof (sortEq := sortEq) covers Faces X.rows Y.rows :=
  RoofFillerIndependence.decorateRoof covers Faces X Y roof.val.val (Classical.choice roof.val.val.certified)

private noncomputable def rebracket (first : (Roofs(A,B)).Obj) (next : (Roofs(B,D)).Obj)
    (last : (Roofs(D,T)).Obj) :
    (Roofs(A,T)).Hom (composeRoof covers (composeRoof covers first next) last)
      (composeRoof covers first (composeRoof covers next last)) :=
  let decoratedFirst := decorated covers first
  let decoratedNext := decorated covers next
  let decoratedLast := decorated covers last
  let left := composeRoofs covers D.full.1.functional
    (composeRoofs covers B.full.1.functional decoratedFirst decoratedNext) decoratedLast
  let right := composeRoofs covers B.full.1.functional
    decoratedFirst (composeRoofs covers D.full.1.functional decoratedNext decoratedLast)
  RoofFillerIndependence.forgetArrow covers Faces A T (first := left) (next := right)
    (Refinement.rebracket covers decoratedFirst.2 decoratedNext.2 decoratedLast.2
      B.full.1.functional D.full.1.functional)

/-- Rebracketing preserves the original ordered tuple of witness
    rows in every strict ladder. -/
private noncomputable def prependAssociator (first : (Roofs(A,B)).Obj) (next : (Roofs(B,D)).Obj)
    (finish : Models) :
    Transformation (prepend covers (composeRoof covers first next) finish)
      ((prepend covers next finish).comp (prepend covers first finish)) where
  component last := rebracket covers first next last
  natural move := by
    apply BareRoof.Arrow.ext covers Faces
    apply Strict.ext covers
    · exact DiagramMap.ext_components fun _ _ _ => Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext rfl rfl)))
    · intro op row
      rfl

/-- The graph comparison and actual pullback associator relate
    contravariant composition in every nerve degree. -/
theorem pre_comp (f : (Cat).Hom A B) (g : (Cat).Hom B D) (finish : Models) :
    SimplicialZigzag (pre covers (f ≫ₘ g) finish) ((pre covers g finish).comp (pre covers f finish)) :=
  .trans (.step (Nerve.transformationHomotopy (prependComparison covers (graphPair covers f g) finish)))
    (.step (Nerve.transformationHomotopy (prependAssociator covers (GuardedRoofComposition.graphRoof covers f) (GuardedRoofComposition.graphRoof covers g) finish)))

variable {endpoints : Bool → (Cat).Hom A B} (homotopy : GuardedHomotopy covers endpoints)

/-- Each endpoint graph is compared with the common preceding
    guarded cylinder by using its actual strict row refinement. -/
noncomputable def preHomotopy (side : Bool) (finish : Models) :
    Nerve.SimplicialHomotopy (pre covers (endpoints side) finish) (prepend covers (homotopy.roof covers) finish) :=
  Nerve.transformationHomotopy (prependComparison covers (homotopy.endpoint covers side) finish)

end Precomposition

section FiniteHomotopies

/-- The two endpoint maps of a generating typed cylinder. -/
def endpoints (first next : (Cat).Hom A B) : Bool → (Cat).Hom A B :=
  fun side => if side then next else first

/-- Finite zigzags connect actual strict maps. Reversal and
    concatenation do not change the chosen cylinder endpoints. -/
inductive GuardedZigzag : (Cat).Hom A B → (Cat).Hom A B → Prop where
  | refl (arrow : (Cat).Hom A B) : GuardedZigzag arrow arrow
  | step {first next : (Cat).Hom A B} :
      GuardedHomotopy covers (endpoints covers first next) → GuardedZigzag first next
  | reverse {first next : (Cat).Hom A B} : GuardedZigzag first next → GuardedZigzag next first
  | trans {first next last : (Cat).Hom A B} :
      GuardedZigzag first next → GuardedZigzag next last → GuardedZigzag first last

namespace GuardedZigzag

variable {first next : (Cat).Hom A B}

theorem precompose (steps : GuardedZigzag covers first next) (change : (Cat).Hom T A) :
    GuardedZigzag covers (change ≫ₘ first) (change ≫ₘ next) := by
  induction steps with
  | refl _ => exact .refl _
  | @step first next cylinder =>
    have printed : (fun bit => change ≫ₘ endpoints covers first next bit) =
        endpoints covers (change ≫ₘ first) (change ≫ₘ next) := by
      funext bit
      cases bit <;> rfl
    exact .step (printed ▸ cylinder.precompose covers change)
  | reverse _ ih => exact .reverse ih
  | trans _ _ left right => exact .trans left right

theorem postcompose (steps : GuardedZigzag covers first next) (change : (Cat).Hom B D) :
    GuardedZigzag covers (first ≫ₘ change) (next ≫ₘ change) := by
  induction steps with
  | refl _ => exact .refl _
  | @step first next cylinder =>
    have printed : (fun bit => endpoints covers first next bit ≫ₘ change) =
        endpoints covers (first ≫ₘ change) (next ≫ₘ change) := by
      funext bit
      cases bit <;> rfl
    exact .step (printed ▸ cylinder.postcompose covers change)
  | reverse _ ih => exact .reverse ih
  | trans _ _ left right => exact .trans left right

theorem pre_action (steps : GuardedZigzag covers first next) (finish : Models) :
    SimplicialZigzag (pre covers first finish) (pre covers next finish) := by
  induction steps with
  | refl _ => exact .refl _
  | step cylinder =>
    exact .trans (.step (preHomotopy covers cylinder false finish))
      (.reverse (.step (preHomotopy covers cylinder true finish)))
  | reverse _ ih => exact .reverse ih
  | trans _ _ left right => exact .trans left right

theorem post_action (steps : GuardedZigzag covers first next) (start : Models) :
    SimplicialZigzag (post covers (X := start) first) (post covers (X := start) next) := by
  induction steps with
  | refl _ => exact .refl _
  | step cylinder =>
    exact .trans (.step (cylinder.postHomotopy covers false start))
      (.reverse (.step (cylinder.postHomotopy covers true start)))
  | reverse _ ih => exact .reverse ih
  | trans _ _ left right => exact .trans left right

variable {E : SortCategory.{u,v}} (F : Functor (Cat) E)
  (inverts : ∀ {a b : Models} (arrow : (Cat).Hom a b), Denominator covers arrow → Inverse (F.map arrow))

include inverts in
theorem images_equal (steps : GuardedZigzag covers first next) : F.map first = F.map next := by
  induction steps with
  | refl _ => rfl
  | step cylinder => exact cylinder.images_equal covers F inverts
  | reverse _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right

end GuardedZigzag

/-- A strict map may be inverted up to finite row-preserving
    homotopy zigzags, including when no single cylinder expresses a
    triangle. -/
structure WeakInverse (arrow : (Cat).Hom A B) where
  inv : (Cat).Hom B A
  unit : GuardedZigzag covers (arrow ≫ₘ inv) ((Cat).id A)
  counit : GuardedZigzag covers (inv ≫ₘ arrow) ((Cat).id B)

namespace WeakInverse

variable {f : (Cat).Hom A B} {g : (Cat).Hom B D}

def identity (model : Models) : WeakInverse covers ((Cat).id model) :=
  ⟨(Cat).id model,.refl _,.refl _⟩

def reverse (witness : WeakInverse covers f) : WeakInverse covers witness.inv :=
  ⟨f,witness.counit,witness.unit⟩

/-- Strict inverse choices compose. Their triangle zigzags
    concatenate after strict whiskering of the original cylinders. -/
def compose (first : WeakInverse covers f) (next : WeakInverse covers g) : WeakInverse covers (f ≫ₘ g) :=
  ⟨next.inv ≫ₘ first.inv,
    .trans ((next.unit.precompose covers f).postcompose covers first.inv) first.unit,
    .trans ((first.counit.precompose covers next.inv).postcompose covers g) next.counit⟩

def ofSingle (original : GuardedHomotopyInversion.HomotopyInverse covers f) : WeakInverse covers f :=
  ⟨original.inv,.step original.unit,.step original.counit⟩

variable (witness : WeakInverse covers f)

section RoofActions

/-- The two contravariant actions are inverse on roof nerves in
    every degree, with no choice of component projection. -/
theorem pre_unit (finish : Models) :
    SimplicialZigzag ((pre covers witness.inv finish).comp (pre covers f finish))
      (Nerve.identity (Roofs(A,finish))) :=
  .trans (.reverse (pre_comp covers f witness.inv finish))
    ((witness.unit.pre_action covers finish).trans
      (.reverse (.step (Nerve.transformationHomotopy (preIdentityComparison covers (A := A) finish)))))

theorem pre_counit (finish : Models) :
    SimplicialZigzag ((pre covers f finish).comp (pre covers witness.inv finish))
      (Nerve.identity (Roofs(B,finish))) :=
  (witness.reverse covers).pre_unit covers finish

theorem post_unit (start : Models) :
    SimplicialZigzag ((post covers (X := start) f).comp (post covers witness.inv))
      (Nerve.identity (Roofs(start,A))) :=
  witness.unit.post_action covers start

theorem post_counit (start : Models) :
    SimplicialZigzag ((post covers (X := start) witness.inv).comp (post covers f))
      (Nerve.identity (Roofs(start,B))) :=
  witness.counit.post_action covers start

end RoofActions

variable {E : SortCategory.{u,v}} (F : Functor (Cat) E)
  (inverts : ∀ {a b : Models} (arrow : (Cat).Hom a b), Denominator covers arrow → Inverse (F.map arrow))

/-- Every functor inverting the uniform row-covering denominators
    already inverts a map with finite guarded inverse homotopies. -/
def inverseIn : Inverse (F.map f) where
  inv := F.map witness.inv
  forward_inv := (F.map_comp _ _).symm.trans
    ((witness.unit.images_equal covers F inverts).trans (F.map_id _))
  inv_forward := (F.map_comp _ _).symm.trans
    ((witness.counit.images_equal covers F inverts).trans (F.map_id _))

end WeakInverse

/-- A finite walk of strict weak equivalences, in either direction,
    retains the strict inverse and two zigzag triangles at each edge. -/
inductive WeakWalk (start : Models) : Models → Type (m+1) where
  | nil : WeakWalk start start
  | forward {middle finish : Models} (prior : WeakWalk start middle) (arrow : (Cat).Hom middle finish) :
      WeakInverse covers arrow → WeakWalk start finish
  | backward {middle finish : Models} (prior : WeakWalk start middle) (arrow : (Cat).Hom finish middle) :
      WeakInverse covers arrow → WeakWalk start finish

namespace WeakWalk

variable {start : Models}

/-- Read a finite zigzag as an actual strict map, using the genuine
    strict inverse only for backward columns. -/
def realize : {finish : Models} → WeakWalk covers start finish →
    (arrow : (Cat).Hom start finish) × WeakInverse covers arrow
  | _, .nil => ⟨(Cat).id start,WeakInverse.identity covers start⟩
  | _, .forward prior arrow proof =>
    let recent := realize prior
    ⟨recent.1 ≫ₘ arrow,WeakInverse.compose covers recent.2 proof⟩
  | _, .backward prior _ proof =>
    let recent := realize prior
    ⟨recent.1 ≫ₘ proof.inv,WeakInverse.compose covers recent.2 (proof.reverse covers)⟩

section Evaluation

variable {E : SortCategory.{u,v}} (F : Functor (Cat) E)
  (inverts : ∀ {a b : Models} (arrow : (Cat).Hom a b), Denominator covers arrow → Inverse (F.map arrow))

/-- Evaluate the actual zigzag in any category where the guarded
    denominators have been inverted. Backward columns read the
    verified inverse, not a new choice of arrow. -/
def evaluate : {finish : Models} → WeakWalk covers start finish → E.Hom (F.obj start) (F.obj finish)
  | _, .nil => E.id _
  | _, .forward prior arrow _ => E.thenDo (evaluate prior) (F.map arrow)
  | _, .backward prior _ proof => E.thenDo (evaluate prior) (proof.inverseIn covers F inverts).inv

theorem evaluate_realize {finish : Models} (walk : WeakWalk covers start finish) :
    evaluate covers F inverts walk = F.map (realize covers walk).1 := by
  induction walk with
  | nil => exact (F.map_id _).symm
  | forward prior arrow proof earlier =>
    exact (congrArg (fun leg => E.thenDo leg (F.map arrow)) earlier).trans
      (F.map_comp (realize covers prior).1 arrow).symm
  | backward prior arrow proof earlier =>
    exact (congrArg (fun leg => E.thenDo leg (F.map proof.inv)) earlier).trans
      (F.map_comp (realize covers prior).1 proof.inv).symm

end Evaluation

/-- Postcomposition reads each column of the actual walk in its
    given direction, using the strict inverse on backward columns. -/
def postAction (source : Models) : {finish : Models} → WeakWalk covers start finish →
    Functor (Roofs(source,start)) (Roofs(source,finish))
  | _, .nil => Nerve.identity (Roofs(source,start))
  | _, .forward prior arrow _ => (postAction source prior).comp (post covers arrow)
  | _, .backward prior _ proof => (postAction source prior).comp (post covers proof.inv)

theorem post_realize {finish : Models} (walk : WeakWalk covers start finish) (source : Models) :
    postAction covers source walk = post covers (X := source) (realize covers walk).1 := by
  induction walk with
  | nil => exact (GuardedHomotopyInversion.post_id covers).symm
  | forward prior arrow proof earlier =>
    exact congrArg (fun mark => mark.comp (post covers arrow)) earlier
  | backward prior arrow proof earlier =>
    exact congrArg (fun mark => mark.comp (post covers proof.inv)) earlier

/-- The raw action of a finite walk on roofs with fixed target,
    in the opposite order, retains all actual pullback models. -/
noncomputable def preAction (target : Models) : {finish : Models} → WeakWalk covers start finish →
    Functor (Roofs(finish,target)) (Roofs(start,target))
  | _, .nil => Nerve.identity (Roofs(start,target))
  | _, .forward prior arrow _ => (pre covers arrow target).comp (preAction target prior)
  | _, .backward prior _ proof => (pre covers proof.inv target).comp (preAction target prior)

theorem pre_realize {finish : Models} (walk : WeakWalk covers start finish) (target : Models) :
    SimplicialZigzag (pre covers (realize covers walk).1 target) (preAction covers target walk) := by
  induction walk with
  | nil => exact .reverse (.step (Nerve.transformationHomotopy (preIdentityComparison covers target)))
  | forward prior arrow proof earlier =>
    exact .trans (pre_comp covers (realize covers prior).1 arrow target)
      (earlier.whiskerBefore (pre covers arrow target))
  | backward prior arrow proof earlier =>
    exact .trans (pre_comp covers (realize covers prior).1 proof.inv target)
      (earlier.whiskerBefore (pre covers proof.inv target))

/-- The folded inverse of a finite walk acts as an inverse to its
    literal contravariant action, including all intermediate rows. -/
theorem pre_action_unit {finish : Models} (walk : WeakWalk covers start finish) (target : Models) :
    SimplicialZigzag ((pre covers (realize covers walk).2.inv target).comp (preAction covers target walk))
      (Nerve.identity (Roofs(start,target))) :=
  .trans ((pre_realize covers walk target).reverse.whiskerBefore _)
    ((realize covers walk).2.pre_unit covers target)

theorem pre_action_counit {finish : Models} (walk : WeakWalk covers start finish) (target : Models) :
    SimplicialZigzag ((preAction covers target walk).comp (pre covers (realize covers walk).2.inv target))
      (Nerve.identity (Roofs(finish,target))) :=
  .trans ((pre_realize covers walk target).reverse.whiskerAfter _)
    ((realize covers walk).2.pre_counit covers target)

theorem post_action_unit {finish : Models} (walk : WeakWalk covers start finish) (source : Models) :
    SimplicialZigzag ((postAction covers source walk).comp (post covers (realize covers walk).2.inv))
      (Nerve.identity (Roofs(source,start))) :=
  (post_realize covers walk source).symm ▸ (realize covers walk).2.post_unit covers source

theorem post_action_counit {finish : Models} (walk : WeakWalk covers start finish) (source : Models) :
    SimplicialZigzag ((post covers (realize covers walk).2.inv).comp (postAction covers source walk))
      (Nerve.identity (Roofs(source,finish))) :=
  (post_realize covers walk source).symm ▸ (realize covers walk).2.post_counit covers source

end WeakWalk

end FiniteHomotopies

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedHomotopyZigzags

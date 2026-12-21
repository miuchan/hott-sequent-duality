import CubicalSignatureNativePrefixPairedCodeLineCollapse

namespace NatCubical.Glue.Sections.SignatureNativePrefixFixedCodeLineCollapse

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCylinders (cylinder signed)
open SignatureNativePrefixCodeLineModels (Endpoint pairEndpoints secondArity pairArity)
open SignatureNativePrefixPairedCodeLineCollapse (Paired Whole collapseObject collapseArrow collapse expand collapse_expand expand_collapse)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor)

universe u v w x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S : Shape P} (ends : Bool → Endpoint S)

local notation "UModel" => SignatureNativePrefixUniverseModels.Model
local notation "UArrow" => SignatureNativePrefixUniverseModels.Arrow
local notation "UCategory" => SignatureNativePrefixUniverseModels.category
local notation "LModel" => SignatureNativePrefixCodeLineModels.Model
local notation "LArrow" => SignatureNativePrefixCodeLineModels.Arrow

abbrev PriorPair (S : Shape P) := UCategory (secondArity S)
abbrev Fixed := SignatureNativePrefixCodeLineModels.category ends

def selectedObject (X : C.Obj) : UModel (secondArity S) :=
  ⟨⟨X, (ends false).family X⟩, (ends true).family X⟩

def selectedArrow {X Y : C.Obj} (f : C.Hom X Y) : UArrow (selectedObject ends X) (selectedObject ends Y) :=
  ⟨⟨f, (ends false).change f⟩, (ends true).change f⟩

/-- Read the two actual endpoint choices and their maps in the free pair. -/
def selectEndpoints : Functor C (PriorPair S) where
  obj := selectedObject ends
  map := selectedArrow ends
  map_id X := SignatureNativePrefixUniverseModels.Arrow.ext
    (SignatureNativePrefixUniverseModels.Arrow.ext rfl ((ends false).map_id X)) ((ends true).map_id X)
  map_comp f g := SignatureNativePrefixUniverseModels.Arrow.ext
    (SignatureNativePrefixUniverseModels.Arrow.ext rfl ((ends false).map_comp f g)) ((ends true).map_comp f g)

abbrev freeForget (S : Shape P) : Functor (Paired S) (PriorPair S) :=
  SignatureNativePrefixCodeLineModels.forget (pairEndpoints S)

abbrev evaluateEnds (S : Shape P) : Functor (Whole S) (PriorPair S) :=
  (expand S).comp (freeForget S)

def pairedObject (X : LModel ends) : LModel (pairEndpoints S) where
  native := ⟨selectedObject ends X.old, X.family⟩
  atEnd side := by cases side; exact X.atEnd false; exact X.atEnd true

def pairedArrow {X Y : LModel ends} (f : LArrow X Y) : LArrow (pairedObject ends X) (pairedObject ends Y) where
  native := ⟨selectedArrow ends f.native.old, f.native.value⟩
  atEnd side := by cases side; exact f.atEnd false; exact f.atEnd true

/-- Embed the exact constrained line into the two free endpoints and
    their whole family. The actual arrow and whole fibre map are retained. -/
def embed : Functor (Fixed ends) (Paired S) where
  obj := pairedObject ends
  map := pairedArrow ends
  map_id X := SignatureNativePrefixCodeLineModels.Arrow.ext
    (SignatureNativePrefixUniverseModels.Arrow.ext ((selectEndpoints ends).map_id X.old) rfl)
  map_comp f g := SignatureNativePrefixCodeLineModels.Arrow.ext
    (SignatureNativePrefixUniverseModels.Arrow.ext ((selectEndpoints ends).map_comp f.native.old g.native.old) rfl)

private theorem functor_eq {D : SortCategory.{u,v}} {E : SortCategory.{w,x}} {F G : Functor D E}
    (objects : ∀ a, F.obj a = G.obj a) (arrows : ∀ {a b} (f : D.Hom a b), HEq (F.map f) (G.map f)) :
    F = G := by
  cases F with
  | mk lhs f fi fc =>
    cases G with
    | mk rhs g gi gc =>
      have same : lhs = rhs := funext objects
      cases same
      have eqMaps : @f = @g := by
        funext a b edge
        exact eq_of_heq (arrows edge)
      cases eqMaps
      rfl

theorem embed_square :
    (embed ends).comp (freeForget S) =
      (SignatureNativePrefixCodeLineModels.forget ends).comp (selectEndpoints ends) :=
  functor_eq (fun _ => rfl) (fun _ => HEq.rfl)

theorem embed_whole :
    (embed ends).comp (collapse S) = SignatureNativePrefixCodeLineModels.whole ends :=
  functor_eq (fun _ => rfl) (fun _ => HEq.rfl)

theorem embed_object_injective {X Y : LModel ends} (same : pairedObject ends X = pairedObject ends Y) : X = Y := by
  have native : X.native = Y.native := congrArg (collapseObject S) same
  cases X
  cases Y
  cases native
  rfl

theorem embed_arrow_injective {X Y : LModel ends} {a b : LArrow X Y}
    (same : pairedArrow ends a = pairedArrow ends b) : a = b :=
  SignatureNativePrefixCodeLineModels.Arrow.ext
    (SignatureNativePrefixUniverseModels.Arrow.ext
      (congrArg (fun f => (collapseArrow S f).old) same)
      (congrArg (fun f => (collapseArrow S f).value.value) same))


structure ObjectLift (X : C.Obj) (line : LModel (pairEndpoints S)) where
  value : LModel ends
  old_exact : value.old = X
  paired_exact : pairedObject ends value = line

/-- The whole family and both chosen signed restrictions are recovered
    once the original endpoint choices agree in the free pair. -/
def liftObject (X : C.Obj) (line : LModel (pairEndpoints S))
    (aligned : line.old = selectedObject ends X) : ObjectLift ends X line := by
  rcases line with ⟨⟨old, whole⟩, endsAt⟩
  change old = selectedObject ends X at aligned
  subst old
  let value : LModel ends := ⟨⟨X, whole⟩, fun side => by
    cases side
    · exact endsAt false
    · exact endsAt true⟩
  exact ⟨value, rfl, rfl⟩

structure ArrowLift {X Y : C.Obj} {first next : LModel (pairEndpoints S)}
    (old : C.Hom X Y) (original : LArrow first next)
    (a : ObjectLift ends X first) (b : ObjectLift ends Y next) where
  value : LArrow a.value b.value
  old_exact : HEq value.native.old old
  paired_exact : HEq (pairedArrow ends value) original

/-- Lift an actual whole-family map with the original two exact signed
    squares. The typed endpoints are aligned by the given pair equalities. -/
def liftArrow {X Y : C.Obj} {first next : LModel (pairEndpoints S)}
    (old : C.Hom X Y) (original : LArrow first next)
    (a : first.old = selectedObject ends X) (b : next.old = selectedObject ends Y)
    (aligned : HEq original.native.old (selectedArrow ends old)) :
    ArrowLift ends old original (liftObject ends X first a) (liftObject ends Y next b) := by
  rcases first with ⟨⟨oldFirst, firstFamily⟩, firstFace⟩
  rcases next with ⟨⟨oldNext, nextFamily⟩, nextFace⟩
  change oldFirst = selectedObject ends X at a
  change oldNext = selectedObject ends Y at b
  subst oldFirst
  subst oldNext
  rcases original with ⟨⟨chosenMap, move⟩, signedMaps⟩
  have chosen : chosenMap = selectedArrow ends old := eq_of_heq aligned
  subst chosenMap
  let value : LArrow
    (liftObject ends X ⟨⟨selectedObject ends X, firstFamily⟩, firstFace⟩ rfl).value
    (liftObject ends Y ⟨⟨selectedObject ends Y, nextFamily⟩, nextFace⟩ rfl).value :=
    ⟨⟨old, move⟩, fun side => by
      cases side
      · exact signedMaps false
      · exact signedMaps true⟩
  exact ⟨value, HEq.rfl, heq_of_eq (SignatureNativePrefixCodeLineModels.Arrow.ext rfl)⟩


private theorem map_heq {D : SortCategory.{v,w}} {E : SortCategory.{x,y}} {F G : Functor D E}
    (same : F = G) {a b : D.Obj} (f : D.Hom a b) : HEq (F.map f) (G.map f) := by
  cases same
  rfl

private theorem id_heq {E : SortCategory.{x,y}} {a b : E.Obj} (same : a = b) :
    HEq (E.id a) (E.id b) := by
  cases same
  rfl

private theorem comp_heq {E : SortCategory.{x,y}} {a b c a' b' c' : E.Obj}
    (sa : a = a') (sb : b = b') (sc : c = c') {f : E.Hom a b} {g : E.Hom b c}
    {f' : E.Hom a' b'} {g' : E.Hom b' c'} (sf : HEq f f') (sg : HEq g g') :
    HEq (E.thenDo f g) (E.thenDo f' g') := by
  cases sa
  cases sb
  cases sc
  cases sf
  cases sg
  rfl

section Universal

variable {D : SortCategory.{v,w}} (old : Functor D C) (line : Functor D (Paired S))
  (agreed : line.comp (freeForget S) = old.comp (selectEndpoints ends))

include agreed in
private theorem atObject (a : D.Obj) : (line.obj a).old = selectedObject ends (old.obj a) :=
  congrArg (fun functor => functor.obj a) agreed

private abbrev objects (a : D.Obj) :=
  liftObject ends (old.obj a) (line.obj a) (atObject ends old line agreed a)

private abbrev arrows {a b : D.Obj} (f : D.Hom a b) :=
  liftArrow ends (old.map f) (line.map f) (atObject ends old line agreed a) (atObject ends old line agreed b)
    (map_heq agreed f)

/-- The lift of any strict cone over the actual chosen endpoint diagrams.
    It keeps all prescribed objects, whole maps and signed constraints. -/
def lift : Functor D (Fixed ends) where
  obj a := (objects ends old line agreed a).value
  map f := (arrows ends old line agreed f).value
  map_id a := by
    apply embed_arrow_injective ends
    apply eq_of_heq
    exact ((arrows ends old line agreed (D.id a)).paired_exact.trans (heq_of_eq (line.map_id a))).trans
      ((id_heq (objects ends old line agreed a).paired_exact.symm).trans
        (heq_of_eq ((embed ends).map_id (objects ends old line agreed a).value).symm))
  map_comp {a b c} f g := by
    apply embed_arrow_injective ends
    apply eq_of_heq
    exact ((arrows ends old line agreed (D.thenDo f g)).paired_exact.trans (heq_of_eq (line.map_comp f g))).trans
      ((comp_heq (objects ends old line agreed a).paired_exact.symm
          (objects ends old line agreed b).paired_exact.symm (objects ends old line agreed c).paired_exact.symm
          (arrows ends old line agreed f).paired_exact.symm (arrows ends old line agreed g).paired_exact.symm).trans
        (heq_of_eq ((embed ends).map_comp (arrows ends old line agreed f).value
          (arrows ends old line agreed g).value).symm))

theorem lift_old :
    (lift ends old line agreed).comp (SignatureNativePrefixCodeLineModels.forget ends) = old :=
  functor_eq (fun a => (objects ends old line agreed a).old_exact)
    (fun f => (arrows ends old line agreed f).old_exact)

theorem lift_paired : (lift ends old line agreed).comp (embed ends) = line :=
  functor_eq (fun a => (objects ends old line agreed a).paired_exact)
    (fun f => (arrows ends old line agreed f).paired_exact)

private theorem embed_arrow_heq_injective {X Y X' Y' : LModel ends} (xs : X = X') (ys : Y = Y')
    {a : LArrow X Y} {b : LArrow X' Y'} (same : HEq (pairedArrow ends a) (pairedArrow ends b)) :
    HEq a b := by
  cases xs
  cases ys
  exact heq_of_eq (embed_arrow_injective ends (eq_of_heq same))

theorem embed_functors_injective {F G : Functor D (Fixed ends)}
    (same : F.comp (embed ends) = G.comp (embed ends)) : F = G := by
  have object_eq (a : D.Obj) : F.obj a = G.obj a :=
    embed_object_injective ends (congrArg (fun functor => functor.obj a) same)
  exact functor_eq object_eq (fun {a b} f =>
    embed_arrow_heq_injective ends (object_eq a) (object_eq b) (map_heq same f))

theorem lift_unique (other : Functor D (Fixed ends)) (reads : other.comp (embed ends) = line) :
    other = lift ends old line agreed :=
  embed_functors_injective ends (reads.trans (lift_paired ends old line agreed).symm)

include agreed in
/-- The constrained category is the strict pullback of the free paired
    code-line block along the specified endpoint-selection functor. -/
theorem strict_pullback :
    ∃ result : Functor D (Fixed ends),
      result.comp (SignatureNativePrefixCodeLineModels.forget ends) = old ∧
      result.comp (embed ends) = line ∧
      ∀ other : Functor D (Fixed ends), other.comp (embed ends) = line → other = result :=
  ⟨lift ends old line agreed, lift_old ends old line agreed, lift_paired ends old line agreed,
    lift_unique ends old line agreed⟩

end Universal
section WholeCylinder

private theorem embed_by_expanding :
    (SignatureNativePrefixCodeLineModels.whole ends).comp (expand S) = embed ends :=
  (congrArg (fun F => F.comp (expand S)) (embed_whole ends).symm).trans
    ((congrArg (embed ends).comp (expand_collapse S)).trans (functor_eq (fun _ => rfl) (fun _ => HEq.rfl)))

/-- Restricting the two signed ends in the one-cylinder description
    gives the specified endpoint-selection functor, strictly. -/
theorem whole_square :
    (SignatureNativePrefixCodeLineModels.whole ends).comp (evaluateEnds S) =
      (SignatureNativePrefixCodeLineModels.forget ends).comp (selectEndpoints ends) :=
  (congrArg (fun F => F.comp (freeForget S)) (embed_by_expanding ends)).trans (embed_square ends)

variable {D : SortCategory.{v,w}} (old : Functor D C) (cylinderFamily : Functor D (Whole S))
  (agreed : cylinderFamily.comp (evaluateEnds S) = old.comp (selectEndpoints ends))

def liftWhole : Functor D (Fixed ends) := lift ends old (cylinderFamily.comp (expand S)) agreed

theorem liftWhole_old :
    (liftWhole ends old cylinderFamily agreed).comp (SignatureNativePrefixCodeLineModels.forget ends) = old :=
  lift_old ends old (cylinderFamily.comp (expand S)) agreed

theorem liftWhole_family :
    (liftWhole ends old cylinderFamily agreed).comp (SignatureNativePrefixCodeLineModels.whole ends) =
      cylinderFamily :=
  (congrArg (liftWhole ends old cylinderFamily agreed).comp (embed_whole ends).symm).trans
    ((congrArg (fun F => F.comp (collapse S)) (lift_paired ends old (cylinderFamily.comp (expand S)) agreed)).trans
      ((congrArg cylinderFamily.comp (collapse_expand S)).trans (functor_eq (fun _ => rfl) (fun _ => HEq.rfl))))

theorem liftWhole_unique (other : Functor D (Fixed ends))
    (reads : other.comp (SignatureNativePrefixCodeLineModels.whole ends) = cylinderFamily) :
    other = liftWhole ends old cylinderFamily agreed :=
  lift_unique ends old (cylinderFamily.comp (expand S)) agreed other
    ((congrArg other.comp (embed_by_expanding ends).symm).trans (congrArg (fun F => F.comp (expand S)) reads))

include agreed in
/-- The same strict pullback over the actual signed evaluation of the
    single free cylinder universe. -/
theorem whole_pullback :
    ∃ result : Functor D (Fixed ends),
      result.comp (SignatureNativePrefixCodeLineModels.forget ends) = old ∧
      result.comp (SignatureNativePrefixCodeLineModels.whole ends) = cylinderFamily ∧
      ∀ other : Functor D (Fixed ends),
        other.comp (SignatureNativePrefixCodeLineModels.whole ends) = cylinderFamily → other = result :=
  ⟨liftWhole ends old cylinderFamily agreed, liftWhole_old ends old cylinderFamily agreed,
    liftWhole_family ends old cylinderFamily agreed, liftWhole_unique ends old cylinderFamily agreed⟩

end WholeCylinder


end
end NatCubical.Glue.Sections.SignatureNativePrefixFixedCodeLineCollapse

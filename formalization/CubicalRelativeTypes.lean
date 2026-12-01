import CubicalKanBaseChange

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub)

namespace Map

def identityMap (context : Presheaf.{u}) : Map context context :=
  ⟨fun value => value, fun _ _ => rfl⟩

def thenMap {source : Presheaf.{u}} {middle : Presheaf.{v}} {target : Presheaf.{w}}
    (first : Map source middle) (next : Map middle target) : Map source target :=
  ⟨fun value => next.apply (first.apply value),
    fun value sub => (next.natural _ sub).trans (congrArg next.apply (first.natural value sub))⟩

theorem equal_of_apply_eq {source : Presheaf.{u}} {target : Presheaf.{v}} {left right : Map source target}
    (equal : ∀ {d} (value : source.At d), left.apply value = right.apply value) : left = right := by
  cases left
  cases right
  rw [Map.mk.injEq]
  exact funext fun _ => funext fun value => equal value

end Map

private theorem equal_cast {source target : Type u} (same : source = target) (value : source) :
    HEq (cast same value) value := by
  subst target
  rfl

private theorem sigma_second {index : Type u} {fibre : index → Type v} {left right : Sigma fibre}
    (same : left = right) : HEq left.2 right.2 := by
  cases same
  rfl

/-- A displayed presheaf with literal chosen fibres rather than pairs
    used merely to present an abstract slice object. -/
structure Displayed (context : Presheaf.{w}) where
  fibre : {d : Nat} → context.At d → Type u
  restrict : ∀ {d e : Nat} {parameter : context.At d}, fibre parameter →
    (sub : CubeSub d e) → fibre (context.restrict parameter sub)
  identity : ∀ {d} {parameter : context.At d} (value : fibre parameter),
    HEq (restrict value CubeSub.identity) value
  compose : ∀ {d e f} {parameter : context.At d} (value : fibre parameter)
    (first : CubeSub d e) (next : CubeSub e f),
    HEq (restrict (restrict value first) next) (restrict value (first.thenDo next))
  congruent : ∀ {d e} {parameter : context.At d} (value : fibre parameter)
    {first next : CubeSub d e}, CubeEquivalent first next →
    HEq (restrict value first) (restrict value next)

namespace Displayed

variable {context : Presheaf.{w}} (family : Displayed.{w,u} context)

theorem restrict_heq {first next : context.At d} (same : first = next)
    {left : family.fibre first} {right : family.fibre next}
    (value : HEq left right) (sub : CubeSub d e) :
    HEq (family.restrict left sub) (family.restrict right sub) := by
  subst next
  cases value
  rfl

def total : Presheaf.{max w u} where
  At d := (parameter : context.At d) × family.fibre parameter
  restrict value sub := ⟨context.restrict value.1 sub, family.restrict value.2 sub⟩
  identity value := Sigma.ext (context.identity value.1) (family.identity value.2)
  compose value first next := Sigma.ext (context.compose value.1 first next) (family.compose value.2 first next)
  congruent := by
    intro d e value first next same
    exact Sigma.ext (context.congruent value.1 same) (family.congruent value.2 same)

def projection : Map family.total context :=
  ⟨fun value => value.1, fun _ _ => rfl⟩

variable {new : Presheaf.{z}} (change : Map new context)

/-- Pull back a displayed family by precomposition of its fibres. -/
def reindex : Displayed.{z,u} new where
  fibre parameter := family.fibre (change.apply parameter)
  restrict {d e parameter} value sub :=
    cast (congrArg family.fibre (change.natural parameter sub)) (family.restrict value sub)
  identity value := (equal_cast _ _).trans (family.identity value)
  compose {d e f parameter} value first next := by
    refine (equal_cast _ _).trans (((family.restrict_heq (change.natural parameter first).symm
      (equal_cast _ _) next).trans (family.compose value first next)).trans (equal_cast _ _).symm)
  congruent := by
    intro d e parameter value first next same
    exact (equal_cast _ _).trans ((family.congruent value same).trans (equal_cast _ _).symm)

theorem reindex_restrict_heq {parameter : new.At d} (value : (family.reindex change).fibre parameter) (sub : CubeSub d e) :
    HEq ((family.reindex change).restrict value sub) (family.restrict value sub) :=
  equal_cast _ _

def reindexFamilyMap : FamilyMap (family.reindex change).projection family.projection change where
  value :=
    { apply := fun value => ⟨change.apply value.1, value.2⟩
      natural value sub := Sigma.ext (change.natural value.1 sub) (family.reindex_restrict_heq change value.2 sub).symm }
  over _ := rfl

def reindexLift : (family.reindexFamilyMap change).Lift where
  lift parameter value equation := ⟨parameter, cast (congrArg family.fibre equation) value.2⟩
  lift_parameter _ _ _ := rfl
  lift_value _ _ equation := Sigma.ext equation.symm (equal_cast _ _)
  ext := by
    intro d left right bases fields
    have pieces := sigma_second fields
    exact Sigma.ext bases pieces

theorem ext_fields {left right : Displayed.{w,u} context}
    (fibres : ∀ {d} (parameter : context.At d), left.fibre parameter = right.fibre parameter)
    (restriction : ∀ {d e} {parameter : context.At d} (first : left.fibre parameter) (next : right.fibre parameter)
      (_same : HEq first next) (sub : CubeSub d e), HEq (left.restrict first sub) (right.restrict next sub)) :
    left = right := by
  cases left with
  | mk leftFiber leftRestrict leftIdentity leftCompose leftCongruent =>
    cases right with
    | mk rightFiber rightRestrict rightIdentity rightCompose rightCongruent =>
      have same : @leftFiber = @rightFiber := funext fun _ => funext fun parameter => fibres parameter
      cases same
      rw [Displayed.mk.injEq]
      exact ⟨rfl, heq_of_eq (funext fun _ => funext fun _ => funext fun _ => funext fun value =>
        funext fun sub => eq_of_heq (restriction value value (HEq.rfl) sub))⟩

theorem reindex_identity : family.reindex (Map.identityMap context) = family := by
  apply ext_fields (left := family.reindex (Map.identityMap context)) (right := family) (fun _ => rfl)
  intro d e parameter x y same sub
  cases same
  exact family.reindex_restrict_heq _ _ _

theorem reindex_compose {first : Presheaf.{z}} {next : Presheaf.{t}}
    (map : Map first context) (last : Map next first) :
    (family.reindex map).reindex last = family.reindex (last.thenMap map) := by
  apply ext_fields (left := (family.reindex map).reindex last)
    (right := family.reindex (last.thenMap map)) (fun _ => rfl)
  intro d e parameter x y same sub
  cases same
  exact ((family.reindex map).reindex_restrict_heq last x sub).trans
    ((family.reindex_restrict_heq map x sub).trans (family.reindex_restrict_heq (last.thenMap map) x sub).symm)

end Displayed

namespace FamilyMap

variable {A : Presheaf.{u}} {B : Presheaf.{v}} {C : Presheaf.{w}}
variable {X : Presheaf.{x}} {Y : Presheaf.{y}} {Z : Presheaf.{z}}
variable {a : Map A X} {b : Map B Y} {c : Map C Z} {f : Map X Y} {g : Map Y Z}

def identityFamily (over : Map A X) : FamilyMap over over (Map.identityMap X) :=
  ⟨Map.identityMap A, fun _ => rfl⟩

def thenFamily (first : FamilyMap a b f) (next : FamilyMap b c g) : FamilyMap a c (f.thenMap g) :=
  ⟨first.value.thenMap next.value, fun value =>
    (next.over _).trans (congrArg g.apply (first.over value))⟩

theorem mapBox_identity (box : Box a d) : (identityFamily a).mapBox box = box := by
  apply Box.ext_components (left := (identityFamily a).mapBox box) (right := box) rfl rfl rfl
  intros
  rfl

theorem mapBox_then (first : FamilyMap a b f) (next : FamilyMap b c g) (box : Box a d) :
    next.mapBox (first.mapBox box) = (first.thenFamily next).mapBox box := by
  apply Box.ext_components (left := next.mapBox (first.mapBox box)) (right := (first.thenFamily next).mapBox box)
    rfl rfl rfl
  intros
  rfl

theorem equal_of_value_eq {first next : FamilyMap a b f}
    (equal : ∀ {d} (value : A.At d), first.value.apply value = next.value.apply value) : first = next := by
  have same := Map.equal_of_apply_eq equal
  cases first
  cases next
  cases same
  rfl

theorem identity_preserves {cof : Cofibrations} (kan : Kan cof a) :
    (identityFamily a).Preserves kan kan := by
  intro d box allowed
  exact kan.compose_equal (mapBox_identity box).symm allowed allowed

theorem Preserves.thenFamily {cof : Cofibrations} {first : FamilyMap a b f} {next : FamilyMap b c g}
    {firstKan : Kan cof a} {middleKan : Kan cof b} {lastKan : Kan cof c}
    (firstPres : first.Preserves firstKan middleKan) (nextPres : next.Preserves middleKan lastKan) :
    (first.thenFamily next).Preserves firstKan lastKan := by
  intro d box allowed
  exact (congrArg next.value.apply (firstPres box allowed)).trans
    ((nextPres (first.mapBox box) allowed).trans (lastKan.compose_equal (mapBox_then first next box) _ _))

end FamilyMap

/-- A small displayed family with its chosen CCHM composition. -/
structure Fibrant (context : Presheaf.{w}) where
  family : Displayed.{w,u} context
  kan : Kan Cofibrations.original family.projection

namespace Fibrant

variable {context : Presheaf.{w}} (type : Fibrant.{w,u} context)

def reindex {new : Presheaf.{z}} (change : Map new context) : Fibrant.{z,u} new where
  family := type.family.reindex change
  kan := (type.family.reindexLift change).liftKan type.kan

theorem reindex_preserves {new : Presheaf.{z}} (change : Map new context) :
    (type.family.reindexFamilyMap change).Preserves (type.reindex change).kan type.kan :=
  (type.family.reindexLift change).liftKan_preserves type.kan

theorem equal_over {new : Presheaf.{z}} {change : Map new context}
    {left right : Fibrant.{z,u} new} (same : left.family = right.family)
    (projectLeft : FamilyMap left.family.projection type.family.projection change)
    (projectRight : FamilyMap right.family.projection type.family.projection change)
    (equal : ∀ {d} (parameter : new.At d) (x : left.family.fibre parameter) (y : right.family.fibre parameter),
      HEq x y → projectLeft.value.apply ⟨parameter, x⟩ = projectRight.value.apply ⟨parameter, y⟩)
    (lift : projectLeft.Lift) (leftPres : projectLeft.Preserves left.kan type.kan)
    (rightPres : projectRight.Preserves right.kan type.kan) :
    left = right := by
  cases left with
  | mk leftFamily leftKan =>
    cases right with
    | mk rightFamily rightKan =>
      change leftFamily = rightFamily at same
      cases same
      have projections : projectLeft = projectRight :=
        FamilyMap.equal_of_value_eq (fun value => equal value.1 value.2 value.2 HEq.rfl)
      subst projectRight
      have channels : leftKan = rightKan :=
        (lift.liftKan_unique type.kan leftKan leftPres).trans
          (lift.liftKan_unique type.kan rightKan rightPres).symm
      cases channels
      rfl

theorem reindex_identity : type.reindex (Map.identityMap context) = type := by
  let identity := Map.identityMap context
  let map := type.family.reindexFamilyMap identity
  refine type.equal_over (left := type.reindex identity) (right := type) (type.family.reindex_identity)
    map (FamilyMap.identityFamily type.family.projection) ?_ (type.family.reindexLift identity)
    (type.reindex_preserves identity) (FamilyMap.identity_preserves type.kan)
  intro d parameter x y same
  exact Sigma.ext rfl same

theorem reindex_compose {middle : Presheaf.{z}} {new : Presheaf.{t}}
    (map : Map middle context) (last : Map new middle) :
    (type.reindex map).reindex last = type.reindex (last.thenMap map) := by
  let combined := last.thenMap map
  let first := (type.family.reindex map).reindexFamilyMap last
  let second := type.family.reindexFamilyMap map
  refine type.equal_over (left := type.reindex combined) (right := (type.reindex map).reindex last)
    (type.family.reindex_compose map last).symm (type.family.reindexFamilyMap combined) (first.thenFamily second)
    ?_ (type.family.reindexLift combined) (type.reindex_preserves combined) ?_ |>.symm
  · intro d parameter x y same
    exact Sigma.ext rfl same
  · exact FamilyMap.Preserves.thenFamily (first := first) (next := second)
      ((type.reindex map).reindex_preserves last) (type.reindex_preserves map)

end Fibrant

end NatCubical.Glue.Sections

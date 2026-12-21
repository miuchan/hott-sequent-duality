import CubicalSignatureMarkedComma

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection.MarkedComma

open PrincipalMatching (SortCategory)
open RoofLocalization (Functor)

universe u v w x

noncomputable section

variable {C : SortCategory.{u,v}} {D : SortCategory.{w,x}}

abbrev includeMaps (forget : Functor D C) (seed : C.Obj) (marks : ∀ {X Y}, D.Hom X Y → Prop) :=
  Localization.includeMaps (D := category forget seed) (fun {_ _} f => mark forget seed marks f)

variable {forget : Functor D C} {seed : C.Obj} {X Y : Object forget seed}

/-- A witness between two strict comma arrows with a shared section
    of its marked endpoints. The section fixes the route at the apex. -/
structure StationarySection (marks : ∀ {X Y}, D.Hom X Y → Prop) (first next : Arrow X Y) where
  apex : D.Obj
  witness : D.Hom X.model apex
  cap : D.Hom Y.model apex
  lower : D.Hom apex Y.model
  upper : D.Hom apex Y.model
  lower_marked : marks lower
  upper_marked : marks upper
  cap_lower : D.thenDo cap lower = D.id Y.model
  cap_upper : D.thenDo cap upper = D.id Y.model
  witness_lower : D.thenDo witness lower = first.val
  witness_upper : D.thenDo witness upper = next.val
  route : C.thenDo X.route (forget.map witness) = C.thenDo Y.route (forget.map cap)

namespace StationarySection

variable {marks : ∀ {X Y}, D.Hom X Y → Prop} {first next : Arrow X Y}
  (path : StationarySection marks first next)

def slot : Object forget seed := ⟨path.apex, C.thenDo Y.route (forget.map path.cap)⟩

def capArrow : Arrow Y path.slot := ⟨path.cap, rfl⟩

def witnessArrow : Arrow X path.slot := ⟨path.witness, path.route⟩

private theorem endpoint_route (endpoint : D.Hom path.apex Y.model)
    (stationary : D.thenDo path.cap endpoint = D.id Y.model) :
    C.thenDo path.slot.route (forget.map endpoint) = Y.route :=
  (C.assoc _ _ _).trans
    ((congrArg (C.thenDo Y.route) ((forget.map_comp _ _).symm.trans
      ((congrArg forget.map stationary).trans (forget.map_id _)))).trans (C.then_id _))

def lowerArrow : Arrow path.slot Y := ⟨path.lower, path.endpoint_route path.lower path.cap_lower⟩

def upperArrow : Arrow path.slot Y := ⟨path.upper, path.endpoint_route path.upper path.cap_upper⟩

theorem cap_lowerArrow : (category forget seed).thenDo path.capArrow path.lowerArrow = (category forget seed).id Y :=
  Subtype.ext path.cap_lower

theorem cap_upperArrow : (category forget seed).thenDo path.capArrow path.upperArrow = (category forget seed).id Y :=
  Subtype.ext path.cap_upper

theorem witness_lowerArrow : (category forget seed).thenDo path.witnessArrow path.lowerArrow = first :=
  Subtype.ext path.witness_lower

theorem witness_upperArrow : (category forget seed).thenDo path.witnessArrow path.upperArrow = next :=
  Subtype.ext path.witness_upper

include path in
/-- The entire stationary witness lives in the original strict comma,
    so its two arrows agree already in that marked localization. -/
theorem localized : (includeMaps forget seed marks).map first = (includeMaps forget seed marks).map next := by
  let maps := includeMaps forget seed marks
  have same : maps.map path.lowerArrow = maps.map path.upperArrow :=
    Localization.equal_of_marked_section (D := category forget seed) (fun {_ _} f => mark forget seed marks f)
      path.lowerArrow path.upperArrow path.capArrow path.lower_marked path.cap_lowerArrow path.cap_upperArrow
  exact (congrArg maps.map path.witness_lowerArrow.symm).trans
    ((maps.map_comp _ _).trans ((congrArg ((MarkedComma.localized forget seed marks).thenDo (maps.map path.witnessArrow)) same).trans
      ((maps.map_comp _ _).symm.trans (congrArg maps.map path.witness_upperArrow))))

end StationarySection
end
end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection.MarkedComma

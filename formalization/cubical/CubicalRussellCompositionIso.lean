import CubicalRussellStrictComposition

namespace NatCubical.Glue.Sections

universe u v w z

/-- An isomorphism of displayed presheaves that preserves the selected
    relative Kan operations in each direction. -/
structure FibrantIso {context : Presheaf.{w}} (source : Fibrant.{w,u} context) (target : Fibrant.{w,v} context) where
  forward : FamilyMap source.family.projection target.family.projection (Map.identityMap context)
  backward : FamilyMap target.family.projection source.family.projection (Map.identityMap context)
  backward_forward : ∀ {d : Nat} (member : source.family.total.At d),
    backward.value.apply (forward.value.apply member) = member
  forward_backward : ∀ {d : Nat} (member : target.family.total.At d),
    forward.value.apply (backward.value.apply member) = member
  forward_preserves : forward.Preserves source.kan target.kan
  backward_preserves : backward.Preserves target.kan source.kan

namespace FibrantIso

variable {context : Presheaf.{w}} {raw : Presheaf.{z}} {over : Map raw context}
variable {source : Displayed.{w,u} context} {target : Displayed.{w,v} context}
variable (first : FamilyMap.Presentation over source.projection)
variable (next : FamilyMap.Presentation over target.projection)
variable (kan : Kan Cofibrations.original over)

/-- Transfer through a common raw type gives the exact same composition
    in either displayed presentation. -/
def ofPresentations :
    FibrantIso (Fibrant.mk source (first.kan kan)) (Fibrant.mk target (next.kan kan)) where
  forward := first.encode.thenFamily next.decode
  backward := next.encode.thenFamily first.decode
  backward_forward member :=
    (congrArg first.decode.value.apply (next.encode_decode (first.encode.value.apply member))).trans
      (first.decode_encode member)
  forward_backward member :=
    (congrArg next.decode.value.apply (first.encode_decode (next.encode.value.apply member))).trans
      (next.decode_encode member)
  forward_preserves := FamilyMap.Preserves.thenFamily (first.encode_preserves kan) (next.decode_preserves kan)
  backward_preserves := FamilyMap.Preserves.thenFamily (next.encode_preserves kan) (first.decode_preserves kan)

theorem ofPresentations_forward_matches {d : Nat} {before : source.total.At d} {after : target.total.At d}
    (same : first.encode.value.apply before = next.encode.value.apply after) :
    (ofPresentations first next kan).forward.value.apply before = after :=
  (congrArg next.decode.value.apply same).trans (next.decode_encode after)

end FibrantIso

namespace Russell.CompositionInput

variable (input : CompositionInput.{u} d)

abbrev strictComposePresentation :=
  input.chartPresentation (fun parameter => input.localChart parameter input.rawCharts)

/-- The strict composition code and the pointwise normalized composition
    code are two exact presentations of one CCHM raw composition. -/
def strictComposeIso : FibrantIso input.strictComposeCode input.composeCode :=
  FibrantIso.ofPresentations input.strictComposePresentation input.normalizedGluePresentation
    (input.strictGlueRawKan input.fibreExtension)

theorem strictComposeIso_forward_matches {e : Nat}
    {before : input.strictComposeCode.family.total.At e} {after : input.composeCode.family.total.At e}
    (same : input.strictComposePresentation.encode.value.apply before =
      input.normalizedGluePresentation.encode.value.apply after) :
    input.strictComposeIso.forward.value.apply before = after :=
  FibrantIso.ofPresentations_forward_matches input.strictComposePresentation input.normalizedGluePresentation
    (input.strictGlueRawKan input.fibreExtension) same

private theorem cast_heq {first next : Type u} (same : first = next) (member : first) :
    HEq (cast same member) member := by
  subst next
  rfl

private theorem encode_active_raw {e : Nat} (parameter : (representable d).At e)
    (active : input.glueFace.holds parameter) (member : input.normalizedGlueFibre parameter) :
    input.normalizedGlueEncode.apply ⟨parameter, member⟩ =
      input.upperRawValue parameter active (cast (input.normalizedGlueFibre_active parameter active) member) :=
  Sigma.ext rfl (heq_of_eq (input.normalizedGlueEncodeAt_active member active))

theorem strictComposeFibre_active {e : Nat} (parameter : (representable d).At e)
    (active : input.glueFace.holds parameter) :
    input.strictComposeCode.family.fibre parameter = input.composeCode.family.fibre parameter := by
  let localActive := (input.pointInput_active parameter).mpr active
  exact ((input.pointInput parameter).normalizedGlueFibre_active (genericCube e) localActive).trans
    ((input.pointInput_upperFibre parameter active localActive).trans
      (input.normalizedGlueFibre_active parameter active).symm)

theorem strictComposeIso_forward_active {e : Nat} (parameter : (representable d).At e)
    (active : input.glueFace.holds parameter)
    (before : input.strictComposeCode.family.fibre parameter)
    (after : input.composeCode.family.fibre parameter) (members : HEq before after) :
    input.strictComposeIso.forward.value.apply ⟨parameter, before⟩ = ⟨parameter, after⟩ := by
  let localActive := (input.pointInput_active parameter).mpr active
  let firstPart := (input.pointInput parameter).normalizedGlueFibre_active (genericCube e) localActive
  let nextPart := input.normalizedGlueFibre_active parameter active
  let firstMember := cast firstPart before
  let nextMember := cast nextPart after
  have matching : HEq firstMember nextMember :=
    (cast_heq firstPart before).trans (members.trans (cast_heq nextPart after).symm)
  let compare := input.rawCharts.comparison parameter
  have side := input.rawCharts_preserve_upper input.rawComparison_congruent
    parameter active localActive firstMember nextMember matching
  apply input.strictComposeIso_forward_matches
  exact (input.localChart_encode_total parameter input.rawCharts before).trans
    ((congrArg compare.value.apply ((input.pointInput parameter).encode_active_raw (genericCube e) localActive before)).trans
      (side.trans (input.encode_active_raw parameter active after).symm))

/-- On the prescribed exterior the isomorphism is the literal
    identification of members of the common endpoint code. -/
theorem strictComposeIso_forward_onFace {e : Nat} (parameter : (representable d).At e)
    (active : input.glueFace.holds parameter) (member : input.strictComposeCode.family.fibre parameter) :
    input.strictComposeIso.forward.value.apply ⟨parameter, member⟩ =
      ⟨parameter, cast (input.strictComposeFibre_active parameter active) member⟩ :=
  input.strictComposeIso_forward_active parameter active member _ (cast_heq _ _).symm


end Russell.CompositionInput

end NatCubical.Glue.Sections

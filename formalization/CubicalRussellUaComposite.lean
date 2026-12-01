import CubicalRelativeEquivalenceCoherence
import CubicalRussellUaReindexIso

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub)

universe u v w x

namespace Data.GlueComparison

/-- Compare exact raw transformations whose source datum and parameter
    map have been presented by different equal records. -/
theorem heq_of_components {small : Presheaf.{v}} {large : Presheaf.{w}}
    {smallFace : Face small} {largeFace : Face large}
    {first next : Data.{v,u} small smallFace} {target : Data.{w,x} large largeFace}
    {change other : Map small large} {left : GlueComparison first target change}
    {right : GlueComparison next target other} (dataEq : first = next) (changeEq : change = other)
    (bases : ∀ {f} (a : first.Base.At f) (b : next.Base.At f), HEq a b →
      left.base.value.apply a = right.base.value.apply b)
    (parts : ∀ {f} (a : first.Part.At f) (b : next.Part.At f), HEq a b →
      left.part.value.apply a = right.part.value.apply b) :
    HEq left right := by
  subst next other
  apply heq_of_eq
  apply Data.GlueComparison.ext_components
  · exact FamilyMap.equal_of_value_eq (fun value => bases value value HEq.rfl)
  · exact FamilyMap.equal_of_value_eq (fun value => parts value value HEq.rfl)

theorem familyMap_of_heq {small : Presheaf.{v}} {large : Presheaf.{w}}
    {smallFace : Face small} {largeFace : Face large}
    {first next : Data.{v,u} small smallFace} {target : Data.{w,x} large largeFace}
    {change other : Map small large} {left : GlueComparison first target change}
    {right : GlueComparison next target other} (dataEq : first = next) (changeEq : change = other)
    (agree : HEq left right) {f : Nat} {a : first.glued.At f} {b : next.glued.At f} (members : HEq a b) :
    left.familyMap.value.apply a = right.familyMap.value.apply b := by
  subst next other
  cases agree
  cases members
  rfl

theorem lift_of_heq {small : Presheaf.{v}} {large : Presheaf.{w}}
    {smallFace : Face small} {largeFace : Face large}
    {first next : Data.{v,u} small smallFace} {target : Data.{w,x} large largeFace}
    {change other : Map small large} {left : GlueComparison first target change}
    {right : GlueComparison next target other} (dataEq : first = next) (changeEq : change = other)
    (agree : HEq left right) (forward : left.familyMap.Lift) (backward : right.familyMap.Lift) :
    HEq forward backward := by
  subst next other
  cases agree
  exact heq_of_eq (FamilyMap.Lift.proofs_unique forward backward)

theorem thenComparison_familyMap {small : Presheaf.{v}} {middle : Presheaf.{w}} {large : Presheaf.{x}}
    {smallFace : Face small} {middleFace : Face middle} {largeFace : Face large}
    {first : Data.{v,u} small smallFace} {next : Data.{w,u} middle middleFace} {target : Data.{x,u} large largeFace}
    {change : Map small middle} {further : Map middle large}
    (compare : GlueComparison first next change) (move : GlueComparison next target further) :
    (compare.thenComparison move).familyMap = compare.familyMap.thenFamily move.familyMap := by
  apply FamilyMap.equal_of_value_eq
  intro n member
  refine Sigma.ext ?_ ?_
  · rfl
  · apply heq_of_eq
    apply Data.Value.ext_components rfl
    intros
    rfl


end Data.GlueComparison

namespace Russell.UaReindex

variable {d e f : Nat} (first : CubeSub d e) (next : CubeSub e f)

theorem lifted_compose :
    (cubeMap next.lift).thenMap (cubeMap first.lift) = cubeMap (first.thenDo next).lift :=
  (cubeMap_compose first.lift next.lift).symm.trans (congrArg cubeMap (CubeSub.lift_compose first next))

theorem faceMap_compose :
    (faceMap next).thenMap (faceMap first) = faceMap (first.thenDo next) :=
  Map.equal_of_apply_eq (fun member => Subtype.ext (congrArg (fun map => map.apply member.val) (lifted_compose first next)))

variable (A B : RussellCode.{u} d) (equivalence : RelativeEquivalence A B)

abbrev midA := source first A
abbrev midB := target first B
abbrev midEquivalence := equivalence.reindex (cubeMap first)

abbrev twiceA := source next (midA first A)
abbrev twiceB := target next (midB first B)
abbrev onceA := source (first.thenDo next) A
abbrev onceB := target (first.thenDo next) B
abbrev twiceEquivalence := (midEquivalence first A B equivalence).reindex (cubeMap next)
abbrev onceEquivalence := equivalence.reindex (cubeMap (first.thenDo next))

private theorem reindex_map_heq {small large : Presheaf.{0}}
    {source target : Fibrant.{0,u} large} (equivalence : RelativeEquivalence source target)
    {first next : Map small large} (same : first = next) :
    HEq (equivalence.reindex first) (equivalence.reindex next) := by
  subst next
  rfl

theorem namedEquivalence_compose :
    HEq (twiceEquivalence first next A B equivalence) (onceEquivalence first next A B equivalence) :=
  (equivalence.reindex_compose_heq (cubeMap first) (cubeMap next)).trans
    (reindex_map_heq equivalence (cubeMap_compose first next).symm)

private theorem patchedData_congr {n : Nat} {firstA firstB lastA lastB : RussellCode.{u} n}
    (sourceEq : firstA = lastA) (targetEq : firstB = lastB)
    {initial : RelativeEquivalence firstA firstB} {final : RelativeEquivalence lastA lastB}
    (same : HEq initial final) :
    (patchedInput firstA firstB initial).glueData = (patchedInput lastA lastB final).glueData := by
  subst lastA lastB
  cases same
  rfl

theorem patchedData_compose :
    (patchedInput (twiceA first next A) (twiceB first next B) (twiceEquivalence first next A B equivalence)).glueData =
      (patchedInput (onceA first next A) (onceB first next B) (onceEquivalence first next A B equivalence)).glueData :=
  patchedData_congr (russellUniverse.compose A first next) (russellUniverse.compose B first next)
    (namedEquivalence_compose first next A B equivalence)

private theorem fields_of_heq {context : Presheaf.{0}} {first next : Displayed.{0,u} context}
    (familyEq : first = next) {f : Nat} {one : first.total.At f} {two : next.total.At f} (same : HEq one two) :
    one.1 = two.1 ∧ HEq one.2 two.2 := by
  subst next
  cases same
  exact ⟨rfl, HEq.rfl⟩

private theorem baseMap_value {m n k : Nat} (sub : CubeSub m n) (C : RussellCode.{u} m)
    (value : (uaBase (target sub C)).family.total.At k) :
    HEq ((baseMap sub C).value.apply value).2 value.2 :=
  (uaBase C).family.realizedMap_value (cubeMap sub.lift) (congrArg Fibrant.family (base_pull sub C)) value

private theorem partMap_value {m n k : Nat} (sub : CubeSub m n) (C D : RussellCode.{u} m)
    (value : (uaPart (source sub C) (target sub D)).family.total.At k) :
    HEq ((partMap sub C D).value.apply value).2 value.2 :=
  (uaPart C D).family.realizedMap_value (faceMap sub) (congrArg Fibrant.family (part_pull sub C D)) value

theorem baseMap_apply_compose {k : Nat}
    (a : (uaBase (twiceB first next B)).family.total.At k)
    (b : (uaBase (onceB first next B)).family.total.At k) (same : HEq a b) :
    (baseMap first B).value.apply ((baseMap next (midB first B)).value.apply a) =
      (baseMap (first.thenDo next) B).value.apply b := by
  have fields := fields_of_heq (congrArg (fun family : RussellCode.{u} f => (uaBase family).family)
    (russellUniverse.compose B first next)) same
  let moved := (baseMap next (midB first B)).value.apply a
  refine Sigma.ext ?_ ?_
  · exact ((baseMap first B).over moved).trans
      ((congrArg (cubeMap first.lift).apply ((baseMap next (midB first B)).over a)).trans
        ((congrArg (fun map => map.apply a.1) (lifted_compose first next)).trans
          ((congrArg (cubeMap (first.thenDo next).lift).apply fields.1).trans
            ((baseMap (first.thenDo next) B).over b).symm)))
  · exact (baseMap_value first B moved).trans
      ((baseMap_value next (midB first B) a).trans
        (fields.2.trans (baseMap_value (first.thenDo next) B b).symm))

theorem partMap_apply_compose {k : Nat}
    (a : (uaPart (twiceA first next A) (twiceB first next B)).family.total.At k)
    (b : (uaPart (onceA first next A) (onceB first next B)).family.total.At k) (same : HEq a b) :
    (partMap first A B).value.apply ((partMap next (midA first A) (midB first B)).value.apply a) =
      (partMap (first.thenDo next) A B).value.apply b := by
  have localTypes : uaPart (twiceA first next A) (twiceB first next B) =
      uaPart (onceA first next A) (onceB first next B) :=
    (congrArg (fun code : RussellCode.{u} f => uaPart code (twiceB first next B)) (russellUniverse.compose A first next)).trans
      (congrArg (uaPart (onceA first next A)) (russellUniverse.compose B first next))
  have fields := fields_of_heq (congrArg Fibrant.family localTypes) same
  let moved := (partMap next (midA first A) (midB first B)).value.apply a
  refine Sigma.ext ?_ ?_
  · exact ((partMap first A B).over moved).trans
      ((congrArg (faceMap first).apply ((partMap next (midA first A) (midB first B)).over a)).trans
        ((congrArg (fun map => map.apply a.1) (faceMap_compose first next)).trans
          ((congrArg (faceMap (first.thenDo next)).apply fields.1).trans
            ((partMap (first.thenDo next) A B).over b).symm)))
  · exact (partMap_value first A B moved).trans
      ((partMap_value next (midA first A) (midB first B) a).trans
        (fields.2.trans (partMap_value (first.thenDo next) A B b).symm))

theorem patchedComparison_compose :
    HEq ((patchedComparison next (midA first A) (midB first B) (midEquivalence first A B equivalence)).thenComparison
      (patchedComparison first A B equivalence)) (patchedComparison (first.thenDo next) A B equivalence) :=
  Data.GlueComparison.heq_of_components (patchedData_compose first next A B equivalence)
    (lifted_compose first next) (baseMap_apply_compose first next B) (partMap_apply_compose first next A B)

theorem patchedComparison_apply_compose {k : Nat}
    (a : (patchedInput (twiceA first next A) (twiceB first next B) (twiceEquivalence first next A B equivalence)).glueData.glued.At k)
    (b : (patchedInput (onceA first next A) (onceB first next B) (onceEquivalence first next A B equivalence)).glueData.glued.At k)
    (same : HEq a b) :
    (patchedComparison first A B equivalence).familyMap.value.apply
      ((patchedComparison next (midA first A) (midB first B) (midEquivalence first A B equivalence)).familyMap.value.apply a) =
    (patchedComparison (first.thenDo next) A B equivalence).familyMap.value.apply b :=
  Data.GlueComparison.familyMap_of_heq (patchedData_compose first next A B equivalence)
    (lifted_compose first next) (patchedComparison_compose first next A B equivalence) same

private theorem cast_heq {source target : Type u} (same : source = target) (value : source) :
    HEq (cast same value) value := by
  subst target
  rfl

theorem patchedLift_compose_heq :
    HEq ((patchedLift next (midA first A) (midB first B) (midEquivalence first A B equivalence)).thenLift
      (patchedLift first A B equivalence)) (patchedLift (first.thenDo next) A B equivalence) := by
  let near := patchedComparison next (midA first A) (midB first B) (midEquivalence first A B equivalence)
  let far := patchedComparison first A B equivalence
  let staged := (patchedLift next (midA first A) (midB first B) (midEquivalence first A B equivalence)).thenLift
    (patchedLift first A B equivalence)
  let renamed := cast (congrArg FamilyMap.Lift ((near.thenComparison_familyMap far).symm)) staged
  exact (cast_heq _ staged).symm.trans
    (Data.GlueComparison.lift_of_heq (patchedData_compose first next A B equivalence)
      (lifted_compose first next) (patchedComparison_compose first next A B equivalence)
      renamed (patchedLift (first.thenDo next) A B equivalence))

private theorem ua_code_congr {n : Nat} {firstA firstB lastA lastB : RussellCode.{u} n}
    (sourceEq : firstA = lastA) (targetEq : firstB = lastB)
    {initial : RelativeEquivalence firstA firstB} {final : RelativeEquivalence lastA lastB}
    (same : HEq initial final) : code firstA firstB initial = code lastA lastB final := by
  subst lastA lastB
  cases same
  rfl

theorem ua_code_compose :
    code (twiceA first next A) (twiceB first next B) (twiceEquivalence first next A B equivalence) =
      code (onceA first next A) (onceB first next B) (onceEquivalence first next A B equivalence) :=
  ua_code_congr (russellUniverse.compose A first next) (russellUniverse.compose B first next)
    (namedEquivalence_compose first next A B equivalence)

private theorem encode_of_heq {n : Nat} {firstA firstB lastA lastB : RussellCode.{u} n}
    (sourceEq : firstA = lastA) (targetEq : firstB = lastB)
    {initial : RelativeEquivalence firstA firstB} {final : RelativeEquivalence lastA lastB}
    (same : HEq initial final) {k : Nat}
    {a : (code firstA firstB initial).family.total.At k} {b : (code lastA lastB final).family.total.At k}
    (members : HEq a b) :
    HEq ((patchedInput firstA firstB initial).normalizedGlueEncode.apply a)
      ((patchedInput lastA lastB final).normalizedGlueEncode.apply b) := by
  subst lastA lastB
  cases same
  cases members
  rfl

/-- The normalized forward comparison has exact composition, by
    cancelling the encoding and decoding in the intermediate code. -/
theorem toDisplayed_apply_compose {k : Nat}
    (a : (code (twiceA first next A) (twiceB first next B)
      (twiceEquivalence first next A B equivalence)).family.total.At k)
    (b : (code (onceA first next A) (onceB first next B)
      (onceEquivalence first next A B equivalence)).family.total.At k) (same : HEq a b) :
    (toDisplayed A B equivalence first).value.apply
      ((toDisplayed (midA first A) (midB first B) (midEquivalence first A B equivalence) next).value.apply a) =
      (toDisplayed A B equivalence (first.thenDo next)).value.apply b := by
  let middle := (patchedInput (midA first A) (midB first B) (midEquivalence first A B equivalence)).normalizedPresentation
  let final := (patchedInput A B equivalence).normalizedPresentation
  let stage := (patchedInput (twiceA first next A) (twiceB first next B)
    (twiceEquivalence first next A B equivalence)).normalizedPresentation
  let direct := (patchedInput (onceA first next A) (onceB first next B)
    (onceEquivalence first next A B equivalence)).normalizedPresentation
  let near := (patchedComparison next (midA first A) (midB first B) (midEquivalence first A B equivalence)).familyMap
  let far := (patchedComparison first A B equivalence).familyMap
  let single := (patchedComparison (first.thenDo next) A B equivalence).familyMap
  let old := near.value.apply (stage.encode.value.apply a)
  have declared : HEq (stage.encode.value.apply a) (direct.encode.value.apply b) :=
    encode_of_heq (russellUniverse.compose A first next) (russellUniverse.compose B first next)
      (namedEquivalence_compose first next A B equivalence) same
  have raws : far.value.apply old = single.value.apply (direct.encode.value.apply b) :=
    patchedComparison_apply_compose first next A B equivalence (stage.encode.value.apply a)
      (direct.encode.value.apply b) declared
  exact congrArg final.decode.value.apply
    ((congrArg far.value.apply (middle.encode_decode old)).trans raws)

private theorem familyMap_obeys_heq {small : Presheaf.{0}} {large : Presheaf.{0}}
    {left right : Displayed.{0,u} small} {target : Displayed.{0,u} large}
    {change other : Map small large} {first : FamilyMap left.projection target.projection change}
    {next : FamilyMap right.projection target.projection other} (sourceEq : left = right) (mapEq : change = other)
    (values : ∀ {f : Nat} (a : left.total.At f) (b : right.total.At f), HEq a b →
      first.value.apply a = next.value.apply b) : HEq first next := by
  subst right other
  exact heq_of_eq (FamilyMap.equal_of_value_eq (fun value => values value value HEq.rfl))

theorem toDisplayed_compose_heq :
    HEq ((toDisplayed (midA first A) (midB first B) (midEquivalence first A B equivalence) next).thenFamily
      (toDisplayed A B equivalence first)) (toDisplayed A B equivalence (first.thenDo next)) :=
  familyMap_obeys_heq (congrArg Fibrant.family (ua_code_compose first next A B equivalence))
    (lifted_compose first next) (toDisplayed_apply_compose first next A B equivalence)

private theorem familyLift_obeys_heq {small : Presheaf.{0}} {large : Presheaf.{0}}
    {left right : Displayed.{0,u} small} {target : Displayed.{0,u} large}
    {change other : Map small large} {first : FamilyMap left.projection target.projection change}
    {next : FamilyMap right.projection target.projection other} (sourceEq : left = right) (mapEq : change = other)
    (same : HEq first next) (initial : first.Lift) (final : next.Lift) :
    HEq initial final := by
  subst right other
  cases same
  exact heq_of_eq (FamilyMap.Lift.proofs_unique initial final)

theorem toDisplayedLift_compose_heq :
    HEq ((toDisplayed_lift (midA first A) (midB first B) (midEquivalence first A B equivalence) next).thenLift
      (toDisplayed_lift A B equivalence first)) (toDisplayed_lift A B equivalence (first.thenDo next)) :=
  familyLift_obeys_heq (congrArg Fibrant.family (ua_code_compose first next A B equivalence))
    (lifted_compose first next) (toDisplayed_compose_heq first next A B equivalence)
    ((toDisplayed_lift (midA first A) (midB first B) (midEquivalence first A B equivalence) next).thenLift
      (toDisplayed_lift A B equivalence first)) (toDisplayed_lift A B equivalence (first.thenDo next))


private theorem iso_of_aligned_maps {small : Presheaf.{0}} {large : Presheaf.{0}}
    {left right : Fibrant.{0,u} small} {target : Fibrant.{0,u} large}
    {change other : Map small large} {initial : FamilyMap left.family.projection target.family.projection change}
    {final : FamilyMap right.family.projection target.family.projection other}
    (sourceEq : left = right) (mapEq : change = other) (forwardEq : HEq initial final)
    (firstLift : initial.Lift) (nextLift : final.Lift)
    (firstKan : initial.Preserves left.kan target.kan) (nextKan : final.Preserves right.kan target.kan) :
    HEq (Fibrant.reindexIso initial firstLift firstKan) (Fibrant.reindexIso final nextLift nextKan) := by
  subst right other
  cases forwardEq
  have lifts := FamilyMap.Lift.proofs_unique firstLift nextLift
  cases lifts
  rfl

/-- The induced iso of the composite normalized comparison, before
    naming its domain and its target with the direct composite. -/
def stagedUaReindexIso :
    FibrantIso (code (twiceA first next A) (twiceB first next B) (twiceEquivalence first next A B equivalence))
      ((code A B equivalence).reindex ((cubeMap next.lift).thenMap (cubeMap first.lift))) :=
  Fibrant.reindexIso ((toDisplayed (midA first A) (midB first B) (midEquivalence first A B equivalence) next).thenFamily
    (toDisplayed A B equivalence first))
    ((toDisplayed_lift (midA first A) (midB first B) (midEquivalence first A B equivalence) next).thenLift
      (toDisplayed_lift A B equivalence first))
    (FamilyMap.Preserves.thenFamily
      (toDisplayed_preserves (midA first A) (midB first B) (midEquivalence first A B equivalence) next)
      (toDisplayed_preserves A B equivalence first))

/-- The two-stage and direct normalized comparison isomorphisms agree
    exactly, through the literal relabelings of their endpoint codes. -/
theorem uaReindexIso_compose_heq :
    HEq (stagedUaReindexIso first next A B equivalence) (uaReindexIso A B equivalence (first.thenDo next)) :=
  iso_of_aligned_maps (ua_code_compose first next A B equivalence) (lifted_compose first next)
    (toDisplayed_compose_heq first next A B equivalence)
    ((toDisplayed_lift (midA first A) (midB first B) (midEquivalence first A B equivalence) next).thenLift
      (toDisplayed_lift A B equivalence first))
    (toDisplayed_lift A B equivalence (first.thenDo next))
    (FamilyMap.Preserves.thenFamily
      (toDisplayed_preserves (midA first A) (midB first B) (midEquivalence first A B equivalence) next)
      (toDisplayed_preserves A B equivalence first))
    (toDisplayed_preserves A B equivalence (first.thenDo next))


/-- Applying the two actual forward isomorphisms and forgetting the
    intermediate chart names gives the direct forward comparison. -/
theorem uaReindexIso_forward_compose {k : Nat}
    (a : (code (twiceA first next A) (twiceB first next B)
      (twiceEquivalence first next A B equivalence)).family.total.At k)
    (b : (code (onceA first next A) (onceB first next B)
      (onceEquivalence first next A B equivalence)).family.total.At k) (same : HEq a b) :
    let mid := code (midA first A) (midB first B) (midEquivalence first A B equivalence)
    let initial := code A B equivalence
    let inner := (uaReindexIso (midA first A) (midB first B) (midEquivalence first A B equivalence) next).forward.value.apply a
    let named := (mid.family.reindexFamilyMap (cubeMap next.lift)).value.apply inner
    let outer := (uaReindexIso A B equivalence first).forward.value.apply named
    (initial.family.reindexFamilyMap (cubeMap first.lift)).value.apply outer =
      (initial.family.reindexFamilyMap (cubeMap (first.thenDo next).lift)).value.apply
        ((uaReindexIso A B equivalence (first.thenDo next)).forward.value.apply b) := by
  let mid := code (midA first A) (midB first B) (midEquivalence first A B equivalence)
  let inner := (uaReindexIso (midA first A) (midB first B) (midEquivalence first A B equivalence) next).forward.value.apply a
  let named := (mid.family.reindexFamilyMap (cubeMap next.lift)).value.apply inner
  have early := Fibrant.reindexIso_forward_project
    (toDisplayed (midA first A) (midB first B) (midEquivalence first A B equivalence) next)
    (toDisplayed_lift (midA first A) (midB first B) (midEquivalence first A B equivalence) next)
    (toDisplayed_preserves (midA first A) (midB first B) (midEquivalence first A B equivalence) next) a
  have later := Fibrant.reindexIso_forward_project (toDisplayed A B equivalence first) (toDisplayed_lift A B equivalence first)
    (toDisplayed_preserves A B equivalence first) named
  have direct := Fibrant.reindexIso_forward_project (toDisplayed A B equivalence (first.thenDo next))
    (toDisplayed_lift A B equivalence (first.thenDo next)) (toDisplayed_preserves A B equivalence (first.thenDo next)) b
  exact later.trans ((congrArg (toDisplayed A B equivalence first).value.apply early).trans
    ((toDisplayed_apply_compose first next A B equivalence a b same).trans direct.symm))


end Russell.UaReindex

end NatCubical.Glue.Sections

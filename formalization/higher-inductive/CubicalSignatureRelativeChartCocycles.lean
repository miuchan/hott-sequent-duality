import CubicalSignatureGuardedDerivedInitiality

namespace NatCubical.Glue.Sections.SignatureRelativeChartCocycles

open PrincipalMatching PrincipalMatching.DecodedConstructors ProfileCompiler Independent PrefixLimits CoverModels
open RoofLocalization (Functor Inverse Transformation)
open RoofNerves
open OperationalHypercovers (Cocycle HypercoverSystem)

universe u v w x

variable {T : SortCategory.{u,v}} {B : SortCategory.{w,x}} (charts : Functor T B)

/-- A free object over each chart has exactly one strict map over each
prescribed chart map. The comparison with its chart is invertible. -/
structure FreeOver where
  obj : B.Obj → T.Obj
  unit : ∀ base, B.Hom base (charts.obj (obj base))
  unitInverse : ∀ base, Inverse (unit base)
  lift : ∀ (base : B.Obj) (target : T.Obj), B.Hom base (charts.obj target) → T.Hom (obj base) target
  lift_chart : ∀ base target (map : B.Hom base (charts.obj target)),
    B.thenDo (unit base) (charts.map (lift base target map)) = map
  lift_unique : ∀ base target (map : B.Hom base (charts.obj target)) (arrow : T.Hom (obj base) target),
    B.thenDo (unit base) (charts.map arrow) = map → arrow = lift base target map

namespace FreeOver

variable {charts} (free : FreeOver charts)

def coordinate {base : B.Obj} {target : T.Obj} (arrow : T.Hom (free.obj base) target) : B.Hom base (charts.obj target) :=
  B.thenDo (free.unit base) (charts.map arrow)

theorem coordinate_lift {base : B.Obj} {target : T.Obj} (map : B.Hom base (charts.obj target)) :
    free.coordinate (free.lift base target map) = map :=
  free.lift_chart base target map

theorem coordinate_id (base : B.Obj) : free.coordinate (T.id (free.obj base)) = free.unit base := by
  rw [coordinate, charts.map_id, B.then_id]

theorem coordinate_then {base : B.Obj} {first next : T.Obj}
    (before : T.Hom (free.obj base) first) (after : T.Hom first next) :
    free.coordinate (T.thenDo before after) = B.thenDo (free.coordinate before) (charts.map after) := by
  rw [coordinate, coordinate, charts.map_comp, B.assoc]

theorem hom_ext {base : B.Obj} {target : T.Obj} {first next : T.Hom (free.obj base) target}
    (same : free.coordinate first = free.coordinate next) : first = next :=
  (free.lift_unique base target _ first same).trans (free.lift_unique base target _ next rfl).symm

theorem lift_over {base : B.Obj} {target : T.Obj} (map : B.Hom (charts.obj (free.obj base)) (charts.obj target)) :
    charts.map (free.lift base target (B.thenDo (free.unit base) map)) = map :=
  Inverse.cancel_left (free.unitInverse base) (free.coordinate_lift (B.thenDo (free.unit base) map))

theorem chart_lift {base : B.Obj} {target : T.Obj} (map : B.Hom base (charts.obj target)) :
    charts.map (free.lift base target map) = B.thenDo (free.unitInverse base).inv map := by
  apply Inverse.cancel_left (free.unitInverse base)
  calc
    _ = map := free.coordinate_lift map
    _ = B.thenDo (B.thenDo (free.unit base) (free.unitInverse base).inv) map :=
      ((congrArg (fun first => B.thenDo first map) (free.unitInverse base).forward_inv).trans (B.id_then _)).symm
    _ = _ := B.assoc _ _ _

def initialOfChart {base : B.Obj} (point : GuardedDerivedInitiality.Initial (D := B) base) :
    GuardedDerivedInitiality.Initial (D := T) (free.obj base) where
  arrow target := free.lift base target (point.arrow (charts.obj target))
  unique target other := free.lift_unique base target _ other (point.unique _ (free.coordinate other))

end FreeOver

variable (W : ∀ {a b : T.Obj}, T.Hom a b → Prop)
  {source middle target : T.Obj}

/-- The ordinary cocycles whose two mapped legs represent the fixed
chart arrow by a literal commuting triangle. -/
def OverChart (arrow : B.Hom (charts.obj source) (charts.obj target)) :=
  { roof : Cocycle W source target // B.thenDo (charts.map roof.left) arrow = charts.map roof.right }

def category (arrow : B.Hom (charts.obj source) (charts.obj target)) : SortCategory.{max u v,v} where
  Obj := OverChart charts W arrow
  Hom before after := Cocycle.Refinement W before.val after.val
  id roof := Cocycle.Refinement.identity W roof.val
  thenDo one two := Cocycle.Refinement.compose W one two
  id_then move := Cocycle.Refinement.ext W (T.id_then move.value)
  then_id move := Cocycle.Refinement.ext W (T.then_id move.value)
  assoc first next last := Cocycle.Refinement.ext W (T.assoc first.value next.value last.value)

/-- The marked pullback used for ordinary cocycle composition also
preserves the two original chart triangles. -/
def compose (system : HypercoverSystem W)
    {one : B.Hom (charts.obj source) (charts.obj middle)}
    {two : B.Hom (charts.obj middle) (charts.obj target)}
    (first : OverChart charts W one) (next : OverChart charts W two) :
    OverChart charts W (B.thenDo one two) := by
  let pull := system.baseChange first.val.right next.val.left next.val.cover
  refine ⟨⟨pull.val.apex, T.thenDo pull.val.left first.val.left, T.thenDo pull.val.right next.val.right,
    system.composition pull.property first.val.cover⟩, ?_⟩
  change B.thenDo (charts.map (T.thenDo pull.val.left first.val.left)) (B.thenDo one two) =
    charts.map (T.thenDo pull.val.right next.val.right)
  have square := congrArg charts.map pull.val.square
  rw [charts.map_comp, charts.map_comp] at square
  rw [charts.map_comp, charts.map_comp, B.assoc, ← B.assoc (charts.map first.val.left), first.property,
    ← B.assoc, square, B.assoc, next.property]

/-- Exactly the cover law needed to replace the apex by its free
object over the same chart. -/
def FreeLeftCovers (free : FreeOver charts) (source : T.Obj) : Prop :=
  ∀ {apex : T.Obj} (left : T.Hom apex source), W left →
    W (free.lift (charts.obj apex) source (charts.map left))

theorem freeLeftCovers_of_marked (free : FreeOver charts) (source : T.Obj)
    (V : ∀ {before after : B.Obj}, B.Hom before after → Prop)
    (project : ∀ {apex} (left : T.Hom apex source), W left → V (charts.map left))
    (lift : ∀ {base} (left : B.Hom base (charts.obj source)), V left → W (free.lift base source left)) :
    FreeLeftCovers charts W free source :=
  fun left marked => lift (charts.map left) (project left marked)

/-- When the denominators are specified by their chart maps, the
free replacement preserves them by the unit isomorphism and composition. -/
theorem freeLeftCovers_comapped (free : FreeOver charts) (source : T.Obj)
    {V : ∀ {before after : B.Obj}, B.Hom before after → Prop} (system : HypercoverSystem V) :
    FreeLeftCovers charts (fun map => V (charts.map map)) free source := by
  intro apex left marked
  change V (charts.map (free.lift (charts.obj apex) source (charts.map left)))
  rw [free.chart_lift]
  let inverse := free.unitInverse (charts.obj apex)
  have isomorphism : Inverse inverse.inv :=
    ⟨free.unit (charts.obj apex), inverse.inv_forward, inverse.forward_inv⟩
  exact system.composition (system.isomorphisms ⟨isomorphism⟩) marked

section Replace

variable {charts W} (free : FreeOver charts) (lifts : FreeLeftCovers charts W free source)
  (arrow : B.Hom (charts.obj source) (charts.obj target))

set_option hygiene false in
local notation "Roofs" => category charts W arrow

def replace (roof : (Roofs).Obj) : (Roofs).Obj := by
  let base := charts.obj roof.val.apex
  let left := free.lift base source (charts.map roof.val.left)
  let right := free.lift base target (charts.map roof.val.right)
  refine ⟨⟨free.obj base, left, right, lifts roof.val.left roof.val.cover⟩, ?_⟩
  change B.thenDo (charts.map left) arrow = charts.map right
  apply Inverse.cancel_left (free.unitInverse base)
  rw [← B.assoc]
  change B.thenDo (free.coordinate left) arrow = free.coordinate right
  rw [free.coordinate_lift, free.coordinate_lift]
  exact roof.property

def replaceMove {first next : (Roofs).Obj} (move : (Roofs).Hom first next) :
    (Roofs).Hom (replace free lifts arrow first) (replace free lifts arrow next) := by
  let old := charts.obj first.val.apex
  let new := charts.obj next.val.apex
  let lift := free.lift old (free.obj new) (B.thenDo (charts.map move.value) (free.unit new))
  refine ⟨lift, ?_, ?_⟩
  · apply free.hom_ext
    change free.coordinate (T.thenDo lift (free.lift new source (charts.map next.val.left))) =
      free.coordinate (free.lift old source (charts.map first.val.left))
    rw [free.coordinate_then, free.coordinate_lift, free.coordinate_lift, B.assoc]
    change B.thenDo (charts.map move.value) (free.coordinate (free.lift new source (charts.map next.val.left))) = _
    rw [free.coordinate_lift, ← charts.map_comp, move.left]
  · apply free.hom_ext
    change free.coordinate (T.thenDo lift (free.lift new target (charts.map next.val.right))) =
      free.coordinate (free.lift old target (charts.map first.val.right))
    rw [free.coordinate_then, free.coordinate_lift, free.coordinate_lift, B.assoc]
    change B.thenDo (charts.map move.value) (free.coordinate (free.lift new target (charts.map next.val.right))) = _
    rw [free.coordinate_lift, ← charts.map_comp, move.right]

theorem replaceMove_chart {first next : (Roofs).Obj} (move : (Roofs).Hom first next) :
    free.coordinate (replaceMove free lifts arrow move).value =
      B.thenDo (charts.map move.value) (free.unit (charts.obj next.val.apex)) :=
  free.coordinate_lift _

def replacement : Functor (Roofs) (Roofs) where
  obj := replace free lifts arrow
  map := replaceMove free lifts arrow
  map_id roof := by
    apply Cocycle.Refinement.ext W
    apply free.hom_ext
    rw [replaceMove_chart]
    change B.thenDo (charts.map (T.id roof.val.apex)) (free.unit (charts.obj roof.val.apex)) =
      free.coordinate (T.id (free.obj (charts.obj roof.val.apex)))
    rw [charts.map_id, B.id_then, free.coordinate_id]
  map_comp {first mid last} left right := by
    apply Cocycle.Refinement.ext W
    apply free.hom_ext
    rw [replaceMove_chart]
    change B.thenDo (charts.map (T.thenDo left.value right.value)) (free.unit (charts.obj last.val.apex)) =
      free.coordinate (T.thenDo (replaceMove free lifts arrow left).value (replaceMove free lifts arrow right).value)
    rw (config := {transparency := .default}) [charts.map_comp, free.coordinate_then, replaceMove_chart, B.assoc]
    rw (config := {transparency := .default}) [B.assoc (charts.map left.value) (free.unit (charts.obj mid.val.apex))]
    change B.thenDo (charts.map left.value) (B.thenDo (charts.map right.value) (free.unit (charts.obj last.val.apex))) =
      B.thenDo (charts.map left.value) (free.coordinate (replaceMove free lifts arrow right).value)
    rw (config := {transparency := .default}) [replaceMove_chart]
    rfl

def toOriginal (roof : (Roofs).Obj) : (Roofs).Hom (replace free lifts arrow roof) roof := by
  let base := charts.obj roof.val.apex
  let lift := free.lift base roof.val.apex (B.id base)
  refine ⟨lift, ?_, ?_⟩
  · apply free.hom_ext
    change free.coordinate (T.thenDo lift roof.val.left) = free.coordinate (free.lift base source (charts.map roof.val.left))
    rw [free.coordinate_then, free.coordinate_lift, free.coordinate_lift, B.id_then]
  · apply free.hom_ext
    change free.coordinate (T.thenDo lift roof.val.right) = free.coordinate (free.lift base target (charts.map roof.val.right))
    rw [free.coordinate_then, free.coordinate_lift, free.coordinate_lift, B.id_then]

theorem toOriginal_chart (roof : (Roofs).Obj) :
    free.coordinate (toOriginal free lifts arrow roof).value = B.id (charts.obj roof.val.apex) :=
  free.coordinate_lift _

def toOriginalNatural : Transformation (replacement free lifts arrow) (Nerve.identity (Roofs)) where
  component := toOriginal free lifts arrow
  natural {first next} arrowMove := by
    apply Cocycle.Refinement.ext W
    apply free.hom_ext
    change free.coordinate (T.thenDo (replaceMove free lifts arrow arrowMove).value (toOriginal free lifts arrow next).value) =
      free.coordinate (T.thenDo (toOriginal free lifts arrow first).value arrowMove.value)
    rw (config := {transparency := .default})
      [free.coordinate_then, free.coordinate_then, replaceMove_chart, toOriginal_chart, B.id_then, B.assoc]
    change B.thenDo (charts.map arrowMove.value) (free.coordinate (toOriginal free lifts arrow next).value) = _
    rw [toOriginal_chart, B.then_id]

end Replace

section FreeSource

variable {charts W} (free : FreeOver charts) (base : B.Obj) {target : T.Obj}
  (lifts : FreeLeftCovers charts W free (free.obj base))
  (arrow : B.Hom (charts.obj (free.obj base)) (charts.obj target))
  (markedIdentity : W (T.id (free.obj base)))

set_option hygiene false in
local notation "Roofs" => category charts W arrow

def center : (Roofs).Obj :=
  ⟨⟨free.obj base, T.id (free.obj base), free.lift base target (B.thenDo (free.unit base) arrow), markedIdentity⟩,
    (congrArg (fun first => B.thenDo first arrow) (charts.map_id _)).trans
      ((B.id_then _).trans (free.lift_over arrow).symm)⟩

def constantCenter : Functor (Roofs) (Roofs) where
  obj _ := center free base arrow markedIdentity
  map _ := (Roofs).id (center free base arrow markedIdentity)
  map_id _ := rfl
  map_comp _ _ := ((Roofs).id_then _).symm

def toCenter (roof : (Roofs).Obj) :
    (Roofs).Hom (replace free lifts arrow roof) (center free base arrow markedIdentity) := by
  let apex := charts.obj roof.val.apex
  let left := (replace free lifts arrow roof).val.left
  refine ⟨left, T.then_id left, ?_⟩
  apply free.hom_ext
  let right := free.lift base target (B.thenDo (free.unit base) arrow)
  change free.coordinate (T.thenDo left right) = free.coordinate (free.lift apex target (charts.map roof.val.right))
  rw (config := {transparency := .default}) [free.coordinate_then, free.coordinate_lift]
  change B.thenDo (charts.map roof.val.left) (charts.map right) =
    free.coordinate (free.lift apex target (charts.map roof.val.right))
  rw [free.lift_over, roof.property, free.coordinate_lift]

def toCenterNatural :
    Transformation (replacement free lifts arrow) (constantCenter free base arrow markedIdentity) where
  component := toCenter free base lifts arrow markedIdentity
  natural {first next} move := by
    apply Cocycle.Refinement.ext W
    dsimp only [category, replacement, constantCenter, Cocycle.Refinement.compose, Cocycle.Refinement.identity, toCenter]
    exact (replaceMove free lifts arrow move).left.trans ((T.then_id (replace free lifts arrow first).val.left).symm)

theorem contraction_agrees_at_center :
    toOriginal free lifts arrow (center free base arrow markedIdentity) =
      toCenter free base lifts arrow markedIdentity (center free base arrow markedIdentity) := by
  apply Cocycle.Refinement.ext W
  apply free.hom_ext
  rw [toOriginal_chart]
  change B.id (charts.obj (free.obj base)) =
    free.coordinate (free.lift (charts.obj (free.obj base)) (free.obj base) (charts.map (T.id (free.obj base))))
  rw [free.coordinate_lift, charts.map_id]

/-- At a prescribed chart arrow, the actual cocycle nerve contracts by
two simplicial homotopies through the free replacement of the apex. -/
structure Contraction where
  toOriginal : Nerve.SimplicialHomotopy (replacement free lifts arrow) (Nerve.identity (Roofs))
  toCenter : Nerve.SimplicialHomotopy (replacement free lifts arrow) (constantCenter free base arrow markedIdentity)

def contract : Contraction free base lifts arrow markedIdentity :=
  ⟨Nerve.transformationHomotopy (toOriginalNatural free lifts arrow),
    Nerve.transformationHomotopy (toCenterNatural free base lifts arrow markedIdentity)⟩

def contract_with_covers (system : HypercoverSystem W) :
    Contraction free base lifts arrow (system.identities (free.obj base)) :=
  contract free base lifts arrow (system.identities (free.obj base))

end FreeSource

end NatCubical.Glue.Sections.SignatureRelativeChartCocycles

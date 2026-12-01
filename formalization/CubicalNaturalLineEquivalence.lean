import CubicalIdentityFibreExtension
import CubicalPresheafLineExtension
import CubicalGlueFibreBaseChange

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub)

universe u v w

/-- A line in an ambient presheaf, specified uniformly at generalized
    elements of the exterior parameter context. -/
structure NaturalTypeLine (base : Presheaf.{w}) (context : Presheaf.{v}) where
  line : ∀ {d : Nat}, base.At d → context.At (d+1)
  natural : ∀ {d e : Nat} (parameter : base.At d) (sub : CubeSub d e),
    context.restrict (line parameter) sub.lift = line (base.restrict parameter sub)

namespace NaturalTypeLine

variable {base : Presheaf.{w}} {context : Presheaf.{v}} (data : NaturalTypeLine base context)
variable (ambient : Fibrant.{v,u} context)

def endMap (upper : Bool) : Map base context where
  apply parameter := context.restrict (data.line parameter) (CubeSub.close upper)
  natural parameter sub := (Box.end_restrict (data.line parameter) sub upper).trans
    (congrArg (fun path => context.restrict path (CubeSub.close upper)) (data.natural parameter sub))

abbrev endType (upper : Bool) := ambient.reindex (data.endMap upper)
abbrev endInclude (upper : Bool) := ambient.family.reindexFamilyMap (data.endMap upper)
abbrev endLift (upper : Bool) := ambient.family.reindexLift (data.endMap upper)

def transported {d : Nat} (source : (data.endType ambient false).family.total.At d) :
    ambient.family.total.At d :=
  ambient.kan.lineForward (data.line source.1) ((data.endInclude ambient false).value.apply source)
    ((data.endInclude ambient false).over source)

theorem transported_at {d : Nat} (source : (data.endType ambient false).family.total.At d) :
    (data.transported ambient source).1 = (data.endMap true).apply source.1 :=
  ambient.kan.lineForward_at _ _ _

private theorem forward_equal {d : Nat} {first next : context.At (d+1)}
    {before after : ambient.family.total.At d} (lines : first = next) (members : before = after)
    (named : before.1 = context.restrict first (CubeSub.close false))
    (moved : after.1 = context.restrict next (CubeSub.close false)) :
    ambient.kan.lineForward first before named = ambient.kan.lineForward next after moved := by
  subst next after
  rfl

theorem transported_natural {d e : Nat} (source : (data.endType ambient false).family.total.At d) (sub : CubeSub d e) :
    ambient.family.total.restrict (data.transported ambient source) sub =
      data.transported ambient ((data.endType ambient false).family.total.restrict source sub) := by
  let map := data.endInclude ambient false
  let target := ambient.family.total.restrict (map.value.apply source) sub
  have named : target.1 = context.restrict (context.restrict (data.line source.1) sub.lift) (CubeSub.close false) :=
    (congrArg (fun site => context.restrict site sub) (map.over source)).trans
      (Box.end_restrict (data.line source.1) sub false)
  exact (ambient.kan.lineForward_natural (data.line source.1) (map.value.apply source) (map.over source) sub named).trans
    (forward_equal ambient (data.natural source.1 sub) (map.value.natural source sub) named _)

/-- Forward transport along the actual line, as a natural relative map. -/
def forward : FamilyMap (data.endType ambient false).family.projection
    (data.endType ambient true).family.projection (Map.identityMap base) where
  value := {
    apply := fun source => (data.endLift ambient true).lift source.1
      (data.transported ambient source) (data.transported_at ambient source)
    natural := by
      intro d e source sub
      let lift := data.endLift ambient true
      let here := lift.lift source.1 (data.transported ambient source) (data.transported_at ambient source)
      let after := (data.endType ambient false).family.total.restrict source sub
      apply lift.ext
      · rfl
      · exact ((data.endInclude ambient true).value.natural here sub).symm.trans
          ((congrArg (fun value => ambient.family.total.restrict value sub) (lift.lift_value _ _ _)).trans
            ((data.transported_natural ambient source sub).trans (lift.lift_value after.1 _ _).symm))
  }
  over _ := rfl

theorem transported_forward {d : Nat} (source : (data.endType ambient false).family.total.At d) :
    (data.endInclude ambient true).value.apply ((data.forward ambient).value.apply source) =
      data.transported ambient source :=
  (data.endLift ambient true).lift_value source.1 (data.transported ambient source) (data.transported_at ambient source)

abbrev fibreData := Data.fullFibreData (data.forward ambient)

section Boundary

variable {n : Nat} (target : (data.endType ambient true).family.total.At n)
variable {extent : Extent n} (boundary : Data.FibreBoundary (data := data.fibreData ambient) target extent)

abbrev lineTarget := (data.endInclude ambient true).value.apply target

def toLineBoundary :
    LineFibreBoundary ambient.kan (data.line target.1) (data.lineTarget ambient target) extent where
  sources := {
    value := fun sub active => (data.endInclude ambient false).value.apply (boundary.piece.value sub active)
    natural := fun sub next before after => ((data.endInclude ambient false).value.natural _ next).trans
      (congrArg (data.endInclude ambient false).value.apply (boundary.piece.natural sub next before after))
    congruent := fun same before after => congrArg (data.endInclude ambient false).value.apply
      (boundary.piece.congruent same before after)
  }
  paths := boundary.path.map (data.endInclude ambient true).value
  sourceAt sub active := by
    let fm := data.endInclude ambient false
    exact (fm.over (boundary.piece.value sub active)).trans
      ((congrArg (data.endMap false).apply (boundary.pieceAt sub active)).trans
        ((data.endMap false).natural target.1 sub).symm)
  pathAt sub active := by
    let fm := data.endInclude ambient true
    exact (fm.over (boundary.path.value sub active)).trans
      ((congrArg (data.endMap true).apply (boundary.pathAt sub active)).trans
        ((data.endMap true).natural target.1 (sub.thenDo CubeSub.weaken)).symm)
  lower sub active := by
    let includeEnd := (data.endInclude ambient true).value
    exact (includeEnd.natural (boundary.path.value sub active) (CubeSub.close false)).trans
      ((congrArg includeEnd.apply (boundary.lower sub active)).trans (includeEnd.natural target sub).symm)
  upper sub active := by
    let includeEnd := (data.endInclude ambient true).value
    let source := boundary.piece.value sub active
    refine (includeEnd.natural (boundary.path.value sub active) (CubeSub.close true)).trans ?_
    refine (congrArg includeEnd.apply (boundary.upper sub active)).trans ?_
    refine (data.transported_forward ambient source).trans ?_
    have line := (congrArg data.line (boundary.pieceAt sub active)).trans (data.natural target.1 sub).symm
    exact ambient.kan.lineForward_congr line ((data.endInclude ambient false).value.apply source) _ _

private theorem lineBoundary_heq {family : Presheaf} {location : Presheaf} {over : Map family location}
    {kan : Kan Cofibrations.original over} {first next : location.At (n+1)} {left right : family.At n}
    {front : LineFibreBoundary kan first left extent} {back : LineFibreBoundary kan next right extent}
    (parameters : first = next) (targets : left = right)
    (pieces : ∀ {f} (sub : CubeSub n f) (active : extent.holds sub), front.sources.value sub active = back.sources.value sub active)
    (paths : ∀ {f} (sub : CubeSub n f) (active : extent.holds sub), front.paths.value sub active = back.paths.value sub active) :
    HEq front back := by
  subst next right
  have sourceEq := eq_of_heq (Partial.values_heq rfl (fun sub active _ => pieces sub active))
  have pathEq := eq_of_heq (Wall.values_eq rfl (fun sub active _ => paths sub active))
  cases front
  cases back
  cases sourceEq
  cases pathEq
  rfl

theorem toLineBoundary_pull {e : Nat} (sub : CubeSub n e) :
    HEq ((data.toLineBoundary ambient target boundary).pull sub)
      (data.toLineBoundary ambient ((data.endType ambient true).family.total.restrict target sub) (boundary.pull sub)) := by
  apply lineBoundary_heq (data.natural target.1 sub) ((data.endInclude ambient true).value.natural target sub)
  · intros
    rfl
  · intros
    rfl

end Boundary

section Selection

variable {n : Nat} (target : (data.endType ambient true).family.total.At n)
variable (point : LineFibrePoint ambient.kan (data.line target.1) (data.lineTarget ambient target))

private theorem path_endpoint_context :
    point.path.1 = (data.endMap true).apply (base.restrict target.1 CubeSub.weaken) :=
  point.pathAt.trans ((data.endMap true).natural target.1 CubeSub.weaken)

def sourceOf : (data.endType ambient false).family.total.At n :=
  (data.endLift ambient false).lift target.1 point.source point.sourceAt

def pathOf : (data.endType ambient true).family.total.At (n+1) :=
  (data.endLift ambient true).lift (base.restrict target.1 CubeSub.weaken) point.path
    (data.path_endpoint_context ambient target point)

theorem sourceOf_embedded :
    (data.endInclude ambient false).value.apply (data.sourceOf ambient target point) = point.source :=
  (data.endLift ambient false).lift_value target.1 point.source point.sourceAt

theorem pathOf_embedded :
    (data.endInclude ambient true).value.apply (data.pathOf ambient target point) = point.path :=
  (data.endLift ambient true).lift_value (base.restrict target.1 CubeSub.weaken) point.path
    (data.path_endpoint_context ambient target point)

def fromLinePoint : Data.FibrePoint (data := data.fibreData ambient) target where
  piece := data.sourceOf ambient target point
  path := data.pathOf ambient target point
  pathAt := rfl
  lower := by
    let embed := (data.endInclude ambient true).value
    let path := data.pathOf ambient target point
    apply (data.endLift ambient true).ext
    · exact restrict_weaken_close base target.1 false
    · exact (embed.natural path (CubeSub.close false)).symm.trans
        ((congrArg (fun member => ambient.family.total.restrict member (CubeSub.close false))
          (data.pathOf_embedded ambient target point)).trans point.lower)
  upper := by
    let embed := (data.endInclude ambient true).value
    let path := data.pathOf ambient target point
    let source := data.sourceOf ambient target point
    apply (data.endLift ambient true).ext
    · exact restrict_weaken_close base target.1 true
    · refine (embed.natural path (CubeSub.close true)).symm.trans ?_
      refine (congrArg (fun member => ambient.family.total.restrict member (CubeSub.close true))
        (data.pathOf_embedded ambient target point)).trans ?_
      refine point.upper.trans ?_
      refine (forward_equal ambient rfl (data.sourceOf_embedded ambient target point).symm point.sourceAt
        ((data.endInclude ambient false).over source)).trans ?_
      exact (data.transported_forward ambient source).symm

end Selection

section Extension

variable {n : Nat} (target : (data.endType ambient true).family.total.At n)
variable {extent : Extent n} (allowed : Cofibrations.original.allows extent)
variable (boundary : Data.FibreBoundary (data := data.fibreData ambient) target extent)

def extendLine : LineFibrePoint ambient.kan (data.line target.1) (data.lineTarget ambient target) :=
  (data.toLineBoundary ambient target boundary).extend ((data.endInclude ambient true).over target) allowed

private theorem extend_heq {family : Presheaf} {location : Presheaf} {over : Map family location}
    {kan : Kan Cofibrations.original over} {first next : location.At (n+1)} {left right : family.At n}
    {front : LineFibreBoundary kan first left extent} {back : LineFibreBoundary kan next right extent}
    (parameters : first = next) (targets : left = right) (same : HEq front back)
    (firstAt : over.apply left = location.restrict first (CubeSub.close true))
    (nextAt : over.apply right = location.restrict next (CubeSub.close true))
    (allowed : Cofibrations.original.allows extent) :
    HEq (front.extend firstAt allowed) (back.extend nextAt allowed) := by
  subst next right
  cases same
  rfl

theorem extendLine_natural {e : Nat} (sub : CubeSub n e) :
    HEq ((data.extendLine ambient target allowed boundary).pull sub)
      (data.extendLine ambient ((data.endType ambient true).family.total.restrict target sub)
        (Cofibrations.original.pull allowed sub) (boundary.pull sub)) := by
  let original := data.toLineBoundary ambient target boundary
  let named := (data.endInclude ambient true).over target
  exact (heq_of_eq (original.extend_natural named allowed sub)).trans
    (extend_heq (data.natural target.1 sub) ((data.endInclude ambient true).value.natural target sub)
      (data.toLineBoundary_pull ambient target boundary sub) _
        ((data.endInclude ambient true).over ((data.endType ambient true).family.total.restrict target sub)) _)

private theorem extend_source_side {e : Nat} (sub : CubeSub n e) (active : extent.holds sub) :
    (data.endType ambient false).family.total.restrict
      (data.sourceOf ambient target (data.extendLine ambient target allowed boundary)) sub =
        boundary.piece.value sub active := by
  let embed := (data.endInclude ambient false).value
  let point := data.extendLine ambient target allowed boundary
  let source := data.sourceOf ambient target point
  apply (data.endLift ambient false).ext
  · exact (boundary.pieceAt sub active).symm
  · exact (embed.natural source sub).symm.trans
      ((congrArg (fun point => ambient.family.total.restrict point sub) (data.sourceOf_embedded ambient target point)).trans
        ((data.toLineBoundary ambient target boundary).extend_source_onSide ((data.endInclude ambient true).over target)
           allowed sub active))

private theorem extend_path_side {e : Nat} (sub : CubeSub n e) (active : extent.holds sub) :
    (data.endType ambient true).family.total.restrict
      (data.pathOf ambient target (data.extendLine ambient target allowed boundary)) sub.lift =
        boundary.path.value sub active := by
  let embed := (data.endInclude ambient true).value
  let point := data.extendLine ambient target allowed boundary
  let path := data.pathOf ambient target point
  apply (data.endLift ambient true).ext
  · change base.restrict (base.restrict target.1 CubeSub.weaken) sub.lift =
      (boundary.path.value sub active).1
    exact (restrict_weaken_lift base target.1 sub).trans
      ((base.compose target.1 sub CubeSub.weaken).trans (boundary.pathAt sub active).symm)
  · exact (embed.natural path sub.lift).symm.trans
      ((congrArg (fun point => ambient.family.total.restrict point sub.lift) (data.pathOf_embedded ambient target point)).trans
        ((data.toLineBoundary ambient target boundary).extend_path_onSide ((data.endInclude ambient true).over target)
          allowed sub active))

private theorem extend_source_natural {e : Nat} (sub : CubeSub n e) :
    (data.endType ambient false).family.total.restrict
      (data.sourceOf ambient target (data.extendLine ambient target allowed boundary)) sub =
    data.sourceOf ambient ((data.endType ambient true).family.total.restrict target sub)
      (data.extendLine ambient ((data.endType ambient true).family.total.restrict target sub)
        (Cofibrations.original.pull allowed sub) (boundary.pull sub)) := by
  let embed := (data.endInclude ambient false).value
  let point := data.extendLine ambient target allowed boundary
  let source := data.sourceOf ambient target point
  let after := (data.endType ambient true).family.total.restrict target sub
  let next := data.extendLine ambient after (Cofibrations.original.pull allowed sub) (boundary.pull sub)
  apply (data.endLift ambient false).ext
  · rfl
  · exact (embed.natural source sub).symm.trans
      ((congrArg (fun point => ambient.family.total.restrict point sub) (data.sourceOf_embedded ambient target point)).trans
        ((LineFibrePoint.source_heq (data.natural target.1 sub) ((data.endInclude ambient true).value.natural target sub)
          (data.extendLine_natural ambient target allowed boundary sub)).trans
            (data.sourceOf_embedded ambient after next).symm))

private theorem extend_path_natural {e : Nat} (sub : CubeSub n e) :
    (data.endType ambient true).family.total.restrict
      (data.pathOf ambient target (data.extendLine ambient target allowed boundary)) sub.lift =
    data.pathOf ambient ((data.endType ambient true).family.total.restrict target sub)
      (data.extendLine ambient ((data.endType ambient true).family.total.restrict target sub)
        (Cofibrations.original.pull allowed sub) (boundary.pull sub)) := by
  let embed := (data.endInclude ambient true).value
  let point := data.extendLine ambient target allowed boundary
  let path := data.pathOf ambient target point
  let after := (data.endType ambient true).family.total.restrict target sub
  let next := data.extendLine ambient after (Cofibrations.original.pull allowed sub) (boundary.pull sub)
  apply (data.endLift ambient true).ext
  · exact restrict_weaken_lift base target.1 sub
  · exact (embed.natural path sub.lift).symm.trans
      ((congrArg (fun point => ambient.family.total.restrict point sub.lift) (data.pathOf_embedded ambient target point)).trans
        ((LineFibrePoint.path_heq (data.natural target.1 sub) (embed.natural target sub)
          (data.extendLine_natural ambient target allowed boundary sub)).trans
            (data.pathOf_embedded ambient after next).symm))

end Extension

/-- Uniform extension of every prescribed forward fibre over the genuine
    relative endpoints. Both the selected source and the entire path
    restrict exactly to all declared sides. -/
def fibreExtension : Data.FibreExtension (data := data.fibreData ambient) (cof := Cofibrations.original) where
  extend target _ _ allowed boundary :=
    data.fromLinePoint ambient target (data.extendLine ambient target allowed boundary)
  pieceBoundary target _ _ allowed boundary sub active :=
    data.extend_source_side ambient target allowed boundary sub active
  pathBoundary target _ _ allowed boundary sub active :=
    data.extend_path_side ambient target allowed boundary sub active
  pieceNatural target _ _ allowed boundary sub _ :=
    data.extend_source_natural ambient target allowed boundary sub
  pathNatural target _ _ allowed boundary sub _ :=
    data.extend_path_natural ambient target allowed boundary sub


end NaturalTypeLine

/-- A relative equivalence presented by a natural forward map and
    chosen extension of its actual homotopy fibres. -/
structure RelativeEquivalence {base : Presheaf.{w}} (source target : Fibrant.{w,u} base) where
  forward : FamilyMap source.family.projection target.family.projection (Map.identityMap base)
  fibreExtension : Data.FibreExtension (data := Data.fullFibreData forward) (cof := Cofibrations.original)

namespace NaturalTypeLine

variable {base : Presheaf.{w}} {context : Presheaf.{v}} (data : NaturalTypeLine base context)
variable (ambient : Fibrant.{v,u} context)

def equivalence : RelativeEquivalence (data.endType ambient false) (data.endType ambient true) :=
  ⟨data.forward ambient, data.fibreExtension ambient⟩

def equivalenceAt {source target : Fibrant.{w,u} base}
    (atSource : data.endType ambient false = source) (atTarget : data.endType ambient true = target) :
    RelativeEquivalence source target := by
  subst source target
  exact data.equivalence ambient

def includeEndpoint (side : Bool) {endpoint : Fibrant.{w,u} base}
    (agrees : data.endType ambient side = endpoint) :
    FamilyMap endpoint.family.projection ambient.family.projection (data.endMap side) := by
  subst endpoint
  exact data.endInclude ambient side

theorem equivalenceAt_transport {source target : Fibrant.{w,u} base}
    (atSource : data.endType ambient false = source) (atTarget : data.endType ambient true = target)
    {d : Nat} (member : source.family.total.At d) :
    (data.includeEndpoint ambient true atTarget).value.apply
      ((data.equivalenceAt ambient atSource atTarget).forward.value.apply member) =
    ambient.kan.lineForward (data.line member.1)
      ((data.includeEndpoint ambient false atSource).value.apply member)
      ((data.includeEndpoint ambient false atSource).over member) := by
  subst source target
  exact data.transported_forward ambient member


end NaturalTypeLine

end NatCubical.Glue.Sections

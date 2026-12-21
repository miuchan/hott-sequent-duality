import CubicalSignatureBrownMappingPaths
import CubicalSignatureBrownDiagramMatching

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownRelativeLimitKan

open BoundSides (CubeSub)
open BrownDenominators (UniformFillers)
open BrownDiagramMatching (matching matchingMap matchingCone relativeMatching limit limitMap relativeLimitMap
  relativeLimitTarget relativeLimitUniform boundaryLimit)
open BrownMappingPaths (paths pathDiagram endpoint applyPaths relativeLower relativeLowerUniform)

universe u

noncomputable section

variable {J : SortCategory.{u,u}} {X Y : Diagram.{u,u,u} J} (f : DiagramMap X Y)

private abbrev lowerAt (i : J.Obj) := (endpoint (Y.carrier i) false).pullback (f.component i)

private def along {i j : J.Obj} (edge : J.Hom i j) : Map (lowerAt f i) (lowerAt f j) where
  apply point := ⟨((X.arrow edge).apply point.val.1, (Y.arrow edge).apply point.val.2),
    ((Y.arrow edge).natural point.val.2 (CubeSub.close false)).trans
      ((congrArg (Y.arrow edge).apply point.property).trans (f.commutes edge point.val.1))⟩
  natural point sub := Subtype.ext (Prod.ext ((X.arrow edge).natural point.val.1 sub)
    ((Y.arrow edge).natural point.val.2 sub.lift))

/-- The original relative lower endpoint data, formed sortwise. -/
def requests : Diagram.{u,u,u} J where
  carrier := lowerAt f
  arrow := along f
  identity point := Subtype.ext (Prod.ext (X.identity point.val.1) (Y.identity point.val.2))
  compose first next point := Subtype.ext (Prod.ext (X.compose first next point.val.1)
    (Y.compose first next point.val.2))

def lower : DiagramMap (pathDiagram X) (requests f) where
  component i := relativeLower (f.component i)
  commutes edge value := Subtype.ext (Prod.ext ((X.arrow edge).natural value (CubeSub.close false)).symm
    (f.commutes edge value))

variable (shape : BrownDiagramMatching.Shape J) (node : shape.Node)

private abbrev directBase :=
  (endpoint ((matchingMap shape f node).pullback (matchingCone shape Y node)) false).pullback
    (relativeMatching shape f node)
private abbrev diagramBase :=
  (matchingMap shape (lower f) node).pullback (matchingCone shape (requests f) node)

private def packRelative : Map (diagramBase f shape node) (directBase f shape node) where
  apply point :=
    ⟨(point.val.1.val.1, ⟨(point.val.1.val.2, point.val.2), Subtype.ext (funext fun _ => funext fun edge =>
      congrArg (fun values => (values.val edge).val.2) point.property)⟩),
      Subtype.ext (Prod.ext point.val.1.property (Subtype.ext (funext fun _ => funext fun edge =>
        congrArg (fun values => (values.val edge).val.1) point.property)))⟩
  natural _ _ := Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext rfl rfl)))

private def unpackRelative : Map (directBase f shape node) (diagramBase f shape node) where
  apply point :=
    ⟨(⟨(point.val.1, point.val.2.val.1),
      congrArg (fun value => value.val.1) point.property⟩, point.val.2.val.2),
      Subtype.ext (funext fun _ => funext fun edge => Subtype.ext (Prod.ext
        (congrArg (fun value => value.val.2.val edge) point.property)
        (congrArg (fun values => values.val edge) point.val.2.property)))⟩
  natural _ _ := Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl rfl)) rfl)

/-- The matching map on lower-path lifting requests has a uniform
    lift from the original relative matching Kan operation. -/
def matchingLowerUniform (kan : Kan Cofibrations.original (relativeMatching shape f node)) :
    UniformFillers (over := relativeMatching shape (lower f) node) Cofibrations.original :=
  UniformFillers.retract
    { intoDomain := Map.identityMap _
      backDomain := Map.identityMap _
      intoBase := packRelative f shape node
      backBase := unpackRelative f shape node
      intoSquare _ := rfl
      backSquare _ := rfl
      domainCancel _ := rfl
      baseCancel _ := Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl rfl)) rfl) }
    (relativeLowerUniform _ kan)

private abbrev globalDirect := (endpoint (limit shape Y) false).pullback (limitMap shape f)

private def packLimit : Map (limit shape (requests f)) (globalDirect f shape) where
  apply point :=
    ⟨(⟨fun a => (point.val a).val.1, fun edge => congrArg (fun value => value.val.1) (point.property edge)⟩,
      ⟨fun a => (point.val a).val.2, fun edge => congrArg (fun value => value.val.2) (point.property edge)⟩),
      Subtype.ext (funext fun a => (point.val a).property)⟩
  natural _ _ := Subtype.ext (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl))

private def unpackLimit : Map (globalDirect f shape) (limit shape (requests f)) where
  apply point :=
    ⟨fun a => ⟨(point.val.1.val a, point.val.2.val a), congrArg (fun value => value.val a) point.property⟩,
      fun edge => Subtype.ext (Prod.ext (point.val.1.property edge) (point.val.2.property edge))⟩
  natural _ _ := Subtype.ext (funext fun _ => Subtype.ext rfl)

/-- The uniform whole-line lift on the inverse limit is obtained from
    the actual relative matching Kan maps, using the exact lower path
    pullbacks at every vertex. -/
def limitLowerUniform (kan : ∀ a, Kan Cofibrations.original (relativeMatching shape f a)) :
    UniformFillers (over := relativeLower (limitMap shape f)) Cofibrations.original :=
  UniformFillers.retract
    { intoDomain := Map.identityMap _
      backDomain := Map.identityMap _
      intoBase := unpackLimit f shape
      backBase := packLimit f shape
      intoSquare _ := rfl
      backSquare _ := rfl
      domainCancel _ := rfl
      baseCancel _ := Subtype.ext (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)) }
    (BrownDiagramMatching.limitUniform (shape := shape) (f := lower f) (fun a => matchingLowerUniform f shape a (kan a)))

section RelativeBoundary

variable (cut : Nat)

private abbrev constrainedDirect :=
  (endpoint (relativeLimitTarget shape f cut) false).pullback (relativeLimitMap shape f cut)

private abbrev constrainedDiagram := relativeLimitTarget shape (lower f) cut

private def packConstrained : Map (constrainedDiagram f shape cut) (constrainedDirect f shape cut) where
  apply {d} point :=
    let whole := (packLimit f shape).apply point.val.1
    let boundary := point.val.2
    let projected := whole.val.2
    ⟨(whole.val.1, ⟨(projected, boundary),
      Subtype.ext (funext fun a => funext fun here => congrArg
        (fun values : (boundaryLimit shape (requests f) cut).At d => (values.val a here).val.2) point.property)⟩),
      Subtype.ext (Prod.ext whole.property (Subtype.ext (funext fun a => funext fun here => congrArg
        (fun values : (boundaryLimit shape (requests f) cut).At d => (values.val a here).val.1) point.property)))⟩
  natural _ _ := Subtype.ext (Prod.ext (Subtype.ext rfl) (Subtype.ext (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl))))

private def unpackConstrained : Map (constrainedDirect f shape cut) (constrainedDiagram f shape cut) where
  apply {d} point :=
    let whole : (globalDirect f shape).At d :=
      ⟨(point.val.1, point.val.2.val.1), congrArg (fun value => value.val.1) point.property⟩
    ⟨((unpackLimit f shape).apply whole, point.val.2.val.2),
      Subtype.ext (funext fun a => funext fun here => Subtype.ext (Prod.ext
        (congrArg (fun value => value.val.2.val a here) point.property)
        (congrArg (fun values => values.val a here) point.val.2.property)))⟩
  natural _ _ := Subtype.ext (Prod.ext (Subtype.ext (funext fun _ => Subtype.ext rfl)) (Subtype.ext rfl))

/-- The prescribed boundary in the relative limit is retained through
    the full lower-path lifting calculation. Interior matching maps
    supply all the Kan operations used in the calculation. -/
def relativeLimitLowerUniform (extra : Nat) (bounded : ∀ a, shape.rank a < cut+extra)
    (kan : ∀ a, cut ≤ shape.rank a → Kan Cofibrations.original (relativeMatching shape f a)) :
    UniformFillers (over := relativeLower (relativeLimitMap shape f cut)) Cofibrations.original :=
  UniformFillers.retract
    { intoDomain := Map.identityMap _
      backDomain := Map.identityMap _
      intoBase := unpackConstrained f shape cut
      backBase := packConstrained f shape cut
      intoSquare _ := rfl
      backSquare _ := rfl
      domainCancel _ := rfl
      baseCancel _ := Subtype.ext (Prod.ext (Subtype.ext rfl) (Subtype.ext (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)))) }
    (relativeLimitUniform shape (lower f) cut extra bounded (fun a hit => matchingLowerUniform f shape a (kan a hit)))

end RelativeBoundary

section Recover

variable {A B : Presheaf.{u}} {over : Map A B}
  (uniform : UniformFillers (over := relativeLower over) Cofibrations.original) {d : Nat} (box : Box over d)

private def problem : ((endpoint B false).pullback over).At d :=
  ⟨(box.cap, box.parameter), box.capAt.symm⟩

private def sides : Partial (paths A) box.extent :=
  ⟨box.side.value, box.side.natural, box.side.congruent⟩

private theorem sides_over : CubeLifting.OnCube (relativeLower over) (problem box) (sides box) :=
  fun sub active => Subtype.ext (Prod.ext (box.lower sub active) (box.sideAt sub active))

private def fill (allowed : Cofibrations.original.allows box.extent) :=
  uniform.lifts box.extent allowed (problem box) (sides box) (sides_over box)

private theorem fill_pull (allowed : Cofibrations.original.allows box.extent) {e : Nat} (sub : CubeSub d e) :
    A.restrict (fill uniform box allowed).value sub.lift =
      (fill uniform (box.pull sub) (Cofibrations.original.pull allowed sub)).value :=
  uniform.natural allowed (problem box) (sides box) (sides_over box) sub (sides_over (box.pull sub))

/-- A uniform whole-line lift over every specified lower value recovers
    a chosen Kan composition on the original map. -/
def kanOfLowerUniform : Kan Cofibrations.original over where
  compose box allowed := A.restrict (fill uniform box allowed).value (CubeSub.close true)
  atUpper box allowed :=
    (over.natural (fill uniform box allowed).value (CubeSub.close true)).symm.trans
      (congrArg (fun point => B.restrict point (CubeSub.close true))
        (congrArg (fun point => point.val.2) (fill uniform box allowed).over))
  natural box allowed sub :=
    ((endpoint A true).natural (fill uniform box allowed).value sub).trans
      (congrArg (endpoint A true).apply (fill_pull uniform box allowed sub))
  full box allowed active := by
    let value : A.At (_+1) := (fill uniform box allowed).value
    have selected : A.restrict value CubeSub.identity.lift = box.side.value CubeSub.identity active :=
      (fill uniform box allowed).agrees CubeSub.identity active
    have identity := (congrArg (A.restrict value) (cube_lift_identity _)).trans (A.identity value)
    exact congrArg (fun point => A.restrict point (CubeSub.close true)) (identity.symm.trans selected)

end Recover

/-- Reedy relative Kan operations induce an actual chosen relative
    composition on the limit. -/
def limitKan (kan : ∀ a, Kan Cofibrations.original (relativeMatching shape f a)) :
    Kan Cofibrations.original (limitMap shape f) :=
  kanOfLowerUniform (limitLowerUniform f shape kan)

/-- A boundary-relative Reedy fibration induces a Kan map from the
    limit to the prescribed profile and boundary carrier coordinates. -/
def relativeLimitKan (cut extra : Nat) (bounded : ∀ a, shape.rank a < cut+extra)
    (kan : ∀ a, cut ≤ shape.rank a → Kan Cofibrations.original (relativeMatching shape f a)) :
    Kan Cofibrations.original (relativeLimitMap shape f cut) :=
  kanOfLowerUniform (relativeLimitLowerUniform f shape cut extra bounded kan)

end
end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownRelativeLimitKan

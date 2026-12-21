import CubicalSignatureNativeSmallAttachmentCotensor

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentCotensor

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureAlgebraMapCubes (time)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow)
open SignatureNativeUniverseCotensors (cotensor asCube asCube_injective exterior clocks element element_over
  element_natural element_congruent element_constant constantFamily asCube_constant readFamily read_name nameFamily name_read nameFamily_asCube)

universe u

noncomputable section

section Families

variable {B : Context.{u}} (family : Fibrant.{u+1,u} B) {rank degree : Nat}

private abbrev generic :=
  readFamily family rank (FamilyMap.identityFamily (cotensor family rank).family.projection)

private def restrictionCube (sub : CubeSub rank degree) :
    SignatureNativeUniverseCotensors.Cube (cotensor family rank).family.projection family degree :=
  let reparameter := time (cotensor family rank).family.total sub
  ⟨reparameter.thenMap (generic (rank := rank) family).value,
    fun point => (generic (rank := rank) family).over (reparameter.apply point)⟩

/-- Read all coordinates through the given cubical substitution. -/
def restrictFamily (sub : CubeSub rank degree) : FamilyMap (cotensor family rank).family.projection
    (cotensor family degree).family.projection (Map.identityMap B) :=
  nameFamily family degree (restrictionCube family sub)

theorem restrict_constant (sub : CubeSub rank degree) :
    (constantFamily family rank).value.thenMap (restrictFamily family sub).value =
      (constantFamily family degree).value := by
  apply Map.equal_of_apply_eq
  intro d point
  apply asCube_injective family degree
  refine (nameFamily_asCube family degree (restrictionCube family sub)
    ((constantFamily family rank).value.apply point)).trans ?_
  rw [asCube_constant]
  change element family rank
    ((cotensor family rank).family.total.restrict ((constantFamily family rank).value.apply point) (exterior degree d))
    (sub.thenDo (clocks degree d)) = family.family.total.restrict point (exterior degree d)
  rw [(constantFamily family rank).value.natural]
  exact element_constant family rank _ _

theorem element_restrict (sub : CubeSub rank degree) {d : Nat} (point : (cotensor family rank).family.total.At d)
    (ticks : CubeSub degree d) :
    element family degree ((restrictFamily family sub).value.apply point) ticks =
      element family rank point (sub.thenDo ticks) :=
  congrArg (fun move => move.value.apply (point, Quot.mk _ ticks))
    (read_name family degree (restrictionCube family sub))

private theorem map_ext {E : Context.{u}} {over : Map E B}
    (first next : FamilyMap over (cotensor family degree).family.projection (Map.identityMap B))
    (reads : ∀ {d : Nat} (point : E.At d) (ticks : CubeSub degree d),
      element family degree (first.value.apply point) ticks = element family degree (next.value.apply point) ticks) :
    first.value = next.value := by
  have readsEqual : readFamily family degree first = readFamily family degree next := by
    apply FamilyMap.equal_of_value_eq
    intro d point
    rcases point with ⟨argument, ticks⟩
    induction ticks using Quot.ind with
    | mk ticks => exact reads argument ticks
  exact congrArg FamilyMap.value ((name_read family degree first).symm.trans
    ((congrArg (nameFamily family degree) readsEqual).trans (name_read family degree next)))

theorem restrictFamily_id : (restrictFamily family (CubeSub.identity : CubeSub rank rank)).value = Map.identityMap _ :=
  map_ext family (restrictFamily family CubeSub.identity) (FamilyMap.identityFamily _) (fun point ticks =>
    (element_restrict family CubeSub.identity point ticks).trans
      (congrArg (element family rank point) (cube_left_identity ticks)))

theorem restrictFamily_comp {last : Nat} (first : CubeSub rank degree) (next : CubeSub degree last) :
    (restrictFamily family first).value.thenMap (restrictFamily family next).value =
      (restrictFamily family (first.thenDo next)).value := by
  apply map_ext family ((restrictFamily family first).thenFamily (restrictFamily family next))
    (restrictFamily family (first.thenDo next))
  intro d point ticks
  change element family last ((restrictFamily family next).value.apply ((restrictFamily family first).value.apply point)) ticks = _
  rw [element_restrict, element_restrict, element_restrict]
  exact congrArg (element family rank point) (cube_compose first next ticks).symm

theorem restrictFamily_congruent {first next : CubeSub rank degree} (same : CubeEquivalent first next) :
    (restrictFamily family first).value = (restrictFamily family next).value := by
  apply map_ext family (restrictFamily family first) (restrictFamily family next)
  intro d point ticks
  rw [element_restrict, element_restrict]
  exact element_congruent family rank point (same.after ticks)

private abbrev cornerAt (vertex : CubeSub rank 0) (d : Nat) : CubeSub rank d :=
  vertex.thenDo Fin.elim0

/-- Evaluate every parameter at the specified signed vertex. -/
def evaluateFamily (vertex : CubeSub rank 0) : FamilyMap (cotensor family rank).family.projection
    family.family.projection (Map.identityMap B) where
  value := ⟨fun point => element family rank point (cornerAt vertex _), fun {d e} point sub => by
    refine (element_natural family rank point (cornerAt vertex d) sub).trans ?_
    exact congrArg (element family rank ((cotensor family rank).family.total.restrict point sub))
      ((cube_compose vertex Fin.elim0 sub).trans
        (congrArg vertex.thenDo (funext fun empty => Fin.elim0 empty)))⟩
  over point := element_over family rank point _

theorem evaluate_constant (vertex : CubeSub rank 0) :
    (constantFamily family rank).value.thenMap (evaluateFamily family vertex).value =
      Map.identityMap _ :=
  Map.equal_of_apply_eq fun point => element_constant family rank point _

end Families

variable {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths}
  (attached : Attachment arity) (X : Model attached) {rank degree : Nat}

/-- Restriction of the complete cube keeps the whole stationary fifth name. -/
def restrict (sub : CubeSub rank degree) : Arrow (model attached X rank) (model attached X degree) where
  display := ⟨P.models.id X.old, ⟨(restrictFamily X.family sub).value, fun point =>
    ((restrictFamily X.family sub).over point).trans
      (congrArg (fun map => map.apply ((model attached X rank).project.apply point)) (arity.change_id X.old).symm)⟩⟩
  reads := (Map.equal_of_apply_eq fun point =>
    congrArg (fun map => map.apply (X.name.value.apply point)) (restrict_constant X.family sub)).trans
      ((congrArg (fun map => map.thenMap (model attached X degree).name.value) (attached.map_id X.old)).symm)

theorem restrict_id : restrict attached X (CubeSub.identity : CubeSub rank rank) = Arrow.id (model attached X rank) :=
  Arrow.ext rfl (restrictFamily_id X.family)

theorem restrict_comp {last : Nat} (first : CubeSub rank degree) (next : CubeSub degree last) :
    (restrict attached X first).thenDo (restrict attached X next) = restrict attached X (first.thenDo next) :=
  Arrow.ext (P.models.id_then _) (restrictFamily_comp X.family first next)

theorem restrict_congruent {first next : CubeSub rank degree} (same : CubeEquivalent first next) :
    restrict attached X first = restrict attached X next :=
  Arrow.ext rfl (restrictFamily_congruent X.family same)

/-- Evaluate all clocks at one vertex without changing any named constructor. -/
def evaluate (vertex : CubeSub rank 0) : Arrow (model attached X rank) X where
  display := ⟨P.models.id X.old, ⟨(evaluateFamily X.family vertex).value, fun point =>
    ((evaluateFamily X.family vertex).over point).trans
      (congrArg (fun map => map.apply ((model attached X rank).project.apply point)) (arity.change_id X.old).symm)⟩⟩
  reads := (Map.equal_of_apply_eq fun point =>
    congrArg (fun map => map.apply (X.name.value.apply point)) (evaluate_constant X.family vertex)).trans
      ((congrArg (fun map => map.thenMap X.name.value) (attached.map_id X.old)).symm)

theorem constant_evaluate (vertex : CubeSub rank 0) :
    (constant attached X rank).thenDo (evaluate attached X vertex) = Arrow.id X :=
  Arrow.ext (P.models.id_then _) (evaluate_constant X.family vertex)

end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentCotensor

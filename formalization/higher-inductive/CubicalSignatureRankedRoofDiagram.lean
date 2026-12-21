import CubicalSignatureRankedRoofComparison
import CubicalSignatureMarkedRoofTargetChange
import CubicalSignatureNativeSmallAttachmentRankedRoofs
import CubicalSignatureNativeSmallAttachmentCotensorContraction
import CubicalSignatureGuardedHomotopyZigzags

namespace NatCubical.Glue.Sections.SignatureRankedRoofDiagram

open BoundSides (CubeSub)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle HypercoverSystem Pullback)
open RoofLocalization (Functor Transformation)
open GuardedHomotopyZigzags (SimplicialZigzag)
open RoofNerves
open SignatureRankedArrowCalculus (Cotensor Restriction)
open SignatureRankedArrowCalculus.Cotensor (constantCube constant_then)
open SignatureRankedRoofComparison
  (Roof Refinement category includeOrdinary replacement replacementRestriction evaluationRestriction restrictRanked restrictOrdinary)

universe u v

section Restriction

variable {C : SortCategory.{u,v}} {T U V : Cotensor C} (weak : ∀ {X Y}, C.Hom X Y → Prop)
  (σ : Restriction T U) (τ : Restriction U V) (ρ : Restriction T V) (X Y : C.Obj)

private theorem cube_comp {A B : C.Obj} (f : T.Cube A B)
    (agrees : ∀ X, ρ.component X = C.thenDo (σ.component X) (τ.component X)) :
    τ.cube (σ.cube f) = ρ.cube f :=
  (C.assoc f (σ.component B) (τ.component B)).trans (congrArg (C.thenDo f) (agrees B).symm)

private theorem same_ranked_object {f g : Roof V weak X Y} (apex : f.apex = g.apex)
    (left : HEq f.left g.left) (right : HEq f.right g.right) : f = g := by
  cases f
  cases g
  cases apex
  cases left
  cases right
  rfl

private theorem same_ranked_refinement {f f' g g' : Roof V weak X Y}
    (first : f = f') (last : g = g') {a : Refinement V weak f g} {b : Refinement V weak f' g'}
    (value : HEq a.value b.value) : HEq a b := by
  cases first
  cases last
  exact heq_of_eq (Refinement.ext (eq_of_heq value))

private theorem same_ordinary_object {f g : Cocycle weak X Y} (apex : f.apex = g.apex)
    (left : HEq f.left g.left) (right : HEq f.right g.right) : f = g := by
  cases f
  cases g
  cases apex
  cases left
  cases right
  rfl

private theorem same_ordinary_refinement {f f' g g' : Cocycle weak X Y}
    (first : f = f') (last : g = g') {a : Cocycle.Refinement weak f g} {b : Cocycle.Refinement weak f' g'}
    (value : HEq a.value b.value) : HEq a b := by
  cases first
  cases last
  exact heq_of_eq (Cocycle.Refinement.ext weak (eq_of_heq value))

theorem ranked_comp (agrees : ∀ X, ρ.component X = C.thenDo (σ.component X) (τ.component X)) :
    (restrictRanked weak σ X Y).comp (restrictRanked weak τ X Y) = restrictRanked weak ρ X Y := by
  have objects (r : Roof T weak X Y) : (restrictRanked weak τ X Y).obj ((restrictRanked weak σ X Y).obj r) =
      (restrictRanked weak ρ X Y).obj r :=
    same_ranked_object weak X Y rfl HEq.rfl (heq_of_eq (cube_comp σ τ ρ r.right agrees))
  apply Functor.ext_pointwise objects
  intro a b move
  exact same_ranked_refinement weak X Y (objects a) (objects b) (heq_of_eq (cube_comp σ τ ρ move.value agrees))

theorem ordinary_comp (agrees : ∀ X, ρ.component X = C.thenDo (σ.component X) (τ.component X)) :
    (restrictOrdinary weak σ X Y).comp (restrictOrdinary weak τ X Y) = restrictOrdinary weak ρ X Y := by
  have objects (r : Cocycle weak X (T.power.obj Y)) :
      (restrictOrdinary weak τ X Y).obj ((restrictOrdinary weak σ X Y).obj r) =
        (restrictOrdinary weak ρ X Y).obj r :=
    same_ordinary_object weak X _ rfl HEq.rfl (heq_of_eq (cube_comp σ τ ρ r.right agrees))
  apply Functor.ext_pointwise objects
  intro a b move
  exact same_ordinary_refinement weak X _ (objects a) (objects b) HEq.rfl

theorem ranked_id (σ : Restriction T T) (agrees : ∀ X, σ.component X = C.id (T.power.obj X)) :
    restrictRanked weak σ X Y = Nerve.identity (category T weak X Y) := by
  have objects (r : Roof T weak X Y) : (restrictRanked weak σ X Y).obj r = r :=
    same_ranked_object weak X Y rfl HEq.rfl
      (heq_of_eq ((congrArg (C.thenDo r.right) (agrees Y)).trans (C.then_id _)))
  apply Functor.ext_pointwise objects
  intro a b move
  exact same_ranked_refinement weak X Y (objects a) (objects b)
    (heq_of_eq ((congrArg (C.thenDo move.value) (agrees b.apex)).trans (C.then_id _)))

theorem ordinary_id (σ : Restriction T T) (agrees : ∀ X, σ.component X = C.id (T.power.obj X)) :
    restrictOrdinary weak σ X Y = Nerve.identity (Cocycle.category weak X (T.power.obj Y)) := by
  have objects (r : Cocycle weak X (T.power.obj Y)) : (restrictOrdinary weak σ X Y).obj r = r :=
    same_ordinary_object weak X _ rfl HEq.rfl
      (heq_of_eq ((congrArg (C.thenDo r.right) (agrees Y)).trans (C.then_id _)))
  apply Functor.ext_pointwise objects
  intro a b _
  exact same_ordinary_refinement weak X _ (objects a) (objects b) HEq.rfl

theorem restriction_ext (other : Restriction T U) (agrees : ∀ X, σ.component X = other.component X) : σ = other := by
  cases σ
  cases other
  cases funext agrees
  rfl

/-- The inclusion of ordinary refinements is strictly natural in the
    cube rank. All original apices and legs are retained. -/
theorem include_restrict :
    (includeOrdinary T weak X Y).comp (restrictRanked weak σ X Y) =
      (restrictOrdinary weak σ X Y).comp (includeOrdinary U weak X Y) := by
  refine Functor.ext_pointwise ?_ ?_
  · intro _
    rfl
  · intro _ _ arrow
    exact heq_of_eq (Refinement.ext (σ.cube_constant arrow.value))

end Restriction

section Replacement

variable {C : SortCategory.{u,v}} (weak : ∀ {X Y}, C.Hom X Y → Prop) (hyper : HypercoverSystem (D := C) weak)
  {T U V : Cotensor C} (keepsT : ∀ {X Y} (f : C.Hom X Y), weak f → weak (T.power.map f))
  (keepsU : ∀ {X Y} (f : C.Hom X Y), weak f → weak (U.power.map f))
  (keepsV : ∀ {X Y} (f : C.Hom X Y), weak f → weak (V.power.map f))
  (σ : Restriction T U) (τ : Restriction U V) (ρ : Restriction T V) (X Y : C.Obj)

private abbrev cone (r : Roof T weak X Y) :=
  (hyper.baseChange (T.constant X) (T.power.map r.left) (keepsT r.left r.cover)).val

private abbrev compare (r : Roof T weak X Y) :=
  ((replacementRestriction weak hyper keepsT σ keepsU X Y).component r).value

private theorem compare_left (r : Roof T weak X Y) :
    C.thenDo (compare weak hyper keepsT keepsU σ X Y r)
      (cone weak hyper keepsU X Y ((restrictRanked weak σ X Y).obj r)).left =
    (cone weak hyper keepsT X Y r).left :=
  ((replacementRestriction weak hyper keepsT σ keepsU X Y).component r).left

private theorem compare_right (r : Roof T weak X Y) :
    C.thenDo (compare weak hyper keepsT keepsU σ X Y r)
      (cone weak hyper keepsU X Y ((restrictRanked weak σ X Y).obj r)).right =
    σ.cube (cone weak hyper keepsT X Y r).right :=
  (constant_then U _ _).symm.trans (evaluationRestriction weak hyper keepsT σ keepsU r)

private theorem pullback_ext {A B D P : C.Obj} {a : C.Hom A D} {b : C.Hom B D}
    (pullback : Pullback a b) {f g : C.Hom P pullback.apex}
    (left : C.thenDo f pullback.left = C.thenDo g pullback.left)
    (right : C.thenDo f pullback.right = C.thenDo g pullback.right) : f = g := by
  have square := (C.assoc f pullback.left a).trans ((congrArg (C.thenDo f) pullback.square).trans (C.assoc f pullback.right b).symm)
  exact (pullback.unique _ _ square f rfl rfl).trans ((pullback.unique _ _ square g left.symm right.symm).symm)

/-- The identity comparison is the identity strict arrow on the original
    pullback apex. -/
theorem replacement_id (σ : Restriction T T) (agrees : ∀ X, σ.component X = C.id (T.power.obj X))
    (r : Roof T weak X Y) : compare weak hyper keepsT keepsT σ X Y r = C.id (cone weak hyper keepsT X Y r).apex := by
  apply pullback_ext (cone weak hyper keepsT X Y r)
  · exact (compare_left weak hyper keepsT keepsT σ X Y r).trans (C.id_then _).symm
  · exact (compare_right weak hyper keepsT keepsT σ X Y r).trans
      (((congrArg (C.thenDo (cone weak hyper keepsT X Y r).right) (agrees r.apex)).trans (C.then_id _)).trans (C.id_then _).symm)

/-- The strict maps of replacement apexes compose for successive cube
    substitutions, with the original left leg and whole evaluation fixed. -/
theorem replacement_comp (agrees : ∀ X, ρ.component X = C.thenDo (σ.component X) (τ.component X)) (r : Roof T weak X Y) :
    C.thenDo (compare weak hyper keepsT keepsU σ X Y r)
      (compare weak hyper keepsU keepsV τ X Y ((restrictRanked weak σ X Y).obj r)) =
    compare weak hyper keepsT keepsV ρ X Y r := by
  let first := compare weak hyper keepsT keepsU σ X Y r
  let moved := (restrictRanked weak σ X Y).obj r
  apply pullback_ext (cone weak hyper keepsV X Y ((restrictRanked weak ρ X Y).obj r))
  · exact ((C.assoc _ _ _).trans ((congrArg (C.thenDo first) (compare_left weak hyper keepsU keepsV τ X Y moved)).trans
      (compare_left weak hyper keepsT keepsU σ X Y r))).trans (compare_left weak hyper keepsT keepsV ρ X Y r).symm
  · exact ((C.assoc _ _ _).trans
      ((congrArg (C.thenDo first) (compare_right weak hyper keepsU keepsV τ X Y moved)).trans
        ((C.assoc _ _ _).symm.trans
          ((congrArg τ.cube (compare_right weak hyper keepsT keepsU σ X Y r)).trans
            (cube_comp σ τ ρ (cone weak hyper keepsT X Y r).right agrees))))).trans
      (compare_right weak hyper keepsT keepsV ρ X Y r).symm

private theorem comparison_congr {first next : Restriction T U} (same : first = next) (r : Roof T weak X Y) :
    HEq ((replacementRestriction weak hyper keepsT first keepsU X Y).component r)
      ((replacementRestriction weak hyper keepsT next keepsU X Y).component r) := by
  cases same
  rfl

end Replacement

/-- Categories and strict reindexing over all exterior cubical ranks. -/
structure CubicalDiagram where
  level : Nat → SortCategory.{u,v}
  restrict : ∀ {d e}, CubeSub d e → Functor (level d) (level e)
  identity : ∀ d, restrict (CubeSub.identity : CubeSub d d) = Nerve.identity (level d)
  compose : ∀ {d e f} (first : CubeSub d e) (next : CubeSub e f),
    (restrict first).comp (restrict next) = restrict (first.thenDo next)
  congruent : ∀ {d e} {first next : CubeSub d e}, CubeEquivalent first next → restrict first = restrict next

namespace CubicalDiagram

/-- Each nerve degree is a cubical presheaf of actual composable strings. -/
def nerve (diagram : CubicalDiagram.{u,v}) (length : Nat) : Presheaf.{max u v} where
  At rank := Nerve.Simplex (diagram.level rank) length
  restrict simplex sub := Nerve.map (diagram.restrict sub) simplex
  identity simplex := by
    rw [diagram.identity]
    rfl
  compose simplex first next := by
    rw [← diagram.compose first next]
    rfl
  congruent := by
    intro d e simplex first next same
    exact congrArg (fun functor => Nerve.map functor simplex) (diagram.congruent same)

/-- Ordinal restriction is a strict map in all cubical ranks. -/
def ordinal (diagram : CubicalDiagram.{u,v}) {a b : Nat} (shape : Nerve.OrdinalMap a b) :
    Map (diagram.nerve b) (diagram.nerve a) where
  apply simplex := Nerve.restrict simplex shape
  natural _ _ := rfl

theorem ordinal_identity (diagram : CubicalDiagram.{u,v}) (length : Nat) :
    diagram.ordinal (Nerve.OrdinalMap.identity length) = Map.identityMap (diagram.nerve length) := rfl

theorem ordinal_comp (diagram : CubicalDiagram.{u,v}) {a b c : Nat}
    (first : Nerve.OrdinalMap b c) (next : Nerve.OrdinalMap a b) :
    (diagram.ordinal first).thenMap (diagram.ordinal next) = diagram.ordinal (next.comp first) := rfl

def constant (D : SortCategory.{u,v}) : CubicalDiagram.{u,v} where
  level _ := D
  restrict _ := Nerve.identity D
  identity _ := rfl
  compose _ _ := rfl
  congruent _ := rfl

end CubicalDiagram

/-- A strict comparison of cubical diagrams induces a map in both
    simplicial and cubical directions. -/
structure DiagramMap (source : CubicalDiagram.{u,v}) (target : CubicalDiagram.{u,v}) where
  atRank : ∀ n, Functor (source.level n) (target.level n)
  natural : ∀ {d e} (sub : CubeSub d e),
    (atRank d).comp (target.restrict sub) = (source.restrict sub).comp (atRank e)

namespace DiagramMap

variable {source target : CubicalDiagram.{u,v}} (comparison : DiagramMap source target)

def nerveMap (length : Nat) : Map (source.nerve length) (target.nerve length) where
  apply simplex := Nerve.map (comparison.atRank _) simplex
  natural simplex sub := congrArg (fun functor => Nerve.map functor simplex) (comparison.natural sub)

theorem nerveMap_ordinal {a b : Nat} (shape : Nerve.OrdinalMap a b) :
    (comparison.nerveMap b).thenMap (target.ordinal shape) = (source.ordinal shape).thenMap (comparison.nerveMap a) := rfl

end DiagramMap

/-- A comparison by strict transformations when cube restriction is
    not strictly natural. All triangles here are actual refinement maps. -/
structure LaxDiagramMap (source target : CubicalDiagram.{u,v}) where
  atRank : ∀ n, Functor (source.level n) (target.level n)
  comparison : ∀ {d e} (sub : CubeSub d e),
    Transformation ((atRank d).comp (target.restrict sub)) ((source.restrict sub).comp (atRank e))
  identity : ∀ {d} (object : (source.level d).Obj),
    HEq ((comparison (CubeSub.identity : CubeSub d d)).component object) ((target.level d).id ((atRank d).obj object))
  compose : ∀ {d e f} (first : CubeSub d e) (next : CubeSub e f) (object : (source.level d).Obj),
    HEq ((comparison (first.thenDo next)).component object)
      ((target.level f).thenDo ((target.restrict next).map ((comparison first).component object))
        ((comparison next).component ((source.restrict first).obj object)))
  congruent : ∀ {d e} {first next : CubeSub d e}, CubeEquivalent first next → ∀ object : (source.level d).Obj,
    HEq ((comparison first).component object) ((comparison next).component object)

def LaxDiagramMap.nerveSquare {source target : CubicalDiagram.{u,v}} (compare : LaxDiagramMap source target)
    {d e : Nat} (sub : CubeSub d e) := Nerve.transformationHomotopy (compare.comparison sub)

/-- The actual cotensors at every cube rank and the component equations
    satisfied by their restrictions. -/
structure CotensorDiagram (C : SortCategory.{u,v}) where
  atRank : Nat → Cotensor C
  restrict : ∀ {d e}, CubeSub d e → Restriction (atRank d) (atRank e)
  identity : ∀ d X, (restrict (CubeSub.identity : CubeSub d d)).component X = C.id ((atRank d).power.obj X)
  compose : ∀ {d e f} (first : CubeSub d e) (next : CubeSub e f) X,
    (restrict (first.thenDo next)).component X = C.thenDo ((restrict first).component X) ((restrict next).component X)
  congruent : ∀ {d e} {first next : CubeSub d e}, CubeEquivalent first next →
    ∀ X, (restrict first).component X = (restrict next).component X

namespace CotensorDiagram

variable {C : SortCategory.{u,v}} (diagram : CotensorDiagram C)
  (weak : ∀ {X Y : C.Obj}, C.Hom X Y → Prop) (X Y : C.Obj)

def ranked : CubicalDiagram.{max u v,v} where
  level n := category (diagram.atRank n) weak X Y
  restrict sub := restrictRanked weak (diagram.restrict sub) X Y
  identity n := ranked_id weak X Y (diagram.restrict _) (diagram.identity n)
  compose one next := ranked_comp weak (diagram.restrict one) (diagram.restrict next) (diagram.restrict _) X Y (diagram.compose one next)
  congruent same := congrArg (fun sub => restrictRanked weak sub X Y) (restriction_ext (diagram.restrict _) _ (diagram.congruent same))

def ordinary : CubicalDiagram.{max u v,v} where
  level n := Cocycle.category weak X ((diagram.atRank n).power.obj Y)
  restrict sub := restrictOrdinary weak (diagram.restrict sub) X Y
  identity n := ordinary_id weak X Y (diagram.restrict _) (diagram.identity n)
  compose one next := ordinary_comp weak (diagram.restrict one) (diagram.restrict next) (diagram.restrict _) X Y (diagram.compose one next)
  congruent same := congrArg (fun sub => restrictOrdinary weak sub X Y) (restriction_ext (diagram.restrict _) _ (diagram.congruent same))

def inclusion : DiagramMap (diagram.ordinary weak X Y) (diagram.ranked weak X Y) where
  atRank n := includeOrdinary (diagram.atRank n) weak X Y
  natural sub := include_restrict weak (diagram.restrict sub) X Y

/-- Constant ordinary roofs embed strictly in the cubical diagram of
    roofs into the actual cotensors. -/
def constantOrdinary : DiagramMap (CubicalDiagram.constant (Cocycle.category weak X Y)) (diagram.ordinary weak X Y) where
  atRank n := SignatureMarkedRoofTargetChange.post weak X ((diagram.atRank n).constant Y)
  natural {d e} sub := by
    have objects (r : Cocycle weak X Y) :
        (restrictOrdinary weak (diagram.restrict sub) X Y).obj
          ((SignatureMarkedRoofTargetChange.post weak X ((diagram.atRank d).constant Y)).obj r) =
        (SignatureMarkedRoofTargetChange.post weak X ((diagram.atRank e).constant Y)).obj r :=
      same_ordinary_object weak X _ rfl HEq.rfl (heq_of_eq ((C.assoc _ _ _).trans
        (congrArg (C.thenDo r.right) ((diagram.restrict sub).constant Y))))
    apply Functor.ext_pointwise objects
    intro a b _
    exact same_ordinary_refinement weak X _ (objects a) (objects b) HEq.rfl

variable (hyper : HypercoverSystem (D := C) weak)
  (keeps : ∀ n {X Y : C.Obj} (f : C.Hom X Y), weak f → weak ((diagram.atRank n).power.map f))

/-- The original replacement functors and refinement transformations
    give a coherent comparison over the entire cubical diagram. -/
def replace : LaxDiagramMap (diagram.ranked weak X Y) (diagram.ordinary weak X Y) where
  atRank n := replacement (diagram.atRank n) weak hyper (keeps n) X Y
  comparison {d e} sub := replacementRestriction weak hyper (keeps d) (diagram.restrict sub) (keeps e) X Y
  identity {d} roof := by
    let σ := diagram.restrict (CubeSub.identity : CubeSub d d)
    let ordinary := replacement (diagram.atRank d) weak hyper (keeps d) X Y
    have left : (restrictOrdinary weak σ X Y).obj (ordinary.obj roof) = ordinary.obj roof :=
      congrArg (fun move => move.obj (ordinary.obj roof)) (ordinary_id weak X Y σ (diagram.identity d))
    have right : ordinary.obj ((restrictRanked weak σ X Y).obj roof) = ordinary.obj roof :=
      congrArg (fun move => ordinary.obj (move.obj roof)) (ranked_id weak X Y σ (diagram.identity d))
    exact same_ordinary_refinement weak X _ left right
      (heq_of_eq (replacement_id weak hyper (keeps d) X Y σ (diagram.identity d) roof))
  compose {d e f} first next roof := by
    let σ := diagram.restrict first
    let τ := diagram.restrict next
    let ρ := diagram.restrict (first.thenDo next)
    let ordinaryStart := replacement (diagram.atRank d) weak hyper (keeps d) X Y
    let ordinaryFinish := replacement (diagram.atRank f) weak hyper (keeps f) X Y
    have left : (restrictOrdinary weak ρ X Y).obj (ordinaryStart.obj roof) =
        (restrictOrdinary weak τ X Y).obj ((restrictOrdinary weak σ X Y).obj (ordinaryStart.obj roof)) :=
      congrArg (fun move => move.obj (ordinaryStart.obj roof))
        (ordinary_comp weak σ τ ρ X Y (diagram.compose first next)).symm
    have right : ordinaryFinish.obj ((restrictRanked weak ρ X Y).obj roof) =
        ordinaryFinish.obj ((restrictRanked weak τ X Y).obj ((restrictRanked weak σ X Y).obj roof)) :=
      congrArg (fun move => ordinaryFinish.obj (move.obj roof))
        (ranked_comp weak σ τ ρ X Y (diagram.compose first next)).symm
    exact same_ordinary_refinement weak X _ left right
      (heq_of_eq (replacement_comp weak hyper (keeps d) (keeps e) (keeps f) σ τ ρ X Y (diagram.compose first next) roof).symm)
  congruent {d e} {first next} same roof :=
    comparison_congr weak hyper (keeps d) (keeps e) X Y
      (restriction_ext (diagram.restrict first) (diagram.restrict next) (diagram.congruent same)) roof

end CotensorDiagram

section Postcomposition

open SignatureMarkedRoofTargetChange (post pull unit)

variable {C : SortCategory.{u,v}} (weak : ∀ {X Y : C.Obj}, C.Hom X Y → Prop) (X : C.Obj)

theorem post_id (Y : C.Obj) : post weak X (C.id Y) = Nerve.identity (Cocycle.category weak X Y) := by
  have objects (r : Cocycle weak X Y) : (post weak X (C.id Y)).obj r = r :=
    same_ordinary_object weak X Y rfl HEq.rfl (heq_of_eq (C.then_id r.right))
  apply Functor.ext_pointwise objects
  intro a b _
  exact same_ordinary_refinement weak X Y (objects a) (objects b) HEq.rfl

theorem post_comp {A B D : C.Obj} (first : C.Hom A B) (next : C.Hom B D) :
    (post weak X first).comp (post weak X next) = post weak X (C.thenDo first next) := by
  have objects (r : Cocycle weak X A) : (post weak X next).obj ((post weak X first).obj r) =
      (post weak X (C.thenDo first next)).obj r :=
    same_ordinary_object weak X D rfl HEq.rfl (heq_of_eq (C.assoc _ _ _))
  apply Functor.ext_pointwise objects
  intro a b _
  exact same_ordinary_refinement weak X D (objects a) (objects b) HEq.rfl

end Postcomposition

section NativeSmallAttachment

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Attachment category)
open SignatureNativeSmallAttachmentCotensor (cotensorAlgebra mapArrow_marked)
open SignatureNativeSmallAttachmentRankedRoofs (substitution)

variable {B : Context.{u}} {P : Prefix B} {arity : Shape P.paths} (attached : Attachment arity)

/-- The actual small-attachment cotensors carry all exterior cubical
    substitutions, with their original names and strict model maps. -/
def smallAttachment : CotensorDiagram (category attached) where
  atRank := cotensorAlgebra attached
  restrict := substitution attached
  identity _ X := SignatureNativeSmallAttachmentCotensor.restrict_id attached X
  compose first next X := (SignatureNativeSmallAttachmentCotensor.restrict_comp attached X first next).symm
  congruent same X := SignatureNativeSmallAttachmentCotensor.restrict_congruent attached X same

noncomputable def smallAttachmentReplacement (X Y : (category attached).Obj) :=
  (smallAttachment attached).replace (SignatureNativeSmallAttachmentModels.Marked attached) X Y
    (SignatureNativeSmallAttachmentHypercovers.hypercovers attached) (fun n {_ _} f marked => mapArrow_marked attached n f marked)

end NativeSmallAttachment

end NatCubical.Glue.Sections.SignatureRankedRoofDiagram

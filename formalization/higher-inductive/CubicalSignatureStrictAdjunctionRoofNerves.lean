import CubicalSignatureCertifiedRoofEndpointChange
import CubicalSignatureOperationalHypercovers
import CubicalSignatureGuardedDerivedInitiality
import CubicalSignatureNativeMixedPrefixes
import CubicalSignatureNativePrefixUniverseInitiality

namespace NatCubical.Glue.Sections.SignatureStrictAdjunctionRoofNerves

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CertifiedRoofEndpointChange (StrictAdjunction)
open GuardedDerivedInitiality (Initial)
open OperationalHypercovers (Cocycle HypercoverSystem)
open RoofLocalization (Functor Transformation)
open RoofNerves

universe u v w x

noncomputable section

variable {D : SortCategory.{u,v}} {E : SortCategory.{w,x}} {F : Functor D E} {G : Functor E D}
  (adj : StrictAdjunction F G)

def unitAt (X : D.Obj) : D.Hom X (G.obj (F.obj X)) := adj.raise (E.id (F.obj X))

theorem lower_unitAt (X : D.Obj) : adj.lower (unitAt adj X) = E.id (F.obj X) := adj.lower_raise _

theorem raise_map {X Y : D.Obj} (f : D.Hom X Y) : adj.raise (F.map f) = D.thenDo f (unitAt adj Y) := by
  apply adj.lower_injective
  rw [adj.lower_raise, adj.pre, lower_unitAt, E.then_id]

theorem raise_post {X : D.Obj} {A B : E.Obj} (f : E.Hom (F.obj X) A) (g : E.Hom A B) :
    adj.raise (E.thenDo f g) = D.thenDo (adj.raise f) (G.map g) := by
  apply adj.lower_injective
  rw [adj.lower_raise, adj.post, adj.lower_raise]

theorem unit_natural {X Y : D.Obj} (f : D.Hom X Y) :
    D.thenDo f (unitAt adj Y) = D.thenDo (unitAt adj X) (G.map (F.map f)) := by
  rw [← raise_map adj f]
  exact (congrArg adj.raise (E.id_then (F.map f))).symm.trans (raise_post adj (E.id (F.obj X)) (F.map f))

theorem unit_counit (A : E.Obj) :
    D.thenDo (unitAt adj (G.obj A)) (G.map (adj.counit A)) = D.id (G.obj A) := by
  exact (raise_post adj (E.id (F.obj (G.obj A))) (adj.counit A)).symm.trans
    ((congrArg adj.raise (E.id_then (adj.counit A))).trans (adj.raise_lower _))

def unitTransformation : Transformation (Nerve.identity D) (F.comp G) where
  component := unitAt adj
  natural := unit_natural adj

def counitTransformation : Transformation (G.comp F) (Nerve.identity E) where
  component := adj.counit
  natural := adj.counit_comp

section Marked

variable (W : ∀ {X Y : D.Obj}, D.Hom X Y → Prop) (V : ∀ {X Y : E.Obj}, E.Hom X Y → Prop)
  (covers : HypercoverSystem (D := D) W)
  (unitMarked : ∀ X, W (unitAt adj X))
  (reflects : ∀ {X Y : E.Obj} {f : E.Hom X Y}, W (G.map f) → V f)
  (cancel : ∀ {A B C : D.Obj} {f : D.Hom A B} {g : D.Hom B C}, W f → W (D.thenDo f g) → W g)

include covers unitMarked reflects cancel in
theorem left_preserves {X Y : D.Obj} {f : D.Hom X Y} (marked : W f) : V (F.map f) := by
  apply reflects
  apply cancel (unitMarked X)
  rw [← unit_natural adj f]
  exact covers.composition marked (unitMarked Y)

include covers unitMarked reflects cancel in
theorem counit_marked (A : E.Obj) : V (adj.counit A) := by
  apply reflects
  apply cancel (unitMarked (G.obj A))
  rw [unit_counit]
  exact covers.identities _

end Marked

section Roofs

variable (W : ∀ {X Y : D.Obj}, D.Hom X Y → Prop) (V : ∀ {X Y : E.Obj}, E.Hom X Y → Prop)
  (leftMarked : ∀ {X Y : D.Obj} {f : D.Hom X Y}, W f → V (F.map f))
  (rightMarked : ∀ {X Y : E.Obj} {f : E.Hom X Y}, V f → W (G.map f))
  (covers : HypercoverSystem (D := D) W) (X : D.Obj) (Y : E.Obj)

private abbrev Source := Cocycle.category W X (G.obj Y)
private abbrev Target := Cocycle.category V (F.obj X) Y

/-- Apply the left adjoint to the actual denominator and transpose the
    complete right leg by the strict hom comparison. -/
def leftRoofs : Functor (Source (G := G) W X Y) (Target (F := F) V X Y) where
  obj roof := ⟨F.obj roof.apex, F.map roof.left, adj.lower roof.right, leftMarked roof.cover⟩
  map {_ next} move := ⟨F.map move.value,
    (F.map_comp move.value next.left).symm.trans (congrArg F.map move.left),
    (adj.pre move.value next.right).symm.trans (congrArg adj.lower move.right)⟩
  map_id roof := Cocycle.Refinement.ext V (F.map_id roof.apex)
  map_comp first next := Cocycle.Refinement.ext V (F.map_comp first.value next.value)

private abbrev opening (roof : Cocycle V (F.obj X) Y) :=
  covers.baseChange (unitAt adj X) (G.map roof.left) (rightMarked roof.cover)

/-- Pull the image of the original marked leg back along the unit. -/
abbrev pulled (roof : Cocycle V (F.obj X) Y) := (opening adj W V rightMarked covers X Y roof).val

def rightRoof (roof : Cocycle V (F.obj X) Y) : Cocycle W X (G.obj Y) :=
  let square := opening adj W V rightMarked covers X Y roof
  ⟨square.val.apex, square.val.left, D.thenDo square.val.right (G.map roof.right), square.property⟩

section Refinements

variable {X Y} {a : Cocycle W X (G.obj Y)} {b : Cocycle V (F.obj X) Y}

private theorem raise_square (move : Cocycle.Refinement V ((leftRoofs adj W V leftMarked X Y).obj a) b) :
    D.thenDo a.left (unitAt adj X) = D.thenDo (adj.raise move.value) (G.map b.left) := by
  exact (raise_map adj a.left).symm.trans
    ((congrArg adj.raise move.left).symm.trans (raise_post adj move.value b.left))

private def raiseRefinement (move : Cocycle.Refinement V ((leftRoofs adj W V leftMarked X Y).obj a) b) :
    Cocycle.Refinement W a (rightRoof adj W V rightMarked covers X Y b) :=
  let square := pulled adj W V rightMarked covers X Y b
  let agrees := raise_square adj W V leftMarked move
  let lift := square.lift a.left (adj.raise move.value) agrees
  ⟨lift, square.lift_left _ _ agrees,
    (D.assoc _ _ _).symm.trans
      ((congrArg (fun f => D.thenDo f (G.map b.right)) (square.lift_right _ _ agrees)).trans
        ((raise_post adj move.value b.right).symm.trans
          ((congrArg adj.raise move.right).trans (adj.raise_lower a.right))))⟩

private def lowerRefinement (move : Cocycle.Refinement W a (rightRoof adj W V rightMarked covers X Y b)) :
    Cocycle.Refinement V ((leftRoofs adj W V leftMarked X Y).obj a) b := by
  let square := pulled adj W V rightMarked covers X Y b
  refine ⟨adj.lower (D.thenDo move.value square.right), ?_, ?_⟩
  · exact (adj.post (D.thenDo move.value square.right) b.left).symm.trans
      ((congrArg adj.lower (D.assoc _ _ _)).trans
        ((congrArg (fun f => adj.lower (D.thenDo move.value f)) square.square.symm).trans
          ((congrArg adj.lower (D.assoc _ _ _).symm).trans
            ((congrArg (fun f => adj.lower (D.thenDo f (unitAt adj X))) move.left).trans
              ((adj.pre a.left (unitAt adj X)).trans
                ((congrArg (E.thenDo (F.map a.left)) (lower_unitAt adj X)).trans (E.then_id _)))))))
  · exact (adj.post (D.thenDo move.value square.right) b.right).symm.trans
      ((congrArg adj.lower (D.assoc _ _ _)).trans (congrArg adj.lower move.right))

private theorem lower_raise (move : Cocycle.Refinement V ((leftRoofs adj W V leftMarked X Y).obj a) b) :
    lowerRefinement adj W V leftMarked rightMarked covers (raiseRefinement adj W V leftMarked rightMarked covers move) = move :=
  Cocycle.Refinement.ext V
    ((congrArg adj.lower ((pulled adj W V rightMarked covers X Y b).lift_right _ _ (raise_square adj W V leftMarked move))).trans
      (adj.lower_raise move.value))

private theorem raise_lower (move : Cocycle.Refinement W a (rightRoof adj W V rightMarked covers X Y b)) :
    raiseRefinement adj W V leftMarked rightMarked covers (lowerRefinement adj W V leftMarked rightMarked covers move) = move := by
  apply Cocycle.Refinement.ext W
  symm
  apply (pulled adj W V rightMarked covers X Y b).unique
  · exact move.left
  · exact (adj.raise_lower _).symm

private theorem lower_injective {p q : Cocycle.Refinement W a (rightRoof adj W V rightMarked covers X Y b)}
    (same : lowerRefinement adj W V leftMarked rightMarked covers p = lowerRefinement adj W V leftMarked rightMarked covers q) : p = q :=
  (raise_lower adj W V leftMarked rightMarked covers p).symm.trans
    ((congrArg (raiseRefinement adj W V leftMarked rightMarked covers) same).trans
      (raise_lower adj W V leftMarked rightMarked covers q))

end Refinements

private def counitRoof (roof : Cocycle V (F.obj X) Y) :
    Cocycle.Refinement V ((leftRoofs adj W V leftMarked X Y).obj (rightRoof adj W V rightMarked covers X Y roof)) roof :=
  lowerRefinement adj W V leftMarked rightMarked covers (Cocycle.Refinement.identity W _)

private def rightMap {a b : Cocycle V (F.obj X) Y} (move : Cocycle.Refinement V a b) :
    Cocycle.Refinement W (rightRoof adj W V rightMarked covers X Y a) (rightRoof adj W V rightMarked covers X Y b) :=
  raiseRefinement adj W V leftMarked rightMarked covers ((Target (F := F) V X Y).thenDo
    (counitRoof adj W V leftMarked rightMarked covers X Y a) move)

private theorem lower_rightMap {a b : Cocycle V (F.obj X) Y} (move : Cocycle.Refinement V a b) :
    lowerRefinement adj W V leftMarked rightMarked covers (rightMap adj W V leftMarked rightMarked covers X Y move) =
      (Target (F := F) V X Y).thenDo (counitRoof adj W V leftMarked rightMarked covers X Y a) move :=
  lower_raise adj W V leftMarked rightMarked covers _

private theorem lower_pre {a a' : Cocycle W X (G.obj Y)} {b : Cocycle V (F.obj X) Y}
    (first : Cocycle.Refinement W a a') (second : Cocycle.Refinement W a' (rightRoof adj W V rightMarked covers X Y b)) :
    lowerRefinement adj W V leftMarked rightMarked covers ((Source (G := G) W X Y).thenDo first second) =
      (Target (F := F) V X Y).thenDo ((leftRoofs adj W V leftMarked X Y).map first)
        (lowerRefinement adj W V leftMarked rightMarked covers second) :=
  Cocycle.Refinement.ext V ((congrArg adj.lower (D.assoc _ _ _)).trans (adj.pre _ _))

private theorem lower_as_counit {a : Cocycle W X (G.obj Y)} {b : Cocycle V (F.obj X) Y}
    (move : Cocycle.Refinement W a (rightRoof adj W V rightMarked covers X Y b)) :
    lowerRefinement adj W V leftMarked rightMarked covers move =
      (Target (F := F) V X Y).thenDo ((leftRoofs adj W V leftMarked X Y).map move)
        (counitRoof adj W V leftMarked rightMarked covers X Y b) :=
  (congrArg (lowerRefinement adj W V leftMarked rightMarked covers) ((Source (G := G) W X Y).then_id move).symm).trans
    (lower_pre adj W V leftMarked rightMarked covers X Y move (Cocycle.Refinement.identity W _))

private theorem lower_post {a : Cocycle W X (G.obj Y)} {b b' : Cocycle V (F.obj X) Y}
    (first : Cocycle.Refinement W a (rightRoof adj W V rightMarked covers X Y b)) (next : Cocycle.Refinement V b b') :
    lowerRefinement adj W V leftMarked rightMarked covers
      ((Source (G := G) W X Y).thenDo first (rightMap adj W V leftMarked rightMarked covers X Y next)) =
    (Target (F := F) V X Y).thenDo (lowerRefinement adj W V leftMarked rightMarked covers first) next :=
  (lower_pre adj W V leftMarked rightMarked covers X Y first (rightMap adj W V leftMarked rightMarked covers X Y next)).trans
    ((congrArg ((Target (F := F) V X Y).thenDo ((leftRoofs adj W V leftMarked X Y).map first))
      (lower_rightMap adj W V leftMarked rightMarked covers X Y next)).trans
      (((Target (F := F) V X Y).assoc _ _ _).symm.trans
        (congrArg (fun f => (Target (F := F) V X Y).thenDo f next)
          (lower_as_counit adj W V leftMarked rightMarked covers X Y first).symm)))

/-- The right adjoint on roofs acts on their actual refinements via the
    strict universal property of the original marked pullback. -/
def rightRoofs : Functor (Target (F := F) V X Y) (Source (G := G) W X Y) where
  obj := rightRoof adj W V rightMarked covers X Y
  map := rightMap adj W V leftMarked rightMarked covers X Y
  map_id roof := by
    apply lower_injective adj W V leftMarked rightMarked covers
    exact (lower_rightMap adj W V leftMarked rightMarked covers X Y ((Target (F := F) V X Y).id roof)).trans
      ((Target (F := F) V X Y).then_id _)
  map_comp first next := by
    apply lower_injective adj W V leftMarked rightMarked covers
    exact (lower_rightMap adj W V leftMarked rightMarked covers X Y ((Target (F := F) V X Y).thenDo first next)).trans
      (((Target (F := F) V X Y).assoc _ _ _).symm.trans
        ((congrArg (fun f => (Target (F := F) V X Y).thenDo f next)
          (lower_rightMap adj W V leftMarked rightMarked covers X Y first).symm).trans
          (lower_post adj W V leftMarked rightMarked covers X Y
            (rightMap adj W V leftMarked rightMarked covers X Y first) next).symm))

def roofAdjunction : StrictAdjunction (leftRoofs adj W V leftMarked X Y) (rightRoofs adj W V leftMarked rightMarked covers X Y) where
  raise := raiseRefinement adj W V leftMarked rightMarked covers
  lower := lowerRefinement adj W V leftMarked rightMarked covers
  lower_raise := lower_raise adj W V leftMarked rightMarked covers
  raise_lower := raise_lower adj W V leftMarked rightMarked covers
  pre := lower_pre adj W V leftMarked rightMarked covers X Y
  post := lower_post adj W V leftMarked rightMarked covers X Y

/-- The strict unit induces a simplicial homotopy in every degree and
    commutes with each ordinal restriction. -/
def roofUnitHomotopy := Nerve.transformationHomotopy
  (unitTransformation (roofAdjunction adj W V leftMarked rightMarked covers X Y))

/-- The strict counit gives the other simplicial homotopy on the actual
    roof nerve, with all refinements and their endpoint triangles. -/
def roofCounitHomotopy := Nerve.transformationHomotopy
  (counitTransformation (roofAdjunction adj W V leftMarked rightMarked covers X Y))

/-- A strict initial roof remains initial after transport. The actual
    unique refinement is obtained by lowering the old initial arrow. -/
def leftInitial {roof : Cocycle W X (G.obj Y)} (initial : Initial (D := Source (G := G) W X Y) roof) :
    Initial (D := Target (F := F) V X Y) ((leftRoofs adj W V leftMarked X Y).obj roof) where
  arrow target := lowerRefinement adj W V leftMarked rightMarked covers
    (initial.arrow (rightRoof adj W V rightMarked covers X Y target))
  unique target other :=
    (lower_raise adj W V leftMarked rightMarked covers other).symm.trans
      (congrArg (lowerRefinement adj W V leftMarked rightMarked covers)
        (initial.unique (rightRoof adj W V rightMarked covers X Y target)
          (raiseRefinement adj W V leftMarked rightMarked covers other)))

private def constantRoof (roof : Cocycle V (F.obj X) Y) : Functor (Target (F := F) V X Y) (Target (F := F) V X Y) where
  obj _ := roof
  map _ := (Target (F := F) V X Y).id roof
  map_id _ := rfl
  map_comp _ _ := ((Target (F := F) V X Y).id_then _).symm

/-- Contract the complete target roof nerve to the transported initial
    roof, with its chosen refinement in every target. -/
def leftContraction {roof : Cocycle W X (G.obj Y)} (initial : Initial (D := Source (G := G) W X Y) roof) :
    Transformation (constantRoof V X Y ((leftRoofs adj W V leftMarked X Y).obj roof))
      (Nerve.identity (Target (F := F) V X Y)) where
  component := (leftInitial adj W V leftMarked rightMarked covers X Y initial).arrow
  natural {_ b} _ :=
    ((leftInitial adj W V leftMarked rightMarked covers X Y initial).unique b _).trans
      ((leftInitial adj W V leftMarked rightMarked covers X Y initial).unique b _).symm

theorem leftContraction_fixed {roof : Cocycle W X (G.obj Y)} (initial : Initial (D := Source (G := G) W X Y) roof) :
    (leftContraction adj W V leftMarked rightMarked covers X Y initial).component ((leftRoofs adj W V leftMarked X Y).obj roof) =
      (Target (F := F) V X Y).id _ :=
  ((leftInitial adj W V leftMarked rightMarked covers X Y initial).unique _ _).symm

def leftNerveContraction {roof : Cocycle W X (G.obj Y)} (initial : Initial (D := Source (G := G) W X Y) roof) :=
  Nerve.transformationHomotopy (leftContraction adj W V leftMarked rightMarked covers X Y initial)

theorem leftNerveContraction_fixed {roof : Cocycle W X (G.obj Y)} (initial : Initial (D := Source (G := G) W X Y) roof)
    {d : Nat} (simplex : Nerve.Simplex (Target (F := F) V X Y) d) (time : Nerve.OrdinalMap d 1) :
    let constant := constantRoof V X Y ((leftRoofs adj W V leftMarked X Y).obj roof)
    (leftNerveContraction adj W V leftMarked rightMarked covers X Y initial).value (Nerve.map constant simplex) time =
      Nerve.map constant simplex := by
  dsimp only
  let constant := constantRoof V X Y ((leftRoofs adj W V leftMarked X Y).obj roof)
  exact Nerve.transformationHomotopy_fixed constant constant
    (leftContraction adj W V leftMarked rightMarked covers X Y initial) rfl rfl
    (fun _ => heq_of_eq (leftContraction_fixed adj W V leftMarked rightMarked covers X Y initial)) simplex time

end Roofs

section NativeUniverse

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixUniverseInitiality (adjunction free)
open SignatureNativePrefixUniverseModels (Model forget)

variable {B : Context.{u}} (old : Prefix B) (arity : Shape old.paths)

/-- The relative matching target of a map between free empty universes
    is empty, so extending a marked arrow is again marked. -/
theorem freeUniverseMarked {X Y : old.models.Obj} {f : old.models.Hom X Y} (marked : old.Marked f) :
    (old.adjoinUniverse arity).Marked ((free arity).map f) :=
  ⟨marked, ⟨{
    lifts := fun _ _ point _ _ => point.val.1.2.elim
    natural := fun _ point _ _ _ _ => point.val.1.2.elim }⟩⟩

variable (X : old.models.Obj) (Y : Model arity)

/-- Transport the actual roof categories across one strict free
    universe declaration of a mixed native prefix. -/
def universeRoofAdjunction :=
  roofAdjunction (adjunction arity) old.Marked (old.adjoinUniverse arity).Marked
    (freeUniverseMarked old arity) (fun marked => marked.1) old.hypercovers X Y

def universeRoofUnitHomotopy := Nerve.transformationHomotopy
  (unitTransformation (universeRoofAdjunction old arity X Y))

def universeRoofCounitHomotopy := Nerve.transformationHomotopy
  (counitTransformation (universeRoofAdjunction old arity X Y))

end NativeUniverse

end
end NatCubical.Glue.Sections.SignatureStrictAdjunctionRoofNerves

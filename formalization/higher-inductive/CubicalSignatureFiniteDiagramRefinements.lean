import CubicalSignatureFiniteFamilyPullback
import CubicalSignatureAdaptiveRoofRowImage

namespace NatCubical.Glue.Sections.SignatureFiniteDiagramRefinements

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (HypercoverSystem)
open RoofLocalization (Functor Inverse Transformation)
open SignatureFiniteFamilyPullback (Family Numbering alongNumbering)
open RoofNerves

universe u v w x

abbrev Outgoing (J : SortCategory.{w,x}) (i : J.Obj) := Σ j, J.Hom i j

abbrev FiniteOutgoing (J : SortCategory.{w,x}) := ∀ i, Numbering (Outgoing J i)

variable {D : SortCategory.{u,v}} {J : SortCategory.{w,x}} (W : ∀ {A B : D.Obj}, D.Hom A B → Prop)
  (system : HypercoverSystem (D := D) W) (number : FiniteOutgoing J)
  (diagram : Functor J D) (sources : J.Obj → D.Obj)
  (cover : ∀ i, D.Hom (sources i) (diagram.obj i)) (marked : ∀ i, W (cover i))

private def atNode (i : J.Obj) : Family W (diagram.obj i)
    (fun key : Outgoing J i => sources key.1) (fun key => diagram.obj key.1)
    (fun key => diagram.map key.2) (fun key => cover key.1) :=
  alongNumbering W system (number i) (diagram.obj i) _ _ _ _ fun key => marked key.1

abbrev apex (i : J.Obj) := (atNode W system number diagram sources cover marked i).apex
abbrev projection (i : J.Obj) := (atNode W system number diagram sources cover marked i).projection
abbrev projection_marked (i : J.Obj) := (atNode W system number diagram sources cover marked i).marked
abbrev branch {i j : J.Obj} (edge : J.Hom i j) :=
  (atNode W system number diagram sources cover marked i).branch ⟨j, edge⟩

theorem branch_square {i j : J.Obj} (edge : J.Hom i j) :
    D.thenDo (branch W system number diagram sources cover marked edge) (cover j) =
      D.thenDo (projection W system number diagram sources cover marked i) (diagram.map edge) :=
  (atNode W system number diagram sources cover marked i).square ⟨j, edge⟩

theorem branch_marked {i j : J.Obj} (edge : J.Hom i j) (edgeMark : W (diagram.map edge)) :
    W (branch W system number diagram sources cover marked edge) :=
  (atNode W system number diagram sources cover marked i).branch_marked ⟨j, edge⟩ edgeMark

section Action

local notation "A(" i ")" => atNode W system number diagram sources cover marked i
local notation "branchOf(" f ")" => branch W system number diagram sources cover marked f
local infixr:70 " ≫ " => D.thenDo

variable {i j : J.Obj} (edge : J.Hom i j)

private theorem branch_agrees (key : Outgoing J j) :
    branchOf(J.thenDo edge key.2) ≫ cover key.1 = (A(i).projection ≫ diagram.map edge) ≫ diagram.map key.2 := by
  rw [branch_square, diagram.map_comp, D.assoc]

/-- Precomposition reindexes all the chosen outgoing lifts, so this
    map exists for every original edge, including unmarked edges. -/
def action : D.Hom A(i).apex A(j).apex :=
  A(j).lift (A(i).projection ≫ diagram.map edge)
    (fun key => branchOf(J.thenDo edge key.2))
    (branch_agrees W system number diagram sources cover marked edge)

theorem action_projection :
    action W system number diagram sources cover marked edge ≫ A(j).projection =
      A(i).projection ≫ diagram.map edge :=
  A(j).lift_projection _ _ _

theorem action_branch {k : J.Obj} (next : J.Hom j k) :
    action W system number diagram sources cover marked edge ≫ branchOf(next) =
      branchOf(J.thenDo edge next) :=
  A(j).lift_branch _ _ _ ⟨k, next⟩

end Action

/-- Marked vertexwise covers of a finite diagram can be synchronized
    into a strict diagram and a pointwise marked natural transformation. -/
def refine : Functor J D where
  obj := apex W system number diagram sources cover marked
  map := action W system number diagram sources cover marked
  map_id i := by
    apply (atNode W system number diagram sources cover marked i).hom_ext
    · rw [action_projection, diagram.map_id, D.then_id, D.id_then]
    · rintro ⟨j, f⟩
      change D.thenDo (action W system number diagram sources cover marked (J.id i))
        (branch W system number diagram sources cover marked f) = D.thenDo (D.id _)
          (branch W system number diagram sources cover marked f)
      rw [action_branch, J.id_then, D.id_then]
  map_comp {i j k} first next := by
    apply (atNode W system number diagram sources cover marked k).hom_ext
    · rw [action_projection, D.assoc, action_projection, ← D.assoc, action_projection,
        D.assoc, diagram.map_comp]
    · rintro ⟨l, last⟩
      change D.thenDo (action W system number diagram sources cover marked (J.thenDo first next))
        (branch W system number diagram sources cover marked last) =
        D.thenDo (D.thenDo (action W system number diagram sources cover marked first)
          (action W system number diagram sources cover marked next))
          (branch W system number diagram sources cover marked last)
      rw [action_branch, D.assoc, action_branch, action_branch, J.assoc]

def comparison : Transformation (refine W system number diagram sources cover marked) diagram where
  component := projection W system number diagram sources cover marked
  natural := action_projection W system number diagram sources cover marked

/-- Recover the originally prescribed cover of a vertex by using its
    identity branch, with its original strict triangle. -/
abbrev atVertex (i : J.Obj) := branch W system number diagram sources cover marked (J.id i)

theorem atVertex_marked (i : J.Obj) : W (atVertex W system number diagram sources cover marked i) :=
  branch_marked W system number diagram sources cover marked (J.id i)
    ((diagram.map_id i).symm ▸ system.identities (diagram.obj i))

theorem atVertex_triangle (i : J.Obj) :
    D.thenDo (atVertex W system number diagram sources cover marked i) (cover i) =
      (comparison W system number diagram sources cover marked).component i := by
  change D.thenDo (branch W system number diagram sources cover marked (J.id i)) (cover i) =
    projection W system number diagram sources cover marked i
  rw [branch_square, diagram.map_id, D.then_id]

abbrev homotopy := Nerve.transformationHomotopy (comparison W system number diagram sources cover marked)

/-- The comparison at a vertex has an actual inverse when all covers
    reached by its outgoing arrows are invertible. -/
def inverseAt (i : J.Obj) (inverses : ∀ (key : Outgoing J i), Inverse (cover key.1)) :
    Inverse ((comparison W system number diagram sources cover marked).component i) :=
  SignatureFiniteFamilyPullback.projectionInverse W
    (atNode W system number diagram sources cover marked i) inverses

/- Every finite ordinal used for nerve simplices has a concrete enumeration
   of all outgoing arrows, including the degenerate identity arrows. -/
private theorem ordinal_ext {n : Nat} {i : Fin (n+1)}
    {a b : Outgoing (Nerve.ordinal n) i} (same : a.1 = b.1) : a = b := by
  rcases a with ⟨a, f⟩
  rcases b with ⟨b, g⟩
  cases same
  exact congrArg (Sigma.mk a) (Subsingleton.elim f g)

def ordinal (n : Nat) : FiniteOutgoing (Nerve.ordinal n) := fun i =>
  { size := n + 1 - i.val
    decode := fun j => ⟨⟨i.val + j.val, by have hi := i.isLt; have hj := j.isLt; omega⟩,
      ⟨Nat.le_add_right i.val j.val⟩⟩
    encode := fun j => ⟨j.1.val - i.val, by
      have hi := i.isLt
      have hj := j.1.isLt
      have lower : i.val ≤ j.1.val := j.2.down
      omega⟩
    decode_encode := fun j => by
      apply ordinal_ext
      apply Fin.ext
      have lower : i.val ≤ j.1.val := j.2.down
      change i.val + (j.1.val - i.val) = j.1.val
      omega
    encode_decode := fun j => by
      apply Fin.ext
      change i.val + j.val - i.val = j.val
      omega }

end NatCubical.Glue.Sections.SignatureFiniteDiagramRefinements

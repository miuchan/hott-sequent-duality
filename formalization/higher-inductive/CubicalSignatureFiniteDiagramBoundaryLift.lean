import CubicalSignatureFiniteDiagramRefinements

namespace NatCubical.Glue.Sections.SignatureFiniteDiagramBoundaryLift

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (HypercoverSystem)
open RoofLocalization (Functor Transformation)
open SignatureFiniteFamilyPullback (Family alongNumbering)
open SignatureFiniteDiagramRefinements (Outgoing FiniteOutgoing refine projection branch action_projection action_branch)

universe u v w x

variable {D : SortCategory.{u,v}} {J : SortCategory.{w,x}} (W : ∀ {A B : D.Obj}, D.Hom A B → Prop)
  (system : HypercoverSystem (D := D) W) (number : FiniteOutgoing J)
  (diagram : Functor J D) (sources : J.Obj → D.Obj)
  (cover : ∀ i, D.Hom (sources i) (diagram.obj i)) (marked : ∀ i, W (cover i))

private abbrev node (i : J.Obj) : Family W (diagram.obj i)
    (fun key : Outgoing J i => sources key.1) (fun key => diagram.obj key.1)
    (fun key => diagram.map key.2) (fun key => cover key.1) :=
  alongNumbering W system (number i) (diagram.obj i) _ _ _ _ fun key => marked key.1

private abbrev refined := refine W system number diagram sources cover marked

variable (boundary : Functor J D) (base : Transformation boundary diagram)
  (prescribed : ∀ i, D.Hom (boundary.obj i) (sources i))
  (exactAt : ∀ i, D.thenDo (prescribed i) (cover i) = base.component i)

private abbrev entry (i : J.Obj) (key : Outgoing J i) : D.Hom (boundary.obj i) (sources key.1) :=
  D.thenDo (boundary.map key.2) (prescribed key.1)

include exactAt in
private theorem entries_fit (i : J.Obj) (key : Outgoing J i) :
    D.thenDo (entry sources boundary prescribed i key) (cover key.1) = D.thenDo (base.component i) (diagram.map key.2) :=
  (D.assoc _ _ _).trans ((congrArg (D.thenDo (boundary.map key.2)) (exactAt key.1)).trans (base.natural key.2))

private def chosen (i : J.Obj) : D.Hom (boundary.obj i) ((refined W system number diagram sources cover marked).obj i) :=
  (node W system number diagram sources cover marked i).lift (base.component i) (entry sources boundary prescribed i)
    (entries_fit diagram sources cover boundary base prescribed exactAt i)

theorem chosen_projection (i : J.Obj) :
    D.thenDo (chosen W system number diagram sources cover marked boundary base prescribed exactAt i)
      (projection W system number diagram sources cover marked i) = base.component i :=
  (node W system number diagram sources cover marked i).lift_projection _ _ _

theorem chosen_branch {i j : J.Obj} (f : J.Hom i j) :
    D.thenDo (chosen W system number diagram sources cover marked boundary base prescribed exactAt i)
      (branch W system number diagram sources cover marked f) = D.thenDo (boundary.map f) (prescribed j) :=
  (node W system number diagram sources cover marked i).lift_branch _ _ _ ⟨j, f⟩

/-- Prescribed exact vertex lifts of a strict boundary diagram extend
    together to the coherent marked cover, using the same outgoing data. -/
def lift : Transformation boundary (refined W system number diagram sources cover marked) where
  component := chosen W system number diagram sources cover marked boundary base prescribed exactAt
  natural {i j} f := by
    let gi := chosen W system number diagram sources cover marked boundary base prescribed exactAt i
    let gj := chosen W system number diagram sources cover marked boundary base prescribed exactAt j
    let R := refined W system number diagram sources cover marked
    apply (node W system number diagram sources cover marked j).hom_ext
    · let project := projection W system number diagram sources cover marked j
      have before : D.thenDo (D.thenDo (boundary.map f) gj) project = D.thenDo (base.component i) (diagram.map f) :=
        (D.assoc _ _ _).trans
          ((congrArg (D.thenDo (boundary.map f)) (chosen_projection W system number diagram sources cover marked boundary base prescribed exactAt j)).trans
            (base.natural f))
      have after : D.thenDo (D.thenDo gi (R.map f)) project = D.thenDo (base.component i) (diagram.map f) :=
        (D.assoc _ _ _).trans
          ((congrArg (D.thenDo gi) (action_projection W system number diagram sources cover marked f)).trans
            ((D.assoc _ _ _).symm.trans
              (congrArg (fun map => D.thenDo map (diagram.map f))
                (chosen_projection W system number diagram sources cover marked boundary base prescribed exactAt i))))
      exact before.trans after.symm
    · rintro ⟨k, step⟩
      let lift := branch W system number diagram sources cover marked step
      have before : D.thenDo (D.thenDo (boundary.map f) gj) lift = D.thenDo (boundary.map (J.thenDo f step)) (prescribed k) :=
        (D.assoc _ _ _).trans
          ((congrArg (D.thenDo (boundary.map f)) (chosen_branch W system number diagram sources cover marked boundary base prescribed exactAt step)).trans
            ((D.assoc _ _ _).symm.trans (congrArg (fun map => D.thenDo map (prescribed k)) (boundary.map_comp f step).symm)))
      have after : D.thenDo (D.thenDo gi (R.map f)) lift = D.thenDo (boundary.map (J.thenDo f step)) (prescribed k) :=
        (D.assoc _ _ _).trans
          ((congrArg (D.thenDo gi) (action_branch W system number diagram sources cover marked f step)).trans
            (chosen_branch W system number diagram sources cover marked boundary base prescribed exactAt (J.thenDo f step)))
      exact before.trans after.symm

/-- The lift returns exactly the prescribed original comparison at each
    vertex, by reading the identity branch. -/
theorem reads (i : J.Obj) :
    D.thenDo ((lift W system number diagram sources cover marked boundary base prescribed exactAt).component i)
      (branch W system number diagram sources cover marked (J.id i)) = prescribed i :=
  (chosen_branch W system number diagram sources cover marked boundary base prescribed exactAt (J.id i)).trans
    ((congrArg (fun map => D.thenDo map (prescribed i)) (boundary.map_id i)).trans (D.id_then _))

/-- The base and the exact prescribed vertex reads determine the coherent
    strict comparison, including all outgoing arrows. -/
theorem unique (other : Transformation boundary (refined W system number diagram sources cover marked))
    (over : ∀ i, D.thenDo (other.component i) (projection W system number diagram sources cover marked i) = base.component i)
    (vertexReads : ∀ i, D.thenDo (other.component i) (branch W system number diagram sources cover marked (J.id i)) = prescribed i)
    (i : J.Obj) : other.component i = (lift W system number diagram sources cover marked boundary base prescribed exactAt).component i := by
  apply (node W system number diagram sources cover marked i).hom_ext
  · exact (over i).trans (chosen_projection W system number diagram sources cover marked boundary base prescribed exactAt i).symm
  · rintro ⟨j, f⟩
    have reindex : D.thenDo ((refined W system number diagram sources cover marked).map f)
        (branch W system number diagram sources cover marked (J.id j)) = branch W system number diagram sources cover marked f := by
      change D.thenDo (SignatureFiniteDiagramRefinements.action W system number diagram sources cover marked f)
        (branch W system number diagram sources cover marked (J.id j)) = branch W system number diagram sources cover marked f
      rw [action_branch, J.then_id]
    exact (congrArg (D.thenDo (other.component i)) reindex.symm).trans
      ((D.assoc _ _ _).symm.trans
        ((congrArg (fun map => D.thenDo map (branch W system number diagram sources cover marked (J.id j))) (other.natural f).symm).trans
          ((D.assoc _ _ _).trans ((congrArg (D.thenDo (boundary.map f)) (vertexReads j)).trans
            (chosen_branch W system number diagram sources cover marked boundary base prescribed exactAt f).symm))))

end NatCubical.Glue.Sections.SignatureFiniteDiagramBoundaryLift

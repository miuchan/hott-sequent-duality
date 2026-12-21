import SyntacticCwFHoTTTelescopeEndpoints

namespace SyntacticCwF.HoTTComprehension.PathSourceDisplay

open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Pullback)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)

variable {R X Y : TelescopeContext}

/-- A written map is a finite display up to an explicit strict inverse
    over its actual codomain. -/
structure Presentation (arrow : Hom Y X) where
  ordered : TelescopeContext
  telescope : Telescope comprehension X ordered
  order : Hom Y ordered
  inverse : Inverse (E := contexts) order
  over : thenDo order telescope.projection = arrow

def identityDisplay (X : TelescopeContext) : Presentation (identity X) :=
  ⟨X, .empty, identity X, ⟨identity X, rfl, rfl⟩, rfl⟩

namespace Presentation

variable {arrow : Hom Y X} (displayed : Presentation arrow)

private theorem backward_over : thenDo displayed.inverse.inv arrow = displayed.telescope.projection :=
  (congrArg (thenDo displayed.inverse.inv) displayed.over).symm.trans
    ((contexts.assoc _ _ _).symm.trans
      ((congrArg (fun f => thenDo f displayed.telescope.projection) displayed.inverse.inv_forward).trans
        (contexts.id_then _)))

private theorem pullback_ext {A B C : TelescopeContext} {f : Hom A C} {g : Hom B C}
    (P : Pullback (D := contexts) f g) {Z : TelescopeContext} {a b : Hom Z P.apex}
    (left : thenDo a P.left = thenDo b P.left)
    (right : thenDo a P.right = thenDo b P.right) : a = b := by
  let first := thenDo b P.left
  let second := thenDo b P.right
  have agrees : thenDo first f = thenDo second g :=
    (contexts.assoc _ _ _).trans ((congrArg (thenDo b) P.square).trans (contexts.assoc _ _ _).symm)
  exact (P.unique first second agrees a left right).trans (P.unique first second agrees b rfl rfl).symm

/-- Pulling back a displayed arrow along an actual display projection
    gives a finite telescope over the new extended context. The proof
    reads and preserves both original pullback coordinates. -/
def pullAcrossExtension (A : TypeAt X) :
    Presentation (comprehension.projectionPullback A arrow).right := by
  let original := comprehension.projectionPullback A arrow
  let reindexed := displayed.telescope.reindex (project A)
  let selected := reindexed.pullback
  have intoSquare :
      thenDo original.right (project A) =
        thenDo (thenDo original.left displayed.order) displayed.telescope.projection :=
    original.square.symm.trans
      ((congrArg (thenDo original.left) displayed.over).symm.trans (contexts.assoc _ _ _).symm)
  let into := selected.lift original.right (thenDo original.left displayed.order) intoSquare
  have outSquare :
      thenDo (thenDo selected.right displayed.inverse.inv) arrow = thenDo selected.left (project A) :=
    (contexts.assoc _ _ _).trans ((congrArg (thenDo selected.right) displayed.backward_over).trans selected.square.symm)
  let out := original.lift (thenDo selected.right displayed.inverse.inv) selected.left outSquare
  have into_left : thenDo into selected.left = original.right := selected.lift_left _ _ _
  have into_right : thenDo into selected.right = thenDo original.left displayed.order := selected.lift_right _ _ _
  have out_left : thenDo out original.left = thenDo selected.right displayed.inverse.inv := original.lift_left _ _ _
  have out_right : thenDo out original.right = selected.left := original.lift_right _ _ _
  have into_then_out : thenDo into out = identity original.apex := by
    apply pullback_ext original
    · exact (contexts.assoc _ _ _).trans ((congrArg (thenDo into) out_left).trans
        ((contexts.assoc _ _ _).symm.trans ((congrArg (fun map => thenDo map displayed.inverse.inv) into_right).trans
          ((contexts.assoc _ _ _).trans ((congrArg (thenDo original.left) displayed.inverse.forward_inv).trans
            ((contexts.then_id _).trans (contexts.id_then _).symm))))))
    · exact (contexts.assoc _ _ _).trans ((congrArg (thenDo into) out_right).trans
        (into_left.trans (contexts.id_then _).symm))
  have out_then_into : thenDo out into = identity selected.apex := by
    apply pullback_ext selected
    · exact (contexts.assoc _ _ _).trans ((congrArg (thenDo out) into_left).trans
        (out_right.trans (contexts.id_then _).symm))
    · exact (contexts.assoc _ _ _).trans ((congrArg (thenDo out) into_right).trans
        ((contexts.assoc _ _ _).symm.trans ((congrArg (fun map => thenDo map displayed.order) out_left).trans
          ((contexts.assoc _ _ _).trans ((congrArg (thenDo selected.right) displayed.inverse.inv_forward).trans
            ((contexts.then_id _).trans (contexts.id_then _).symm))))))
  exact ⟨selected.apex, reindexed.telescope, into, ⟨out, into_then_out, out_then_into⟩,
    (congrArg (thenDo into) reindexed.projection_eq).trans into_left⟩

/-- A further written declaration moves along the inverse comparison.
    The new comparison and its inverse preserve both its original
    variable and the older projection. -/
def add (B : TypeAt Y) : Presentation (thenDo (project B) arrow) := by
  let pulled := comprehension.projectionPullback B displayed.inverse.inv
  have commutes :
      thenDo (thenDo (project B) displayed.order) displayed.inverse.inv =
        thenDo (identity (extend B)) (project B) :=
    (contexts.assoc _ _ _).trans ((congrArg (thenDo (project B)) displayed.inverse.forward_inv).trans
      ((contexts.then_id _).trans (contexts.id_then _).symm))
  let into := pulled.lift (thenDo (project B) displayed.order) (identity (extend B)) commutes
  have left : thenDo into pulled.left = thenDo (project B) displayed.order := pulled.lift_left _ _ _
  have right : thenDo into pulled.right = identity (extend B) := pulled.lift_right _ _ _
  have back : thenDo pulled.right into = identity pulled.apex := by
    apply pullback_ext pulled
    · exact (contexts.assoc _ _ _).trans ((congrArg (thenDo pulled.right) left).trans
        ((contexts.assoc _ _ _).symm.trans ((congrArg (fun map => thenDo map displayed.order) pulled.square.symm).trans
          ((contexts.assoc _ _ _).trans ((congrArg (thenDo pulled.left) displayed.inverse.inv_forward).trans
            ((contexts.then_id _).trans (contexts.id_then _).symm))))))
    · exact (contexts.assoc _ _ _).trans ((congrArg (thenDo pulled.right) right).trans
        ((contexts.then_id _).trans (contexts.id_then _).symm))
  exact ⟨pulled.apex, .snoc displayed.telescope (pullType B displayed.inverse.inv), into,
    ⟨pulled.right, right, back⟩,
    (contexts.assoc _ _ _).symm.trans ((congrArg (fun f => thenDo f displayed.telescope.projection) left).trans
      ((contexts.assoc _ _ _).trans (congrArg (thenDo (project B)) displayed.over)))⟩

end Presentation

private theorem term_heq {G : TelescopeContext} {A B : TypeAt G} (same : A = B) {p : TermAt A} {q : TermAt B}
    (reads : p.val = q.val) : HEq p q := by
  cases same
  exact heq_of_eq (Subtype.ext reads)

variable (P : ContextPath contexts X) (A : TypeAt X) (elimination : PathElimination P)

private abbrev transport := PathExtension.transportFromElimination P A elimination

private theorem source_factor :
    (PathExtension.extendPath P A elimination).source =
      thenDo (project (PathExtension.proofType P A (transport P A elimination)))
        (thenDo (project (PathExtension.RightDomain P A)) (comprehension.lift A P.source)) := by
  apply congrArg (thenDo (project (PathExtension.proofType P A (transport P A elimination))))
  let one := project (PathExtension.RightDomain P A)
  apply comprehension.extension_ext A
  · exact (pair_project A _ _).trans ((contexts.assoc _ _ _).trans
      ((congrArg (thenDo one) (comprehension.lift_project A P.source)).trans
        (contexts.assoc one (project (PathExtension.LeftDomain P A)) P.source).symm)).symm
  · have first := comprehension.pair_member A (PathExtension.leftBase P A) (PathExtension.lowerMember P A)
    have next := comprehension.lift_member A P.source one
    have same : pullType A (PathExtension.leftBase P A) =
        pullType (PathExtension.LeftDomain P A) (PathExtension.oldPath P A) :=
      (pullType_comp A P.source (PathExtension.oldPath P A)).symm
    exact first.trans ((term_heq same rfl).trans next.symm)

/-- Extending the path by one dependent field retains a source display
    up to a strict chart. The two additional declarations are moved
    through the actual pullback comparison over the original source. -/
def extendSource (earlier : Presentation P.source) : Presentation (PathExtension.extendPath P A elimination).source :=
  (source_factor P A elimination).symm ▸
    ((earlier.pullAcrossExtension A).add (PathExtension.RightDomain P A)).add
      (PathExtension.proofType P A (transport P A elimination))

variable (base : TelescopeContext)

/-- For any actual telescope, the source of its recursively constructed
    path is a finite display up to a strict equivalence over the source. -/
def telescopeSource : ∀ {X : TelescopeContext} (tower : Telescope comprehension base X),
    Presentation (telescopeInduction base tower).path.source
  | _, .empty => identityDisplay base
  | _, .snoc previous A =>
    let p := telescopeInduction base previous
    extendSource p.path A p.eliminate (telescopeSource previous)

def contextSource (X : TelescopeContext) : Presentation (contextInduction X).path.source :=
  telescopeSource emptyContext (declarations X.written X.formed)

end SyntacticCwF.HoTTComprehension.PathSourceDisplay

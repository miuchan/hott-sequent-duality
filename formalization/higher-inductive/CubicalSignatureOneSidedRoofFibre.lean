import CubicalSignatureMarkedRowFibreReduction

namespace NatCubical.Glue.Sections.SignatureOneSidedRoofFibre

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open RoofNerves
open SignatureMarkedRowCartesianLifts (Lift baseArrow baseArrow_comp)
open SignatureMarkedRowFibreReduction (fibre Object)

universe u

variable {C B : SortCategory.{u,u}} (p : Functor C B)
  {A D : B.Obj} {X Y : C.Obj} (readX : p.obj X = D)
  (left : B.Hom A D) (right : B.Hom A (p.obj Y))

/-- A strict roof over two specified earlier legs. When the earlier
    left arrow is marked, these are base-saturated roofs over it. -/
structure Roof where
  apex : Object p A
  incoming : C.Hom apex.val X
  outgoing : C.Hom apex.val Y
  incoming_reads : baseArrow p apex.property readX incoming = left
  outgoing_reads : baseArrow p apex.property rfl outgoing = right

structure Move (first next : Roof p readX left right) where
  value : (fibre p A).Hom first.apex next.apex
  left_reads : C.thenDo value.val next.incoming = first.incoming
  right_reads : C.thenDo value.val next.outgoing = first.outgoing

theorem Move.ext {first next : Roof p readX left right} {f g : Move p readX left right first next}
    (same : f.value = g.value) : f = g := by
  cases f
  cases g
  cases same
  rfl

def category : SortCategory.{u,u} where
  Obj := Roof p readX left right
  Hom := Move p readX left right
  id X := ⟨(fibre p A).id X.apex, C.id_then _, C.id_then _⟩
  thenDo f g := ⟨(fibre p A).thenDo f.value g.value,
    (C.assoc _ _ _).trans ((congrArg (C.thenDo f.value.val) g.left_reads).trans f.left_reads),
    (C.assoc _ _ _).trans ((congrArg (C.thenDo f.value.val) g.right_reads).trans f.right_reads)⟩
  id_then f := Move.ext p readX left right (Subtype.ext (C.id_then f.value.val))
  then_id f := Move.ext p readX left right (Subtype.ext (C.then_id f.value.val))
  assoc f g h := Move.ext p readX left right (Subtype.ext (C.assoc f.value.val g.value.val h.value.val))

theorem Roof.ext {r s : Roof p readX left right}
    (apex : r.apex = s.apex) (incoming : HEq r.incoming s.incoming) (outgoing : HEq r.outgoing s.outgoing) :
    r = s := by
  cases r
  cases s
  cases apex
  cases incoming
  cases outgoing
  rfl

theorem Move.heq {r s r' s' : Roof p readX left right} (lower : r = r') (upper : s = s')
    {a : Move p readX left right r s} {b : Move p readX left right r' s'}
    (same : HEq a.value b.value) : HEq a b := by
  cases lower
  cases upper
  exact heq_of_eq (Move.ext p readX left right (eq_of_heq same))

variable (chosen : Lift p X readX left)

abbrev fixed := category p chosen.read (B.id A) right

private abbrev fit (r : Roof p readX left right) :=
  r.incoming_reads.trans (B.id_then left).symm

def factorAt (r : Roof p readX left right) : C.Hom r.apex.val chosen.source :=
  chosen.factor r.apex.property (B.id A) r.incoming (fit p readX left right r)

theorem factor_base (r : Roof p readX left right) :
    baseArrow p r.apex.property chosen.read (factorAt p readX left right chosen r) = B.id A :=
  chosen.factor_base _ _ _ _

theorem factor_projects (r : Roof p readX left right) :
    C.thenDo (factorAt p readX left right chosen r) chosen.project = r.incoming :=
  chosen.factor_project _ _ _ _

/-- Factor only the left leg. The original right object and entire
    right arrow are unchanged, even if the right earlier arrow has
    no Cartesian lift. -/
def factor : Functor (category p readX left right) (fixed p readX left right chosen) where
  obj r := ⟨r.apex, factorAt p readX left right chosen r, r.outgoing,
    factor_base p readX left right chosen r, r.outgoing_reads⟩
  map {r s} m := ⟨m.value, chosen.factor_unique r.apex.property (B.id A) r.incoming
      (fit p readX left right r) _
      ((baseArrow_comp p r.apex.property s.apex.property chosen.read _ _).trans
        (by rw [m.value.property, factor_base p readX left right chosen s, B.id_then]))
      ((C.assoc _ _ _).trans
        ((congrArg (C.thenDo m.value.val) (factor_projects p readX left right chosen s)).trans m.left_reads)),
    m.right_reads⟩
  map_id _ := Move.ext p chosen.read _ right rfl
  map_comp _ _ := Move.ext p chosen.read _ right rfl

/-- Compose the factored left leg with the chosen earlier projection,
    keeping the entire right leg unchanged. -/
def forget : Functor (fixed p readX left right chosen) (category p readX left right) where
  obj r := ⟨r.apex, C.thenDo r.incoming chosen.project, r.outgoing,
    (baseArrow_comp p r.apex.property chosen.read readX _ _).trans
      (by rw [r.incoming_reads, chosen.projects, B.id_then]),
    r.outgoing_reads⟩
  map m := ⟨m.value, (C.assoc _ _ _).symm.trans (congrArg (fun h => C.thenDo h chosen.project) m.left_reads),
    m.right_reads⟩
  map_id _ := Move.ext p readX left right rfl
  map_comp _ _ := Move.ext p readX left right rfl

theorem factor_forget :
    (factor p readX left right chosen).comp (forget p readX left right chosen) = Nerve.identity _ := by
  have same (r : Roof p readX left right) :
      ((factor p readX left right chosen).comp (forget p readX left right chosen)).obj r = r :=
    Roof.ext p readX left right rfl (heq_of_eq (factor_projects p readX left right chosen r)) HEq.rfl
  exact Functor.ext_pointwise same fun {_ _} _ => Move.heq p readX left right (same _) (same _) HEq.rfl

theorem forget_factor :
    (forget p readX left right chosen).comp (factor p readX left right chosen) = Nerve.identity _ := by
  have same (r : Roof p chosen.read (B.id A) right) :
      ((forget p readX left right chosen).comp (factor p readX left right chosen)).obj r = r := by
    let s := (forget p readX left right chosen).obj r
    exact Roof.ext p chosen.read (B.id A) right rfl
      (heq_of_eq ((chosen.factor_unique s.apex.property (B.id A) s.incoming
        (fit p readX left right s) r.incoming r.incoming_reads rfl).symm)) HEq.rfl
  exact Functor.ext_pointwise same fun {_ _} _ => Move.heq p chosen.read (B.id A) right (same _) (same _) HEq.rfl

end NatCubical.Glue.Sections.SignatureOneSidedRoofFibre

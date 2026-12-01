import CubicalRussellIsoPathSquare

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub)

universe u

namespace FibrantIso

variable {context : Presheaf.{0}} {A B X Y : Fibrant.{0,u} context}

theorem relabel_forward_heq (atA : A = X) (atB : B = Y) (iso : FibrantIso A B)
    {d : Nat} {first : A.family.total.At d} {next : X.family.total.At d} (same : HEq first next) :
    HEq (iso.forward.value.apply first) ((relabel atA atB iso).forward.value.apply next) := by
  subst X Y
  cases same
  rfl

theorem member_parameter {A B : Fibrant.{0,u} context} (same : A = B)
    {n : Nat} {first : A.family.total.At n} {next : B.family.total.At n} (members : HEq first next) :
    first.1 = next.1 := by
  subst B
  cases members
  rfl

theorem member_fibre {A B : Fibrant.{0,u} context} (same : A = B)
    {n : Nat} {first : A.family.total.At n} {next : B.family.total.At n} (members : HEq first next) :
    HEq first.2 next.2 := by
  subst B
  cases members
  rfl

theorem reindex_fixed {small : Presheaf.{0}} (iso : FibrantIso A B) (change : Map small context)
    {n : Nat} (site : small.At n)
    (fixed : ∀ (a : A.family.fibre (change.apply site)) (b : B.family.fibre (change.apply site)),
      HEq a b → iso.forward.value.apply ⟨change.apply site, a⟩ = ⟨change.apply site, b⟩)
    (before : (A.reindex change).family.fibre site) (after : (B.reindex change).family.fibre site) (same : HEq before after) :
    (iso.reindex change).forward.value.apply ⟨site, before⟩ = ⟨site, after⟩ := by
  apply (B.family.reindexLift change).ext
  · exact (iso.reindex change).forward.over ⟨site, before⟩
  · exact (iso.reindex_forward_project change ⟨site, before⟩).trans (fixed before after same)

theorem relabel_fixed (atA : A = X) (atB : B = Y) (iso : FibrantIso A B)
    {n : Nat} (site : context.At n)
    (fixed : ∀ (first : A.family.fibre site) (next : B.family.fibre site), HEq first next →
      iso.forward.value.apply ⟨site, first⟩ = ⟨site, next⟩)
    (first : X.family.fibre site) (next : Y.family.fibre site) (same : HEq first next) :
    (relabel atA atB iso).forward.value.apply ⟨site, first⟩ = ⟨site, next⟩ := by
  subst X Y
  exact fixed first next same

end FibrantIso

namespace Russell.UaReindex

variable {d e f : Nat} (first : CubeSub d e) (next : CubeSub e f)
variable (A B : RussellCode.{u} d) (equivalence : RelativeEquivalence A B)

abbrev innerCode := code (twiceA first next A) (twiceB first next B) (twiceEquivalence first next A B equivalence)
abbrev midCode := (code (midA first A) (midB first B) (midEquivalence first A B equivalence)).reindex (cubeMap next.lift)
abbrev outerCode := (code A B equivalence).reindex (cubeMap (first.thenDo next).lift)

abbrev near := uaReindexIso (midA first A) (midB first B) (midEquivalence first A B equivalence) next

private theorem outer_relabel : (((code A B equivalence).reindex (cubeMap first.lift)).reindex (cubeMap next.lift)) =
    outerCode first next A B equivalence :=
  ((code A B equivalence).reindex_compose (cubeMap first.lift) (cubeMap next.lift)).trans
    (congrArg (code A B equivalence).reindex (lifted_compose first next))

def far : FibrantIso (midCode first next A B equivalence) (outerCode first next A B equivalence) :=
  FibrantIso.relabel rfl (outer_relabel first next A B equivalence)
    ((uaReindexIso A B equivalence first).reindex (cubeMap next.lift))

private theorem far_projects {k : Nat} (member : (midCode first next A B equivalence).family.total.At k) :
    ((code A B equivalence).family.reindexFamilyMap (cubeMap (first.thenDo next).lift)).value.apply
      ((far first next A B equivalence).forward.value.apply member) =
    ((code A B equivalence).family.reindexFamilyMap (cubeMap first.lift)).value.apply
      ((uaReindexIso A B equivalence first).forward.value.apply
        (((code (midA first A) (midB first B) (midEquivalence first A B equivalence)).family.reindexFamilyMap
          (cubeMap next.lift)).value.apply member)) := by
  let original := code A B equivalence
  let moved := (uaReindexIso A B equivalence first).reindex (cubeMap next.lift)
  let prior := moved.forward.value.apply member
  let after := (far first next A B equivalence).forward.value.apply member
  let earlier := original.family.reindexFamilyMap (cubeMap first.lift)
  let later := (original.reindex (cubeMap first.lift)).family.reindexFamilyMap (cubeMap next.lift)
  have aligned : HEq prior after := FibrantIso.relabel_forward_heq rfl
    (outer_relabel first next A B equivalence) moved (HEq.rfl : HEq member member)
  have composition : (original.family.reindexFamilyMap (cubeMap (first.thenDo next).lift)).value.apply after =
      earlier.value.apply (later.value.apply prior) := by
    refine Sigma.ext ?_ ?_
    · exact ((congrArg (cubeMap (first.thenDo next).lift).apply
        (FibrantIso.member_parameter (outer_relabel first next A B equivalence) aligned).symm).trans
        (congrArg (fun map => map.apply prior.1) (lifted_compose first next).symm))
    · exact (FibrantIso.member_fibre (outer_relabel first next A B equivalence) aligned).symm
  exact composition.trans
    (congrArg earlier.value.apply ((uaReindexIso A B equivalence first).reindex_forward_project (cubeMap next.lift) member))

private theorem cast_heq {X Y : Type u} (equal : X = Y) (value : X) : HEq (cast equal value) value := by
  subst Y
  rfl

/-- The actual two isomorphisms in the last common context compose to
    the direct ua comparison, through the literal source relabeling. -/
theorem localIso_compose :
    FibrantIso.relabel (ua_code_compose first next A B equivalence) rfl
      ((near first next A B equivalence).thenIso (far first next A B equivalence)) =
    uaReindexIso A B equivalence (first.thenDo next) := by
  let initial := innerCode first next A B equivalence
  let final := code (onceA first next A) (onceB first next B) (onceEquivalence first next A B equivalence)
  let equality := ua_code_compose first next A B equivalence
  let staged := (near first next A B equivalence).thenIso (far first next A B equivalence)
  let direct := uaReindexIso A B equivalence (first.thenDo next)
  let relabeled := FibrantIso.relabel equality rfl staged
  apply FibrantIso.eq_of_forward
  apply FamilyMap.equal_of_value_eq
  intro k member
  let inStage := cast (congrArg (fun (type : RussellCode.{u} (f+1)) => type.family.total.At k) equality.symm) member
  have together : HEq inStage member := cast_heq _ _
  have named : inStage.1 = member.1 := FibrantIso.member_parameter equality together
  have retyped : staged.forward.value.apply inStage = relabeled.forward.value.apply member :=
    eq_of_heq (FibrantIso.relabel_forward_heq equality rfl staged together)
  apply ((code A B equivalence).family.reindexLift (cubeMap (first.thenDo next).lift)).ext
  · exact (relabeled.forward.over member).trans (direct.forward.over member).symm
  · refine (congrArg ((code A B equivalence).family.reindexFamilyMap (cubeMap (first.thenDo next).lift)).value.apply retyped.symm).trans ?_
    exact (far_projects first next A B equivalence ((near first next A B equivalence).forward.value.apply inStage)).trans
      (uaReindexIso_forward_compose first next A B equivalence inStage member together)

private theorem active_end {n k : Nat} (side : Bool) (name : (representable n).At k) :
    (uaExtent n).asFace.holds ((cubeMap (CubeSub.close side)).apply name) := by
  induction name using Quot.ind with
  | mk sub =>
    have edge := (Extent.newest n side).stable (Extent.newest_close_active n side) sub
    cases side
    · exact Or.inl edge
    · exact Or.inr edge

theorem near_fixed (side : Bool) :
    IsoPath.FixedOn (near first next A B equivalence) (CubeSub.close side : CubeSub (f+1) f) := by
  intro k site name identity before after members
  exact uaReindexIso_active (midA first A) (midB first B) (midEquivalence first A B equivalence) next
    site (identity ▸ active_end side name) before after members

theorem far_fixed (side : Bool) :
    IsoPath.FixedOn (far first next A B equivalence) (CubeSub.close side : CubeSub (f+1) f) := by
  intro k site name identity before after members
  have active : (uaExtent e).asFace.holds ((cubeMap next.lift).apply site) :=
    (face_reflects next site).mp (identity ▸ active_end side name)
  apply FibrantIso.relabel_fixed rfl (outer_relabel first next A B equivalence)
    ((uaReindexIso A B equivalence first).reindex (cubeMap next.lift)) site
  · intro a b agree
    exact FibrantIso.reindex_fixed (uaReindexIso A B equivalence first) (cubeMap next.lift) site
      (uaReindexIso_active A B equivalence first _ active) a b agree
  · exact members

/-- The composition witness for the actual chosen ua comparison paths.
    The two fresh axes are homotopy coordinates; both original endpoint
    faces remain marked. -/
def comparisonCube : RussellCode.{u} (((f+1)+1)+1) :=
  IsoPath.compositionSquare (near first next A B equivalence) (far first next A B equivalence)

theorem comparisonCube_bottom :
    russellUniverse.restrict (comparisonCube first next A B equivalence) (CubeSub.close false) =
      IsoPath.code (near first next A B equivalence) :=
  IsoPath.compositionSquare_bottom (near first next A B equivalence) (far first next A B equivalence)

private theorem code_of_heq {n : Nat} {W X Y Z : RussellCode.{u} n}
    (left : W = Y) (right : X = Z) {first : FibrantIso W X} {next : FibrantIso Y Z} (same : HEq first next) :
    IsoPath.code first = IsoPath.code next := by
  subst Y Z
  cases same
  rfl

theorem comparisonCube_top :
    russellUniverse.restrict (comparisonCube first next A B equivalence) (CubeSub.close true) =
      IsoPath.code (uaReindexIso A B equivalence (first.thenDo next)) :=
  (IsoPath.compositionSquare_top (near first next A B equivalence) (far first next A B equivalence)).trans
    (code_of_heq (ua_code_compose first next A B equivalence) rfl
      ((FibrantIso.relabel_heq (ua_code_compose first next A B equivalence) rfl
        ((near first next A B equivalence).thenIso (far first next A B equivalence))).symm.trans
          (heq_of_eq (localIso_compose first next A B equivalence))))

theorem comparisonCube_right :
    russellUniverse.restrict (comparisonCube first next A B equivalence)
      ((CubeSub.close true : CubeSub ((f+1)+1) (f+1)).lift) =
      russellUniverse.restrict (IsoPath.code (uaReindexIso A B equivalence first)) next.lift.lift :=
  (IsoPath.compositionSquare_right (near first next A B equivalence) (far first next A B equivalence)).trans
    ((code_of_heq rfl (outer_relabel first next A B equivalence)
      ((FibrantIso.relabel_heq rfl (outer_relabel first next A B equivalence)
        ((uaReindexIso A B equivalence first).reindex (cubeMap next.lift))).symm)).symm.trans
          (IsoPath.code_pull (uaReindexIso A B equivalence first) next.lift).symm)

theorem comparisonCube_left :
    russellUniverse.restrict (comparisonCube first next A B equivalence)
      ((CubeSub.close false : CubeSub ((f+1)+1) (f+1)).lift) =
      (innerCode first next A B equivalence).reindex (uaExterior (f+1)) :=
  IsoPath.compositionSquare_left (near first next A B equivalence) (far first next A B equivalence)

private theorem originalEnd_agreement (side : Bool) :
    russellUniverse.restrict (innerCode first next A B equivalence) (CubeSub.close side) =
      russellUniverse.restrict (midCode first next A B equivalence) (CubeSub.close side) :=
  (codePath_end (twiceA first next A) (twiceB first next B)
    (path (twiceA first next A) (twiceB first next B) (twiceEquivalence first next A B equivalence)) side).trans
    (codePath_end _ _ (restrictCodePath (midA first A) (midB first B)
      (path (midA first A) (midB first B) (midEquivalence first A B equivalence)) next) side).symm

private theorem compEnd_agreement (side : Bool) :
    russellUniverse.restrict (midCode first next A B equivalence) (CubeSub.close side) =
      russellUniverse.restrict (outerCode first next A B equivalence) (CubeSub.close side) := by
  refine (codePath_end _ _ (restrictCodePath (midA first A) (midB first B)
    (path (midA first A) (midB first B) (midEquivalence first A B equivalence)) next) side).trans ?_
  refine Eq.trans ?_ (codePath_end _ _ (restrictCodePath A B (path A B equivalence) (first.thenDo next)) side).symm
  cases side
  · exact russellUniverse.compose A first next
  · exact russellUniverse.compose B first next

theorem comparisonCube_marked (side : Bool) :
    russellUniverse.restrict (comparisonCube first next A B equivalence)
      ((CubeSub.close side : CubeSub (f+1) f).lift.lift) =
      (((if side then onceB first next B else onceA first next A).reindex (uaExterior f)).reindex (uaExterior (f+1))) :=
  (IsoPath.compositionSquare_relative (near first next A B equivalence) (far first next A B equivalence)
    (CubeSub.close side) (originalEnd_agreement first next A B equivalence side)
    (compEnd_agreement first next A B equivalence side) (near_fixed first next A B equivalence side)
    (far_fixed first next A B equivalence side)).trans
      (congrArg (fun (F : RussellCode.{u} f) => (F.reindex (uaExterior f)).reindex (uaExterior (f+1)))
        (codePath_end _ _ (restrictCodePath A B (path A B equivalence) (first.thenDo next)) side))

end Russell.UaReindex
end NatCubical.Glue.Sections

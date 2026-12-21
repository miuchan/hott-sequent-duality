import CubicalRussellIsoPathTriple
import CubicalRussellUaComparisonCube

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub)

universe u

namespace FibrantIso

variable {large middle small : Presheaf.{0}} {A B : Fibrant.{0,u} large}
variable (iso : FibrantIso A B) (outer : Map middle large) (inner : Map small middle)

private theorem cast_heq {A B : Type u} (same : A = B) (value : A) :
    HEq (cast same value) value := by
  subst B
  rfl

private theorem composed_projection (type : Fibrant.{0,u} large) {n : Nat}
    (before : ((type.reindex outer).reindex inner).family.total.At n)
    (after : (type.reindex (inner.thenMap outer)).family.total.At n) (same : HEq before after) :
    (type.family.reindexFamilyMap outer).value.apply
      (((type.reindex outer).family.reindexFamilyMap inner).value.apply before) =
    (type.family.reindexFamilyMap (inner.thenMap outer)).value.apply after := by
  refine Sigma.ext ?_ ?_
  · exact congrArg (inner.thenMap outer).apply (member_parameter (type.reindex_compose outer inner) same)
  · exact member_fibre (type.reindex_compose outer inner) same

/-- Successive pullbacks of an isomorphism agree with a direct pullback
    after comparing the displayed endpoint codes. -/
theorem reindex_compose :
    relabel (A.reindex_compose outer inner) (B.reindex_compose outer inner) ((iso.reindex outer).reindex inner) =
      iso.reindex (inner.thenMap outer) := by
  let stages := (iso.reindex outer).reindex inner
  let exactIso := iso.reindex (inner.thenMap outer)
  let old := relabel (A.reindex_compose outer inner) (B.reindex_compose outer inner) stages
  apply eq_of_forward
  apply FamilyMap.equal_of_value_eq
  intro n value
  let fromStages := cast (congrArg (fun (fibre : Fibrant.{0,u} small) => fibre.family.total.At n)
    (A.reindex_compose outer inner).symm) value
  have source : HEq fromStages value := cast_heq _ _
  have outputs : HEq (stages.forward.value.apply fromStages) (old.forward.value.apply value) :=
    relabel_forward_heq (A.reindex_compose outer inner) (B.reindex_compose outer inner) stages source
  apply (B.family.reindexLift (inner.thenMap outer)).ext
  · exact (old.forward.over value).trans (exactIso.forward.over value).symm
  · refine (composed_projection outer inner B _ _ outputs).symm.trans ?_
    refine (congrArg (B.family.reindexFamilyMap outer).value.apply
      ((iso.reindex outer).reindex_forward_project inner fromStages)).trans ?_
    refine (iso.reindex_forward_project outer (((A.reindex outer).family.reindexFamilyMap inner).value.apply fromStages)).trans ?_
    exact (congrArg iso.forward.value.apply (composed_projection outer inner A fromStages value source)).trans
      (iso.reindex_forward_project (inner.thenMap outer) value).symm

theorem reindex_compose_heq :
    HEq ((iso.reindex outer).reindex inner) (iso.reindex (inner.thenMap outer)) :=
  (relabel_heq (A.reindex_compose outer inner) (B.reindex_compose outer inner) ((iso.reindex outer).reindex inner)).symm.trans
    (heq_of_eq (iso.reindex_compose outer inner))

theorem reindex_of_heq {W X Y Z : Fibrant.{0,u} large} (source : W = Y) (target : X = Z)
    {first : FibrantIso W X} {next : FibrantIso Y Z} (same : HEq first next) (change : Map small large) :
    HEq (first.reindex change) (next.reindex change) := by
  subst Y Z
  cases same
  rfl

theorem reindex_map_heq (iso : FibrantIso A B) {before after : Map small large} (same : before = after) :
    HEq (iso.reindex before) (iso.reindex after) := by
  subst after
  rfl

end FibrantIso

namespace Russell.UaReindex.Three

variable {d e f g : Nat} (first : CubeSub d e) (next : CubeSub e f) (last : CubeSub f g)
variable (A B : RussellCode.{u} d) (equivalence : RelativeEquivalence A B)

abbrev afterA := midA first A
abbrev afterB := midB first B
abbrev after := midEquivalence first A B equivalence

abbrev firstIso := near next last (afterA first A) (afterB first B) (after first A B equivalence)
abbrev nextIso := far next last (afterA first A) (afterB first B) (after first A B equivalence)
abbrev lastIso := far first (next.thenDo last) A B equivalence

abbrev startCode := innerCode next last (afterA first A) (afterB first B) (after first A B equivalence)
abbrev firstMiddle := midCode next last (afterA first A) (afterB first B) (after first A B equivalence)
abbrev secondMiddle := outerCode next last (afterA first A) (afterB first B) (after first A B equivalence)
abbrev finalCode := outerCode first (next.thenDo last) A B equivalence

/-- The actual three-substitution comparison cube in the last name
    context. The three new axes compare the rebuilt and pulled codes. -/
def cube : RussellCode.{u} ((((g+1)+1)+1)+1) :=
  IsoPath.tripleCube (firstIso first next last A B equivalence) (nextIso first next last A B equivalence)
    (lastIso first next last A B equivalence)

theorem newest_zero :
    russellUniverse.restrict (cube first next last A B equivalence) (CubeSub.close false) =
      comparisonCube next last (afterA first A) (afterB first B) (after first A B equivalence) :=
  IsoPath.tripleCube_bottom (firstIso first next last A B equivalence)
    (nextIso first next last A B equivalence) (lastIso first next last A B equivalence)

theorem middle_zero :
    russellUniverse.restrict (cube first next last A B equivalence)
      ((CubeSub.close false : CubeSub (((g+1)+1)+1) ((g+1)+1)).lift) =
      (IsoPath.code (firstIso first next last A B equivalence)).reindex (uaExterior ((g+1)+1)) :=
  IsoPath.tripleCube_left (firstIso first next last A B equivalence)
    (nextIso first next last A B equivalence) (lastIso first next last A B equivalence)

theorem original_zero :
    russellUniverse.restrict (cube first next last A B equivalence)
      ((CubeSub.close false : CubeSub ((g+1)+1) (g+1)).lift.lift) =
      ((startCode first next last A B equivalence).reindex (uaExterior (g+1))).reindex (uaExterior ((g+1)+1)) :=
  IsoPath.tripleCube_original_zero (firstIso first next last A B equivalence)
    (nextIso first next last A B equivalence) (lastIso first next last A B equivalence)

private theorem square_of_heq {n : Nat} {W X Y W' X' Y' : RussellCode.{u} n}
    (atFirst : W = W') (atMiddle : X = X') (atLast : Y = Y')
    {first : FibrantIso W X} {next : FibrantIso X Y} {first' : FibrantIso W' X'} {next' : FibrantIso X' Y'}
    (firstEq : HEq first first') (nextEq : HEq next next') :
    IsoPath.compositionSquare first next = IsoPath.compositionSquare first' next' := by
  subst W' X' Y'
  cases firstEq
  cases nextEq
  rfl

private theorem pair_relabel :
    startCode first next last A B equivalence = innerCode first (next.thenDo last) A B equivalence :=
  ua_code_compose next last (afterA first A) (afterB first B) (after first A B equivalence)

theorem middle_one :
    russellUniverse.restrict (cube first next last A B equivalence)
      ((CubeSub.close true : CubeSub (((g+1)+1)+1) ((g+1)+1)).lift) =
      comparisonCube first (next.thenDo last) A B equivalence := by
  let fg := (firstIso first next last A B equivalence).thenIso (nextIso first next last A B equivalence)
  have compares : HEq fg (near first (next.thenDo last) A B equivalence) :=
    (FibrantIso.relabel_heq (pair_relabel first next last A B equivalence) rfl fg).symm.trans
      (heq_of_eq (localIso_compose next last (afterA first A) (afterB first B) (after first A B equivalence)))
  exact (IsoPath.tripleCube_right (firstIso first next last A B equivalence)
    (nextIso first next last A B equivalence) (lastIso first next last A B equivalence)).trans
      (square_of_heq (pair_relabel first next last A B equivalence) rfl rfl compares HEq.rfl)

private theorem ua_relabel {n m p : Nat} (outer : CubeSub n m) (inner : CubeSub m p)
    (A B : RussellCode.{u} n) (equivalence : RelativeEquivalence A B) :
    ((code A B equivalence).reindex (cubeMap outer.lift)).reindex (cubeMap inner.lift) =
      (code A B equivalence).reindex (cubeMap (outer.thenDo inner).lift) :=
  ((code A B equivalence).reindex_compose (cubeMap outer.lift) (cubeMap inner.lift)).trans
    (congrArg (code A B equivalence).reindex (lifted_compose outer inner))

private theorem far_named {n m p : Nat} (outer : CubeSub n m) (inner : CubeSub m p)
    (A B : RussellCode.{u} n) (equivalence : RelativeEquivalence A B) :
    HEq (far outer inner A B equivalence) ((uaReindexIso A B equivalence outer).reindex (cubeMap inner.lift)) :=
  FibrantIso.relabel_heq rfl (ua_relabel outer inner A B equivalence)
    ((uaReindexIso A B equivalence outer).reindex (cubeMap inner.lift))

private theorem last_name :
    (outerCode first next A B equivalence).reindex (cubeMap last.lift) =
      finalCode first next last A B equivalence :=
  (ua_relabel (first.thenDo next) last A B equivalence).trans
    (congrArg (fun name : CubeSub d g => (code A B equivalence).reindex (cubeMap name.lift)) (cube_compose first next last))

private theorem next_from_old :
    HEq ((near first next A B equivalence).reindex (cubeMap last.lift)) (nextIso first next last A B equivalence) :=
  (far_named next last (afterA first A) (afterB first B) (after first A B equivalence)).symm

private theorem last_from_old :
    HEq ((far first next A B equivalence).reindex (cubeMap last.lift)) (lastIso first next last A B equivalence) := by
  let old := uaReindexIso A B equivalence first
  refine (FibrantIso.reindex_of_heq rfl (ua_relabel first next A B equivalence).symm
    (far_named first next A B equivalence) (cubeMap last.lift)).trans ?_
  refine (old.reindex_compose_heq (cubeMap next.lift) (cubeMap last.lift)).trans ?_
  exact (FibrantIso.reindex_map_heq old (lifted_compose next last)).trans
    (far_named first (next.thenDo last) A B equivalence).symm

/-- The original one face is the actual first pair comparison pulled
    through the third substitution, with all its selected operations. -/
theorem original_one :
    russellUniverse.restrict (cube first next last A B equivalence)
      ((CubeSub.close true : CubeSub ((g+1)+1) (g+1)).lift.lift) =
      russellUniverse.restrict (comparisonCube first next A B equivalence) last.lift.lift.lift := by
  refine (IsoPath.tripleCube_original_one (firstIso first next last A B equivalence)
    (nextIso first next last A B equivalence) (lastIso first next last A B equivalence)).trans ?_
  refine Eq.trans ?_ (IsoPath.compositionSquare_pull (near first next A B equivalence)
    (far first next A B equivalence) last.lift).symm
  exact (square_of_heq rfl
    (ua_relabel next last (afterA first A) (afterB first B) (after first A B equivalence))
    (last_name first next last A B equivalence) (next_from_old first next last A B equivalence)
    (last_from_old first next last A B equivalence)).symm

private theorem iso_then_heq {n : Nat} {W X Y W' X' Y' : RussellCode.{u} n}
    (atFirst : W = W') (atMiddle : X = X') (atLast : Y = Y')
    {first : FibrantIso W X} {next : FibrantIso X Y} {first' : FibrantIso W' X'} {next' : FibrantIso X' Y'}
    (firstEq : HEq first first') (nextEq : HEq next next') :
    HEq (first.thenIso next) (first'.thenIso next') := by
  subst W' X' Y'
  cases firstEq
  cases nextEq
  rfl

private theorem ua_rebuild_heq {n m : Nat} {A B C D : RussellCode.{u} n} (name : CubeSub n m)
    (atA : A = C) (atB : B = D) {first : RelativeEquivalence A B} {next : RelativeEquivalence C D}
    (same : HEq first next) :
    HEq (uaReindexIso A B first name) (uaReindexIso C D next name) := by
  subst C D
  cases same
  rfl

private theorem rebuilt_code_eq {n m : Nat} {A B C D : RussellCode.{u} n} (name : CubeSub n m)
    (atA : A = C) (atB : B = D) {first : RelativeEquivalence A B} {next : RelativeEquivalence C D}
    (same : HEq first next) :
    code (source name A) (target name B) (first.reindex (cubeMap name)) =
      code (source name C) (target name D) (next.reindex (cubeMap name)) := by
  subst C D
  cases same
  rfl

private theorem face_top_first :
    HEq (firstIso first next last A B equivalence) (near (first.thenDo next) last A B equivalence) :=
  ua_rebuild_heq last (russellUniverse.compose A first next) (russellUniverse.compose B first next)
    (namedEquivalence_compose first next A B equivalence)

private theorem face_top_rest :
    HEq ((nextIso first next last A B equivalence).thenIso (lastIso first next last A B equivalence))
      (far (first.thenDo next) last A B equivalence) := by
  let pair := (near first next A B equivalence).thenIso (far first next A B equivalence)
  have aa := ua_code_compose first next A B equivalence
  have bb : HEq pair (uaReindexIso A B equivalence (first.thenDo next)) :=
    (FibrantIso.relabel_heq aa rfl pair).symm.trans (heq_of_eq (localIso_compose first next A B equivalence))
  have cc := iso_then_heq rfl
    (ua_relabel next last (afterA first A) (afterB first B) (after first A B equivalence))
    (last_name first next last A B equivalence) (next_from_old first next last A B equivalence)
    (last_from_old first next last A B equivalence)
  exact cc.symm.trans
    ((heq_of_eq (FibrantIso.reindex_then (near first next A B equivalence) (far first next A B equivalence)
      (cubeMap last.lift))).symm.trans
      ((FibrantIso.reindex_of_heq aa rfl bb (cubeMap last.lift)).trans
        (far_named (first.thenDo next) last A B equivalence).symm))

/-- The newest one face is the actual comparison for the first two
    substitutions composed before applying the third. -/
theorem newest_one :
    russellUniverse.restrict (cube first next last A B equivalence) (CubeSub.close true) =
      comparisonCube (first.thenDo next) last A B equivalence := by
  refine (IsoPath.tripleCube_top (firstIso first next last A B equivalence)
    (nextIso first next last A B equivalence) (lastIso first next last A B equivalence)).trans ?_
  exact square_of_heq
    (rebuilt_code_eq last (russellUniverse.compose A first next) (russellUniverse.compose B first next)
      (namedEquivalence_compose first next A B equivalence))
    (congrArg (fun (F : RussellCode.{u} (f+1)) => F.reindex (cubeMap last.lift)) (ua_code_compose first next A B equivalence))
    (congrArg (fun name : CubeSub d g => (code A B equivalence).reindex (cubeMap name.lift)) (cube_compose first next last).symm)
    (face_top_first first next last A B equivalence) (face_top_rest first next last A B equivalence)


private theorem end_start_middle (side : Bool) :
    russellUniverse.restrict (startCode first next last A B equivalence) (CubeSub.close side) =
      russellUniverse.restrict (firstMiddle first next last A B equivalence) (CubeSub.close side) := by
  let before := twiceA first next A
  let following := twiceB first next B
  let original := path before following (twiceEquivalence first next A B equivalence)
  let rebuilt := path (source last before) (target last following)
    ((twiceEquivalence first next A B equivalence).reindex (cubeMap last))
  exact (codePath_end _ _ rebuilt side).trans (codePath_end _ _ (restrictCodePath before following original last) side).symm

private theorem end_middle_pair (side : Bool) :
    russellUniverse.restrict (firstMiddle first next last A B equivalence) (CubeSub.close side) =
      russellUniverse.restrict (secondMiddle first next last A B equivalence) (CubeSub.close side) := by
  let a := afterA first A
  let b := afterB first B
  let original := path a b (after first A B equivalence)
  let before := path (source next a) (target next b) ((after first A B equivalence).reindex (cubeMap next))
  refine (codePath_end _ _ (restrictCodePath _ _ before last) side).trans ?_
  refine Eq.trans ?_ (codePath_end _ _ (restrictCodePath a b original (next.thenDo last)) side).symm
  cases side
  · exact russellUniverse.compose a next last
  · exact russellUniverse.compose b next last

private theorem end_pair_final (side : Bool) :
    russellUniverse.restrict (secondMiddle first next last A B equivalence) (CubeSub.close side) =
      russellUniverse.restrict (finalCode first next last A B equivalence) (CubeSub.close side) := by
  let a := afterA first A
  let b := afterB first B
  let prior := path a b (after first A B equivalence)
  let original := path A B equivalence
  refine (codePath_end _ _ (restrictCodePath a b prior (next.thenDo last)) side).trans ?_
  refine Eq.trans ?_ (codePath_end _ _ (restrictCodePath A B original (first.thenDo (next.thenDo last))) side).symm
  cases side
  · exact russellUniverse.compose A first (next.thenDo last)
  · exact russellUniverse.compose B first (next.thenDo last)

/-- Both original UA endpoint codes are held constant in all three
    comparison directions. The equation includes their chosen Kan
    operations. -/
theorem marked (side : Bool) :
    russellUniverse.restrict (cube first next last A B equivalence)
      ((CubeSub.close side : CubeSub (g+1) g).lift.lift.lift) =
      Fibrant.reindex
        (((if side then target (first.thenDo (next.thenDo last)) B else source (first.thenDo (next.thenDo last)) A).reindex
          (uaExterior g)).reindex (uaExterior (g+1))) (uaExterior ((g+1)+1)) := by
  let close : CubeSub (g+1) g := CubeSub.close side
  let original := restrictCodePath A B (path A B equivalence) (first.thenDo (next.thenDo last))
  exact (IsoPath.tripleCube_relative (firstIso first next last A B equivalence)
    (nextIso first next last A B equivalence) (lastIso first next last A B equivalence) close
    (end_start_middle first next last A B equivalence side) (end_middle_pair first next last A B equivalence side)
    (end_pair_final first next last A B equivalence side)
    (near_fixed next last (afterA first A) (afterB first B) (after first A B equivalence) side)
    (far_fixed next last (afterA first A) (afterB first B) (after first A B equivalence) side)
    (far_fixed first (next.thenDo last) A B equivalence side)).trans
      (congrArg (fun (code : RussellCode.{u} g) =>
        Fibrant.reindex ((code.reindex (uaExterior g)).reindex (uaExterior (g+1))) (uaExterior ((g+1)+1)))
          (codePath_end _ _ original side))


end Russell.UaReindex.Three

end NatCubical.Glue.Sections

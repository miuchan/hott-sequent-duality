import CubicalPresheafGlueKan

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub Dimension)

namespace Extent

abbrev intersection (left right : Extent d) : Extent d where
  holds sub := left.holds sub ∧ right.holds sub
  stable active next := ⟨left.stable active.1 next, right.stable active.2 next⟩
  congruent same := and_congr (left.congruent same) (right.congruent same)

theorem pull_compose_extent (extent : Extent d) (sub : CubeSub d e) (next : CubeSub e f) :
    (extent.pull sub).pull next = extent.pull (sub.thenDo next) := by
  apply ext_holds
  intro g last
  change extent.holds (sub.thenDo (next.thenDo last)) ↔ extent.holds ((sub.thenDo next).thenDo last)
  rw [cube_compose]

theorem pull_congruent_extent (extent : Extent d) {sub next : CubeSub d e}
    (same : CubeEquivalent sub next) : extent.pull sub = extent.pull next :=
  ext_holds (fun last => extent.congruent (same.after last))

theorem formula_intersection (left right : Dimension d) :
    (formula left).intersection (formula right) = formula (.meet left right) := by
  apply ext_holds
  intro e sub
  change (formula left).holds sub ∧ (formula right).holds sub ↔ (formula (.meet left right)).holds sub
  rw [formula_holds, formula_holds, formula_holds]
  exact iff_of_eq (Bool.and_eq_true _ _).symm

end Extent

namespace Partial

def pull {extent : Extent d} (part : Partial family extent) (sub : CubeSub d e) :
    Partial family (extent.pull sub) where
  value next active := part.value (sub.thenDo next) active
  natural next last active after := by
    have result := part.natural (sub.thenDo next) last active (extent.stable active last)
    exact result.trans (part.congruent (fun name valuation =>
      congrArg (fun substitutions : CubeSub d _ => (substitutions name).erase.eval valuation)
        (cube_compose sub next last)) _ after)
  congruent same active after := part.congruent (same.before sub) active after

theorem values_heq {left right : Extent d} (same : left = right)
    {first : Partial family left} {next : Partial family right}
    (values : ∀ {e} (sub : CubeSub d e) (before : left.holds sub) (after : right.holds sub),
      first.value sub before = next.value sub after) : HEq first next := by
  subst right
  cases first
  cases next
  apply heq_of_eq
  rw [Partial.mk.injEq]
  exact funext fun _ => funext fun sub => funext fun active => values sub active active

def union {left right : Extent d} (first : Partial family left) (next : Partial family right)
    [∀ {e} (sub : CubeSub d e), Decidable (left.holds sub)]
    (agree : ∀ {e} (sub : CubeSub d e) (inLeft : left.holds sub) (inRight : right.holds sub),
      first.value sub inLeft = next.value sub inRight) : Partial family (left.union right) where
  value sub active := if h : left.holds sub then first.value sub h else next.value sub (active.resolve_left h)
  natural sub after active full := by
    by_cases old : left.holds sub
    · rw [dite_eq_left old, dite_eq_left (left.stable old after)]
      exact first.natural sub after _ _
    · rw [dite_eq_right old]
      by_cases later : left.holds (sub.thenDo after)
      · rw [dite_eq_left later, next.natural sub after _ (right.stable (active.resolve_left old) after)]
        exact (agree _ later _).symm
      · rw [dite_eq_right later]
        exact next.natural sub after _ _
  congruent same active after := by
    rename_i e firstMap nextMap
    by_cases old : left.holds firstMap
    · rw [dite_eq_left old, dite_eq_left ((left.congruent same).mp old)]
      exact first.congruent same _ _
    · rw [dite_eq_right old, dite_eq_right (fun later => old ((left.congruent same).mpr later))]
      exact next.congruent same _ _

theorem union_left {left right : Extent d} (first : Partial family left) (next : Partial family right)
    [∀ {e} (sub : CubeSub d e), Decidable (left.holds sub)] (agree)
    (sub : CubeSub d e) (active : left.holds sub) :
    (first.union next agree).value sub (.inl active) = first.value sub active := by
  change (if h : left.holds sub then first.value sub h else _) = _
  rw [dite_eq_left active]

theorem union_right {left right : Extent d} (first : Partial family left) (next : Partial family right)
    [∀ {e} (sub : CubeSub d e), Decidable (left.holds sub)] (agree)
    (sub : CubeSub d e) (active : right.holds sub) :
    (first.union next agree).value sub (.inr active) = next.value sub active := by
  change (if h : left.holds sub then first.value sub h else _) = _
  split
  · exact agree sub ‹left.holds sub› active
  · rfl

end Partial

namespace Data

variable {context : Presheaf.{u}} {face : Face context} {data : Data.{u,v} context face}
variable {cof : Cofibrations}

/-- The comparison path on the whole-line face, oriented from the base
    approximation to the image of the partial composite. -/
structure UniformPreservation (baseKan : Kan cof data.baseOver) (partKan : Kan cof data.partFaceOver) where
  path : ∀ {d} (box : Box data.contextMap d) (_allowed : cof.allows box.extent),
    Wall data.Base (wholeExtent box)
  pathAt : ∀ {d e} (box : Box data.contextMap d) (allowed : cof.allows box.extent)
    (sub : CubeSub d e) (active : (wholeExtent box).holds sub),
    data.baseOver.apply ((path box allowed).value sub active) =
      context.restrict box.upper (sub.thenDo CubeSub.weaken)
  lower : ∀ {d e} (box : Box data.contextMap d) (allowed : cof.allows box.extent)
    (sub : CubeSub d e) (active : (wholeExtent box).holds sub),
    ((path box allowed).endpoint false).value sub active =
      data.Base.restrict (approximation baseKan box allowed) sub
  upper : ∀ {d e} (box : Box data.contextMap d) (allowed : cof.allows box.extent)
    (sub : CubeSub d e) (active : (wholeExtent box).holds sub),
    ((path box allowed).endpoint true).value sub active =
      data.forward.apply ((wholeComposite box allowed partKan).value sub active)
  overlap : ∀ {d e} (box : Box data.contextMap d) (allowed : cof.allows box.extent)
    (sub : CubeSub d e) (active : (wholeExtent box).holds sub) (outside : box.extent.holds sub),
    (path box allowed).value sub active = (exteriorWall box).value sub outside
  path_pull : ∀ {d e f} (box : Box data.contextMap d) (allowed : cof.allows box.extent)
    (sub : CubeSub d e) (next : CubeSub e f)
    (before : (wholeExtent box).holds (sub.thenDo next)) (after : (wholeExtent (box.pull sub)).holds next),
    (path box allowed).value (sub.thenDo next) before =
      (path (box.pull sub) (cof.pull allowed sub)).value next after

/-- A partial section of the fibre of a forward map. The path coordinate
    uses the orientation from the fixed base value to the forward image. -/
structure FibreBoundary {d : Nat} (base : data.Base.At d) (extent : Extent d) where
  piece : Partial data.Part extent
  path : Wall data.Base extent
  pathAt : ∀ {e} (sub : CubeSub d e) (active : extent.holds sub),
    data.baseOver.apply (path.value sub active) =
      context.restrict (data.baseOver.apply base) (sub.thenDo CubeSub.weaken)
  lower : ∀ {e} (sub : CubeSub d e) (active : extent.holds sub),
    (path.endpoint false).value sub active = data.Base.restrict base sub
  upper : ∀ {e} (sub : CubeSub d e) (active : extent.holds sub),
    (path.endpoint true).value sub active = data.forward.apply (piece.value sub active)

structure FibrePoint {d : Nat} (base : data.Base.At d) where
  piece : data.Part.At d
  path : data.Base.At (d+1)
  pathAt : data.baseOver.apply path = context.restrict (data.baseOver.apply base) CubeSub.weaken
  lower : data.Base.restrict path (CubeSub.close false) = base
  upper : data.Base.restrict path (CubeSub.close true) = data.forward.apply piece

namespace FibreBoundary

variable {base : data.Base.At d} {extent : Extent d} (boundary : FibreBoundary (data := data) base extent)

def pull (sub : CubeSub d e) : FibreBoundary (data := data) (data.Base.restrict base sub) (extent.pull sub) where
  piece := boundary.piece.pull sub
  path := boundary.path.pull sub
  pathAt next active := by
    change data.baseOver.apply (boundary.path.value (sub.thenDo next) active) = _
    rw [boundary.pathAt, ← data.baseOver.natural, context.compose, cube_compose]
  lower next active := by
    change (boundary.path.endpoint false).value (sub.thenDo next) active = _
    rw [boundary.lower, data.Base.compose]
  upper next active := boundary.upper (sub.thenDo next) active

theorem heq_fields {leftBase rightBase : data.Base.At d} {leftFace rightFace : Extent d}
    {left : FibreBoundary (data := data) leftBase leftFace}
    {right : FibreBoundary (data := data) rightBase rightFace}
    (bases : leftBase = rightBase) (extents : leftFace = rightFace)
    (parts : ∀ {e} (sub : CubeSub d e) (before : leftFace.holds sub) (after : rightFace.holds sub),
      left.piece.value sub before = right.piece.value sub after)
    (paths : ∀ {e} (sub : CubeSub d e) (before : leftFace.holds sub) (after : rightFace.holds sub),
      left.path.value sub before = right.path.value sub after) : HEq left right := by
  subst rightBase rightFace
  have samePart := eq_of_heq (Partial.values_heq rfl parts)
  have samePath := eq_of_heq (Wall.values_eq rfl paths)
  cases left
  cases right
  apply heq_of_eq
  simp_all

end FibreBoundary

/-- CCHM's natural fibre extension operation (with the path reversed
    relative to the convention in Definition 16). -/
structure FibreExtension where
  extend : ∀ {d} (base : data.Base.At d) (extent : Extent d),
    face.holds (data.baseOver.apply base) → cof.allows extent →
    FibreBoundary (data := data) base extent → FibrePoint (data := data) base
  pieceBoundary : ∀ {d e} (base : data.Base.At d) (extent : Extent d)
    (active : face.holds (data.baseOver.apply base)) (allowed : cof.allows extent) (boundary)
    (sub : CubeSub d e) (visible : extent.holds sub),
    data.Part.restrict (extend base extent active allowed boundary).piece sub = boundary.piece.value sub visible
  pathBoundary : ∀ {d e} (base : data.Base.At d) (extent : Extent d)
    (active : face.holds (data.baseOver.apply base)) (allowed : cof.allows extent) (boundary)
    (sub : CubeSub d e) (visible : extent.holds sub),
    data.Base.restrict (extend base extent active allowed boundary).path sub.lift = boundary.path.value sub visible
  pieceNatural : ∀ {d e} (base : data.Base.At d) (extent : Extent d)
    (active : face.holds (data.baseOver.apply base)) (allowed : cof.allows extent) (boundary)
    (sub : CubeSub d e) (after : face.holds (data.baseOver.apply (data.Base.restrict base sub))),
    data.Part.restrict (extend base extent active allowed boundary).piece sub =
      (extend (data.Base.restrict base sub) (extent.pull sub) after (cof.pull allowed sub) (boundary.pull sub)).piece
  pathNatural : ∀ {d e} (base : data.Base.At d) (extent : Extent d)
    (active : face.holds (data.baseOver.apply base)) (allowed : cof.allows extent) (boundary)
    (sub : CubeSub d e) (after : face.holds (data.baseOver.apply (data.Base.restrict base sub))),
    data.Base.restrict (extend base extent active allowed boundary).path sub.lift =
      (extend (data.Base.restrict base sub) (extent.pull sub) after (cof.pull allowed sub) (boundary.pull sub)).path

namespace FibreBoundary

def union {base : data.Base.At d} {left right : Extent d}
    (first : FibreBoundary (data := data) base left) (next : FibreBoundary (data := data) base right)
    [∀ {e} (sub : CubeSub d e), Decidable (left.holds sub)]
    (parts : ∀ {e} (sub : CubeSub d e) (before : left.holds sub) (after : right.holds sub),
      first.piece.value sub before = next.piece.value sub after)
    (paths : ∀ {e} (sub : CubeSub d e) (before : left.holds sub) (after : right.holds sub),
      first.path.value sub before = next.path.value sub after) :
    FibreBoundary (data := data) base (left.union right) where
  piece := first.piece.union next.piece parts
  path := first.path.union next.path paths
  pathAt sub active := by
    rcases active with a | a
    · rw [Wall.union_left]
      exact first.pathAt sub a
    · rw [Wall.union_right]
      exact next.pathAt sub a
  lower sub active := by
    rcases active with a | a
    · change data.Base.restrict ((first.path.union next.path paths).value sub (.inl a)) _ = _
      rw [Wall.union_left]
      exact first.lower sub a
    · change data.Base.restrict ((first.path.union next.path paths).value sub (.inr a)) _ = _
      rw [Wall.union_right]
      exact next.lower sub a
  upper sub active := by
    rcases active with a | a
    · change data.Base.restrict ((first.path.union next.path paths).value sub (.inl a)) _ =
        data.forward.apply ((first.piece.union next.piece parts).value sub (.inl a))
      rw [Wall.union_left, Partial.union_left]
      exact first.upper sub a
    · change data.Base.restrict ((first.path.union next.path paths).value sub (.inr a)) _ =
        data.forward.apply ((first.piece.union next.piece parts).value sub (.inr a))
      rw [Wall.union_right, Partial.union_right]
      exact next.upper sub a

theorem pull_compose_heq {base : data.Base.At d} {extent : Extent d}
    (boundary : FibreBoundary (data := data) base extent) (sub : CubeSub d e) (next : CubeSub e f) :
    HEq ((boundary.pull sub).pull next) (boundary.pull (sub.thenDo next)) := by
  apply heq_fields (data.Base.compose base sub next) (extent.pull_compose_extent sub next)
  · intro g last first after
    exact boundary.piece.congruent (fun name valuation =>
      congrArg (fun substitutions : CubeSub d g => (substitutions name).erase.eval valuation)
        (cube_compose sub next last).symm) first after
  · intro g last first after
    exact boundary.path.value_congr (cube_compose sub next last).symm first after

end FibreBoundary

namespace FibreExtension

variable (extension : FibreExtension (data := data) (cof := cof))

theorem piece_congr {first next : data.Base.At d} {firstFace nextFace : Extent d}
    {firstBoundary : FibreBoundary (data := data) first firstFace}
    {nextBoundary : FibreBoundary (data := data) next nextFace}
    (bases : first = next) (extents : firstFace = nextFace)
    (boundary : HEq firstBoundary nextBoundary)
    (active : face.holds (data.baseOver.apply first)) (after : face.holds (data.baseOver.apply next))
    (allowed : cof.allows firstFace) (otherAllowed : cof.allows nextFace) :
    (extension.extend first firstFace active allowed firstBoundary).piece =
      (extension.extend next nextFace after otherAllowed nextBoundary).piece := by
  subst next nextFace
  cases boundary
  rfl

theorem path_congr {first next : data.Base.At d} {firstFace nextFace : Extent d}
    {firstBoundary : FibreBoundary (data := data) first firstFace}
    {nextBoundary : FibreBoundary (data := data) next nextFace}
    (bases : first = next) (extents : firstFace = nextFace)
    (boundary : HEq firstBoundary nextBoundary)
    (active : face.holds (data.baseOver.apply first)) (after : face.holds (data.baseOver.apply next))
    (allowed : cof.allows firstFace) (otherAllowed : cof.allows nextFace) :
    (extension.extend first firstFace active allowed firstBoundary).path =
      (extension.extend next nextFace after otherAllowed nextBoundary).path := by
  subst next nextFace
  cases boundary
  rfl

end FibreExtension

variable (baseKan : Kan cof data.baseOver) (partKan : Kan cof data.partFaceOver)
variable (box : Box data.contextMap d) (allowed : cof.allows box.extent)

abbrev fibreExteriorExtent : Extent d := (upperExtent box).intersection box.extent
abbrev fibreBoundaryExtent : Extent d := (wholeExtent box).union (fibreExteriorExtent box)

private theorem fibreOpenEq {left right : data.glued.At e} (equal : left = right)
    (before : face.holds left.1) (after : face.holds right.1) :
    (left.2.openAt before).val = (right.2.openAt after).val := by
  cases equal
  rfl

def exteriorPartial : Partial data.Part (fibreExteriorExtent box) where
  value sub active := exteriorPiece box sub active.2 active.1
  natural sub next active after := by
    let value := exteriorUpper box sub active.2
    have opened : face.holds value.1 := (exteriorUpper_at box sub active.2).symm ▸ active.1
    have now : face.holds (context.restrict value.1 next) := face.stable opened next
    change data.Part.restrict (value.2.openAt opened).val next = _
    have initial : face.holds (context.restrict value.1 CubeSub.identity) :=
      (context.identity value.1).symm ▸ opened
    exact (value.2.natural CubeSub.identity next initial now).trans
      (exteriorPiece_restrict box sub next active.2 after.2 now after.1)
  congruent same active after := by
    have value := (box.side.endpoint true).congruent same active.2 after.2
    exact fibreOpenEq value _ _

def exteriorFibreWall : Wall data.Base (fibreExteriorExtent box) where
  value sub active := (exteriorWall box).value sub active.2
  natural sub next active after := (exteriorWall box).natural sub next active.2 after.2
  congruent same active after := (exteriorWall box).congruent same active.2 after.2

def exteriorBoundary : FibreBoundary (data := data) (approximation baseKan box allowed) (fibreExteriorExtent box) where
  piece := exteriorPartial box
  path := exteriorFibreWall box
  pathAt sub active := by
    change data.baseOver.apply (data.Base.restrict (exteriorBase box sub active.2) CubeSub.weaken) = _
    rw [← data.baseOver.natural, (exteriorUpper box sub active.2).2.base_at, exteriorUpper_at,
      approximation_at, context.compose]
  lower sub active := by
    change data.Base.restrict (data.Base.restrict (exteriorBase box sub active.2) CubeSub.weaken)
      (CubeSub.close false) = _
    exact (restrict_weaken_close data.Base (exteriorBase box sub active.2) false).trans
      (approximation_on_exterior baseKan box allowed sub active.2).symm
  upper sub active := by
    change data.Base.restrict (data.Base.restrict (exteriorBase box sub active.2) CubeSub.weaken)
      (CubeSub.close true) = data.forward.apply (exteriorPiece box sub active.2 active.1)
    refine (restrict_weaken_close data.Base (exteriorBase box sub active.2) true).trans ?_
    let value := exteriorUpper box sub active.2
    have opened : face.holds value.1 := (exteriorUpper_at box sub active.2).symm ▸ active.1
    have initial : face.holds (context.restrict value.1 CubeSub.identity) :=
      (context.identity value.1).symm ▸ opened
    exact ((value.2.agrees CubeSub.identity initial).trans (data.Base.identity _)).symm

def wholeBoundary (pres : UniformPreservation baseKan partKan) :
    FibreBoundary (data := data) (approximation baseKan box allowed) (wholeExtent box) where
  piece := wholeComposite box allowed partKan
  path := pres.path box allowed
  pathAt sub active := by rw [pres.pathAt, approximation_at]
  lower sub active := pres.lower box allowed sub active
  upper sub active := pres.upper box allowed sub active

variable (test : face.Test)

private def decidableWhole {e} (sub : CubeSub d e) : Decidable ((wholeExtent box).holds sub) :=
  decidable_of_iff (test.exposed (context.restrict box.parameter sub.lift) = true) (test.exposed_iff _)

/-- The CCHM extension boundary is delta joined with the exterior side
    restricted to the upper Glue face. -/
def glueFibreBoundary (pres : UniformPreservation baseKan partKan) :
    FibreBoundary (data := data) (approximation baseKan box allowed) (fibreBoundaryExtent box) :=
  letI {e} (sub : CubeSub d e) := decidableWhole box test sub
  (wholeBoundary baseKan partKan box allowed pres).union (exteriorBoundary baseKan box allowed)
    (fun sub whole outside => wholeComposite_on_exterior box allowed partKan sub whole outside.2)
    (fun sub whole outside => pres.overlap box allowed sub whole outside.2)

theorem glueFibreBoundary_whole_piece (pres : UniformPreservation baseKan partKan)
    (sub : CubeSub d e) (active : (wholeExtent box).holds sub) :
    (glueFibreBoundary baseKan partKan box allowed test pres).piece.value sub (.inl active) =
      (wholeComposite box allowed partKan).value sub active := by
  letI {f} (next : CubeSub d f) := decidableWhole box test next
  exact Partial.union_left (wholeBoundary baseKan partKan box allowed pres).piece
    (exteriorBoundary baseKan box allowed).piece
    (fun sub whole outside => wholeComposite_on_exterior box allowed partKan sub whole outside.2) sub active

theorem glueFibreBoundary_whole_path (pres : UniformPreservation baseKan partKan)
    (sub : CubeSub d e) (active : (wholeExtent box).holds sub) :
    (glueFibreBoundary baseKan partKan box allowed test pres).path.value sub (.inl active) =
      (pres.path box allowed).value sub active := by
  letI {f} (next : CubeSub d f) := decidableWhole box test next
  exact Wall.union_left (wholeBoundary baseKan partKan box allowed pres).path
    (exteriorBoundary baseKan box allowed).path
    (fun sub whole outside => pres.overlap box allowed sub whole outside.2) sub active

theorem glueFibreBoundary_exterior_piece (pres : UniformPreservation baseKan partKan)
    (sub : CubeSub d e) (inner : (upperExtent box).holds sub) (outer : box.extent.holds sub) :
    (glueFibreBoundary baseKan partKan box allowed test pres).piece.value sub (.inr ⟨inner, outer⟩) =
      exteriorPiece box sub outer inner := by
  letI {f} (next : CubeSub d f) := decidableWhole box test next
  exact Partial.union_right (wholeBoundary baseKan partKan box allowed pres).piece
    (exteriorBoundary baseKan box allowed).piece
    (fun sub whole outside => wholeComposite_on_exterior box allowed partKan sub whole outside.2) sub ⟨inner, outer⟩

theorem glueFibreBoundary_exterior_path (pres : UniformPreservation baseKan partKan)
    (sub : CubeSub d e) (inner : (upperExtent box).holds sub) (outer : box.extent.holds sub) :
    (glueFibreBoundary baseKan partKan box allowed test pres).path.value sub (.inr ⟨inner, outer⟩) =
      (exteriorWall box).value sub outer := by
  letI {f} (next : CubeSub d f) := decidableWhole box test next
  exact Wall.union_right (wholeBoundary baseKan partKan box allowed pres).path
    (exteriorBoundary baseKan box allowed).path
    (fun sub whole outside => pres.overlap box allowed sub whole outside.2) sub ⟨inner, outer⟩

theorem fibreBoundaryExtent_pull (sub : CubeSub d e) :
    fibreBoundaryExtent (box.pull sub) = (fibreBoundaryExtent box).pull sub := by
  apply Extent.ext_holds
  intro f next
  change (wholeExtent (box.pull sub)).holds next ∨
      ((upperExtent (box.pull sub)).holds next ∧ (box.pull sub).extent.holds next) ↔ _
  rw [wholeExtent_pull, upperExtent_pull]
  rfl

theorem glueFibreBoundary_pull (pres : UniformPreservation baseKan partKan) (sub : CubeSub d e) :
    HEq ((glueFibreBoundary baseKan partKan box allowed test pres).pull sub)
      (glueFibreBoundary baseKan partKan (box.pull sub) (cof.pull allowed sub) test pres) := by
  apply FibreBoundary.heq_fields (approximation_pull baseKan box allowed sub)
    (fibreBoundaryExtent_pull box sub).symm
  · intro f next before after
    rcases before with whole | ⟨inner, outer⟩
    · have moved : (wholeExtent (box.pull sub)).holds next := by
        rw [wholeExtent_pull]
        exact whole
      exact (glueFibreBoundary_whole_piece baseKan partKan box allowed test pres _ whole).trans
        ((wholeComposite_pull box allowed partKan sub next whole moved).trans
          (glueFibreBoundary_whole_piece baseKan partKan (box.pull sub)
            (cof.pull allowed sub) test pres next moved).symm)
    · have moved : (upperExtent (box.pull sub)).holds next := by
        rw [upperExtent_pull]
        exact inner
      exact (glueFibreBoundary_exterior_piece baseKan partKan box allowed test pres _ inner outer).trans
        (glueFibreBoundary_exterior_piece baseKan partKan (box.pull sub)
          (cof.pull allowed sub) test pres next moved outer).symm
  · intro f next before after
    rcases before with whole | ⟨inner, outer⟩
    · have moved : (wholeExtent (box.pull sub)).holds next := by
        rw [wholeExtent_pull]
        exact whole
      exact (glueFibreBoundary_whole_path baseKan partKan box allowed test pres _ whole).trans
        ((pres.path_pull box allowed sub next whole moved).trans
          (glueFibreBoundary_whole_path baseKan partKan (box.pull sub)
            (cof.pull allowed sub) test pres next moved).symm)
    · have moved : (upperExtent (box.pull sub)).holds next := by
        rw [upperExtent_pull]
        exact inner
      exact (glueFibreBoundary_exterior_path baseKan partKan box allowed test pres _ inner outer).trans
        (glueFibreBoundary_exterior_path baseKan partKan (box.pull sub)
          (cof.pull allowed sub) test pres next moved outer).symm

/-- The extents used by the CCHM construction must be allowed by the Kan
    operations, in addition to the original exterior extent. -/
structure FibreAdmissibility : Prop where
  upperAllowed : ∀ {d} (box : Box data.contextMap d),
    cof.allows box.extent → cof.allows (upperExtent box)
  boundaryAllowed : ∀ {d} (box : Box data.contextMap d),
    cof.allows box.extent → cof.allows (fibreBoundaryExtent box)

theorem original_fibre_admissibility
    (presented : ∀ {d} (parameter : context.At d),
      ∃ guard, Extent.atParameter face parameter = Extent.formula guard) :
    FibreAdmissibility (data := data) (cof := Cofibrations.original) := by
  constructor
  · intro d box _
    obtain ⟨guard, equation⟩ := presented box.parameter
    exact ⟨guard.subst (CubeSub.close true), (upperExtent_formula box equation).symm⟩
  · intro d box allowed
    obtain ⟨guard, equation⟩ := presented box.parameter
    obtain ⟨exterior, exteriorEq⟩ := allowed
    refine ⟨.join (Extent.quantifyNewest guard) (.meet (guard.subst (CubeSub.close true)) exterior), ?_⟩
    change Extent.formula _ = (wholeExtent box).union ((upperExtent box).intersection box.extent)
    rw [wholeExtent_formula box equation, upperExtent_formula box equation, ← exteriorEq,
      Extent.formula_intersection, Extent.formula_union]

namespace UniformPreservation

variable {baseKan partKan} (pres : UniformPreservation baseKan partKan)
variable (admissible : FibreAdmissibility (data := data) (cof := cof))
variable (extension : FibreExtension (data := data) (cof := cof))

def extendHere (active : face.holds box.upper) :
    FibrePoint (data := data) (approximation baseKan box allowed) :=
  extension.extend _ (fibreBoundaryExtent box)
    ((approximation_at baseKan box allowed).symm ▸ active)
    (admissible.boundaryAllowed box allowed) (glueFibreBoundary baseKan partKan box allowed test pres)

theorem extendHere_piece_pull (active : face.holds box.upper) (sub : CubeSub d e)
    (after : face.holds (box.pull sub).upper) :
    data.Part.restrict (pres.extendHere box allowed test admissible extension active).piece sub =
      (pres.extendHere (box.pull sub) (cof.pull allowed sub) test admissible extension after).piece := by
  have activePull : face.holds (data.baseOver.apply (data.Base.restrict (approximation baseKan box allowed) sub)) :=
    (congrArg data.baseOver.apply (approximation_pull baseKan box allowed sub)).symm ▸
      ((approximation_at baseKan (box.pull sub) (cof.pull allowed sub)).symm ▸ after)
  refine (extension.pieceNatural _ _ _ _ _ sub activePull).trans ?_
  exact extension.piece_congr (approximation_pull baseKan box allowed sub)
    (fibreBoundaryExtent_pull box sub).symm (glueFibreBoundary_pull baseKan partKan box allowed test pres sub)
    activePull _ _ _

theorem extendHere_path_pull (active : face.holds box.upper) (sub : CubeSub d e)
    (after : face.holds (box.pull sub).upper) :
    data.Base.restrict (pres.extendHere box allowed test admissible extension active).path sub.lift =
      (pres.extendHere (box.pull sub) (cof.pull allowed sub) test admissible extension after).path := by
  have activePull : face.holds (data.baseOver.apply (data.Base.restrict (approximation baseKan box allowed) sub)) :=
    (congrArg data.baseOver.apply (approximation_pull baseKan box allowed sub)).symm ▸
      ((approximation_at baseKan (box.pull sub) (cof.pull allowed sub)).symm ▸ after)
  refine (extension.pathNatural _ _ _ _ _ sub activePull).trans ?_
  exact extension.path_congr (approximation_pull baseKan box allowed sub)
    (fibreBoundaryExtent_pull box sub).symm (glueFibreBoundary_pull baseKan partKan box allowed test pres sub)
    activePull _ _ _

theorem extendHere_piece_congr {first next : Box data.contextMap d} (same : first = next)
    (firstAllowed : cof.allows first.extent) (nextAllowed : cof.allows next.extent)
    (active : face.holds first.upper) (after : face.holds next.upper) :
    (pres.extendHere first firstAllowed test admissible extension active).piece =
      (pres.extendHere next nextAllowed test admissible extension after).piece := by
  cases same
  rfl

theorem extendHere_path_congr {first next : Box data.contextMap d} (same : first = next)
    (firstAllowed : cof.allows first.extent) (nextAllowed : cof.allows next.extent)
    (active : face.holds first.upper) (after : face.holds next.upper) :
    (pres.extendHere first firstAllowed test admissible extension active).path =
      (pres.extendHere next nextAllowed test admissible extension after).path := by
  cases same
  rfl

theorem extendHere_piece_boundary (active : face.holds box.upper)
    (visible : (fibreBoundaryExtent box).holds CubeSub.identity) :
    (pres.extendHere box allowed test admissible extension active).piece =
      (glueFibreBoundary baseKan partKan box allowed test pres).piece.value CubeSub.identity visible :=
  (data.Part.identity _).symm.trans
    (extension.pieceBoundary _ _ _ _ _ CubeSub.identity visible)

theorem extendHere_path_boundary (active : face.holds box.upper)
    (visible : (fibreBoundaryExtent box).holds CubeSub.identity) :
    (pres.extendHere box allowed test admissible extension active).path =
      (glueFibreBoundary baseKan partKan box allowed test pres).path.value CubeSub.identity visible := by
  have boundary := extension.pathBoundary (approximation baseKan box allowed) (fibreBoundaryExtent box)
    ((approximation_at baseKan box allowed).symm ▸ active) (admissible.boundaryAllowed box allowed)
    (glueFibreBoundary baseKan partKan box allowed test pres) CubeSub.identity visible
  rw [cube_lift_identity, data.Base.identity] at boundary
  exact boundary

private theorem upper_after (sub : CubeSub d e) (active : (upperExtent box).holds sub) :
    face.holds (box.pull sub).upper := by
  change face.holds (context.restrict (context.restrict box.parameter sub.lift) (CubeSub.close true))
  exact Box.end_restrict box.parameter sub true ▸ active

def extendAt (sub : CubeSub d e) (active : (upperExtent box).holds sub) :
    FibrePoint (data := data) (approximation baseKan (box.pull sub) (cof.pull allowed sub)) :=
  pres.extendHere (box.pull sub) (cof.pull allowed sub) test admissible extension (upper_after box sub active)

theorem extendAt_piece_exterior (sub : CubeSub d e) (inner : (upperExtent box).holds sub)
    (outer : box.extent.holds sub) :
    (pres.extendAt box allowed test admissible extension sub inner).piece = exteriorPiece box sub outer inner := by
  have upperRoot : (upperExtent (box.pull sub)).holds CubeSub.identity := by
    rw [upperExtent_pull]
    change (upperExtent box).holds (sub.thenDo CubeSub.identity)
    rwa [cube_right_identity]
  have outerRoot : (box.pull sub).extent.holds CubeSub.identity := by
    change box.extent.holds (sub.thenDo CubeSub.identity)
    rwa [cube_right_identity]
  refine (pres.extendHere_piece_boundary (box.pull sub) (cof.pull allowed sub) test admissible extension
    (upper_after box sub inner) (.inr ⟨upperRoot, outerRoot⟩)).trans ?_
  refine (glueFibreBoundary_exterior_piece baseKan partKan (box.pull sub) (cof.pull allowed sub)
    test pres CubeSub.identity upperRoot outerRoot).trans ?_
  exact fibreOpenEq ((box.side.endpoint true).congruent
    (fun name valuation => congrArg (fun substitutions : CubeSub d e =>
      (substitutions name).erase.eval valuation) (cube_right_identity sub)) outerRoot outer) _ _

theorem extendAt_path_exterior (sub : CubeSub d e) (inner : (upperExtent box).holds sub)
    (outer : box.extent.holds sub) :
    (pres.extendAt box allowed test admissible extension sub inner).path = (exteriorWall box).value sub outer := by
  have upperRoot : (upperExtent (box.pull sub)).holds CubeSub.identity := by
    rw [upperExtent_pull]
    change (upperExtent box).holds (sub.thenDo CubeSub.identity)
    rwa [cube_right_identity]
  have outerRoot : (box.pull sub).extent.holds CubeSub.identity := by
    change box.extent.holds (sub.thenDo CubeSub.identity)
    rwa [cube_right_identity]
  refine (pres.extendHere_path_boundary (box.pull sub) (cof.pull allowed sub) test admissible extension
    (upper_after box sub inner) (.inr ⟨upperRoot, outerRoot⟩)).trans ?_
  refine (glueFibreBoundary_exterior_path baseKan partKan (box.pull sub) (cof.pull allowed sub)
    test pres CubeSub.identity upperRoot outerRoot).trans ?_
  exact (exteriorWall box).value_congr (cube_right_identity sub) outerRoot outer

theorem extendAt_piece_whole (sub : CubeSub d e) (whole : (wholeExtent box).holds sub) :
    (pres.extendAt box allowed test admissible extension sub (whole_to_upper box sub whole)).piece =
      (wholeComposite box allowed partKan).value sub whole := by
  have wholeRoot : (wholeExtent (box.pull sub)).holds CubeSub.identity := by
    rw [wholeExtent_pull]
    change (wholeExtent box).holds (sub.thenDo CubeSub.identity)
    rwa [cube_right_identity]
  have originalWhole : (wholeExtent box).holds (sub.thenDo CubeSub.identity) := by
    rwa [cube_right_identity]
  refine (pres.extendHere_piece_boundary (box.pull sub) (cof.pull allowed sub) test admissible extension
    (upper_after box sub (whole_to_upper box sub whole)) (.inl wholeRoot)).trans ?_
  refine (glueFibreBoundary_whole_piece baseKan partKan (box.pull sub) (cof.pull allowed sub)
    test pres CubeSub.identity wholeRoot).trans ?_
  exact (wholeComposite_pull box allowed partKan sub CubeSub.identity originalWhole wholeRoot).symm.trans
    ((wholeComposite box allowed partKan).congruent
      (fun name valuation => congrArg (fun substitutions : CubeSub d e =>
        (substitutions name).erase.eval valuation) (cube_right_identity sub)) originalWhole whole)

def endpointExtension : EndpointExtension baseKan box allowed where
  piece :=
    { value := fun sub active => (pres.extendAt box allowed test admissible extension sub active).piece
      natural := fun sub next active after =>
        let moved := upper_after box (sub.thenDo next) after
        let localAfter := (congrArg Box.upper (box.pull_compose sub next)).symm ▸ moved
        (pres.extendHere_piece_pull (box.pull sub) (cof.pull allowed sub) test admissible extension
          (upper_after box sub active) next localAfter).trans
          (pres.extendHere_piece_congr test admissible extension (box.pull_compose sub next) _ _ localAfter moved)
      congruent := fun same active after =>
        pres.extendHere_piece_congr test admissible extension (box.pull_congruent same) _ _
          (upper_after box _ active) (upper_after box _ after) }
  path :=
    { value := fun sub active => (pres.extendAt box allowed test admissible extension sub active).path
      natural := fun sub next active after =>
        let moved := upper_after box (sub.thenDo next) after
        let localAfter := (congrArg Box.upper (box.pull_compose sub next)).symm ▸ moved
        (pres.extendHere_path_pull (box.pull sub) (cof.pull allowed sub) test admissible extension
          (upper_after box sub active) next localAfter).trans
          (pres.extendHere_path_congr test admissible extension (box.pull_compose sub next) _ _ localAfter moved)
      congruent := fun same active after =>
        pres.extendHere_path_congr test admissible extension (box.pull_congruent same) _ _
          (upper_after box _ active) (upper_after box _ after) }
  pathAt sub active := by
    refine (pres.extendAt box allowed test admissible extension sub active).pathAt.trans ?_
    exact (congrArg (fun parameter => context.restrict parameter CubeSub.weaken)
      (approximation_at baseKan (box.pull sub) (cof.pull allowed sub))).trans
      ((congrArg (fun parameter => context.restrict parameter CubeSub.weaken)
        (Box.end_restrict box.parameter sub true).symm).trans
        (context.compose box.upper sub CubeSub.weaken))
  lower sub active :=
    (pres.extendAt box allowed test admissible extension sub active).lower.trans
      (approximation_pull baseKan box allowed sub).symm
  upper sub active := (pres.extendAt box allowed test admissible extension sub active).upper
  overlap sub inner outer := pres.extendAt_path_exterior box allowed test admissible extension sub inner outer
  onExterior sub inner outer := pres.extendAt_piece_exterior box allowed test admissible extension sub inner outer

/-- Natural fibre extension and whole-line preservation supply the
    uniform endpoint extension used in the final Glue correction. -/
def extendGlue : UniformExtension baseKan where
  upperAllowed := admissible.upperAllowed
  choose box allowed := pres.endpointExtension box allowed test admissible extension
  path_pull box _allowed sub next before after :=
    pres.extendHere_path_congr test admissible extension (box.pull_compose sub next).symm _ _
      (upper_after box (sub.thenDo next) before) (upper_after (box.pull sub) next after)
  piece_pull box _allowed sub next before after :=
    pres.extendHere_piece_congr test admissible extension (box.pull_compose sub next).symm _ _
      (upper_after box (sub.thenDo next) before) (upper_after (box.pull sub) next after)

theorem extendGlue_whole (sub : CubeSub d e) (whole : (wholeExtent box).holds sub) :
    (((pres.extendGlue test admissible extension).choose box allowed).piece.value sub
      (whole_to_upper box sub whole)) = (wholeComposite box allowed partKan).value sub whole :=
  pres.extendAt_piece_whole box allowed test admissible extension sub whole

end UniformPreservation
end Data
end NatCubical.Glue.Sections

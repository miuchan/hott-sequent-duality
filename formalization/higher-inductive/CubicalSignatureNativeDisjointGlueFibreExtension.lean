import CubicalRussellEquivPathPatch

namespace NatCubical.Glue.Sections.SignatureNativeDisjointGlueFibreExtension

open BoundSides (CubeSub)

universe u v

noncomputable section

variable {C : Presheaf.{u}} {face : Face C} (data : Data.{u,v} C face)

section Branch

variable (branch : Face C)

private abbrev Base := (branch.pull data.baseOver).context
private abbrev Part := (branch.pull data.partOver).context

/-- Restrict the actual base and partial family to one branch. The
    original forward map stays exactly over the same parameter. -/
def branchData : Data.{u,v} branch.context (Face.full branch.context) where
  Base := Base data branch
  Part := Part data branch
  baseOver := ⟨fun point => ⟨data.baseOver.apply point.val, point.property⟩,
    fun point sub => Subtype.ext (data.baseOver.natural point.val sub)⟩
  partOver := ⟨fun point => ⟨data.partOver.apply point.val, point.property⟩,
    fun point sub => Subtype.ext (data.partOver.natural point.val sub)⟩
  supported _ := True.intro
  forward := ⟨fun point => ⟨data.forward.apply point.val, by
      change branch.holds (data.baseOver.apply (data.forward.apply point.val))
      rw [data.over]
      exact point.property⟩,
    fun point sub => Subtype.ext (data.forward.natural point.val sub)⟩
  over point := Subtype.ext (data.over point.val)

variable {d : Nat} {base : data.Base.At d} {extent : Extent d}
  (active : branch.holds (data.baseOver.apply base))
  (boundary : Data.FibreBoundary (data := data) base extent)

abbrev branchBase : (branchData data branch).Base.At d := ⟨base, active⟩

private def pieceAt {e : Nat} (sub : CubeSub d e) (seen : extent.holds sub) : (Part data branch).At e :=
  ⟨boundary.piece.value sub seen, by
    change branch.holds (data.partOver.apply (boundary.piece.value sub seen))
    rw [boundary.piece_parameter sub seen]
    exact branch.stable active sub⟩

private def pathAt {e : Nat} (sub : CubeSub d e) (seen : extent.holds sub) : (Base data branch).At (e+1) :=
  ⟨boundary.path.value sub seen, by
    change branch.holds (data.baseOver.apply (boundary.path.value sub seen))
    rw [boundary.pathAt sub seen]
    exact branch.stable active (sub.thenDo CubeSub.weaken)⟩

/-- The complete wall, including the path coordinate, restricts to
    the chosen branch because its parameter is constant in that path. -/
def branchBoundary :
    Data.FibreBoundary (data := branchData data branch) (branchBase data branch active) extent where
  piece := {
    value := pieceAt data branch active boundary
    natural a b before after := Subtype.ext (boundary.piece.natural a b before after)
    congruent same before after := Subtype.ext (boundary.piece.congruent same before after) }
  path := {
    value := pathAt data branch active boundary
    natural a b before after := Subtype.ext (boundary.path.natural a b before after)
    congruent same before after := Subtype.ext (boundary.path.congruent same before after) }
  pathAt sub seen := Subtype.ext (boundary.pathAt sub seen)
  lower sub seen := Subtype.ext (boundary.lower sub seen)
  upper sub seen := Subtype.ext (boundary.upper sub seen)

theorem branchBoundary_pull {e : Nat} (sub : CubeSub d e)
    (after : branch.holds (data.baseOver.apply (data.Base.restrict base sub))) :
    (branchBoundary data branch active boundary).pull sub = branchBoundary data branch after (boundary.pull sub) := by
  apply eq_of_heq
  apply Data.FibreBoundary.heq_fields rfl rfl
  · exact fun _ _ _ => rfl
  · exact fun _ _ _ => rfl

def forgetPoint (point : Data.FibrePoint (data := branchData data branch) (branchBase data branch active)) :
    Data.FibrePoint (data := data) base where
  piece := point.piece.val
  path := point.path.val
  pathAt := congrArg Subtype.val point.pathAt
  lower := congrArg Subtype.val point.lower
  upper := congrArg Subtype.val point.upper

variable {cof : Cofibrations} (allowed : cof.allows extent)
  (extension : Data.FibreExtension (data := branchData data branch) (cof := cof))

abbrev extendBranch : Data.FibrePoint (data := data) base :=
  forgetPoint data branch active (extension.extend (branchBase data branch active) extent trivial allowed
    (branchBoundary data branch active boundary))

theorem pieceBoundary {e : Nat} (sub : CubeSub d e) (seen : extent.holds sub) :
    data.Part.restrict (extendBranch data branch active boundary allowed extension).piece sub = boundary.piece.value sub seen :=
  congrArg Subtype.val (extension.pieceBoundary (branchBase data branch active) extent trivial allowed
    (branchBoundary data branch active boundary) sub seen)

theorem pathBoundary {e : Nat} (sub : CubeSub d e) (seen : extent.holds sub) :
    data.Base.restrict (extendBranch data branch active boundary allowed extension).path sub.lift = boundary.path.value sub seen :=
  congrArg Subtype.val (extension.pathBoundary (branchBase data branch active) extent trivial allowed
    (branchBoundary data branch active boundary) sub seen)

theorem pieceNatural {e : Nat} (sub : CubeSub d e)
    (after : branch.holds (data.baseOver.apply (data.Base.restrict base sub))) :
    data.Part.restrict (extendBranch data branch active boundary allowed extension).piece sub =
      (extendBranch data branch after (boundary.pull sub) (cof.pull allowed sub) extension).piece := by
  have reads := extension.pieceNatural (branchBase data branch active) extent trivial allowed
    (branchBoundary data branch active boundary) sub True.intro
  rw [branchBoundary_pull data branch active boundary sub after] at reads
  exact congrArg Subtype.val reads

theorem pathNatural {e : Nat} (sub : CubeSub d e)
    (after : branch.holds (data.baseOver.apply (data.Base.restrict base sub))) :
    data.Base.restrict (extendBranch data branch active boundary allowed extension).path sub.lift =
      (extendBranch data branch after (boundary.pull sub) (cof.pull allowed sub) extension).path := by
  have reads := extension.pathNatural (branchBase data branch active) extent trivial allowed
    (branchBoundary data branch active boundary) sub True.intro
  rw [branchBoundary_pull data branch active boundary sub after] at reads
  exact congrArg Subtype.val reads

end Branch

section Patch

variable (branches : Bool → Face C)
  (coverage : ∀ {d : Nat} {value : C.At d}, face.holds value → ∃ side, (branches side).holds value)
  (disjoint : ∀ {d : Nat} {value : C.At d}, (branches false).holds value → (branches true).holds value → False)
  {cof : Cofibrations}
  (extensions : ∀ side, Data.FibreExtension (data := branchData data (branches side)) (cof := cof))

private def select {value : C.At d} (active : face.holds value) := Classical.choose (coverage active)

private theorem selected {value : C.At d} (active : face.holds value) :
    (branches (select branches coverage active)).holds value := Classical.choose_spec (coverage active)

include disjoint in
private theorem agrees {d : Nat} {value : C.At d} {left right : Bool}
    (before : (branches left).holds value) (after : (branches right).holds value) : left = right := by
  cases left <;> cases right
  · rfl
  · exact (disjoint before after).elim
  · exact (disjoint after before).elim
  · rfl

include disjoint in
private theorem select_natural {d e : Nat} (base : data.Base.At d) (sub : CubeSub d e)
    (active : face.holds (data.baseOver.apply base))
    (after : face.holds (data.baseOver.apply (data.Base.restrict base sub))) :
    select branches coverage active = select branches coverage after :=
  agrees branches disjoint ((data.baseOver.natural base sub) ▸
    (branches (select branches coverage active)).stable (selected branches coverage active) sub)
    (selected branches coverage after)

private def assembled {d : Nat} {base : data.Base.At d} {extent : Extent d}
    (active : face.holds (data.baseOver.apply base)) (allowed : cof.allows extent)
    (boundary : Data.FibreBoundary (data := data) base extent) : Data.FibrePoint (data := data) base :=
  let branch := select branches coverage active
  extendBranch data (branches branch) (selected branches coverage active) boundary allowed (extensions branch)

private theorem extend_equivalent {d : Nat} {base : data.Base.At d} {extent : Extent d} {left right : Bool}
    (same : left = right) (before : (branches left).holds (data.baseOver.apply base))
    (after : (branches right).holds (data.baseOver.apply base)) (allowed : cof.allows extent)
    (boundary : Data.FibreBoundary (data := data) base extent) :
    extendBranch data (branches left) before boundary allowed (extensions left) =
      extendBranch data (branches right) after boundary allowed (extensions right) := by
  subst right
  rfl

include disjoint in
private theorem assembled_after {d e : Nat} (base : data.Base.At d) (extent : Extent d)
    (active : face.holds (data.baseOver.apply base)) (allowed : cof.allows extent)
    (boundary : Data.FibreBoundary (data := data) base extent) (sub : CubeSub d e)
    (after : face.holds (data.baseOver.apply (data.Base.restrict base sub))) :
    let branch := select branches coverage active
    let atBranch : (branches branch).holds (data.baseOver.apply (data.Base.restrict base sub)) :=
      (data.baseOver.natural base sub) ▸ (branches branch).stable (selected branches coverage active) sub
    extendBranch data (branches branch) atBranch (boundary.pull sub) (cof.pull allowed sub) (extensions branch) =
      assembled data branches coverage extensions after (cof.pull allowed sub) (boundary.pull sub) := by
  dsimp only
  unfold assembled
  exact extend_equivalent data branches extensions (select_natural data branches coverage disjoint base sub active after)
    _ _ (cof.pull allowed sub) (boundary.pull sub)

/-- On a disjoint cover, patch two actual fibre extensions. Selection
    of the active branch is stable under every cubical restriction. -/
def assemble : Data.FibreExtension (data := data) (cof := cof) where
  extend _ _ active allowed boundary := assembled data branches coverage extensions active allowed boundary
  pieceBoundary _ _ active allowed boundary sub seen :=
    pieceBoundary data _ (selected branches coverage active) boundary allowed _ sub seen
  pathBoundary _ _ active allowed boundary sub seen :=
    pathBoundary data _ (selected branches coverage active) boundary allowed _ sub seen
  pieceNatural base extent active allowed boundary sub after := by
    let branch := select branches coverage active
    let atBranch : (branches branch).holds (data.baseOver.apply (data.Base.restrict base sub)) :=
      (data.baseOver.natural base sub) ▸ (branches branch).stable (selected branches coverage active) sub
    exact (pieceNatural data (branches branch) (selected branches coverage active) boundary allowed
      (extensions branch) sub atBranch).trans
      (congrArg Data.FibrePoint.piece (assembled_after data branches coverage disjoint extensions base extent active allowed boundary sub after))
  pathNatural base extent active allowed boundary sub after := by
    let branch := select branches coverage active
    let atBranch : (branches branch).holds (data.baseOver.apply (data.Base.restrict base sub)) :=
      (data.baseOver.natural base sub) ▸ (branches branch).stable (selected branches coverage active) sub
    exact (pathNatural data (branches branch) (selected branches coverage active) boundary allowed
      (extensions branch) sub atBranch).trans
      (congrArg Data.FibrePoint.path (assembled_after data branches coverage disjoint extensions base extent active allowed boundary sub after))

end Patch
end
end NatCubical.Glue.Sections.SignatureNativeDisjointGlueFibreExtension

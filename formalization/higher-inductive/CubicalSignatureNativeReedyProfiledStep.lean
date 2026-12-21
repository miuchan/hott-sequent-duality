import CubicalSignatureNativeReedyProfiledFilling

namespace NatCubical.Glue.Sections.SignatureNativeReedyProfiledStep

open BoundSides (CubeSub)
open PrincipalMatching (SortCategory Diagram DiagramMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open SignatureNativeRelativeReedyReplacement (Prefix relativeMatching actualMatching)
open SignatureNativeCoherentReedyKan (edgeFamily)
open SignatureNativeReedyProfiledFilling (inputDiagram inputOver profileOver over forget profileEdge profileFill box_profile ProfiledFilling)
open BrownMappingPaths (paths endpoint relativeLower relativeLowerUniform)

universe u

noncomputable section

variable {J : SortCategory.{u+1,u+1}} {shape : BrownDiagramMatching.Shape J}
  {original profiles inputs : Diagram.{u+1,u+1,u+1} J} {base : DiagramMap original profiles}
  (index : DiagramMap profiles inputs) {limit : Nat} (diagram : Prefix shape original profiles base limit)
  (profileKan : ∀ i, Kan Cofibrations.original (profileOver index i))

private abbrev fullEdge {i j : shape.Node} (edge : shape.Edge i j)
    (here : shape.rank i < limit) (next : shape.rank j < limit) :=
  edgeFamily (inputDiagram index diagram) edge here next

/-- Chosen fillings of the original input boxes through one rank,
    with naturality on every strict predecessor arrow. -/
structure Table (rank : Nat) where
  row : ∀ i, shape.rank i < rank → ∀ here : shape.rank i < limit, ProfiledFilling index diagram profileKan i here
  natural : ∀ {i j : shape.Node} (edge : shape.Edge i j) (atI : shape.rank i < rank) (atJ : shape.rank j < rank)
    (here : shape.rank i < limit) (next : shape.rank j < limit) {d : Nat}
    (box : Box (inputOver index diagram here) d) (ok : Cofibrations.original.allows box.extent),
    (diagram.move edge here next).apply ((row i atI here).filling.fill box ok) =
      (row j atJ next).filling.fill ((fullEdge index diagram edge here next).mapBox box) ok

variable {rank : Nat} (prior : Table index diagram profileKan rank)
  (keeps : ∀ {i j : shape.Node} (edge : shape.Edge i j), (profileEdge index edge).Preserves (profileKan i) (profileKan j))
  {i : shape.Node} (ready : shape.rank i ≤ rank) (here : shape.rank i < limit)

include ready in
private theorem below {j : shape.Node} (edge : shape.Edge i j) : shape.rank j < rank :=
  Nat.lt_of_lt_of_le (shape.descends edge) ready

include here in
private theorem there {j : shape.Node} (edge : shape.Edge i j) : shape.rank j < limit :=
  Nat.lt_trans (shape.descends edge) here

private abbrev target := relativeMatching diagram (Nat.le_of_lt here)

private abbrev matchMap := actualMatching diagram i here

private abbrev successor {j : shape.Node} (edge : shape.Edge i j) :=
  prior.row j (below ready edge) (there here edge)

variable {d : Nat} (box : Box (inputOver index diagram here) d) (ok : Cofibrations.original.allows box.extent)

private abbrev branchBox {j : shape.Node} (edge : shape.Edge i j) :=
  (fullEdge index diagram edge here (there here edge)).mapBox box

private abbrev branchLine {j : shape.Node} (edge : shape.Edge i j) :=
  (successor index diagram profileKan prior ready here edge).filling.fill (branchBox index diagram here box edge) ok

private theorem sameFilling {j : shape.Node} (atJ : shape.rank j < limit)
    (chosen : ProfiledFilling index diagram profileKan j atJ)
    {n : Nat} {one two : Box (inputOver index diagram atJ) n} (same : one = two)
    (oneOK : Cofibrations.original.allows one.extent) (twoOK : Cofibrations.original.allows two.extent) :
    chosen.filling.fill one oneOK = chosen.filling.fill two twoOK := by
  cases same
  rfl

private theorem sameProfileFilling (j : shape.Node) {n : Nat} {one two : Box (profileOver index j) n}
    (same : one = two) (oneOK : Cofibrations.original.allows one.extent) (twoOK : Cofibrations.original.allows two.extent) :
    (profileKan j).cchmFilling.fill one oneOK = (profileKan j).cchmFilling.fill two twoOK := by
  cases same
  rfl

private theorem branchComp {j k : shape.Node} (first : shape.Edge i j) (next : shape.Edge j k) :
    (fullEdge index diagram next (there here first) (there here (shape.compose first next))).mapBox
      (branchBox index diagram here box first) = branchBox index diagram here box (shape.compose first next) := by
  apply Box.ext_components
  · exact (inputs.compose (shape.arrow first) (shape.arrow next) box.parameter).trans
      (congrArg (fun arrow => (inputs.arrow arrow).apply box.parameter) (shape.arrow_compose first next).symm)
  · rfl
  · exact congrArg (fun move => move.apply box.cap) (diagram.comp first next here (there here first)
      (there here (shape.compose first next)))
  · intro n sub active _
    exact congrArg (fun move => move.apply (box.side.value sub active)) (diagram.comp first next here (there here first)
      (there here (shape.compose first next)))

include keeps in
private theorem profileComp {j : shape.Node} (edge : shape.Edge i j) :
    (over diagram (there here edge)).apply (branchLine index diagram profileKan prior ready here box ok edge) =
      (profiles.arrow (shape.arrow edge)).apply (profileFill index diagram profileKan here box ok) := by
  have fills := (successor index diagram profileKan prior ready here edge).profile (branchBox index diagram here box edge) ok
  have mapped := FamilyMap.Preserves.filling (profileEdge index edge) (keeps edge)
    (fun _ => ⟨.literal 0 false, rfl⟩) ((forget index diagram here).mapBox box) ok
  exact fills.trans ((sameProfileFilling index profileKan j
    (box_profile index diagram edge here (there here edge) box) ok ok).trans mapped.symm)

private def matchingLine : (target diagram here).At (d+1) :=
  ⟨(profileFill index diagram profileKan here box ok,
    ⟨branchLine index diagram profileKan prior ready here box ok, fun first next =>
      (prior.natural next (below ready first) (below ready (shape.compose first next))
        (there here first) (there here (shape.compose first next)) (branchBox index diagram here box first) ok).trans
        (sameFilling index diagram profileKan _ (successor index diagram profileKan prior ready here
          (shape.compose first next)) (branchComp index diagram here box first next) ok ok)⟩),
    funext fun slot => profileComp index diagram profileKan prior (@keeps) ready here box ok slot.2⟩

private theorem capReads :
    (matchMap diagram here).apply box.cap = (target diagram here).restrict
      (matchingLine index diagram profileKan prior (@keeps) ready here box ok) (CubeSub.close false) := by
  apply Subtype.ext
  refine Prod.ext (((profileKan i).cchmFilling.lower ((forget index diagram here).mapBox box) ok).symm) ?_
  apply Subtype.ext
  funext j edge
  exact ((successor index diagram profileKan prior ready here edge).filling.cap (branchBox index diagram here box edge) ok).symm

private def request : ((endpoint (target diagram here) false).pullback (matchMap diagram here)).At d :=
  ⟨(box.cap, matchingLine index diagram profileKan prior (@keeps) ready here box ok),
    (capReads index diagram profileKan prior (@keeps) ready here box ok).symm⟩

private def walls : Partial (paths (diagram.entry i here).total) box.extent :=
  ⟨box.side.value, box.side.natural, box.side.congruent⟩

private theorem wallsOver : CubeLifting.OnCube (relativeLower (matchMap diagram here))
    (request index diagram profileKan prior (@keeps) ready here box ok) (walls index diagram here box) := by
  intro n sub active
  apply Subtype.ext
  refine Prod.ext (box.lower sub active) ?_
  apply Subtype.ext
  refine Prod.ext (((profileKan i).cchmFilling.onSide ((forget index diagram here).mapBox box) ok sub active).symm) ?_
  apply Subtype.ext
  funext j edge
  exact ((successor index diagram profileKan prior ready here edge).filling.wall
    (branchBox index diagram here box edge) ok sub active).symm

variable (kan : Kan Cofibrations.original (matchMap diagram here))

private abbrev lift := (relativeLowerUniform (matchMap diagram here) kan).lifts box.extent ok
  (request index diagram profileKan prior (@keeps) ready here box ok) (walls index diagram here box)
  (wallsOver index diagram profileKan prior (@keeps) ready here box ok)

private theorem request_natural {n : Nat} (sub : CubeSub d n) :
    ((endpoint (target diagram here) false).pullback (matchMap diagram here)).restrict
        (request index diagram profileKan prior (@keeps) ready here box ok) sub =
      request index diagram profileKan prior (@keeps) ready here (box.pull sub) (Cofibrations.original.pull ok sub) := by
  apply Subtype.ext
  refine Prod.ext rfl ?_
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · exact ((profileKan i).cchmFilling.natural ((forget index diagram here).mapBox box) ok sub).trans
      (sameProfileFilling index profileKan i ((forget index diagram here).mapBox_pull box sub)
        (Cofibrations.original.pull ok sub) (Cofibrations.original.pull ok sub))
  · apply Subtype.ext
    funext j edge
    exact ((successor index diagram profileKan prior ready here edge).filling.natural
      (branchBox index diagram here box edge) ok sub).trans
      (sameFilling index diagram profileKan _ (successor index diagram profileKan prior ready here edge)
        ((fullEdge index diagram edge here (there here edge)).mapBox_pull box sub)
        (Cofibrations.original.pull ok sub) (Cofibrations.original.pull ok sub))

private theorem lift_natural {n : Nat} (sub : CubeSub d n) :
    (diagram.entry i here).total.restrict (lift index diagram profileKan prior (@keeps) ready here box ok kan).value sub.lift =
      (lift index diagram profileKan prior (@keeps) ready here (box.pull sub) (Cofibrations.original.pull ok sub) kan).value := by
  let uniform := relativeLowerUniform (matchMap diagram here) kan
  let source := request index diagram profileKan prior (@keeps) ready here box ok
  let face := walls index diagram here box
  have over0 : CubeLifting.OnCube (relativeLower (matchMap diagram here)) source face :=
    wallsOver index diagram profileKan prior (@keeps) ready here box ok
  let B := (endpoint (target diagram here) false).pullback (matchMap diagram here)
  have restricted : CubeLifting.OnCube (relativeLower (matchMap diagram here)) (B.restrict source sub) (face.pull sub) :=
    fun move hit => (over0 (sub.thenDo move) hit).trans (B.compose source sub move).symm
  have sameReq := request_natural index diagram profileKan prior (@keeps) ready here box ok sub
  have sameWalls : face.pull sub = walls index diagram here (box.pull sub) :=
    eq_of_heq (Partial.values_heq rfl fun _ _ _ => rfl)
  refine (uniform.natural ok source face over0 sub restricted).trans ?_
  generalize B.restrict source sub = parameter at *
  generalize face.pull sub = side at *
  cases sameReq
  cases sameWalls
  rfl

/-- Choose one new filling over the original input using only the
    local relative matching Kan operation. Prescribed lower-rank
    fillings can lie on a boundary that has no such operation. -/
def extendAt : ProfiledFilling index diagram profileKan i here where
  filling := {
    fill box ok := (lift index diagram profileKan prior (@keeps) ready here box ok kan).value
    parameter {d} box ok := (congrArg (fun point : ((endpoint (target diagram here) false).pullback
        (matchMap diagram here)).At d => (profileOver index i).apply point.val.2.val.1)
      (lift index diagram profileKan prior (@keeps) ready here box ok kan).over).trans
      ((profileKan i).cchmFilling.atParameter ((forget index diagram here).mapBox box) ok)
    cap box ok := congrArg (fun target => target.val.1) (lift index diagram profileKan prior (@keeps) ready here box ok kan).over
    wall box ok sub active := (lift index diagram profileKan prior (@keeps) ready here box ok kan).agrees sub active
    natural box ok sub := lift_natural index diagram profileKan prior (@keeps) ready here box ok kan sub }
  profile box ok := congrArg (fun target => target.val.2.val.1) (lift index diagram profileKan prior (@keeps) ready here box ok kan).over

theorem extendAt_branch {j : shape.Node} (edge : shape.Edge i j) :
    (diagram.move edge here (there here edge)).apply
        ((extendAt index diagram profileKan prior (@keeps) ready here kan).filling.fill box ok) =
      branchLine index diagram profileKan prior ready here box ok edge :=
  congrArg (fun target => target.val.2.val.2.val edge) (lift index diagram profileKan prior (@keeps) ready here box ok kan).over

end
end NatCubical.Glue.Sections.SignatureNativeReedyProfiledStep

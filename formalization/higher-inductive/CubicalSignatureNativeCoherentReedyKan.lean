import CubicalSignatureNativeRelativeReedyReplacement

namespace NatCubical.Glue.Sections.SignatureNativeCoherentReedyKan

open BoundSides (CubeSub)
open PrincipalMatching (SortCategory Diagram DiagramMap)
open SignatureNativeRelativeReedyReplacement (Prefix relativeMatching actualMatching)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths endpoint relativeLower relativeLowerUniform)
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {J : SortCategory.{u+1,u+1}} {shape : BrownDiagramMatching.Shape J}
  {original arities : Diagram.{u+1,u+1,u+1} J} {base : DiagramMap original arities}
  {limitRank : Nat} (diagram : Prefix shape original arities base limitRank)

private abbrev A (i : shape.Node) (atI : shape.rank i < limitRank) := (diagram.entry i atI).total
private abbrev over (i : shape.Node) (atI : shape.rank i < limitRank) := (diagram.entry i atI).over

def edgeFamily {i j : shape.Node} (edge : shape.Edge i j)
    (atI : shape.rank i < limitRank) (atJ : shape.rank j < limitRank) :
    FamilyMap (over diagram i atI) (over diagram j atJ) (arities.arrow (shape.arrow edge)) :=
  ⟨diagram.move edge atI atJ, fun point => congrArg (fun map => map.apply point) (diagram.over edge atI atJ)⟩

private theorem boxCompose {i j k : shape.Node} (first : shape.Edge i j) (next : shape.Edge j k)
    (atI : shape.rank i < limitRank) (atJ : shape.rank j < limitRank) (atK : shape.rank k < limitRank)
    {d : Nat} (box : Box (over diagram i atI) d) :
    (edgeFamily diagram next atJ atK).mapBox ((edgeFamily diagram first atI atJ).mapBox box) =
      (edgeFamily diagram (shape.compose first next) atI atK).mapBox box := by
  apply Box.ext_components
  · exact (arities.compose (shape.arrow first) (shape.arrow next) box.parameter).trans
      (congrArg (fun arrow => (arities.arrow arrow).apply box.parameter) (shape.arrow_compose first next).symm)
  · rfl
  · exact congrArg (fun move => move.apply box.cap) (diagram.comp first next atI atJ atK)
  · intro e sub active _
    exact congrArg (fun move => move.apply (box.side.value sub active)) (diagram.comp first next atI atJ atK)

/-- A chosen whole filler, with actual cap and side readbacks. The
    operation commutes with every exterior substitution. -/
structure Filling (i : shape.Node) (atI : shape.rank i < limitRank) where
  fill : ∀ {d} (box : Box (over diagram i atI) d), Cofibrations.original.allows box.extent → (A diagram i atI).At (d+1)
  parameter : ∀ {d} (box : Box (over diagram i atI) d) (ok : Cofibrations.original.allows box.extent),
    (over diagram i atI).apply (fill box ok) = box.parameter
  cap : ∀ {d} (box : Box (over diagram i atI) d) (ok : Cofibrations.original.allows box.extent),
    (A diagram i atI).restrict (fill box ok) (CubeSub.close false) = box.cap
  wall : ∀ {d e} (box : Box (over diagram i atI) d) (ok : Cofibrations.original.allows box.extent)
      (sub : CubeSub d e) (active : box.extent.holds sub),
    (A diagram i atI).restrict (fill box ok) sub.lift = box.side.value sub active
  natural : ∀ {d e} (box : Box (over diagram i atI) d) (ok : Cofibrations.original.allows box.extent)
      (sub : CubeSub d e),
    (A diagram i atI).restrict (fill box ok) sub.lift = fill (box.pull sub) (Cofibrations.original.pull ok sub)

private theorem Filling.fill_eq {i : shape.Node} {atI : shape.rank i < limitRank}
    (choice : Filling diagram i atI) {d : Nat} {first next : Box (over diagram i atI) d}
    (same : first = next) (firstOk : Cofibrations.original.allows first.extent)
    (nextOk : Cofibrations.original.allows next.extent) :
    choice.fill first firstOk = choice.fill next nextOk := by
  cases same
  rfl

/-- Extract the upper composition of a coherent whole filler. -/
def Filling.toKan {i : shape.Node} {atI : shape.rank i < limitRank}
    (choice : Filling diagram i atI) : Kan Cofibrations.original (over diagram i atI) where
  compose box ok := (A diagram i atI).restrict (choice.fill box ok) (CubeSub.close true)
  atUpper box ok := ((over diagram i atI).natural (choice.fill box ok) (CubeSub.close true)).symm.trans
    (congrArg (fun parameter => (arities.carrier (shape.sort i)).restrict parameter (CubeSub.close true))
      (choice.parameter box ok))
  natural box ok sub :=
    (Box.end_restrict (choice.fill box ok) sub true).trans
      (congrArg (fun value => (A diagram i atI).restrict value (CubeSub.close true)) (choice.natural box ok sub))
  full box ok active := by
    let value := choice.fill box ok
    have exactSide := choice.wall box ok CubeSub.identity active
    have ident := (congrArg ((A diagram i atI).restrict value) (cube_lift_identity _)).trans
      ((A diagram i atI).identity value)
    exact congrArg (fun line => (A diagram i atI).restrict line (CubeSub.close true)) (ident.symm.trans exactSide)

private structure Table (rank : Nat) where
  operation : ∀ i, shape.rank i < rank → ∀ atI : shape.rank i < limitRank, Filling diagram i atI
  compatible : ∀ {i j} (edge : shape.Edge i j) (belowI : shape.rank i < rank) (belowJ : shape.rank j < rank)
    (atI : shape.rank i < limitRank) (atJ : shape.rank j < limitRank) {d : Nat}
    (box : Box (over diagram i atI) d) (ok : Cofibrations.original.allows box.extent),
    (diagram.move edge atI atJ).apply ((operation i belowI atI).fill box ok) =
      (operation j belowJ atJ).fill ((edgeFamily diagram edge atI atJ).mapBox box) ok

variable (matchingKan : ∀ i (atI : shape.rank i < limitRank),
  Kan Cofibrations.original (actualMatching diagram i atI))

section AtNode

variable {rank : Nat} (prior : Table diagram rank) {i : shape.Node}
  (ready : shape.rank i ≤ rank) (atI : shape.rank i < limitRank)

include ready in
private theorem below {j : shape.Node} (edge : shape.Edge i j) : shape.rank j < rank :=
  Nat.lt_of_lt_of_le (shape.descends edge) ready

include atI in
private theorem present {j : shape.Node} (edge : shape.Edge i j) : shape.rank j < limitRank :=
  Nat.lt_trans (shape.descends edge) atI

variable {d : Nat} (box : Box (over diagram i atI) d) (ok : Cofibrations.original.allows box.extent)

private abbrev nextBox {j : shape.Node} (edge : shape.Edge i j) :=
  (edgeFamily diagram edge atI (present atI edge)).mapBox box

private abbrev nextFill {j : shape.Node} (edge : shape.Edge i j) :=
  prior.operation j (below ready edge) (present atI edge)

private abbrev nextValue {j : shape.Node} (edge : shape.Edge i j) :=
  (nextFill diagram prior ready atI edge).fill (nextBox diagram atI box edge) ok

private abbrev realized := actualMatching diagram i atI

private def matchingLine : (SignatureNativeRelativeReedyReplacement.relativeMatching diagram (Nat.le_of_lt atI)).At (d+1) :=
  ⟨(box.parameter, ⟨nextValue diagram prior ready atI box ok, fun first next =>
      (prior.compatible next (below ready first) (below ready (shape.compose first next)) (present atI first)
        (present atI (shape.compose first next)) (nextBox diagram atI box first) ok).trans
        (Filling.fill_eq diagram (nextFill diagram prior ready atI (shape.compose first next))
          (boxCompose diagram first next atI (present atI first) (present atI (shape.compose first next)) box) ok ok)⟩),
    funext fun slot => (nextFill diagram prior ready atI slot.2).parameter (nextBox diagram atI box slot.2) ok⟩

private theorem matchingCap :
    (realized diagram atI).apply box.cap =
      (SignatureNativeRelativeReedyReplacement.relativeMatching diagram (Nat.le_of_lt atI)).restrict
        (matchingLine diagram prior ready atI box ok) (CubeSub.close false) := by
  apply Subtype.ext
  refine Prod.ext box.capAt ?_
  apply Subtype.ext
  funext j edge
  exact ((nextFill diagram prior ready atI edge).cap (nextBox diagram atI box edge) ok).symm

private def lowerInput :
    ((endpoint (SignatureNativeRelativeReedyReplacement.relativeMatching diagram (Nat.le_of_lt atI)) false).pullback
      (realized diagram atI)).At d :=
  ⟨(box.cap, matchingLine diagram prior ready atI box ok), (matchingCap diagram prior ready atI box ok).symm⟩

private def outerWalls : Partial (paths (A diagram i atI)) box.extent :=
  ⟨box.side.value, box.side.natural, box.side.congruent⟩

private theorem outerOver :
    CubeLifting.OnCube (relativeLower (realized diagram atI)) (lowerInput diagram prior ready atI box ok)
      (outerWalls diagram atI box) := by
  intro e sub active
  apply Subtype.ext
  refine Prod.ext (box.lower sub active) ?_
  apply Subtype.ext
  refine Prod.ext (box.sideAt sub active) ?_
  apply Subtype.ext
  funext j edge
  exact ((nextFill diagram prior ready atI edge).wall (nextBox diagram atI box edge) ok sub active).symm

private abbrev nativeUniform := relativeLowerUniform (realized diagram atI) (matchingKan i atI)
private abbrev nextLift := (nativeUniform diagram matchingKan atI).lifts box.extent ok
  (lowerInput diagram prior ready atI box ok) (outerWalls diagram atI box) (outerOver diagram prior ready atI box ok)

private theorem lowerInput_pull {e : Nat} (sub : CubeSub d e) :
    ((endpoint (SignatureNativeRelativeReedyReplacement.relativeMatching diagram (Nat.le_of_lt atI)) false).pullback
      (realized diagram atI)).restrict (lowerInput diagram prior ready atI box ok) sub =
    lowerInput diagram prior ready atI (box.pull sub) (Cofibrations.original.pull ok sub) := by
  apply Subtype.ext
  refine Prod.ext rfl ?_
  apply Subtype.ext
  refine Prod.ext rfl ?_
  apply Subtype.ext
  funext j edge
  exact ((nextFill diagram prior ready atI edge).natural (nextBox diagram atI box edge) ok sub).trans
    (Filling.fill_eq diagram (nextFill diagram prior ready atI edge)
      ((edgeFamily diagram edge atI (present atI edge)).mapBox_pull box sub)
      (Cofibrations.original.pull ok sub) (Cofibrations.original.pull ok sub))

private theorem walls_pull {e : Nat} (sub : CubeSub d e) :
    (outerWalls diagram atI box).pull sub = outerWalls diagram atI (box.pull sub) :=
  eq_of_heq (Partial.values_heq rfl fun _ _ _ => rfl)

private theorem fill_pull {e : Nat} (sub : CubeSub d e) :
    (A diagram i atI).restrict (nextLift diagram matchingKan prior ready atI box ok).value sub.lift =
      (nextLift diagram matchingKan prior ready atI (box.pull sub) (Cofibrations.original.pull ok sub)).value := by
  let uniform := nativeUniform diagram matchingKan atI
  have agrees := lowerInput_pull diagram prior ready atI box ok sub
  have walls := walls_pull diagram atI box sub
  have restricted : CubeLifting.OnCube (relativeLower (realized diagram atI))
      (((endpoint (SignatureNativeRelativeReedyReplacement.relativeMatching diagram (Nat.le_of_lt atI)) false).pullback
        (realized diagram atI)).restrict (lowerInput diagram prior ready atI box ok) sub)
      ((outerWalls diagram atI box).pull sub) := fun next active =>
    ((outerOver diagram prior ready atI box ok) (sub.thenDo next) active).trans
      ((((endpoint (SignatureNativeRelativeReedyReplacement.relativeMatching diagram (Nat.le_of_lt atI)) false).pullback
        (realized diagram atI))).compose (lowerInput diagram prior ready atI box ok) sub next).symm
  have first := uniform.natural ok _ _ (outerOver diagram prior ready atI box ok) sub restricted
  refine first.trans ?_
  generalize oldInput : ((endpoint (SignatureNativeRelativeReedyReplacement.relativeMatching diagram (Nat.le_of_lt atI)) false).pullback
    (realized diagram atI)).restrict (lowerInput diagram prior ready atI box ok) sub = src at *
  generalize oldWalls : (outerWalls diagram atI box).pull sub = wall at *
  cases agrees
  cases walls
  rfl

private def nextOperation : Filling diagram i atI where
  fill box ok := (nextLift diagram matchingKan prior ready atI box ok).value
  parameter box ok := congrArg (fun target => target.val.2.val.1) (nextLift diagram matchingKan prior ready atI box ok).over
  cap box ok := congrArg (fun target => target.val.1) (nextLift diagram matchingKan prior ready atI box ok).over
  wall box ok sub active := (nextLift diagram matchingKan prior ready atI box ok).agrees sub active
  natural box ok sub := fill_pull diagram matchingKan prior ready atI box ok sub

private theorem next_preserves {j : shape.Node} (edge : shape.Edge i j) :
    (diagram.move edge atI (present atI edge)).apply ((nextOperation diagram matchingKan prior ready atI).fill box ok) =
      nextValue diagram prior ready atI box ok edge :=
  congrArg (fun target => target.val.2.val.2.val edge) (nextLift diagram matchingKan prior ready atI box ok).over

end AtNode

section Build

private def empty : Table diagram 0 where
  operation i absent _ := (Nat.not_lt_zero (shape.rank i) absent).elim
  compatible {i _} _ absent _ _ _ _ _ := (Nat.not_lt_zero (shape.rank i) absent).elim

variable {rank : Nat} (prior : Table diagram rank)

private def step (i : shape.Node) (now : shape.rank i < rank+1) (atI : shape.rank i < limitRank) :
    Filling diagram i atI :=
  if old : shape.rank i < rank then prior.operation i old atI
  else nextOperation diagram matchingKan prior (Nat.lt_succ_iff.mp now) atI

private theorem step_old (i : shape.Node) (now : shape.rank i < rank+1) (old : shape.rank i < rank)
    (atI : shape.rank i < limitRank) :
    step diagram matchingKan prior i now atI = prior.operation i old atI :=
  dite_eq_left old

private theorem step_new (i : shape.Node) (now : shape.rank i < rank+1) (fresh : ¬ shape.rank i < rank)
    (atI : shape.rank i < limitRank) :
    step diagram matchingKan prior i now atI = nextOperation diagram matchingKan prior (Nat.lt_succ_iff.mp now) atI :=
  dite_eq_right fresh

private def addRank : Table diagram (rank+1) where
  operation := step diagram matchingKan prior
  compatible {i j} edge readyI readyJ atI atJ {d} box ok := by
    have lower := Nat.lt_of_lt_of_le (shape.descends edge) (Nat.lt_succ_iff.mp readyI)
    rw [step_old diagram matchingKan prior j readyJ lower atJ]
    by_cases already : shape.rank i < rank
    · rw [step_old diagram matchingKan prior i readyI already atI]
      exact prior.compatible edge already lower atI atJ box ok
    · rw [step_new diagram matchingKan prior i readyI already atI]
      exact next_preserves diagram matchingKan prior (Nat.lt_succ_iff.mp readyI) atI box ok edge

private def build : (rank : Nat) → Table diagram rank
  | 0 => empty diagram
  | rank+1 => addRank diagram matchingKan (build rank)

abbrev filling (i : shape.Node) (atI : shape.rank i < limitRank) : Filling diagram i atI :=
  (build diagram matchingKan limitRank).operation i atI atI

/-- Choose the vertex Kan operations together. Every box is filled
    against the whole previously chosen trajectories of its proper
    successors. -/
def kan (i : shape.Node) (atI : shape.rank i < limitRank) : Kan Cofibrations.original (over diagram i atI) :=
  (filling diagram matchingKan i atI).toKan

/-- Every actual refinement in the assembled relative diagram
    preserves the chosen Kan operation, and even the whole filler
    used to define it. -/
theorem preserves {i j : shape.Node} (edge : shape.Edge i j) (atI : shape.rank i < limitRank)
    (atJ : shape.rank j < limitRank) :
    (edgeFamily diagram edge atI atJ).Preserves (kan diagram matchingKan i atI) (kan diagram matchingKan j atJ) := by
  intro d box ok
  let line := (filling diagram matchingKan i atI).fill box ok
  exact ((diagram.move edge atI atJ).natural line (CubeSub.close true)).symm.trans
    (congrArg (fun value => (A diagram j atJ).restrict value (CubeSub.close true))
      ((build diagram matchingKan limitRank).compatible edge atI atJ atI atJ box ok))

end Build

end
end NatCubical.Glue.Sections.SignatureNativeCoherentReedyKan

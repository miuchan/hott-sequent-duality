import CubicalRussellConnectionGlue

namespace NatCubical.Glue.Sections.Russell

open BoundSides (CubeSub)

universe u

namespace NaturalTypeLine

section NamedCode

variable {n m : Nat} (line : NaturalTypeLine (representable n) (representable m))
variable (ambient : RussellCode.{u} m)

def reversedName {e : Nat} (parameter : (representable n).At e) :
    (representable m).At (e+1) :=
  (representable m).restrict (line.line parameter) (reverseLineSub e)

theorem reversedName_natural {e f : Nat} (parameter : (representable n).At e) (sub : CubeSub e f) :
    (representable m).restrict (reversedName line parameter) sub.lift =
      reversedName line ((representable n).restrict parameter sub) :=
  (restrict_reverseLine_lift (representable m) (line.line parameter) sub).trans
    (congrArg (fun point => (representable m).restrict point (reverseLineSub f)) (line.natural parameter sub))

def reversedWall (extent : Extent n) : Wall russellUniverse.{u} extent where
  value sub _ := ambient.classify.apply (reversedName line (Quot.mk _ sub))
  natural sub next _ _ :=
    (ambient.classify.natural (reversedName line (Quot.mk _ sub)) next.lift).trans
      (congrArg ambient.classify.apply (reversedName_natural line (Quot.mk _ sub) next))
  congruent same _ _ := congrArg (fun parameter => ambient.classify.apply (reversedName line parameter)) (Quot.sound same)

private theorem classify_endpoint {e : Nat} (side : Bool) (parameter : (representable n).At e) :
    (line.endType ambient side).classify.apply parameter =
      ambient.classify.apply ((line.endMap side).apply parameter) := by
  change (ambient.reindex (line.endMap side)).reindex (nameMap parameter) =
    ambient.reindex (nameMap ((line.endMap side).apply parameter))
  exact (ambient.reindex_compose (line.endMap side) (nameMap parameter)).trans
    (congrArg ambient.reindex (nameMap_natural (line.endMap side) parameter))

theorem reversedWall_endpoint (extent : Extent n) {e : Nat} (sub : CubeSub n e)
    (visible : extent.holds sub) (side : Bool) :
    ((reversedWall line ambient extent).endpoint side).value sub visible =
      russellUniverse.restrict (line.endType ambient (!side)) sub := by
  let parameter : (representable n).At e := Quot.mk _ sub
  change russellUniverse.restrict (ambient.classify.apply (reversedName line parameter)) (CubeSub.close side) =
    (line.endType ambient (!side)).classify.apply parameter
  exact (ambient.classify.natural (reversedName line parameter) (CubeSub.close side)).trans
    ((congrArg ambient.classify.apply (restrict_reverseLine_close (representable m) (line.line parameter) side)).trans
      (classify_endpoint line ambient (!side) parameter).symm)

def reversedComposition (cap : RussellCode.{u} n) (atCap : line.endType ambient true = cap)
    (extent : Extent n) (allowed : Cofibrations.original.allows extent)
    (test : ∀ {e} (sub : CubeSub n e), Decidable (extent.holds sub)) : CompositionInput.{u} n where
  cap := cap
  extent := extent
  allowed := allowed
  test := test
  side := reversedWall line ambient extent
  lower sub visible := (reversedWall_endpoint line ambient extent sub visible false).trans
    (congrArg (fun code => russellUniverse.restrict code sub) atCap)

theorem reversedComposition_onSide (cap : RussellCode.{u} n) (atCap : line.endType ambient true = cap)
    (extent : Extent n) (allowed : Cofibrations.original.allows extent)
    (test : ∀ {e} (sub : CubeSub n e), Decidable (extent.holds sub))
    {e : Nat} (sub : CubeSub n e) (visible : extent.holds sub) :
    russellUniverse.restrict (reversedComposition line ambient cap atCap extent allowed test).strictComposeCode sub =
      russellUniverse.restrict (line.endType ambient false) sub :=
  ((reversedComposition line ambient cap atCap extent allowed test).strictComposeCode_onSide sub visible).trans
    (reversedWall_endpoint line ambient extent sub visible true)

private def reversedWallSites (extent : Extent n) : Wall (representable m) extent where
  value sub _ := reversedName line (Quot.mk _ sub)
  natural sub next _ _ := reversedName_natural line (Quot.mk _ sub) next
  congruent same _ _ := congrArg (reversedName line) (Quot.sound same)

def wallSites (extent : Extent n) (test : ∀ {e} (sub : CubeSub n e), Decidable (extent.holds sub)) :
    Map extent.cylinder.asFace.context (representable m) :=
  (reversedWallSites line extent).lineMap test

private theorem reversedWall_codes (extent : Extent n)
    (test : ∀ {e} (sub : CubeSub n e), Decidable (extent.holds sub)) :
    (reversedWall line ambient extent).lineMap test = (wallSites line extent test).thenMap ambient.classify := by
  apply Map.equal_of_apply_eq
  intro e parameter
  rcases parameter with ⟨name, visible⟩
  induction name using Quot.ind with
  | mk sub =>
    refine ((reversedWall line ambient extent).lineMap_mk test sub visible).trans ?_
    refine (ambient.classify.natural _ _).trans ?_
    exact (congrArg ambient.classify.apply ((reversedWallSites line extent).lineMap_mk test sub visible)).symm

theorem wallSites_lineAt (extent : Extent n)
    (test : ∀ {e} (sub : CubeSub n e), Decidable (extent.holds sub))
    {e : Nat} (parameter : extent.asFace.context.At e) :
    (wallSites line extent test).apply (extent.lineAt parameter) = reversedName line parameter.val := by
  rcases parameter with ⟨name, visible⟩
  induction name using Quot.ind with
  | mk sub => exact (reversedWallSites line extent).lineMap_line test sub visible

section Interpretation

variable (cap : RussellCode.{u} n) (atCap : line.endType ambient true = cap)
variable (extent : Extent n) (allowed : Cofibrations.original.allows extent)
variable (test : ∀ {e} (sub : CubeSub n e), Decidable (extent.holds sub))

abbrev reversedInput := reversedComposition line ambient cap atCap extent allowed test

theorem wallType_eq :
    (reversedInput line ambient cap atCap extent allowed test).lineType =
      ambient.reindex (wallSites line extent test) := by
  refine (congrArg decodeFibrant (reversedWall_codes line ambient extent test)).trans ?_
  refine (decodeFibrant_reindex ambient.classify (wallSites line extent test)).symm.trans ?_
  exact congrArg (fun ty : RussellCode.{u} m => ty.reindex (wallSites line extent test)) (decodeFibrant_classify ambient)

def wallInclude :
    FamilyMap (reversedInput line ambient cap atCap extent allowed test).lineType.family.projection
      ambient.family.projection (wallSites line extent test) :=
  ambient.family.realizedMap (wallSites line extent test)
    (congrArg Fibrant.family (wallType_eq line ambient cap atCap extent allowed test).symm)

theorem wallInclude_preserves :
    (wallInclude line ambient cap atCap extent allowed test).Preserves
      (reversedInput line ambient cap atCap extent allowed test).lineType.kan ambient.kan :=
  ambient.realized_preserves (wallSites line extent test) (wallType_eq line ambient cap atCap extent allowed test)

section Piece

variable {e : Nat} (piece : (reversedInput line ambient cap atCap extent allowed test).upperType.family.total.At e)

def ambientPiece : ambient.family.total.At e :=
  (wallInclude line ambient cap atCap extent allowed test).value.apply ((reversedInput line ambient cap atCap extent allowed test).fromUpper.value.apply piece)

theorem ambientPiece_at :
    (ambientPiece line ambient cap atCap extent allowed test piece).1 =
      (representable m).restrict (line.line piece.1.val) (CubeSub.close false) := by
  let contextMap := wallSites line extent test
  let name := extent.lineAt piece.1
  let reversed := reversedName line piece.1.val
  let source :=  (reversedInput line ambient cap atCap extent allowed test).fromUpper.value.apply piece
  exact ((wallInclude line ambient cap atCap extent allowed test).over source).trans
    ((congrArg contextMap.apply ((reversedInput line ambient cap atCap extent allowed test).upperMember_at piece)).trans
      ((contextMap.natural name (CubeSub.close true)).symm.trans
        ((congrArg (fun point => (representable m).restrict point (CubeSub.close true))
          (wallSites_lineAt line extent test piece.1)).trans
          (restrict_reverseLine_close (representable m) (line.line piece.1.val) true))))

/-- The forward map used by the normalized Glue is the actual forward
    transport in the ambient line once its selected source is decoded. -/
theorem transported_decoded :
    (wallInclude line ambient cap atCap extent allowed test).value.apply ((reversedInput line ambient cap atCap extent allowed test).transported piece) =
      ambient.kan.lineForward (line.line piece.1.val)
        (ambientPiece line ambient cap atCap extent allowed test piece)
        (ambientPiece_at line ambient cap atCap extent allowed test piece) := by
  let contextMap := wallSites line extent test
  let name := extent.lineAt piece.1
  let source := (reversedInput line ambient cap atCap extent allowed test).fromUpper.value.apply piece
  let picture := ambientPiece line ambient cap atCap extent allowed test piece
  have endpoints : picture.1 = (representable m).restrict (contextMap.apply name) (CubeSub.close true) :=
    ((wallInclude line ambient cap atCap extent allowed test).over source).trans
      ((congrArg contextMap.apply ((reversedInput line ambient cap atCap extent allowed test).upperMember_at piece)).trans (contextMap.natural name _).symm)
  refine (FamilyMap.Preserves.lineBackward (wallInclude line ambient cap atCap extent allowed test) (wallInclude_preserves line ambient cap atCap extent allowed test)
    name source ((reversedInput line ambient cap atCap extent allowed test).upperMember_at piece) endpoints).trans ?_
  have original : (representable m).restrict (contextMap.apply name) (reverseLineSub e) = line.line piece.1.val :=
    (congrArg (fun point => (representable m).restrict point (reverseLineSub e)) (wallSites_lineAt line extent test piece.1)).trans
      (restrict_reverseLine_twice (representable m) (line.line piece.1.val))
  exact ambient.kan.lineForward_congr original picture _ _

theorem glueForward_decoded (active : extent.asFace.holds ((reversedInput line ambient cap atCap extent allowed test).glueData.forward.apply piece).1) :
    (wallInclude line ambient cap atCap extent allowed test).value.apply ((reversedInput line ambient cap atCap extent allowed test).embedLower ((reversedInput line ambient cap atCap extent allowed test).glueData.forward.apply piece) active) =
      ambient.kan.lineForward (line.line piece.1.val)
        (ambientPiece line ambient cap atCap extent allowed test piece)
        (ambientPiece_at line ambient cap atCap extent allowed test piece) :=
  (congrArg (wallInclude line ambient cap atCap extent allowed test).value.apply ((reversedInput line ambient cap atCap extent allowed test).embedLower_forward piece active)).trans
    (transported_decoded line ambient cap atCap extent allowed test piece)

end Piece

end Interpretation


end NamedCode
end NaturalTypeLine

namespace StrictJoinSquare

variable {d : Nat} (A B : RussellCode.{u} d)
variable (path : (pathOfCodes A B).Member (genericCube d))

private def endpointTest (sub : CubeSub (d+1) e) : Decidable ((uaExtent d).holds sub) :=
  @instDecidableOr _ _ (Extent.newestDecidable false sub) (Extent.newestDecidable true sub)

private def squareTest (sub : CubeSub ((d+1)+1) e) : Decidable ((JoinSquare.extent d).holds sub) :=
  @instDecidableOr _ _ (endpointTest (exteriorMap sub)) (Extent.newestDecidable true sub)

def input : CompositionInput.{u} ((d+1)+1) :=
  NaturalTypeLine.reversedComposition (JoinSquare.line d) path.value (JoinSquare.target B)
    (JoinSquare.target_eq A B path) (JoinSquare.extent d) (JoinSquare.squareAllowed d) squareTest

/-- The literal two-face transport-normalized Glue code at j = 0. -/
def bottomInput : CompositionInput.{u} (d+1) :=
  NaturalTypeLine.reversedComposition (JoinLine.naturalLine d) path.value (uaBase B)
    (JoinLine.targetType A B path) (uaExtent d)
    (Cofibrations.original.union (Extent.newest_allowed d false) (Extent.newest_allowed d true)) endpointTest

def code : RussellCode.{u} ((d+1)+1) := (input A B path).strictComposeCode

def bottomCode : RussellCode.{u} (d+1) := (bottomInput A B path).strictComposeCode

private theorem drop_j (d : Nat) (side : Bool) :
    (cubeMap (CubeSub.close side : CubeSub ((d+1)+1) (d+1))).thenMap (uaExterior (d+1)) =
      Map.identityMap (representable (d+1)) :=
  (cubeMap_compose CubeSub.weaken (CubeSub.close side)).symm.trans
    ((congrArg cubeMap (weaken_close (d+1) side)).trans (cubeMap_identity (d+1)))

private theorem reindex_j (base : RussellCode.{u} (d+1)) (side : Bool) :
    (base.reindex (uaExterior (d+1))).reindex (cubeMap (CubeSub.close side)) = base :=
  (base.reindex_compose (uaExterior (d+1)) (cubeMap (CubeSub.close side))).trans
    ((congrArg base.reindex (drop_j d side)).trans base.reindex_identity)

theorem extent_bottom (d : Nat) :
    (JoinSquare.extent d).pull (CubeSub.close false) = uaExtent d := by
  apply Extent.ext_holds
  intro e sub
  change ((uaExtent d).holds (exteriorMap ((CubeSub.close false).thenDo sub)) ∨
    (Extent.newest (d+1) true).holds ((CubeSub.close false).thenDo sub)) ↔ (uaExtent d).holds sub
  rw [exteriorMap_close]
  exact ⟨fun both => both.resolve_right (Extent.newest_true_after_false sub), Or.inl⟩

theorem input_bottom :
    (input A B path).pull (CubeSub.close false) = bottomInput A B path := by
  refine CompositionInput.equal_components (first := (input A B path).pull (CubeSub.close false))
    (next := bottomInput A B path) (reindex_j (uaBase B) false) (extent_bottom d) ?_
  intro e sub first next
  let pre : (representable ((d+1)+1)).At e := Quot.mk _ ((CubeSub.close false).thenDo sub)
  let post : (representable (d+1)).At e := Quot.mk _ sub
  have there : (uaExterior (d+1)).apply pre = post :=
    congrArg (Quot.mk _) (exteriorMap_close false sub)
  exact congrArg (fun place => path.value.classify.apply
    ((representable (d+1)).restrict ((JoinLine.naturalLine d).line place) (reverseLineSub e))) there

/-- This equality compares literal code fibres even at the proper
    cubes of the bottom face. -/
theorem code_bottom :
    russellUniverse.restrict (code A B path) (CubeSub.close false) = bottomCode A B path :=
  ((input A B path).strictComposeCode_pull (CubeSub.close false)).trans
    (congrArg CompositionInput.strictComposeCode (input_bottom A B path))

theorem code_top :
    russellUniverse.restrict (code A B path) (CubeSub.close true) = path.value := by
  have active : (JoinSquare.extent d).holds (CubeSub.close true) :=
    Or.inr (Extent.newest_close_active (d+1) true)
  exact (NaturalTypeLine.reversedComposition_onSide (JoinSquare.line d) path.value (JoinSquare.target B)
    (JoinSquare.target_eq A B path) (JoinSquare.extent d) (JoinSquare.squareAllowed d) squareTest
    (CubeSub.close true) active).trans
      ((congrArg (fun source => russellUniverse.restrict source (CubeSub.close true))
        (JoinSquare.source_eq A B path)).trans (reindex_j path.value true))

private theorem code_i_visible (side : Bool) :
    (JoinSquare.extent d).holds ((CubeSub.close side : CubeSub (d+1) d).lift) := by
  have active : (Extent.newest d side).holds (exteriorMap ((CubeSub.close side : CubeSub (d+1) d).lift)) := by
    cases side <;> rfl
  cases side
  · exact Or.inl (Or.inl active)
  · exact Or.inl (Or.inr active)

theorem code_i (side : Bool) :
    russellUniverse.restrict (code A B path) ((CubeSub.close side : CubeSub (d+1) d).lift) =
      (if side then B else A).reindex (uaExterior d) := by
  let cut : CubeSub ((d+1)+1) (d+1) := (CubeSub.close side : CubeSub (d+1) d).lift
  have drop : (cubeMap cut).thenMap (uaExterior (d+1)) =
      (uaExterior d).thenMap (cubeMap (CubeSub.close side)) :=
    (cubeMap_compose CubeSub.weaken cut).symm.trans
      ((congrArg cubeMap (weaken_lift (CubeSub.close side : CubeSub (d+1) d))).trans
        (cubeMap_compose (CubeSub.close side) CubeSub.weaken))
  refine (NaturalTypeLine.reversedComposition_onSide (JoinSquare.line d) path.value (JoinSquare.target B)
    (JoinSquare.target_eq A B path) (JoinSquare.extent d) (JoinSquare.squareAllowed d) squareTest cut
      (code_i_visible side)).trans ?_
  refine (congrArg (fun source => russellUniverse.restrict source cut) (JoinSquare.source_eq A B path)).trans ?_
  exact (path.value.reindex_compose (uaExterior (d+1)) (cubeMap cut)).trans
    ((congrArg path.value.reindex drop).trans
      ((path.value.reindex_compose (cubeMap (CubeSub.close side)) (uaExterior d)).symm.trans
        (congrArg (fun type : RussellCode.{u} d => type.reindex (uaExterior d)) (codePath_end A B path side))))

private theorem constant_end (family : RussellCode.{u} d) (side : Bool) :
    (family.reindex (uaExterior d)).reindex (cubeMap (CubeSub.close side)) = family := by
  have drop : (cubeMap (CubeSub.close side : CubeSub (d+1) d)).thenMap (uaExterior d) =
      Map.identityMap (representable d) :=
    (cubeMap_compose CubeSub.weaken (CubeSub.close side)).symm.trans
      ((congrArg cubeMap (weaken_close d side)).trans (cubeMap_identity d))
  exact (family.reindex_compose (uaExterior d) (cubeMap (CubeSub.close side))).trans
    ((congrArg family.reindex drop).trans family.reindex_identity)

theorem bottom_endpoint (side : Bool) :
    russellUniverse.restrict (bottomCode A B path) (CubeSub.close side) =
      if side then B else A := by
  let family : RussellCode.{u} d := if side then B else A
  let code := code A B path
  refine (congrArg (fun line => russellUniverse.restrict line (CubeSub.close side)) (code_bottom A B path).symm).trans ?_
  refine (russellUniverse.compose code (CubeSub.close false) (CubeSub.close side)).trans ?_
  rw [← CubeSub.lift_close (CubeSub.close side) false]
  exact (russellUniverse.compose code (CubeSub.close side).lift (CubeSub.close false)).symm.trans
    ((congrArg (fun member => russellUniverse.restrict member (CubeSub.close false)) (code_i A B path side)).trans
      (constant_end family false))

/-- The initial edge of the three-face Glue square, retaining the exact
    endpoints of P. -/
def bottomPath : (pathOfCodes A B).Member (genericCube d) where
  value := bottomCode A B path
  atLine := rfl
  endpoint side := (bottom_endpoint A B path side).trans ((if side then B else A).classify_generic).symm

private def swappedPath : (pathOfCodes A B).Member
    ((representable d).restrict (genericCube d) CubeSub.weaken) where
  value := russellUniverse.restrict (code A B path) (SquareAxes.swapFresh d)
  atLine := rfl
  endpoint side := by
    let family : RussellCode.{u} d := if side then B else A
    refine (russellUniverse.compose (code A B path) (SquareAxes.swapFresh d) (CubeSub.close side)).trans ?_
    rw [SquareAxes.swap_close]
    exact (code_i A B path side).trans
      ((congrArg (fun member => russellUniverse.restrict member CubeSub.weaken) family.classify_generic.symm).trans
        (family.classify.natural (genericCube d) CubeSub.weaken))

private def namedPath (endpoint : (pathOfCodes A B).Member (genericCube d)) :
    Map (representable d) (pathOfCodes A B).displayed.total :=
  nameMap (⟨genericCube d, endpoint⟩ : (pathOfCodes A B).displayed.total.At d)

private theorem namedPath_over (endpoint : (pathOfCodes A B).Member (genericCube d))
    {e : Nat} (parameter : (representable d).At e) :
    ((namedPath A B endpoint).apply parameter).1 = parameter := by
  let data := pathOfCodes A B
  let initial : data.displayed.total.At d := ⟨genericCube d, endpoint⟩
  have names : (namedPath A B endpoint).thenMap data.displayed.projection = Map.identityMap (representable d) :=
    (nameMap_natural data.displayed.projection initial).trans (cubeMap_identity d)
  exact congrArg (fun map => map.apply parameter) names

def comparisonPathLine :
    PathLine (representable d) (pathOfCodes A B).displayed.projection :=
  PathLine.homogeneous (fun side => namedPath A B (if side then path else bottomPath A B path))
    (fun side parameter => namedPath_over A B (if side then path else bottomPath A B path) parameter)

/-- A genuine relative square of code paths. The homotopy and both
    original endpoints are represented in the existing path presheaf. -/
def pathComparison : (comparisonPathLine A B path).Member (genericCube d) where
  value := ⟨(representable d).restrict (genericCube d) CubeSub.weaken, swappedPath A B path⟩
  atLine := rfl
  endpoint side := by
    let first := (representable d).restrict (genericCube d) CubeSub.weaken
    let finish := if side then path else bottomPath A B path
    let value : (pathOfCodes A B).displayed.total.At (d+1) := ⟨first, swappedPath A B path⟩
    change (pathOfCodes A B).displayed.total.restrict value (CubeSub.close side) =
      (namedPath A B finish).apply (genericCube d)
    have atGeneric : (namedPath A B finish).apply (genericCube d) =
        (⟨genericCube d, finish⟩ : (pathOfCodes A B).displayed.total.At d) :=
      nameMap_generic (context := (pathOfCodes A B).displayed.total) ⟨genericCube d, finish⟩
    refine Eq.trans ?_ atGeneric.symm
    have position := restrict_weaken_close (representable d) (genericCube d) side
    refine Sigma.ext position (PathLine.Member.heq_value position ?_)
    change russellUniverse.restrict (russellUniverse.restrict (code A B path) (SquareAxes.swapFresh d))
      (CubeSub.close side).lift = finish.value
    refine (russellUniverse.compose (code A B path) (SquareAxes.swapFresh d) (CubeSub.close side).lift).trans ?_
    rw [SquareAxes.swap_close_lift]
    cases side
    · exact code_bottom A B path
    · exact code_top A B path


end StrictJoinSquare

end NatCubical.Glue.Sections.Russell

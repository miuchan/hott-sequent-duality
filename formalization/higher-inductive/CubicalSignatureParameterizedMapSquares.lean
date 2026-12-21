import CubicalSignatureParameterizedMapLines

namespace NatCubical.Glue.Sections.SignatureAlgebraMapCubes

open BoundSides (CubeSub Dimension)
open ConstructorIdentityIntegration (NamedLine)
open SignatureNativeAlgebraMaps (UniverseField)
open RelativeMapHomotopy (CoherenceSquare)
open SquareAxes (dropBoth closeJ)

universe u

variable {source target : UniverseField.{u}} {base : Map source.base target.base} {rank : Nat}

abbrev ParamSquare (base : Map source.base target.base) (rank : Nat) :=
  CoherenceSquare ((forget source.family.family.total rank).thenMap (source.over.thenMap base)) target.over

private def insertTwo {d : Nat} (newest earlier : Dimension d) : CubeSub (d+2) d :=
  Fin.cases newest (Fin.cases earlier CubeSub.identity)

private theorem drop_insert {d : Nat} (newest earlier : Dimension d) :
    (dropBoth d).thenDo (insertTwo newest earlier) = CubeSub.identity := rfl

private theorem insert_restrict {d e : Nat} (newest earlier : Dimension d) (sub : CubeSub d e) :
    (insertTwo newest earlier).thenDo sub =
      sub.lift.lift.thenDo (insertTwo (newest.subst sub) (earlier.subst sub)) := by
  funext position
  refine Fin.cases rfl (fun tail => Fin.cases rfl (fun name => ?_) tail) position
  change sub name = (((sub name).subst CubeSub.weaken).subst CubeSub.weaken).subst
    (insertTwo (newest.subst sub) (earlier.subst sub))
  rw [Dimension.subst_compose, Dimension.subst_compose, ← cube_compose, drop_insert, Dimension.subst_identity]

private theorem insert_equiv {d : Nat} {newest earlier nextNewest nextEarlier : Dimension d}
    (one : ∀ v, newest.erase.eval v = nextNewest.erase.eval v)
    (two : ∀ v, earlier.erase.eval v = nextEarlier.erase.eval v) :
    CubeEquivalent (insertTwo newest earlier) (insertTwo nextNewest nextEarlier) := by
  intro position
  exact Fin.cases one (fun tail => Fin.cases two (fun _ _ => rfl) tail) position

private def older {n d : Nat} (cell : CubeSub (n+2) d) : CubeSub n d :=
  fun position => cell position.succ.succ

private theorem rebuild {n d : Nat} (cell : CubeSub (n+2) d) :
    (older cell).lift.lift.thenDo (insertTwo (cell 0) (cell 1)) = cell := by
  funext position
  refine Fin.cases rfl (fun tail => Fin.cases rfl (fun name => ?_) tail) position
  change (((cell name.succ.succ).subst CubeSub.weaken).subst CubeSub.weaken).subst
    (insertTwo (cell 0) (cell 1)) = cell name.succ.succ
  rw [Dimension.subst_compose, Dimension.subst_compose, ← cube_compose, drop_insert, Dimension.subst_identity]

private theorem older_lift {n d : Nat} (cell : CubeSub n d) : older cell.lift.lift = cell.thenDo (dropBoth d) := by
  funext position
  change ((cell position).subst CubeSub.weaken).subst CubeSub.weaken = _
  exact Dimension.subst_compose _ _ _

private theorem drop_lift_insert (d : Nat) :
    (dropBoth d).lift.lift.thenDo (insertTwo (.literal 0 true) (.literal 1 true)) = CubeSub.identity := by
  funext position
  exact Fin.cases rfl (fun tail => Fin.cases rfl (fun _ => rfl) tail) position

private theorem liftName_liftName_restrict {n d e : Nat} (name : (representable n).At d) (sub : CubeSub d e) :
    (representable (n+2)).restrict (NamedLine.liftName (NamedLine.liftName name)) sub.lift.lift =
      NamedLine.liftName (NamedLine.liftName ((representable n).restrict name sub)) :=
  (NamedLine.liftName_restrict (NamedLine.liftName name) sub.lift).trans
    (congrArg NamedLine.liftName (NamedLine.liftName_restrict name sub))

/-- Read both newest coordinates of the full map cube. The original
parameter name and the source member stay paired at rank (n). -/
def readSquare (cube : At base (rank+2)) : ParamSquare base rank where
  square {d} point := cube.value.apply (source.family.family.total.restrict point.1 (dropBoth d),
    NamedLine.liftName (NamedLine.liftName point.2))
  over {d} point := (cube.over _).trans (((source.over.thenMap base).natural point.1 (dropBoth d)).symm)
  natural point sub := (cube.value.natural _ sub.lift.lift).trans
    (congrArg cube.value.apply (Prod.ext
      (SquareAxes.restrict_dropBoth_liftLift source.family.family.total point.1 sub)
      (liftName_liftName_restrict point.2 sub)))

private def nameAt (square : ParamSquare (source := source) (target := target) base rank) {d : Nat}
    (point : source.family.family.total.At d) (cell : (representable (rank+2)).At d) : target.family.family.total.At d :=
  Quot.lift
    (fun sub : CubeSub (rank+2) d => target.family.family.total.restrict
      (square.square (point, Quot.mk _ (older sub))) (insertTwo (sub 0) (sub 1)))
    (fun first next agrees => by
      have earlier : Quot.mk CubeEquivalent (older first) = Quot.mk CubeEquivalent (older next) :=
        Quot.sound (fun index valuation => agrees index.succ.succ valuation)
      exact (target.family.family.total.congruent _ (insert_equiv (agrees 0) (agrees 1))).trans
        (congrArg (fun name => target.family.family.total.restrict (square.square (point, name))
          (insertTwo (next 0) (next 1))) earlier))
    cell

/-- A relative coherence square is a genuine whole map cube. The two
new names can independently be arbitrary signed dimensions. -/
def nameSquare (square : ParamSquare (source := source) (target := target) base rank) : At base (rank+2) where
  value := {
    apply point := nameAt square point.1 point.2
    natural := by
      rintro d e ⟨point, ⟨cell⟩⟩ sub
      let paired : (Parameters source.family.family.total rank).At d := (point, Quot.mk _ (older cell))
      change target.family.family.total.restrict
        (target.family.family.total.restrict (square.square paired) (insertTwo (cell 0) (cell 1))) sub =
          target.family.family.total.restrict
            (square.square ((Parameters source.family.family.total rank).restrict paired sub))
            (insertTwo ((cell 0).subst sub) ((cell 1).subst sub))
      rw [target.family.family.total.compose, insert_restrict, ← target.family.family.total.compose, square.natural] }
  over := by
    rintro d ⟨point, ⟨cell⟩⟩
    let paired : (Parameters source.family.family.total rank).At d := (point, Quot.mk _ (older cell))
    change target.over.apply (target.family.family.total.restrict
      (square.square paired) (insertTwo (cell 0) (cell 1))) = base.apply (source.over.apply point)
    rw [← target.over.natural, square.over, target.base.compose, drop_insert]
    exact target.base.identity _

theorem name_readSquare (cube : At base (rank+2)) : nameSquare (readSquare cube) = cube := by
  apply FamilyMap.equal_of_value_eq
  rintro d ⟨point, ⟨cell⟩⟩
  refine (cube.value.natural _ _).trans (congrArg cube.value.apply (Prod.ext ?_ ?_))
  · exact (source.family.family.total.compose point (dropBoth d) (insertTwo (cell 0) (cell 1))).trans
      ((congrArg (source.family.family.total.restrict point) (drop_insert _ _)).trans
        (source.family.family.total.identity point))
  · exact congrArg (Quot.mk _) (rebuild cell)

theorem paramSquare_ext {first next : ParamSquare (source := source) (target := target) base rank}
    (same : @first.square = @next.square) : first = next := by
  cases first
  cases next
  cases same
  rfl

theorem read_nameSquare (square : ParamSquare (source := source) (target := target) base rank) :
    readSquare (nameSquare square) = square := by
  apply paramSquare_ext
  funext d point
  obtain ⟨member, ⟨cell⟩⟩ := point
  let named : (Parameters source.family.family.total rank).At d := (member, Quot.mk _ cell)
  have olderName : Quot.mk CubeEquivalent (older cell.lift.lift) =
      (representable rank).restrict (Quot.mk _ cell) (dropBoth d) := congrArg (Quot.mk _) (older_lift cell)
  change target.family.family.total.restrict
    (square.square (source.family.family.total.restrict member (dropBoth d), Quot.mk _ (older cell.lift.lift)))
    (insertTwo (.literal 0 true) (.literal 1 true)) = square.square named
  rw [olderName]
  change target.family.family.total.restrict
    (square.square ((Parameters source.family.family.total rank).restrict named (dropBoth d)))
    (insertTwo (.literal 0 true) (.literal 1 true)) = square.square named
  rw [← square.natural, target.family.family.total.compose, drop_lift_insert, target.family.family.total.identity]

private theorem after_newest (d : Nat) (side : Bool) :
    (dropBoth d).thenDo (CubeSub.close side) = (CubeSub.weaken : CubeSub d (d+1)) := by
  change (((CubeSub.weaken : CubeSub d (d+1)).thenDo CubeSub.weaken).thenDo (CubeSub.close side)) = CubeSub.weaken
  rw [cube_compose, weaken_close, cube_right_identity]

private theorem after_earlier (d : Nat) (side : Bool) :
    (dropBoth d).thenDo (closeJ d side) = (CubeSub.weaken : CubeSub d (d+1)) := by
  rw [← SquareAxes.dropBoth_other, cube_compose, SquareAxes.dropJ_close, cube_right_identity]

/-- Restrict the earlier of the fresh coordinates, leaving the newest
coordinate and the original parameters intact. -/
def earlierEnd (square : ParamSquare (source := source) (target := target) base rank) (side : Bool) :
    ParamLine base rank where
  line {d} point := target.family.family.total.restrict (square.square point) (closeJ d side)
  lineAt {d} point := by
    rw [← target.over.natural, square.over, target.base.compose, after_earlier]
  natural {d e} point sub := by
    change target.family.family.total.restrict
      (target.family.family.total.restrict (square.square point) (closeJ d side)) sub.lift =
      target.family.family.total.restrict
        (square.square ((Parameters source.family.family.total rank).restrict point sub)) (closeJ e side)
    rw [target.family.family.total.compose, SquareAxes.closeJ_lift,
      ← target.family.family.total.compose, square.natural]

theorem readSquare_end (cube : At base (rank+2)) (side : Bool) :
    (readSquare cube).atEnd side =
      readLine (restrict cube (CubeSub.close side : CubeSub (rank+2) (rank+1))) := by
  apply paramLine_ext
  funext d point
  refine (cube.value.natural _ (CubeSub.close side)).trans (congrArg cube.value.apply (Prod.ext ?_ ?_))
  · exact (source.family.family.total.compose point.1 (dropBoth d) (CubeSub.close side)).trans
      (congrArg (source.family.family.total.restrict point.1) (after_newest d side))
  · exact NamedLine.liftName_endpoint (NamedLine.liftName point.2) side

private theorem cubeMap_liftName {d e f : Nat} (sub : CubeSub d e) (name : (representable e).At f) :
    (cubeMap sub.lift).apply (NamedLine.liftName name) = NamedLine.liftName ((cubeMap sub).apply name) := by
  induction name using Quot.ind with
  | mk raw => exact congrArg (Quot.mk _) (CubeSub.lift_compose sub raw)

theorem readSquare_earlier (cube : At base (rank+2)) (side : Bool) :
    earlierEnd (readSquare cube) side = readLine (restrict cube (closeJ rank side)) := by
  apply paramLine_ext
  funext d point
  refine (cube.value.natural _ (closeJ d side)).trans (congrArg cube.value.apply (Prod.ext ?_ ?_))
  · exact (source.family.family.total.compose point.1 (dropBoth d) (closeJ d side)).trans
      (congrArg (source.family.family.total.restrict point.1) (after_earlier d side))
  · exact (NamedLine.liftName_restrict (NamedLine.liftName point.2) (CubeSub.close side)).trans
      ((congrArg NamedLine.liftName (NamedLine.liftName_endpoint point.2 side)).trans
        (cubeMap_liftName (CubeSub.close side : CubeSub (rank+1) rank) point.2).symm)

theorem nameSquare_end (square : ParamSquare (source := source) (target := target) base rank) (side : Bool) :
    restrict (nameSquare square) (CubeSub.close side : CubeSub (rank+2) (rank+1)) =
      nameLine (square.atEnd side) :=
  (name_readLine _).symm.trans (congrArg nameLine ((readSquare_end (nameSquare square) side).symm.trans
    (congrArg (fun read => read.atEnd side) (read_nameSquare square))))

theorem nameSquare_end_eq (square : ParamSquare (source := source) (target := target) base rank) (side : Bool)
    (cube : At base (rank+1)) (face : square.atEnd side = readLine cube) :
    restrict (nameSquare square) (CubeSub.close side : CubeSub (rank+2) (rank+1)) = cube :=
  (nameSquare_end square side).trans ((congrArg nameLine face).trans (name_readLine cube))

theorem nameSquare_earlier (square : ParamSquare (source := source) (target := target) base rank) (side : Bool) :
    restrict (nameSquare square) (closeJ rank side) = nameLine (earlierEnd square side) :=
  (name_readLine _).symm.trans (congrArg nameLine ((readSquare_earlier (nameSquare square) side).symm.trans
    (congrArg (fun read => earlierEnd read side) (read_nameSquare square))))

theorem readSquare_restrict {degree : Nat} (cube : At (source := source) (target := target) base (rank+2))
    (sub : CubeSub rank degree) :
    readSquare (restrict cube sub.lift.lift) =
      (readSquare cube).precompose (time source.family.family.total sub) := by
  apply paramSquare_ext
  funext d point
  exact congrArg cube.value.apply (Prod.ext rfl
    ((cubeMap_liftName sub.lift (NamedLine.liftName point.2)).trans
      (congrArg NamedLine.liftName (cubeMap_liftName sub point.2))))

theorem nameSquare_restrict {degree : Nat} (square : ParamSquare (source := source) (target := target) base rank)
    (sub : CubeSub rank degree) :
    restrict (nameSquare square) sub.lift.lift =
      nameSquare (square.precompose (time source.family.family.total sub)) :=
  (name_readSquare _).symm.trans (congrArg nameSquare
    ((readSquare_restrict (nameSquare square) sub).trans
      (congrArg (fun read => read.precompose (time source.family.family.total sub)) (read_nameSquare square))))

private theorem weaken_liftName {n d : Nat} (name : (representable n).At d) :
    (cubeMap (CubeSub.weaken : CubeSub n (n+1))).apply (NamedLine.liftName name) =
      (representable n).restrict name CubeSub.weaken := by
  induction name using Quot.ind with
  | mk raw => exact congrArg (Quot.mk _) (weaken_lift raw)

theorem readLine_degenerate (cube : At (source := source) (target := target) base rank) :
    readLine (restrict cube (CubeSub.weaken : CubeSub rank (rank+1))) =
      RelativeMapHomotopy.stationary (asParamRelative cube) := by
  apply paramLine_ext
  funext d point
  let sourcePart := (source.family.family.total.restrict point.1 CubeSub.weaken, NamedLine.liftName point.2)
  have same : (time source.family.family.total (CubeSub.weaken : CubeSub rank (rank+1))).apply sourcePart =
      (Parameters source.family.family.total rank).restrict point CubeSub.weaken :=
    Prod.ext rfl (weaken_liftName point.2)
  exact (congrArg cube.value.apply same).trans (cube.value.natural point CubeSub.weaken).symm

/-- A fixed earlier wall of the relative square is exactly the
degenerate named cube at that signed face. -/
theorem nameSquare_earlier_fixed (square : ParamSquare (source := source) (target := target) base rank)
    (side : Bool) (endpoint : At base rank)
    (fixed : ∀ {d} (point : (Parameters source.family.family.total rank).At d),
      target.family.family.total.restrict (square.square point) (closeJ d side) =
        target.family.family.total.restrict (endpoint.value.apply point) CubeSub.weaken) :
    restrict (nameSquare square) (closeJ rank side) =
      restrict endpoint (CubeSub.weaken : CubeSub rank (rank+1)) := by
  have stationary : earlierEnd square side = RelativeMapHomotopy.stationary (asParamRelative endpoint) :=
    paramLine_ext (funext fun _ => funext fixed)
  exact (nameSquare_earlier square side).trans ((congrArg nameLine
    (stationary.trans (readLine_degenerate endpoint).symm)).trans (name_readLine _))

theorem nameSquare_earlier_fixed_iff (square : ParamSquare (source := source) (target := target) base rank)
    (side : Bool) (endpoint : At base rank) :
    restrict (nameSquare square) (closeJ rank side) = restrict endpoint (CubeSub.weaken : CubeSub rank (rank+1)) ↔
      ∀ {d} (point : (Parameters source.family.family.total rank).At d),
        target.family.family.total.restrict (square.square point) (closeJ d side) =
          target.family.family.total.restrict (endpoint.value.apply point) CubeSub.weaken := by
  constructor
  · intro literal d point
    have earlier : earlierEnd square side = RelativeMapHomotopy.stationary (asParamRelative endpoint) :=
      (congrArg (fun read => earlierEnd read side) (read_nameSquare square)).symm.trans
        ((readSquare_earlier (nameSquare square) side).trans
          ((congrArg readLine literal).trans (readLine_degenerate endpoint)))
    exact congrArg (fun line => line.line point) earlier
  · exact nameSquare_earlier_fixed square side endpoint

theorem readSquare_earlier_fixed (cube : At (source := source) (target := target) base (rank+2))
    (side : Bool) (endpoint : At base rank)
    (face : restrict cube (closeJ rank side) =
      restrict endpoint (CubeSub.weaken : CubeSub rank (rank+1)))
    {d : Nat} (point : (Parameters source.family.family.total rank).At d) :
    target.family.family.total.restrict ((readSquare cube).square point) (closeJ d side) =
      target.family.family.total.restrict ((asParamRelative endpoint).value.apply point) CubeSub.weaken :=
  (nameSquare_earlier_fixed_iff (readSquare cube) side endpoint).mp
    ((congrArg (fun named => restrict named (closeJ rank side)) (name_readSquare cube)).trans face) point

section Spaces

variable (base)

/-- Keep two designated cube axes while restricting all earlier coordinates. -/
def literalSquareCubes : Presheaf.{u+1} where
  At rank := At base (rank+2)
  restrict cube sub := restrict cube sub.lift.lift
  identity cube := by
    rw [cube_lift_identity, cube_lift_identity, restrict_id]
  compose cube first next := by
    rw [restrict_compose, CubeSub.lift_compose, CubeSub.lift_compose]
  congruent := by
    intro d e cube first next same
    exact restrict_congruent cube same.lift.lift

private theorem nameSquare_injective (rank : Nat) :
    Function.Injective (nameSquare (source := source) (target := target) (base := base) (rank := rank)) :=
  fun one two same => (read_nameSquare one).symm.trans
    ((congrArg readSquare same).trans (read_nameSquare two))

/-- Exterior substitutions act by precomposing the actual parameter
source of the relative coherence. -/
def relativeSquares : Presheaf.{u+1} where
  At rank := ParamSquare base rank
  restrict square sub := square.precompose (time source.family.family.total sub)
  identity square := by
    apply nameSquare_injective base
    exact (nameSquare_restrict square CubeSub.identity).symm.trans
      ((literalSquareCubes base).identity (nameSquare square))
  compose square one two := by
    apply nameSquare_injective base
    exact (nameSquare_restrict (square.precompose (time source.family.family.total one)) two).symm.trans
      ((congrArg (fun cube => restrict cube two.lift.lift) (nameSquare_restrict square one).symm).trans
        (((literalSquareCubes base).compose (nameSquare square) one two).trans
          (nameSquare_restrict square (one.thenDo two))))
  congruent := by
    intro d e square first next same
    apply nameSquare_injective base
    exact (nameSquare_restrict square _).symm.trans
      ((restrict_congruent (nameSquare square) same.lift.lift).trans (nameSquare_restrict square _))

/-- The two-axis naming comparison is a natural presheaf map. -/
def namingSquares : Map (relativeSquares base) (literalSquareCubes base) :=
  ⟨nameSquare, nameSquare_restrict⟩

def readingSquares : Map (literalSquareCubes base) (relativeSquares base) :=
  ⟨readSquare, fun cube sub => (readSquare_restrict cube sub).symm⟩

theorem namingSquares_inverse :
    (namingSquares base).thenMap (readingSquares base) = Map.identityMap (relativeSquares base) :=
  Map.equal_of_apply_eq read_nameSquare

theorem readingSquares_inverse :
    (readingSquares base).thenMap (namingSquares base) = Map.identityMap (literalSquareCubes base) :=
  Map.equal_of_apply_eq name_readSquare

end Spaces

end NatCubical.Glue.Sections.SignatureAlgebraMapCubes

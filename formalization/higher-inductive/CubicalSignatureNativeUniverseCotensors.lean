import CubicalSignatureAlgebraMapCubes
import CubicalGlueFibreExtension

namespace NatCubical.Glue.Sections.SignatureNativeUniverseCotensors

open BoundSides (CubeSub Dimension)
open SignatureIdentityCompiler (Context)
open SignatureAlgebraMapCubes (Parameters forget)

universe u

noncomputable section

/-- The exterior dimensions come first so the newest exterior dimension
remains the newest one when the parameter block is adjoined. -/
def exterior (n : Nat) : (d : Nat) → CubeSub d (n+d)
  | 0 => Fin.elim0
  | d+1 => (exterior n d).lift

def clocks (n : Nat) : (d : Nat) → CubeSub n (n+d)
  | 0 => CubeSub.identity
  | d+1 => (clocks n d).thenDo CubeSub.weaken

def join {n : Nat} : ∀ {d e}, CubeSub d e → CubeSub n e → CubeSub (n+d) e
  | 0, _, _, ticks => ticks
  | _d+1, _, sub, ticks => Fin.cases (sub 0) (join (fun i => sub i.succ) ticks)

theorem join_after {n d e f : Nat} (outer : CubeSub d e) (ticks : CubeSub n e) (next : CubeSub e f) :
    (join outer ticks).thenDo next = join (outer.thenDo next) (ticks.thenDo next) := by
  induction d with
  | zero => rfl
  | succ d induction =>
    funext i
    refine Fin.cases rfl (fun i => ?_) i
    exact congrFun (induction (fun i => outer i.succ)) i

theorem exterior_join {n d e : Nat} (outer : CubeSub d e) (ticks : CubeSub n e) :
    (exterior n d).thenDo (join outer ticks) = outer := by
  induction d with
  | zero => exact funext fun i => Fin.elim0 i
  | succ d induction =>
    funext i
    refine Fin.cases rfl (fun i => ?_) i
    change ((exterior n d i).subst CubeSub.weaken).subst (join outer ticks) = outer i.succ
    rw [Dimension.subst_compose]
    exact congrFun (induction (fun i => outer i.succ)) i

theorem clocks_join {n d e : Nat} (outer : CubeSub d e) (ticks : CubeSub n e) :
    (clocks n d).thenDo (join outer ticks) = ticks := by
  induction d with
  | zero => rfl
  | succ d induction =>
    change ((clocks n d).thenDo (CubeSub.weaken : CubeSub (n+d) (n+d+1))).thenDo (join (n := n) outer ticks) = ticks
    exact (cube_compose _ _ _).trans (induction (fun i => outer i.succ))

theorem join_split {n d e : Nat} (sub : CubeSub (n+d) e) :
    join ((exterior n d).thenDo sub) ((clocks n d).thenDo sub) = sub := by
  induction d with
  | zero => rfl
  | succ d induction =>
    funext i
    refine Fin.cases rfl (fun old => ?_) i
    have oldNames :
        (fun j : Fin d => ((exterior n d j).subst CubeSub.weaken).subst sub) =
          (exterior n d).thenDo (fun j : Fin (n+d) => sub j.succ) :=
      funext fun j => Dimension.subst_compose _ _ _
    have clockNames :
        ((clocks n d).thenDo CubeSub.weaken).thenDo sub =
          (clocks n d).thenDo (fun j : Fin (n+d) => sub j.succ) :=
      cube_compose _ _ _
    change join (fun j : Fin d => ((exterior n d j).subst CubeSub.weaken).subst sub)
      (((clocks n d).thenDo CubeSub.weaken).thenDo sub) old = sub old.succ
    rw [oldNames, clockNames]
    exact congrFun (induction (fun j : Fin (n+d) => sub j.succ)) old

theorem join_congruent {n d e : Nat} {old old' : CubeSub d e} {ticks ticks' : CubeSub n e}
    (outside : CubeEquivalent old old') (inside : CubeEquivalent ticks ticks') :
    CubeEquivalent (join old ticks) (join old' ticks') := by
  induction d with
  | zero => exact inside
  | succ d induction =>
    intro i valuation
    refine Fin.cases (outside 0 valuation) (fun j => ?_) i
    exact induction (fun j => outside j.succ) j valuation

def extend (n : Nat) {d e : Nat} (sub : CubeSub d e) : CubeSub (n+d) (n+e) :=
  join (sub.thenDo (exterior n e)) (clocks n e)

theorem exterior_extend (n : Nat) {d e : Nat} (sub : CubeSub d e) :
    (exterior n d).thenDo (extend n sub) = sub.thenDo (exterior n e) :=
  exterior_join _ _

theorem clocks_extend (n : Nat) {d e : Nat} (sub : CubeSub d e) :
    (clocks n d).thenDo (extend n sub) = clocks n e :=
  clocks_join _ _

theorem extend_identity (n d : Nat) :
    extend n (CubeSub.identity : CubeSub d d) = CubeSub.identity := by
  unfold extend
  rw [cube_left_identity]
  simpa only [cube_right_identity] using join_split (n := n) (d := d) (CubeSub.identity : CubeSub (n+d) (n+d))

theorem extend_compose (n : Nat) {d e f : Nat} (sub : CubeSub d e) (next : CubeSub e f) :
    (extend n sub).thenDo (extend n next) = extend n (sub.thenDo next) := by
  rw [extend, join_after, clocks_extend, cube_compose, exterior_extend]
  rw [← cube_compose]
  rfl

theorem extend_congruent {n d e : Nat} {first next : CubeSub d e} (same : CubeEquivalent first next) :
    CubeEquivalent (extend n first) (extend n next) :=
  join_congruent (same.after (exterior n e)) (fun _ _ => rfl)

theorem extend_lift (n : Nat) {d e : Nat} (sub : CubeSub d e) :
    extend n sub.lift = (extend n sub).lift := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  change join (fun i : Fin d => ((sub i).subst CubeSub.weaken).subst (exterior n (e+1)))
    ((clocks n e).thenDo CubeSub.weaken) j =
      ((join (sub.thenDo (exterior n e)) (clocks n e)) j).subst CubeSub.weaken
  rw [show (fun i : Fin d => ((sub i).subst CubeSub.weaken).subst (exterior n (e+1))) =
    (sub.thenDo (exterior n e)).thenDo CubeSub.weaken from funext fun i => by
      change ((sub i).subst CubeSub.weaken).subst (exterior n (e+1)) =
        ((sub i).subst (exterior n e)).subst CubeSub.weaken
      rw [Dimension.subst_compose, Dimension.subst_compose]
      rfl]
  exact congrFun (join_after (sub.thenDo (exterior n e)) (clocks n e) CubeSub.weaken).symm j

theorem extend_join {n d e f : Nat} (sub : CubeSub d e) (next : CubeSub e f) (ticks : CubeSub n f) :
    (extend n sub).thenDo (join next ticks) = join (sub.thenDo next) ticks := by
  rw [extend, join_after, clocks_join, cube_compose, exterior_join]

theorem specialize_join {n d : Nat} (ticks : CubeSub n d) :
    (exterior n d).thenDo (join (CubeSub.identity : CubeSub d d) ticks) = CubeSub.identity :=
  exterior_join _ _

section Display

variable {B : Context.{u}} (U : Fibrant.{u+1,u} B) (n : Nat)

private theorem exterior_restrict {d e : Nat} (base : B.At d) (sub : CubeSub d e) :
    B.restrict (B.restrict base (exterior n d)) (extend n sub) =
      B.restrict (B.restrict base sub) (exterior n e) := by
  rw [B.compose, exterior_extend, B.compose]

private theorem cast_heq {X Y : Type u} (same : X = Y) (value : X) : HEq (cast same value) value := by
  cases same
  rfl

private def restrictMember {d e : Nat} {base : B.At d} (member : U.family.fibre (B.restrict base (exterior n d)))
    (sub : CubeSub d e) : U.family.fibre (B.restrict (B.restrict base sub) (exterior n e)) :=
  cast (congrArg U.family.fibre (exterior_restrict (n := n) base sub)) (U.family.restrict member (extend n sub))

private theorem restrictMember_heq {d e : Nat} {base : B.At d} (member : U.family.fibre (B.restrict base (exterior n d)))
    (sub : CubeSub d e) : HEq (restrictMember U n member sub) (U.family.restrict member (extend n sub)) :=
  cast_heq _ _

/-- Use the original small fibre at the exterior base with the parameter block adjoined. -/
def displayed : Displayed.{u+1,u} B where
  fibre {d} base := U.family.fibre (B.restrict base (exterior n d))
  restrict := restrictMember U n
  identity {d _} member := (restrictMember_heq U n member CubeSub.identity).trans (by
    rw [extend_identity]
    exact U.family.identity member)
  compose member first next := by
    refine (restrictMember_heq U n (restrictMember U n member first) next).trans ?_
    have compared := U.family.restrict_heq (exterior_restrict (n := n) _ first).symm
      (restrictMember_heq U n member first) (extend n next)
    refine compared.trans ((U.family.compose member (extend n first) (extend n next)).trans ?_)
    rw [extend_compose]
    exact (restrictMember_heq U n member (first.thenDo next)).symm
  congruent := by
    intro d e base member first next same
    exact (restrictMember_heq U n member first).trans
      ((U.family.congruent member (extend_congruent (n := n) same)).trans (restrictMember_heq U n member next).symm)

def asCube {d : Nat} (entry : (displayed U n).total.At d) : U.family.total.At (n+d) :=
  ⟨B.restrict entry.1 (exterior n d), entry.2⟩

def ofCube {d : Nat} (base : B.At d) (entry : U.family.total.At (n+d))
    (fits : entry.1 = B.restrict base (exterior n d)) : (displayed U n).total.At d :=
  ⟨base, cast (congrArg U.family.fibre fits) entry.2⟩

theorem asCube_of {d : Nat} (base : B.At d) (entry : U.family.total.At (n+d))
    (fits : entry.1 = B.restrict base (exterior n d)) :
    asCube U n (ofCube U n base entry fits) = entry :=
  Sigma.ext fits.symm (cast_heq _ _)

theorem ofCube_as {d : Nat} (entry : (displayed U n).total.At d) :
    ofCube U n entry.1 (asCube U n entry) rfl = entry := rfl

theorem asCube_restrict {d e : Nat} (entry : (displayed U n).total.At d) (sub : CubeSub d e) :
    U.family.total.restrict (asCube U n entry) (extend n sub) =
      asCube U n ((displayed U n).total.restrict entry sub) :=
  Sigma.ext (exterior_restrict (n := n) _ sub) (restrictMember_heq U n entry.2 sub).symm

/-- Specialize the complete parameter block to the actual cube name. -/
def element {d : Nat} (entry : (displayed U n).total.At d) (ticks : CubeSub n d) : U.family.total.At d :=
  U.family.total.restrict (asCube U n entry) (join CubeSub.identity ticks)

theorem element_over {d : Nat} (entry : (displayed U n).total.At d) (ticks : CubeSub n d) :
    (element U n entry ticks).1 = entry.1 := by
  change B.restrict (B.restrict entry.1 (exterior n d)) (join CubeSub.identity ticks) = entry.1
  rw [B.compose, specialize_join, B.identity]

theorem asCube_injective {d : Nat} : Function.Injective (asCube U n (d := d)) := by
  intro first next same
  let ticks : CubeSub n d := fun _ => .bottom
  have bases := (element_over U n first ticks).symm.trans
    ((congrArg (fun cube => (U.family.total.restrict cube (join CubeSub.identity ticks)).1) same).trans
      (element_over U n next ticks))
  exact Sigma.ext bases (Sigma.ext_iff.mp same).2

theorem element_natural {d e : Nat} (entry : (displayed U n).total.At d) (ticks : CubeSub n d) (sub : CubeSub d e) :
    U.family.total.restrict (element U n entry ticks) sub =
      element U n ((displayed U n).total.restrict entry sub) (ticks.thenDo sub) := by
  have joined : (join CubeSub.identity ticks).thenDo sub =
      (extend n sub).thenDo (join CubeSub.identity (ticks.thenDo sub)) := by
    rw [join_after, extend_join, cube_left_identity, cube_right_identity]
  unfold element
  rw [U.family.total.compose, joined, ← U.family.total.compose, asCube_restrict]

theorem element_congruent {d : Nat} (entry : (displayed U n).total.At d) {first next : CubeSub n d}
    (same : CubeEquivalent first next) :
    element U n entry first = element U n entry next :=
  U.family.total.congruent (asCube U n entry) (join_congruent (fun _ _ => rfl) same)

theorem element_joined {d e : Nat} (entry : (displayed U n).total.At d) (sub : CubeSub d e) (ticks : CubeSub n e) :
    element U n ((displayed U n).total.restrict entry sub) ticks =
      U.family.total.restrict (asCube U n entry) (join sub ticks) := by
  unfold element
  rw [← asCube_restrict, U.family.total.compose, extend_join, cube_right_identity]

end Display

section Cubes

variable {B S R : Context.{u}} (U : Fibrant.{u+1,u} B) (n : Nat) {over : Map S B}

abbrev Cube (over : Map S B) (family : Fibrant.{u+1,u} B) (rank : Nat) :=
  FamilyMap ((forget S rank).thenMap over) family.family.projection (Map.identityMap B)

def readFamily (arrow : FamilyMap over (displayed U n).projection (Map.identityMap B)) : Cube over U n where
  value := {
    apply point := Quot.lift (element U n (arrow.value.apply point.1))
      (fun _ _ same => element_congruent U n _ same) point.2
    natural point sub := by
      rcases point with ⟨argument, ticks⟩
      induction ticks using Quot.ind with
      | mk ticks =>
        exact (element_natural U n (arrow.value.apply argument) ticks sub).trans
          (congrArg (fun name => element U n name (ticks.thenDo sub)) (arrow.value.natural argument sub)) }
  over point := by
    rcases point with ⟨argument, ticks⟩
    induction ticks using Quot.ind with
    | mk ticks => exact (element_over U n (arrow.value.apply argument) ticks).trans (arrow.over argument)

theorem readFamily_apply {d : Nat} (arrow : FamilyMap over (displayed U n).projection (Map.identityMap B))
    (argument : S.At d) (ticks : CubeSub n d) :
    (readFamily U n arrow).value.apply (argument, Quot.mk _ ticks) =
      element U n (arrow.value.apply argument) ticks :=
  rfl

private def names {d : Nat} (argument : S.At d) : (Parameters S n).At (n+d) :=
  (S.restrict argument (exterior n d), Quot.mk _ (clocks n d))

private theorem names_extend {d e : Nat} (argument : S.At d) (sub : CubeSub d e) :
    (Parameters S n).restrict (names n argument) (extend n sub) = names n (S.restrict argument sub) := by
  apply Prod.ext
  · change S.restrict (S.restrict argument (exterior n d)) (extend n sub) =
      S.restrict (S.restrict argument sub) (exterior n e)
    rw [S.compose, exterior_extend, S.compose]
  · exact congrArg (Quot.mk _) (clocks_extend n sub)

private theorem names_specialize {d : Nat} (argument : S.At d) (ticks : CubeSub n d) :
    (Parameters S n).restrict (names n argument) (join CubeSub.identity ticks) =
      (argument, Quot.mk _ ticks) := by
  apply Prod.ext
  · change S.restrict (S.restrict argument (exterior n d)) (join CubeSub.identity ticks) = argument
    rw [S.compose, specialize_join, S.identity]
  · exact congrArg (Quot.mk _) (clocks_join CubeSub.identity ticks)

private theorem names_over (cube : Cube over U n) {d : Nat} (argument : S.At d) :
    (cube.value.apply (names n argument)).1 = B.restrict (over.apply argument) (exterior n d) :=
  (cube.over (names n argument)).trans (over.natural argument (exterior n d)).symm

def nameFamily (cube : Cube over U n) : FamilyMap over (displayed U n).projection (Map.identityMap B) where
  value := {
    apply argument := ofCube U n (over.apply argument) (cube.value.apply (names n argument)) (names_over U n cube argument)
    natural argument sub := by
      apply asCube_injective U n
      rw [← asCube_restrict, asCube_of, asCube_of]
      exact (cube.value.natural (names n argument) (extend n sub)).trans (congrArg cube.value.apply (names_extend n argument sub)) }
  over _ := rfl

theorem nameFamily_asCube {d : Nat} (cube : Cube over U n) (argument : S.At d) :
    asCube U n ((nameFamily U n cube).value.apply argument) =
      cube.value.apply (S.restrict argument (exterior n d), Quot.mk _ (clocks n d)) :=
  asCube_of U n _ _ (names_over U n cube argument)

theorem read_name (cube : Cube over U n) : readFamily U n (nameFamily U n cube) = cube := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  rcases point with ⟨argument, ticks⟩
  induction ticks using Quot.ind with
  | mk ticks =>
    change element U n ((nameFamily U n cube).value.apply argument) ticks = _
    unfold element
    rw [nameFamily, asCube_of]
    exact (cube.value.natural (names n argument) (join CubeSub.identity ticks)).trans
      (congrArg cube.value.apply (names_specialize n argument ticks))

theorem name_read (arrow : FamilyMap over (displayed U n).projection (Map.identityMap B)) :
    nameFamily U n (readFamily U n arrow) = arrow := by
  apply FamilyMap.equal_of_value_eq
  intro d argument
  apply asCube_injective U n
  have identity : join (exterior n d) (clocks n d) = CubeSub.identity := by
    simpa only [cube_right_identity] using join_split (n := n) (d := d) (CubeSub.identity : CubeSub (n+d) (n+d))
  rw [nameFamily, asCube_of]
  change element U n (arrow.value.apply (S.restrict argument (exterior n d))) (clocks n d) = _
  rw [← arrow.value.natural, element_joined, identity, U.family.total.identity]

def pullCube {before : Map R B} (f : FamilyMap before over (Map.identityMap B)) (cube : Cube over U n) :
    Cube before U n where
  value := {
    apply point := cube.value.apply (f.value.apply point.1, point.2)
    natural point sub := (cube.value.natural (f.value.apply point.1, point.2) sub).trans
      (congrArg (fun named => cube.value.apply (named, (representable n).restrict point.2 sub)) (f.value.natural point.1 sub)) }
  over point := (cube.over _).trans (f.over point.1)

theorem read_precompose {before : Map R B} (f : FamilyMap before over (Map.identityMap B))
    (arrow : FamilyMap over (displayed U n).projection (Map.identityMap B)) :
    readFamily U n (f.thenFamily arrow) = pullCube U n f (readFamily U n arrow) :=
  FamilyMap.equal_of_value_eq fun _ => rfl

theorem name_precompose {before : Map R B} (f : FamilyMap before over (Map.identityMap B))
    (cube : Cube over U n) :
    nameFamily U n (pullCube U n f cube) = f.thenFamily (nameFamily U n cube) := by
  have same : readFamily U n (f.thenFamily (nameFamily U n cube)) = pullCube U n f cube :=
    (read_precompose U n f (nameFamily U n cube)).trans (congrArg (pullCube U n f) (read_name U n cube))
  exact (congrArg (nameFamily U n) same.symm).trans (name_read U n _)

end Cubes

section Kan

variable {B : Context.{u}} (U : Fibrant.{u+1,u} B) (n : Nat)
  {d : Nat} (box : Box (displayed U n).projection d)

private def wideWall : Wall U.family.total (box.extent.pull (exterior n d)) where
  value sub active :=
    element U n (box.side.value ((exterior n d).thenDo sub) active) (((clocks n d).thenDo sub).thenDo CubeSub.weaken)
  natural sub next active after := by
    let outer := (exterior n d).thenDo sub
    let inner := (clocks n d).thenDo sub
    have entered := box.side.natural outer next active (box.extent.stable active next)
    have names := entered.trans (box.side.value_congr (cube_compose (exterior n d) sub next) _ after)
    have ticks : (inner.thenDo CubeSub.weaken).thenDo next.lift =
        ((clocks n d).thenDo (sub.thenDo next)).thenDo CubeSub.weaken := by
      rw [cube_compose inner CubeSub.weaken next.lift, weaken_lift, ← cube_compose inner next CubeSub.weaken]
      exact congrArg (fun name => name.thenDo CubeSub.weaken) (cube_compose (clocks n d) sub next)
    exact (element_natural U n (box.side.value outer active) _ next.lift).trans
      ((congrArg (fun value => element U n value _) names).trans
        (congrArg (element U n (box.side.value ((exterior n d).thenDo (sub.thenDo next)) after)) ticks))
  congruent := by
    intro degree before after same old new
    have walls := box.side.congruent (same.before (exterior n d)) old new
    exact (congrArg (fun named => element U n named _) walls).trans
      (element_congruent U n _ ((same.before (clocks n d)).after CubeSub.weaken))

private theorem wideWall_end {e : Nat} (sub : CubeSub (n+d) e)
    (active : (box.extent.pull (exterior n d)).holds sub) (side : Bool) :
    U.family.total.restrict ((wideWall U n box).value sub active) (CubeSub.close side) =
      element U n ((box.side.endpoint side).value ((exterior n d).thenDo sub) active) ((clocks n d).thenDo sub) := by
  refine (element_natural U n _ _ (CubeSub.close side)).trans ?_
  apply congrArg (element U n _)
  rw [cube_compose, weaken_close, cube_right_identity]

/-- Enlarge the native open box by the parameter block behind the newest
filling axis. Every generalized wall is read at its own parameter name. -/
def enlargeBox : Box U.family.projection (n+d) where
  parameter := B.restrict box.parameter (exterior n (d+1))
  extent := box.extent.pull (exterior n d)
  cap := asCube U n box.cap
  side := wideWall U n box
  capAt := by
    change B.restrict box.cap.1 (exterior n d) =
      B.restrict (B.restrict box.parameter (exterior n (d+1))) (CubeSub.close false)
    exact (congrArg (fun base : B.At d => B.restrict base (exterior n d)) box.capAt).trans
      (Box.end_restrict box.parameter (exterior n d) false)
  sideAt sub active := by
    refine (element_over U n _ _).trans ((box.sideAt _ active).trans ?_)
    exact (congrArg (B.restrict box.parameter) (CubeSub.lift_compose (exterior n d) sub).symm).trans
      (B.compose box.parameter (exterior n (d+1)) sub.lift).symm
  lower sub active := (wideWall_end U n box sub active false).trans
    ((congrArg (fun entry => element U n entry ((clocks n d).thenDo sub)) (box.lower _ active)).trans
      ((element_joined U n box.cap ((exterior n d).thenDo sub) ((clocks n d).thenDo sub)).trans
        (congrArg (U.family.total.restrict (asCube U n box.cap)) (join_split (d := d) sub))))

theorem enlargeBox_upper :
    (enlargeBox U n box).upper = B.restrict box.upper (exterior n d) :=
  (Box.end_restrict box.parameter (exterior n d) true).symm

theorem enlargeBox_pull {e : Nat} (sub : CubeSub d e) :
    (enlargeBox U n box).pull (extend n sub) = enlargeBox U n (box.pull sub) := by
  apply Box.ext_components
  · change B.restrict (B.restrict box.parameter (exterior n (d+1))) (extend n sub).lift =
      B.restrict (B.restrict box.parameter sub.lift) (exterior n (e+1))
    rw [← extend_lift]
    exact exterior_restrict (n := n) box.parameter sub.lift
  · exact (Extent.pull_compose_extent box.extent (exterior n d) (extend n sub)).trans
      ((congrArg box.extent.pull (exterior_extend n sub)).trans (Extent.pull_compose_extent box.extent sub (exterior n e)).symm)
  · exact asCube_restrict U n box.cap sub
  · intro rank next before after
    have outside : (exterior n d).thenDo ((extend n sub).thenDo next) = sub.thenDo ((exterior n e).thenDo next) := by
      rw [← cube_compose, exterior_extend, cube_compose]
    have inside : ((clocks n d).thenDo ((extend n sub).thenDo next)).thenDo CubeSub.weaken =
        ((clocks n e).thenDo next).thenDo CubeSub.weaken := by
      rw [← cube_compose (clocks n d), clocks_extend]
    have wall := box.side.value_congr outside before after
    exact (congrArg (fun entry => element U n entry _) wall).trans
      (congrArg (element U n (box.side.value (sub.thenDo ((exterior n e).thenDo next)) after)) inside)

variable (allowed : Cofibrations.original.allows box.extent)

private abbrev wideAllowed : Cofibrations.original.allows (enlargeBox U n box).extent :=
  Cofibrations.original.pull allowed (exterior n d)

def composeCotensor : (displayed U n).total.At d :=
  let chosen := U.kan.compose (enlargeBox U n box) (wideAllowed U n box allowed)
  ofCube U n box.upper chosen
    ((U.kan.atUpper (enlargeBox U n box) (wideAllowed U n box allowed)).trans (enlargeBox_upper U n box))

theorem composeCotensor_asCube :
    asCube U n (composeCotensor U n box allowed) = U.kan.compose (enlargeBox U n box) (wideAllowed U n box allowed) :=
  asCube_of U n box.upper _ ((U.kan.atUpper (enlargeBox U n box) (wideAllowed U n box allowed)).trans (enlargeBox_upper U n box))

theorem composeCotensor_natural {e : Nat} (sub : CubeSub d e) :
    (displayed U n).total.restrict (composeCotensor U n box allowed) sub =
      composeCotensor U n (box.pull sub) (Cofibrations.original.pull allowed sub) := by
  apply asCube_injective U n
  rw (config := {transparency := .default}) [← asCube_restrict, composeCotensor_asCube, composeCotensor_asCube]
  exact (U.kan.natural (enlargeBox U n box) _ (extend n sub)).trans
    (U.kan.compose_equal (enlargeBox_pull U n box sub) _ _)

theorem composeCotensor_full (active : box.extent.holds CubeSub.identity) :
    composeCotensor U n box allowed = (box.side.endpoint true).value CubeSub.identity active := by
  apply asCube_injective U n
  rw [composeCotensor_asCube]
  let named := exterior n d
  have reached := box.extent.stable active named
  have exposed : (enlargeBox U n box).extent.holds CubeSub.identity := by
    change box.extent.holds (named.thenDo CubeSub.identity)
    rw [cube_right_identity, ← cube_left_identity named]
    exact reached
  have exposedCube :
      ((enlargeBox U n box).side.endpoint true).value CubeSub.identity exposed =
        element U n ((box.side.endpoint true).value (named.thenDo CubeSub.identity) exposed)
          ((clocks n d).thenDo CubeSub.identity) :=
    wideWall_end U n box CubeSub.identity exposed true
  let cap := (box.side.endpoint true).value CubeSub.identity active
  have walls : (displayed U n).total.restrict cap named =
      (box.side.endpoint true).value (named.thenDo CubeSub.identity) exposed :=
    ((box.side.endpoint true).natural CubeSub.identity named active reached).trans
      (congrArg (fun cube => (displayed U n).total.restrict cube (CubeSub.close true))
        (box.side.value_congr ((cube_left_identity named).trans (cube_right_identity named).symm) reached exposed))
  have identity : join named (clocks n d) = CubeSub.identity := by
    simpa only [cube_right_identity] using join_split (n := n) (d := d) (CubeSub.identity : CubeSub (n+d) (n+d))
  refine (U.kan.full (enlargeBox U n box) (wideAllowed U n box allowed) exposed).trans (exposedCube.trans ?_)
  rw [← walls, cube_right_identity, element_joined, identity, U.family.total.identity]

end Kan

/-- The fixed-base cotensor is small and uses the chosen composition
of the original family on its actual enlarged box. -/
def cotensor {B : Context.{u}} (U : Fibrant.{u+1,u} B) (n : Nat) : Fibrant.{u+1,u} B where
  family := displayed U n
  kan := {
    compose := composeCotensor U n
    atUpper _ _ := rfl
    natural box allowed sub := composeCotensor_natural U n box allowed sub
    full := composeCotensor_full U n }

section NativeArrows

variable {B : Context.{u}} {X : Fibrant.{u+1,u} B} (U : Fibrant.{u+1,u} B) (n : Nat)

abbrev read (arrow : FamilyMap X.family.projection (cotensor U n).family.projection (Map.identityMap B)) :
    Cube X.family.projection U n :=
  readFamily U n arrow

abbrev name (cube : Cube X.family.projection U n) :
    FamilyMap X.family.projection (cotensor U n).family.projection (Map.identityMap B) :=
  nameFamily U n cube

end NativeArrows

end
end NatCubical.Glue.Sections.SignatureNativeUniverseCotensors

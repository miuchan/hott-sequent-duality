import CubicalSignatureNativeForwardFusionModels
import CubicalSignatureNativeFixedSpanMovingRoofReplacement
import SyntacticCwFHammockCoarseBackwardFusion

namespace NatCubical.Glue.Sections.SignatureNativeFixedSpanForwardFusion

open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model Arrow)
open SignatureNativeUniverseMappingPaths (triples first last firstUniform)
open SignatureNativeEndpointSpanReedyFunctor (ReedySpan category)
open SignatureNativeFixedSpanRelativeEquivalence (profile family read read_id read_comp readUniform)
open SignatureNativeFixedSpanProfileChart (install write read_write read_injective write_marked installedCover installedCover_reads
  readInstalled nameInstalled read_name_installed name_read_installed)
open SignatureNativeFixedSpanHammockEntrance (originalMarks)
open SignatureNativeFixedSpanMovingRoofReplacement (Arrows selected exit cover action)
open SignatureNativeMappingPathBaseChange (Square mapped)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open RoofLocalization (Functor Transformation)
open SyntacticCwF.Hammock
open CubicalMaps (Iso)

universe u
noncomputable section

variable {K : Context.{u}} {ends : Bool → Model K} {X Y Z : ReedySpan ends}
  (f : (category ends).Hom X Y) (g : (category ends).Hom Y Z)

private abbrev C := category ends
local infixr:70 " ≫ " => C.thenDo

private abbrev RF := read f
private abbrev RG := read g
private abbrev RFG := (RF f).thenFamily (RG g)

private abbrev named {A B : ReedySpan ends} (h : C.Hom A B) : (Arrows ends).Obj :=
  ⟨A, B, h, trivial⟩

private abbrev selectedRead {A B : ReedySpan ends} (h : C.Hom A B) :=
  readInstalled (triples (read h)) (first (read h)) (firstUniform (read h))

private abbrev selectedName {A B : ReedySpan ends} (h : C.Hom A B) :=
  nameInstalled (triples (read h)) (first (read h)) (firstUniform (read h))

private theorem exit_reads {A B : ReedySpan ends} (h : C.Hom A B) :
    read (exit (named h)) = (selectedRead h).thenFamily (first (read h)) :=
  installedCover_reads _ _ _

private theorem cover_reads {A B : ReedySpan ends} (h : C.Hom A B) :
    read (cover (named h)) = (selectedRead h).thenFamily (last (read h)) :=
  read_write _

private def selectedIso {A B : ReedySpan ends} (h : C.Hom A B) :
    Iso (family (selected (named h))).family.total (triples (read h)).family.total where
  forward := (selectedRead h).value
  backward := (selectedName h).value
  backward_forward x := congrArg (fun m => m.value.apply x) (name_read_installed _ _ _)
  forward_backward x := congrArg (fun m => m.value.apply x) (read_name_installed _ _ _)

private def isoUniform {A B : Presheaf.{u}} (e : Iso A B) :
    UniformFillers (over := e.forward) Cofibrations.original :=
  UniformFillers.retract (larger := Map.identityMap _)
    { intoDomain := e.forward
      backDomain := e.backward
      intoBase := Map.identityMap _
      backBase := Map.identityMap _
      intoSquare _ := rfl
      backSquare := e.forward_backward
      domainCancel := e.backward_forward
      baseCancel _ := rfl } (UniformFillers.identity _ _)

private abbrev fusion := SignatureNativeForwardFusionModels.model (RF f) (RG g)
private abbrev compositeRaw := SignatureNativeForwardFusionModels.composite (RF f) (RG g)
private abbrev composedRaw := SignatureNativeForwardFusionModels.composed (RF f) (RG g)
private abbrev oldLeft := SignatureNativeUniverseRoofs.toLeft (last (RF f)) (first (RG g)) (firstUniform (RG g))
private abbrev oldRight := SignatureNativeUniverseRoofs.toRight (last (RF f)) (first (RG g)) (firstUniform (RG g))

private abbrev anchor : Arrow (fusion f g) (family X) := (compositeRaw f g).thenFamily (first (RFG f g))

private def anchorUniform : UniformFillers (over := (anchor f g).value) Cofibrations.original :=
  (Classical.choice (SignatureNativeForwardFusionModels.composite_marked (RF f) (RG g))).compose (firstUniform (RFG f g))

/-- Native original fixed Reedy span holding the common marked
    two-dimensional fusion lift over the literal endpoint profile. -/
def apex : ReedySpan ends := install (fusion f g) (anchor f g) (anchorUniform f g)

private abbrev opened := readInstalled (fusion f g) (anchor f g) (anchorUniform f g)
private abbrev closed := nameInstalled (fusion f g) (anchor f g) (anchorUniform f g)

private def openIso : Iso (family (apex f g)).family.total (fusion f g).family.total where
  forward := (opened f g).value
  backward := (closed f g).value
  backward_forward x := congrArg (fun m => m.value.apply x) (name_read_installed _ _ _)
  forward_backward x := congrArg (fun m => m.value.apply x) (read_name_installed _ _ _)

private def retagPath {P Q : Model (profile ends)} {a b : Arrow P Q} (same : a = b) :
    Arrow (triples a) (triples b) := same ▸ FamilyMap.identityFamily _

private theorem retag_first {P Q : Model (profile ends)} {a b : Arrow P Q} (same : a = b) :
    (retagPath same).thenFamily (first b) = first a := by
  cases same
  rfl

private theorem retag_last {P Q : Model (profile ends)} {a b : Arrow P Q} (same : a = b) :
    (retagPath same).thenFamily (last b) = last a := by
  cases same
  rfl

private def retag_uniform {P Q : Model (profile ends)} {a b : Arrow P Q} (same : a = b) :
    UniformFillers (over := (retagPath same).value) Cofibrations.original := by
  cases same
  exact UniformFillers.identity _ _

private abbrev compareRaw : Arrow (triples (RFG f g)) (triples (read (f ≫ g))) :=
  retagPath (read_comp f g).symm

/-- The genuine refinement to the original chosen single forward
    replacement. The original composite spelling is retained. -/
def single : C.Hom (apex f g) (selected (named (f ≫ g))) :=
  write (((opened f g).thenFamily (compositeRaw f g)).thenFamily
    ((compareRaw f g).thenFamily (selectedName (f ≫ g))))

/-- Exact original refinement to the first chosen separate path. -/
def firstLeg : C.Hom (apex f g) (selected (named f)) :=
  write (((opened f g).thenFamily (composedRaw f g)).thenFamily ((oldLeft f g).thenFamily (selectedName f)))

/-- Exact original refinement to the second chosen separate path. -/
def secondLeg : C.Hom (apex f g) (selected (named g)) :=
  write (((opened f g).thenFamily (composedRaw f g)).thenFamily ((oldRight f g).thenFamily (selectedName g)))

theorem single_marked : (originalMarks ends).weak (single f g) :=
  write_marked _ (((isoUniform (openIso f g)).compose
    (Classical.choice (SignatureNativeForwardFusionModels.composite_marked (RF f) (RG g)))).compose
      ((retag_uniform (read_comp f g).symm).compose (isoUniform (selectedIso (f ≫ g)).symm)))

theorem first_marked : (originalMarks ends).weak (firstLeg f g) :=
  write_marked _ (((isoUniform (openIso f g)).compose
    (Classical.choice (SignatureNativeForwardFusionModels.composed_marked (RF f) (RG g)))).compose
      ((SignatureNativeUniverseRoofs.pullbackUniform (last (RF f)) (first (RG g)) (firstUniform (RG g))).compose
        (isoUniform (selectedIso f).symm)))

private theorem throughSelected {A B D E : ReedySpan ends} (h : C.Hom A B)
    (namedIn : Arrow (family D) (triples (read h))) (observed : C.Hom (selected (named h)) E)
    (readOut : Arrow (triples (read h)) (family E))
    (same : read observed = (selectedRead h).thenFamily readOut) :
    read (write (namedIn.thenFamily (selectedName h)) ≫ observed) = namedIn.thenFamily readOut := by
  refine (read_comp (write (namedIn.thenFamily (selectedName h))) observed).trans <|
    (congrArg (fun a : Arrow (family D) (family (selected (named h))) => a.thenFamily (read observed))
      (read_write (namedIn.thenFamily (selectedName h)))).trans <|
    (congrArg ((namedIn.thenFamily (selectedName h)).thenFamily) same).trans ?_
  exact FamilyMap.equal_of_value_eq fun point => congrArg readOut.value.apply
    (congrArg (fun m => m.value.apply (namedIn.value.apply point))
      (read_name_installed (triples (read h)) (first (read h)) (firstUniform (read h))))

private def singleOpened : Arrow (family (apex f g)) (triples (read (f ≫ g))) :=
  ((opened f g).thenFamily (compositeRaw f g)).thenFamily (compareRaw f g)

private def firstOpened : Arrow (family (apex f g)) (triples (RF f)) :=
  ((opened f g).thenFamily (composedRaw f g)).thenFamily (oldLeft f g)

private def secondOpened : Arrow (family (apex f g)) (triples (RG g)) :=
  ((opened f g).thenFamily (composedRaw f g)).thenFamily (oldRight f g)

private theorem single_left_reads :
    read (single f g ≫ exit (named (f ≫ g))) = (singleOpened f g).thenFamily (first (read (f ≫ g))) :=
  throughSelected (f ≫ g) (singleOpened f g) (exit (named (f ≫ g))) _ (exit_reads (f ≫ g))

private theorem single_right_reads :
    read (single f g ≫ cover (named (f ≫ g))) = (singleOpened f g).thenFamily (last (read (f ≫ g))) :=
  throughSelected (f ≫ g) (singleOpened f g) (cover (named (f ≫ g))) _ (cover_reads (f ≫ g))

private theorem first_left_reads :
    read (firstLeg f g ≫ exit (named f)) = (firstOpened f g).thenFamily (first (RF f)) :=
  throughSelected f (firstOpened f g) (exit (named f)) _ (exit_reads f)

private theorem first_right_reads :
    read (firstLeg f g ≫ cover (named f)) = (firstOpened f g).thenFamily (last (RF f)) :=
  throughSelected f (firstOpened f g) (cover (named f)) _ (cover_reads f)

private theorem second_left_reads :
    read (secondLeg f g ≫ exit (named g)) = (secondOpened f g).thenFamily (first (RG g)) :=
  throughSelected g (secondOpened f g) (exit (named g)) _ (exit_reads g)

private theorem second_right_reads :
    read (secondLeg f g ≫ cover (named g)) = (secondOpened f g).thenFamily (last (RG g)) :=
  throughSelected g (secondOpened f g) (cover (named g)) _ (cover_reads g)

/-- Both routes retain the literal original source of the selected
    forward roofs. -/
theorem source :
    single f g ≫ exit (named (f ≫ g)) = firstLeg f g ≫ exit (named f) := by
  apply read_injective
  refine (single_left_reads f g).trans ((FamilyMap.equal_of_value_eq fun point => ?_).trans (first_left_reads f g).symm)
  let square := (opened f g).value.apply point
  let output := (compositeRaw f g).value.apply square
  exact (congrArg (fun arrow => arrow.value.apply output) (retag_first (read_comp f g).symm)).trans
    (congrArg (fun arrow => arrow.value.apply square) (SignatureNativeForwardFusionModels.source (RF f) (RG g)))

/-- Both routes retain the literal final output of the selected
    forward roofs. -/
theorem target :
    single f g ≫ cover (named (f ≫ g)) = secondLeg f g ≫ cover (named g) := by
  apply read_injective
  refine (single_right_reads f g).trans ((FamilyMap.equal_of_value_eq fun point => ?_).trans (second_right_reads f g).symm)
  let square := (opened f g).value.apply point
  let output := (compositeRaw f g).value.apply square
  exact (congrArg (fun arrow => arrow.value.apply output) (retag_last (read_comp f g).symm)).trans
    (congrArg (fun arrow => arrow.value.apply square) (SignatureNativeForwardFusionModels.target (RF f) (RG g)))

/-- The two separate legs on the common square obey the exact
    intermediate pullback square of the original selected paths. -/
theorem middle :
    firstLeg f g ≫ cover (named f) = secondLeg f g ≫ exit (named g) := by
  apply read_injective
  have eq := (SignatureNativeUniverseRoofs.chosenPullback (last (RF f)) (first (RG g)) (firstUniform (RG g))).square
  refine (first_right_reads f g).trans ((FamilyMap.equal_of_value_eq fun point => ?_).trans (second_left_reads f g).symm)
  exact congrArg (fun arrow => arrow.value.apply ((composedRaw f g).value.apply ((opened f g).value.apply point))) eq

section Moving

open SignatureNativeFixedSpanMappingPaths (allWeak)
open SignatureNativeForwardPathFusion (Move firstSquare secondSquare compositeSquare)

variable (ends)

abbrev Pairs := CoarseBackwardFusion.category (allWeak ends)


abbrev firstArrow := CoarseBackwardFusion.nextArrow (allWeak ends)
abbrev secondArrow := CoarseBackwardFusion.firstArrow (allWeak ends)
abbrev fusedArrow := CoarseBackwardFusion.fusedArrow (allWeak ends)

/-- Read a pair of original forward arrows with all three actual
    vertical arrows marked. The horizontal composites remain strict. -/
def pairMarks : Marking (Pairs ends) where
  weak s := (originalMarks ends).weak s.outgoing ∧ (originalMarks ends).weak s.middle ∧
    (originalMarks ends).weak s.incoming
  identity p := ⟨(originalMarks ends).identity p.outgoing, (originalMarks ends).identity p.middle,
    (originalMarks ends).identity p.incoming⟩
  compose a b := ⟨(originalMarks ends).compose a.1 b.1, (originalMarks ends).compose a.2.1 b.2.1,
    (originalMarks ends).compose a.2.2 b.2.2⟩

variable {ends} {a b c : (Pairs ends).Obj}

private def pairMove (s : (Pairs ends).Hom a b) :
    Move (read a.next) (read a.first) (f' := read b.next) (g' := read b.first) where
  source := read s.outgoing
  middle := read s.middle
  target := read s.incoming
  first := (read_comp s.outgoing b.next).symm.trans
    ((congrArg read s.next).trans (read_comp a.next s.middle))
  next := (read_comp s.middle b.first).symm.trans
    ((congrArg read s.first).trans (read_comp a.first s.incoming))

private theorem Move.ext {P Q R P' Q' R' : Model (profile ends)}
    {p : Arrow P Q} {q : Arrow Q R} {p' : Arrow P' Q'} {q' : Arrow Q' R'}
    {a b : Move p q (f' := p') (g' := q')} (source : a.source = b.source)
    (middle : a.middle = b.middle) (target : a.target = b.target) : a = b := by
  cases a
  cases b
  cases source
  cases middle
  cases target
  rfl

private theorem pairMove_id (a : (Pairs ends).Obj) :
    pairMove ((Pairs ends).id a) = Move.identity (read a.next) (read a.first) :=
  Move.ext (read_id a.outgoing) (read_id a.middle) (read_id a.incoming)

private theorem pairMove_comp (s : (Pairs ends).Hom a b) (t : (Pairs ends).Hom b c) :
    pairMove ((Pairs ends).thenDo s t) = Move.thenMove (read a.next) (read a.first) (pairMove s) (pairMove t) :=
  Move.ext (read_comp s.outgoing t.outgoing) (read_comp s.middle t.middle) (read_comp s.incoming t.incoming)

private abbrev actual (a : (Pairs ends).Obj) := apex a.next a.first
private abbrev openedAt (a : (Pairs ends).Obj) := opened a.next a.first
private abbrev closedAt (a : (Pairs ends).Obj) := closed a.next a.first

private abbrev moved (s : (Pairs ends).Hom a b) :=
  SignatureNativeForwardFusionModels.move (read a.next) (read a.first) (pairMove s)

/-- Act on the complete fusion square in the actual original fixed
    span category. Both old endpoint families stay fixed. -/
def moveApex (s : (Pairs ends).Hom a b) : C.Hom (actual a) (actual b) :=
  write (((openedAt a).thenFamily (moved s)).thenFamily (closedAt b))

private theorem move_reads (s : (Pairs ends).Hom a b) :
    read (moveApex s) = ((openedAt a).thenFamily (moved s)).thenFamily (closedAt b) := read_write _

private theorem moved_apply (s : (Pairs ends).Hom a b) {d : Nat} (x : (family (actual a)).family.total.At d) :
    (openedAt b).value.apply ((read (moveApex s)).value.apply x) =
      (moved s).value.apply ((openedAt a).value.apply x) :=
  (congrArg (fun arrow : Arrow (family (actual a)) (family (actual b)) =>
    (openedAt b).value.apply (arrow.value.apply x)) (move_reads s)).trans
    ((openIso b.next b.first).forward_backward ((moved s).value.apply ((openedAt a).value.apply x)))

theorem move_marked (s : (Pairs ends).Hom a b) (marks : (pairMarks ends).weak s) :
    (originalMarks ends).weak (moveApex s) :=
  write_marked _ (((isoUniform (openIso a.next a.first)).compose
    (Classical.choice (SignatureNativeForwardFusionModels.move_marked (read a.next) (read a.first) (pairMove s)
      ⟨readUniform s.outgoing (Classical.choice marks.1)⟩
      ⟨readUniform s.middle (Classical.choice marks.2.1)⟩
      ⟨readUniform s.incoming (Classical.choice marks.2.2)⟩))).compose
    (isoUniform (openIso b.next b.first).symm))

private theorem move_id (a : (Pairs ends).Obj) : moveApex ((Pairs ends).id a) = C.id (actual a) := by
  apply read_injective
  refine (move_reads ((Pairs ends).id a)).trans (Eq.trans ?_ (read_id (actual a)).symm)
  have same : moved ((Pairs ends).id a) = FamilyMap.identityFamily _ :=
    (congrArg (SignatureNativeForwardFusionModels.move (read a.next) (read a.first)) (pairMove_id a)).trans
      (SignatureNativeForwardFusionModels.move_id (read a.next) (read a.first))
  exact FamilyMap.equal_of_value_eq fun point =>
    (congrArg (fun arrow : Arrow (fusion a.next a.first) (fusion a.next a.first) =>
      (closedAt a).value.apply (arrow.value.apply ((openedAt a).value.apply point))) same).trans
      ((openIso a.next a.first).backward_forward point)

private theorem move_comp (s : (Pairs ends).Hom a b) (t : (Pairs ends).Hom b c) :
    moveApex ((Pairs ends).thenDo s t) = moveApex s ≫ moveApex t := by
  apply read_injective
  refine (move_reads ((Pairs ends).thenDo s t)).trans
    (Eq.trans ?_ ((congrArg (read (moveApex s)).thenFamily (move_reads t)).symm.trans
      (read_comp (moveApex s) (moveApex t)).symm))
  have same : moved ((Pairs ends).thenDo s t) = (moved s).thenFamily (moved t) :=
    (congrArg (SignatureNativeForwardFusionModels.move (read a.next) (read a.first)) (pairMove_comp s t)).trans
      (SignatureNativeForwardFusionModels.move_comp (read a.next) (read a.first) (pairMove s) (pairMove t))
  exact FamilyMap.equal_of_value_eq fun point =>
    (congrArg (fun arrow : Arrow (fusion a.next a.first) (fusion c.next c.first) =>
      (closedAt c).value.apply (arrow.value.apply ((openedAt a).value.apply point))) same).trans
      (congrArg (fun x => (closedAt c).value.apply ((moved t).value.apply x)) (moved_apply s point)).symm

/-- The chosen common comparison model is a strict originally marked
    functor on actual composable forward arrows and moving squares. -/
def apexFunctor (ends : Bool → Model K) : Functor (Pairs ends) (category ends) where
  obj := actual
  map := moveApex
  map_id := move_id
  map_comp := move_comp

private def readSquare {a b : (Arrows ends).Obj} (s : (Arrows ends).Hom a b) :
    Square (read a.value) (read b.value) (Map.identityMap (profile ends)) where
  source := read s.source
  target := read s.target
  commutes := (congrArg FamilyMap.value (read_comp s.source b.value).symm).trans
    ((congrArg (fun arrow => (read arrow).value) s.commutes.symm).trans
      (congrArg FamilyMap.value (read_comp a.value s.target)))

private theorem action_open {a b : (Arrows ends).Obj} (s : (Arrows ends).Hom a b)
    {d : Nat} (point : (family (selected a)).family.total.At d) :
    (selectedRead b.value).value.apply ((read (action s)).value.apply point) =
      (mapped (readSquare s)).value.apply ((selectedRead a.value).value.apply point) := by
  have readAction : read (action s) = ((selectedRead a.value).thenFamily (mapped (readSquare s))).thenFamily
      (selectedName b.value) := read_write _
  exact (congrArg (fun arrow : Arrow (family (selected a)) (family (selected b)) =>
      (selectedRead b.value).value.apply (arrow.value.apply point)) readAction).trans
    ((selectedIso b.value).forward_backward _)

private theorem selected_injective {A B : ReedySpan ends} (h : C.Hom A B) (d : Nat) :
    Function.Injective ((selectedRead h).value.apply (d := d)) := by
  intro a b same
  exact ((selectedIso h).backward_forward a).symm.trans
    ((congrArg (selectedName h).value.apply same).trans ((selectedIso h).backward_forward b))

private theorem leg_open {A B D : ReedySpan ends} (h : C.Hom A B)
    (arrow : Arrow (family D) (triples (read h))) {d : Nat} (x : (family D).family.total.At d) :
    (selectedRead h).value.apply ((read (write (arrow.thenFamily (selectedName h)))).value.apply x) =
      arrow.value.apply x :=
  (congrArg (fun m : Arrow (family D) (family (selected (named h))) =>
    (selectedRead h).value.apply (m.value.apply x)) (read_write (arrow.thenFamily (selectedName h)))).trans
    ((selectedIso h).forward_backward (arrow.value.apply x))

set_option maxHeartbeats 2000000 in
/-- Both chosen source-path refinements commute strictly along the
    actual marked moving squares. -/
theorem first_natural (s : (Pairs ends).Hom a b) :
    moveApex s ≫ firstLeg b.next b.first = firstLeg a.next a.first ≫ action ((firstArrow ends).map s) := by
  apply read_injective
  refine (read_comp (moveApex s) (firstLeg b.next b.first)).trans
    (Eq.trans ?_ (read_comp (firstLeg a.next a.first) (action ((firstArrow ends).map s))).symm)
  apply FamilyMap.equal_of_value_eq
  intro d x
  apply selected_injective b.next d
  let movedX := (read (moveApex s)).value.apply x
  let firstX := (read (firstLeg a.next a.first)).value.apply x
  have natural := (SignatureNativeForwardFusionModels.composed_natural (read a.next) (read a.first) (pairMove s)
    ((openedAt a).value.apply x)).1
  exact (leg_open b.next (firstOpened b.next b.first) movedX).trans
    ((congrArg (fun point => ((oldLeft b.next b.first).value.apply ((composedRaw b.next b.first).value.apply point)))
      (moved_apply s x)).trans
      (natural.trans (((action_open ((firstArrow ends).map s) firstX).trans
        (congrArg (mapped (firstSquare (read a.next) (read a.first) (pairMove s))).value.apply
          (leg_open a.next (firstOpened a.next a.first) x))).symm)))

set_option maxHeartbeats 2000000 in
/-- Both chosen target-path refinements commute strictly along the
    same actual moving comparison squares. -/
theorem second_natural (s : (Pairs ends).Hom a b) :
    moveApex s ≫ secondLeg b.next b.first = secondLeg a.next a.first ≫ action ((secondArrow ends).map s) := by
  apply read_injective
  refine (read_comp (moveApex s) (secondLeg b.next b.first)).trans
    (Eq.trans ?_ (read_comp (secondLeg a.next a.first) (action ((secondArrow ends).map s))).symm)
  apply FamilyMap.equal_of_value_eq
  intro d x
  apply selected_injective b.first d
  let movedX := (read (moveApex s)).value.apply x
  let secondX := (read (secondLeg a.next a.first)).value.apply x
  have natural := (SignatureNativeForwardFusionModels.composed_natural (read a.next) (read a.first) (pairMove s)
    ((openedAt a).value.apply x)).2
  exact (leg_open b.first (secondOpened b.next b.first) movedX).trans
    ((congrArg (fun point => ((oldRight b.next b.first).value.apply ((composedRaw b.next b.first).value.apply point)))
      (moved_apply s x)).trans
      (natural.trans (((action_open ((secondArrow ends).map s) secondX).trans
        (congrArg (mapped (secondSquare (read a.next) (read a.first) (pairMove s))).value.apply
          (leg_open a.first (secondOpened a.next a.first) x))).symm)))

private theorem retag_mapped {P Q P' Q' : Model (profile ends)}
    {a b : Arrow P Q} {a' b' : Arrow P' Q'} (e : a = b) (e' : a' = b')
    (first : Square a a' (Map.identityMap (profile ends))) (next : Square b b' (Map.identityMap (profile ends)))
    (left : first.source.value = next.source.value) (right : first.target.value = next.target.value) :
    (mapped first).thenFamily (retagPath e') = (retagPath e).thenFamily (mapped next) := by
  cases e
  cases e'
  exact FamilyMap.equal_of_value_eq fun point =>
    congrArg (fun m => m.apply point) (SignatureNativeMappingPathBaseChange.mapped_values first next left right)

set_option maxHeartbeats 8000000 in
/-- The selected fusion into the actual strict composite respects
    the same moving marked square, including both original ends. -/
theorem single_natural (s : (Pairs ends).Hom a b) :
    moveApex s ≫ single b.next b.first = single a.next a.first ≫ action ((fusedArrow ends).map s) := by
  apply read_injective
  refine (read_comp (moveApex s) (single b.next b.first)).trans
    (Eq.trans ?_ (read_comp (single a.next a.first) (action ((fusedArrow ends).map s))).symm)
  apply FamilyMap.equal_of_value_eq
  intro d x
  apply selected_injective (b.next ≫ b.first) d
  let movedX := (read (moveApex s)).value.apply x
  let singleX := (read (single a.next a.first)).value.apply x
  let start := ((openedAt a).value.apply x)
  have natural := congrArg (fun m : Arrow (fusion a.next a.first) (triples (RFG b.next b.first)) =>
    m.value.apply start) (SignatureNativeForwardFusionModels.composite_natural (read a.next) (read a.first) (pairMove s))
  have retag := retag_mapped (read_comp a.next a.first).symm (read_comp b.next b.first).symm
    (compositeSquare (read a.next) (read a.first) (pairMove s))
    (readSquare ((fusedArrow ends).map s)) rfl rfl
  let mapOut := mapped (readSquare ((fusedArrow ends).map s))
  have left := leg_open (b.next ≫ b.first) (singleOpened b.next b.first) movedX
  have step := congrArg (fun point : (fusion b.next b.first).family.total.At d =>
      (compareRaw b.next b.first).value.apply ((compositeRaw b.next b.first).value.apply point))
    (moved_apply s x)
  have compare := congrArg (compareRaw b.next b.first).value.apply natural
  have retagged := congrArg (fun m : Arrow (triples (RFG a.next a.first)) (triples (read (b.next ≫ b.first))) =>
    m.value.apply ((compositeRaw a.next a.first).value.apply start)) retag
  have right := (action_open ((fusedArrow ends).map s) singleX).trans
    (congrArg mapOut.value.apply (leg_open (a.next ≫ a.first) (singleOpened a.next a.first) x))
  exact left.trans (step.trans (compare.trans (retagged.trans right.symm)))

end Moving

end
end NatCubical.Glue.Sections.SignatureNativeFixedSpanForwardFusion

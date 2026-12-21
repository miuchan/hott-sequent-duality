import SyntacticCwFHammockFixedShapes
import CubicalSignatureHypercoverSpanComposition
import CubicalSignatureLocalizationTransformations

namespace SyntacticCwF.Hammock.PullbackStrings

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.SignatureHypercoverSpanComposition (detect)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (HypercoverSystem Pullback)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Transformation)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection

universe u

variable {C : SortCategory.{u,u}} (V : ∀ {A B : C.Obj}, C.Hom A B → Prop) (n : Nat)
local infixr:70 " ≫ " => C.thenDo

/-- A finite forward string, its specified final arrow to a terminal
    vertex of the left-hand block, and a cover of that vertex. -/
structure Data where
  chain : Nerve.Simplex C n
  tip : C.Obj
  last : C.Hom (chain.obj (Fin.last n)) tip
  coverApex : C.Obj
  cover : C.Hom coverApex tip
  covered : V cover

variable {V n}

namespace Data

private def lastStep (i : Fin (n+1)) : (Nerve.ordinal n).Hom i (Fin.last n) :=
  ⟨Nat.le_of_lt_succ i.isLt⟩

/-- The actual composite from the indicated string entry to the tip. -/
def toTip (d : Data V n) (i : Fin (n+1)) : C.Hom (d.chain.obj i) d.tip :=
  d.chain.map (lastStep i) ≫ d.last

theorem toTip_last (d : Data V n) : d.toTip (Fin.last n) = d.last :=
  (congrArg (fun f => f ≫ d.last) (d.chain.map_id (Fin.last n))).trans (C.id_then d.last)

theorem toTip_natural (d : Data V n) {i j : Fin (n+1)} (step : (Nerve.ordinal n).Hom i j) :
    d.chain.map step ≫ d.toTip j = d.toTip i :=
  (C.assoc (d.chain.map step) (d.chain.map (lastStep j)) d.last).symm.trans
    (congrArg (fun f => f ≫ d.last) (d.chain.map_comp step (lastStep j)).symm)

end Data

/-- The original strict ladder of strings and the two strict squares
    at their covers. -/
structure Move (first next : Data V n) where
  chain : Transformation first.chain next.chain
  tip : C.Hom first.tip next.tip
  cover : C.Hom first.coverApex next.coverApex
  last_natural : chain.component (Fin.last n) ≫ next.last = first.last ≫ tip
  cover_natural : cover ≫ next.cover = first.cover ≫ tip

namespace Move

def identity (d : Data V n) : Move d d where
  chain :=
    { component := fun i => C.id (d.chain.obj i)
      natural arrow := (C.then_id (d.chain.map arrow)).trans (C.id_then (d.chain.map arrow)).symm }
  tip := C.id d.tip
  cover := C.id d.coverApex
  last_natural := (C.id_then d.last).trans (C.then_id d.last).symm
  cover_natural := (C.id_then d.cover).trans (C.then_id d.cover).symm

private theorem paste {A B G D E F : C.Obj}
    {a : C.Hom A B} {b : C.Hom B G} {c : C.Hom D E} {d : C.Hom E F}
    {p : C.Hom A D} {q : C.Hom B E} {r : C.Hom G F}
    (first : a ≫ q = p ≫ c) (next : b ≫ r = q ≫ d) :
    (a ≫ b) ≫ r = p ≫ c ≫ d :=
  (C.assoc _ _ _).trans ((congrArg (C.thenDo a) next).trans
    ((C.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ d) first).trans (C.assoc _ _ _))))

def thenDo {first next last : Data V n} (a : Move first next) (b : Move next last) : Move first last where
  chain := LocalizedEquivalence.compose a.chain b.chain
  tip := a.tip ≫ b.tip
  cover := a.cover ≫ b.cover
  last_natural := paste a.last_natural b.last_natural
  cover_natural := paste a.cover_natural b.cover_natural

theorem toTip_natural {first next : Data V n} (move : Move first next) (i : Fin (n+1)) :
    move.chain.component i ≫ next.toTip i = first.toTip i ≫ move.tip :=
  (C.assoc (move.chain.component i) (next.chain.map (Data.lastStep i)) next.last).symm.trans
    ((congrArg (fun f => f ≫ next.last) (move.chain.natural (Data.lastStep i)).symm).trans
      ((C.assoc (first.chain.map (Data.lastStep i)) (move.chain.component (Fin.last n)) next.last).trans
        ((congrArg (C.thenDo (first.chain.map (Data.lastStep i))) move.last_natural).trans
          (C.assoc (first.chain.map (Data.lastStep i)) first.last move.tip).symm)))

end Move

variable (system : HypercoverSystem (D := C) V)

/-- The original chosen pullback over each numbered string entry. -/
abbrev chosen (d : Data V n) (i : Fin (n+1)) :=
  (system.baseChange (d.toTip i) d.cover d.covered).val

theorem projection_marked (d : Data V n) (i : Fin (n+1)) : V (chosen system d i).left :=
  (system.baseChange (d.toTip i) d.cover d.covered).property

private theorem forward_fits (d : Data V n) {i j : Fin (n+1)} (step : (Nerve.ordinal n).Hom i j) :
    ((chosen system d i).left ≫ d.chain.map step) ≫ d.toTip j =
      (chosen system d i).right ≫ d.cover :=
  (C.assoc _ _ _).trans ((congrArg (C.thenDo (chosen system d i).left) (d.toTip_natural step)).trans
    (chosen system d i).square)

/-- The induced forward arrow between two specified pullback entries. -/
def forward (d : Data V n) {i j : Fin (n+1)} (step : (Nerve.ordinal n).Hom i j) :
    C.Hom (chosen system d i).apex (chosen system d j).apex :=
  (chosen system d j).lift ((chosen system d i).left ≫ d.chain.map step) (chosen system d i).right (forward_fits system d step)

theorem forward_left (d : Data V n) {i j : Fin (n+1)} (step : (Nerve.ordinal n).Hom i j) :
    forward system d step ≫ (chosen system d j).left = (chosen system d i).left ≫ d.chain.map step :=
  (chosen system d j).lift_left _ _ (forward_fits system d step)

theorem forward_right (d : Data V n) {i j : Fin (n+1)} (step : (Nerve.ordinal n).Hom i j) :
    forward system d step ≫ (chosen system d j).right = (chosen system d i).right :=
  (chosen system d j).lift_right _ _ (forward_fits system d step)

private theorem forward_id (d : Data V n) (i : Fin (n+1)) :
    forward system d ((Nerve.ordinal n).id i) = C.id (chosen system d i).apex := by
  apply detect (chosen system d i)
  · exact (forward_left system d _).trans ((congrArg (C.thenDo (chosen system d i).left) (d.chain.map_id i)).trans
      ((C.then_id _).trans (C.id_then _).symm))
  · exact (forward_right system d _).trans (C.id_then _).symm

private theorem forward_comp (d : Data V n) {i j k : Fin (n+1)}
    (first : (Nerve.ordinal n).Hom i j) (next : (Nerve.ordinal n).Hom j k) :
    forward system d ((Nerve.ordinal n).thenDo first next) = forward system d first ≫ forward system d next := by
  apply detect (chosen system d k)
  · have reads : (forward system d first ≫ forward system d next) ≫ (chosen system d k).left =
        (chosen system d i).left ≫ (d.chain.map first ≫ d.chain.map next) :=
      (C.assoc _ _ _).trans ((congrArg (C.thenDo (forward system d first)) (forward_left system d next)).trans
        ((C.assoc _ _ _).symm.trans ((congrArg (fun a => a ≫ d.chain.map next) (forward_left system d first)).trans (C.assoc _ _ _))))
    exact (forward_left system d _).trans ((congrArg (C.thenDo (chosen system d i).left) (d.chain.map_comp first next)).trans reads.symm)
  · exact (forward_right system d _).trans
      (((C.assoc _ _ _).trans ((congrArg (C.thenDo (forward system d first)) (forward_right system d next)).trans
        (forward_right system d first))).symm)

/-- Pull the entire finite string back to the actual cover of its
    tip, retaining both original projections at all numbered entries. -/
def chain (d : Data V n) : Nerve.Simplex C n where
  obj i := (chosen system d i).apex
  map := forward system d
  map_id := forward_id system d
  map_comp := forward_comp system d

variable {first next : Data V n}

private theorem move_fits (move : Move first next) (i : Fin (n+1)) :
    ((chosen system first i).left ≫ move.chain.component i) ≫ next.toTip i =
      ((chosen system first i).right ≫ move.cover) ≫ next.cover :=
  (C.assoc _ _ _).trans ((congrArg (C.thenDo (chosen system first i).left) (move.toTip_natural i)).trans
    ((C.assoc _ _ _).symm.trans ((congrArg (fun a => a ≫ move.tip) (chosen system first i).square).trans
      ((C.assoc _ _ _).trans ((congrArg (C.thenDo (chosen system first i).right) move.cover_natural.symm).trans
        (C.assoc _ _ _).symm)))))

/-- The induced strict arrow between matching pullback entries
    retains both original maps of the given ladder. -/
def moveAt (move : Move first next) (i : Fin (n+1)) :
    C.Hom (chosen system first i).apex (chosen system next i).apex :=
  (chosen system next i).lift ((chosen system first i).left ≫ move.chain.component i)
    ((chosen system first i).right ≫ move.cover) (move_fits system move i)

theorem moveAt_left (move : Move first next) (i : Fin (n+1)) :
    moveAt system move i ≫ (chosen system next i).left = (chosen system first i).left ≫ move.chain.component i :=
  (chosen system next i).lift_left _ _ (move_fits system move i)

theorem moveAt_right (move : Move first next) (i : Fin (n+1)) :
    moveAt system move i ≫ (chosen system next i).right = (chosen system first i).right ≫ move.cover :=
  (chosen system next i).lift_right _ _ (move_fits system move i)

/-- The resulting map of whole strings is natural at every original
    forward arrow, by the two exact pullback reads. -/
def moveChain (move : Move first next) : Transformation (chain system first) (chain system next) where
  component := moveAt system move
  natural {i j} step := by
    apply detect (chosen system next j)
    · have left : (forward system first step ≫ moveAt system move j) ≫ (chosen system next j).left =
          (chosen system first i).left ≫ (first.chain.map step ≫ move.chain.component j) :=
        (C.assoc _ _ _).trans ((congrArg (C.thenDo (forward system first step)) (moveAt_left system move j)).trans
          ((C.assoc _ _ _).symm.trans ((congrArg (fun a => a ≫ move.chain.component j) (forward_left system first step)).trans (C.assoc _ _ _))))
      have right : (moveAt system move i ≫ forward system next step) ≫ (chosen system next j).left =
          (chosen system first i).left ≫ (move.chain.component i ≫ next.chain.map step) :=
        (C.assoc _ _ _).trans ((congrArg (C.thenDo (moveAt system move i)) (forward_left system next step)).trans
          ((C.assoc _ _ _).symm.trans ((congrArg (fun a => a ≫ next.chain.map step) (moveAt_left system move i)).trans (C.assoc _ _ _))))
      exact left.trans ((congrArg (C.thenDo (chosen system first i).left) (move.chain.natural step)).trans right.symm)
    · have left : (forward system first step ≫ moveAt system move j) ≫ (chosen system next j).right =
          (chosen system first i).right ≫ move.cover :=
        (C.assoc _ _ _).trans ((congrArg (C.thenDo (forward system first step)) (moveAt_right system move j)).trans
          ((C.assoc _ _ _).symm.trans (congrArg (fun a => a ≫ move.cover) (forward_right system first step))))
      exact left.trans (((C.assoc _ _ _).trans ((congrArg (C.thenDo (moveAt system move i))
        (forward_right system next step)).trans (moveAt_right system move i))).symm)

/-- If the original denominator has a strict section, its pulled
    section has exactly the original entry and named terminal section
    as the two projections. -/
def liftSection (d : Data V n) (sectionMap : C.Hom d.tip d.coverApex)
    (split : sectionMap ≫ d.cover = C.id d.tip) (i : Fin (n+1)) :
    C.Hom (d.chain.obj i) (chosen system d i).apex :=
  (chosen system d i).lift (C.id _) (d.toTip i ≫ sectionMap)
    ((C.id_then _).trans (((C.assoc (d.toTip i) sectionMap d.cover).trans
      ((congrArg (C.thenDo (d.toTip i)) split).trans (C.then_id _))).symm))

theorem liftSection_left (d : Data V n) (sectionMap : C.Hom d.tip d.coverApex)
    (split : sectionMap ≫ d.cover = C.id d.tip) (i : Fin (n+1)) :
    liftSection system d sectionMap split i ≫ (chosen system d i).left = C.id _ :=
  (chosen system d i).lift_left _ _ _

theorem liftSection_right (d : Data V n) (sectionMap : C.Hom d.tip d.coverApex)
    (split : sectionMap ≫ d.cover = C.id d.tip) (i : Fin (n+1)) :
    liftSection system d sectionMap split i ≫ (chosen system d i).right = d.toTip i ≫ sectionMap :=
  (chosen system d i).lift_right _ _ _

theorem liftSection_natural (d : Data V n) (sectionMap : C.Hom d.tip d.coverApex)
    (split : sectionMap ≫ d.cover = C.id d.tip) {i j : Fin (n+1)} (step : (Nerve.ordinal n).Hom i j) :
    d.chain.map step ≫ liftSection system d sectionMap split j =
      liftSection system d sectionMap split i ≫ forward system d step := by
  let a := liftSection system d sectionMap split i
  let b := liftSection system d sectionMap split j
  let f := d.chain.map step
  let lifted := forward system d step
  apply detect (chosen system d j)
  · have firstRead : (f ≫ b) ≫ (chosen system d j).left = f :=
      (C.assoc _ _ _).trans ((congrArg (C.thenDo f) (liftSection_left system d sectionMap split j)).trans (C.then_id f))
    have nextRead : (a ≫ lifted) ≫ (chosen system d j).left = f :=
      (C.assoc _ _ _).trans ((congrArg (C.thenDo a) (forward_left system d step)).trans
        ((C.assoc _ _ _).symm.trans ((congrArg (fun p => p ≫ f) (liftSection_left system d sectionMap split i)).trans (C.id_then f))))
    exact firstRead.trans nextRead.symm
  · have firstRead : (f ≫ b) ≫ (chosen system d j).right = d.toTip i ≫ sectionMap :=
      (C.assoc _ _ _).trans ((congrArg (C.thenDo f) (liftSection_right system d sectionMap split j)).trans
        ((C.assoc _ _ _).symm.trans (congrArg (fun p => p ≫ sectionMap) (d.toTip_natural step))))
    have nextRead : (a ≫ lifted) ≫ (chosen system d j).right = d.toTip i ≫ sectionMap :=
      (C.assoc _ _ _).trans ((congrArg (C.thenDo a) (forward_right system d step)).trans
        (liftSection_right system d sectionMap split i))
    exact firstRead.trans nextRead.symm


/-- On the outer ladder identity the original pullback comparison
    is the identity, checked by its two literal projections. -/
theorem moveAt_id (d : Data V n) (i : Fin (n+1)) :
    moveAt system (Move.identity d) i = C.id (chosen system d i).apex := by
  apply detect (chosen system d i)
  · exact (moveAt_left system (Move.identity d) i).trans ((C.then_id _).trans (C.id_then _).symm)
  · exact (moveAt_right system (Move.identity d) i).trans ((C.then_id _).trans (C.id_then _).symm)

/-- Outer ladder composition commutes strictly with the whole
    entrywise pullback construction. -/
theorem moveAt_comp {final : Data V n} (a : Move first next) (b : Move next final) (i : Fin (n+1)) :
    moveAt system (a.thenDo b) i = moveAt system a i ≫ moveAt system b i := by
  apply detect (chosen system final i)
  · have reads : (moveAt system a i ≫ moveAt system b i) ≫ (chosen system final i).left =
        (chosen system first i).left ≫ a.chain.component i ≫ b.chain.component i :=
      (C.assoc _ _ _).trans ((congrArg (C.thenDo (moveAt system a i)) (moveAt_left system b i)).trans
        ((C.assoc _ _ _).symm.trans ((congrArg (fun f => f ≫ b.chain.component i) (moveAt_left system a i)).trans
          (C.assoc _ _ _))))
    exact (moveAt_left system (a.thenDo b) i).trans reads.symm
  · have reads : (moveAt system a i ≫ moveAt system b i) ≫ (chosen system final i).right =
        (chosen system first i).right ≫ a.cover ≫ b.cover :=
      (C.assoc _ _ _).trans ((congrArg (C.thenDo (moveAt system a i)) (moveAt_right system b i)).trans
        ((C.assoc _ _ _).symm.trans ((congrArg (fun f => f ≫ b.cover) (moveAt_right system a i)).trans
          (C.assoc _ _ _))))
    exact (moveAt_right system (a.thenDo b) i).trans reads.symm

/-- Sections at the terminal cover induce natural sections of all
    pulled entries, including under strict outer moves of covers. -/
theorem liftSection_move (move : Move first next) (left : C.Hom first.tip first.coverApex)
    (right : C.Hom next.tip next.coverApex) (leftSplit : left ≫ first.cover = C.id first.tip)
    (rightSplit : right ≫ next.cover = C.id next.tip) (same : left ≫ move.cover = move.tip ≫ right) (i : Fin (n+1)) :
    liftSection system first left leftSplit i ≫ moveAt system move i =
      move.chain.component i ≫ liftSection system next right rightSplit i := by
  let a := liftSection system first left leftSplit i
  let b := liftSection system next right rightSplit i
  let h := moveAt system move i
  let f := move.chain.component i
  apply detect (chosen system next i)
  · have firstRead : (a ≫ h) ≫ (chosen system next i).left = f :=
      (C.assoc _ _ _).trans ((congrArg (C.thenDo a) (moveAt_left system move i)).trans
        ((C.assoc _ _ _).symm.trans ((congrArg (fun p => p ≫ f) (liftSection_left system first left leftSplit i)).trans
          (C.id_then f))))
    have nextRead : (f ≫ b) ≫ (chosen system next i).left = f :=
      (C.assoc _ _ _).trans ((congrArg (C.thenDo f) (liftSection_left system next right rightSplit i)).trans (C.then_id f))
    exact firstRead.trans nextRead.symm
  · calc
    (a ≫ h) ≫ (chosen system next i).right = a ≫ (chosen system first i).right ≫ move.cover :=
      (C.assoc _ _ _).trans (congrArg (C.thenDo a) (moveAt_right system move i))
    _ = (a ≫ (chosen system first i).right) ≫ move.cover := (C.assoc _ _ _).symm
    _ = (first.toTip i ≫ left) ≫ move.cover :=
      congrArg (fun p => p ≫ move.cover) (liftSection_right system first left leftSplit i)
    _ = first.toTip i ≫ left ≫ move.cover := C.assoc _ _ _
    _ = first.toTip i ≫ move.tip ≫ right := congrArg (C.thenDo (first.toTip i)) same
    _ = (first.toTip i ≫ move.tip) ≫ right := (C.assoc _ _ _).symm
    _ = (f ≫ next.toTip i) ≫ right := congrArg (fun p => p ≫ right) (move.toTip_natural i).symm
    _ = f ≫ next.toTip i ≫ right := C.assoc _ _ _
    _ = f ≫ b ≫ (chosen system next i).right :=
      congrArg (C.thenDo f) (liftSection_right system next right rightSplit i).symm
    _ = _ := (C.assoc _ _ _).symm

end SyntacticCwF.Hammock.PullbackStrings

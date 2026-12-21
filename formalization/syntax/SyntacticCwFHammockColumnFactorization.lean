import SyntacticCwFHammockColumns
import CubicalSignatureOperationalHypercovers
import SyntacticCwFHoTTJudgmentalHammockRoofWords

namespace SyntacticCwF.Hammock.ColumnFactorization

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (Pullback HypercoverSystem)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves

universe u

variable {C : SortCategory.{u,u}} {M : Marking C} {n : Nat}
variable {V : ∀ {X Y : C.Obj}, C.Hom X Y → Prop} {A B : Column M n}

abbrev terminalRow (n : Nat) : Fin (n+1) := ⟨n, Nat.lt_succ_self n⟩

private def toTerminal (row : Fin (n+1)) : (Nerve.ordinal n).Hom row (terminalRow n) :=
  ⟨Nat.le_of_lt_succ row.isLt⟩

private theorem map_toTerminal (column : Column M n) {a b : Fin (n+1)} (arrow : (Nerve.ordinal n).Hom a b) :
    C.thenDo (column.diagram.map arrow) (column.diagram.map (toTerminal b)) = column.diagram.map (toTerminal a) :=
  (column.diagram.map_comp arrow (toTerminal b)).symm.trans (congrArg column.diagram.map (Subsingleton.elim _ _))

/-- A chosen terminal-row factorization with a right leg in the stronger denominator class. -/
structure TerminalFactor (V : ∀ {X Y : C.Obj}, C.Hom X Y → Prop) (original : Column.Hom A B) where
  middle : C.Obj
  upper : C.Hom (A.diagram.obj (terminalRow n)) middle
  lower : C.Hom middle (B.diagram.obj (terminalRow n))
  acyclic : V lower
  factors : C.thenDo upper lower = original.component (terminalRow n)

/-- The objectwise outgoing denominators and the marked incoming map are whole natural transformations. -/
structure Factorization (V : ∀ {X Y : C.Obj}, C.Hom X Y → Prop) (original : Column.Hom A B) where
  middle : Column M n
  incoming : Column.Hom A middle
  outgoing : Column.Hom middle B
  incomingMarked : (Column.marking M n).weak incoming
  outgoingAcyclic : ∀ row, V (outgoing.component row)
  factors : Column.thenDo incoming outgoing = original

private theorem pullback_ext {X Y T P : C.Obj} {f : C.Hom X T} {g : C.Hom Y T}
    (pullback : Pullback (D := C) f g) {first next : C.Hom P pullback.apex}
    (left : C.thenDo first pullback.left = C.thenDo next pullback.left)
    (right : C.thenDo first pullback.right = C.thenDo next pullback.right) : first = next := by
  have agreement : C.thenDo (C.thenDo next pullback.left) f = C.thenDo (C.thenDo next pullback.right) g :=
    (C.assoc _ _ _).trans ((congrArg (C.thenDo next) pullback.square).trans (C.assoc _ _ _).symm)
  exact (pullback.unique _ _ agreement first left right).trans (pullback.unique _ _ agreement next rfl rfl).symm

namespace TerminalFactor

variable {original : Column.Hom A B} (factor : TerminalFactor V original) (covers : HypercoverSystem (D := C) V)

def atRow (row : Fin (n+1)) :
    { pullback : Pullback (D := C) (B.diagram.map (toTerminal row)) factor.lower // V pullback.left } :=
  covers.baseChange (B.diagram.map (toTerminal row)) factor.lower factor.acyclic

abbrev square (row : Fin (n+1)) := (factor.atRow covers row).val

private theorem row_agreement {a b : Fin (n+1)} (arrow : (Nerve.ordinal n).Hom a b) :
    C.thenDo (C.thenDo (factor.square covers a).left (B.diagram.map arrow)) (B.diagram.map (toTerminal b)) =
      C.thenDo (factor.square covers a).right factor.lower :=
  (C.assoc _ _ _).trans ((congrArg (C.thenDo (factor.square covers a).left) (map_toTerminal B arrow)).trans
    (factor.square covers a).square)

/-- The inter-row map is the unique map into the new row's chosen pullback. -/
def transition {a b : Fin (n+1)} (arrow : (Nerve.ordinal n).Hom a b) :
    C.Hom (factor.square covers a).apex (factor.square covers b).apex :=
  (factor.square covers b).lift (C.thenDo (factor.square covers a).left (B.diagram.map arrow))
    (factor.square covers a).right (factor.row_agreement covers arrow)

theorem transition_left {a b : Fin (n+1)} (arrow : (Nerve.ordinal n).Hom a b) :
    C.thenDo (factor.transition covers arrow) (factor.square covers b).left =
      C.thenDo (factor.square covers a).left (B.diagram.map arrow) :=
  (factor.square covers b).lift_left _ _ _

theorem transition_right {a b : Fin (n+1)} (arrow : (Nerve.ordinal n).Hom a b) :
    C.thenDo (factor.transition covers arrow) (factor.square covers b).right = (factor.square covers a).right :=
  (factor.square covers b).lift_right _ _ _

private theorem transition_lift_agreement {a b : Fin (n+1)} (arrow : (Nerve.ordinal n).Hom a b) {P : C.Obj}
    (start : C.Hom P (B.diagram.obj a)) (finish : C.Hom P (factor.square covers b).apex)
    (compatible : C.thenDo start (B.diagram.map arrow) = C.thenDo finish (factor.square covers b).left) :
    C.thenDo start (B.diagram.map (toTerminal a)) =
      C.thenDo (C.thenDo finish (factor.square covers b).right) factor.lower := by
  calc
    _ = C.thenDo start (C.thenDo (B.diagram.map arrow) (B.diagram.map (toTerminal b))) :=
      (congrArg (C.thenDo start) (map_toTerminal B arrow)).symm
    _ = C.thenDo (C.thenDo start (B.diagram.map arrow)) (B.diagram.map (toTerminal b)) := (C.assoc _ _ _).symm
    _ = C.thenDo (C.thenDo finish (factor.square covers b).left) (B.diagram.map (toTerminal b)) :=
      congrArg (fun map => C.thenDo map (B.diagram.map (toTerminal b))) compatible
    _ = C.thenDo finish (C.thenDo (factor.square covers b).left (B.diagram.map (toTerminal b))) := C.assoc _ _ _
    _ = C.thenDo finish (C.thenDo (factor.square covers b).right factor.lower) :=
      congrArg (C.thenDo finish) (factor.square covers b).square
    _ = _ := (C.assoc _ _ _).symm

private def transitionLift {a b : Fin (n+1)} (arrow : (Nerve.ordinal n).Hom a b) {P : C.Obj}
    (start : C.Hom P (B.diagram.obj a)) (finish : C.Hom P (factor.square covers b).apex)
    (compatible : C.thenDo start (B.diagram.map arrow) = C.thenDo finish (factor.square covers b).left) :
    C.Hom P (factor.square covers a).apex :=
  (factor.square covers a).lift start (C.thenDo finish (factor.square covers b).right)
    (factor.transition_lift_agreement covers arrow start finish compatible)

/-- Each outgoing naturality square is itself a categorical pullback, with the earlier
row as its chosen universal object. -/
def transitionPullback {a b : Fin (n+1)} (arrow : (Nerve.ordinal n).Hom a b) :
    Pullback (D := C) (B.diagram.map arrow) (factor.square covers b).left where
  apex := (factor.square covers a).apex
  left := (factor.square covers a).left
  right := factor.transition covers arrow
  square := (factor.transition_left covers arrow).symm
  lift := factor.transitionLift covers arrow
  lift_left _ _ _ := (factor.square covers a).lift_left _ _ _
  lift_right start finish compatible := by
    let lifted := factor.transitionLift covers arrow start finish compatible
    apply pullback_ext (factor.square covers b)
    · calc
        _ = C.thenDo lifted (C.thenDo (factor.transition covers arrow) (factor.square covers b).left) := C.assoc _ _ _
        _ = C.thenDo lifted (C.thenDo (factor.square covers a).left (B.diagram.map arrow)) :=
          congrArg (C.thenDo lifted) (factor.transition_left covers arrow)
        _ = C.thenDo (C.thenDo lifted (factor.square covers a).left) (B.diagram.map arrow) := (C.assoc _ _ _).symm
        _ = C.thenDo start (B.diagram.map arrow) :=
          congrArg (fun map => C.thenDo map (B.diagram.map arrow)) ((factor.square covers a).lift_left _ _ _)
        _ = _ := compatible
    · exact (C.assoc _ _ _).trans ((congrArg (C.thenDo lifted) (factor.transition_right covers arrow)).trans
        ((factor.square covers a).lift_right _ _ _))
  unique start finish compatible map left right := by
    have reaches : C.thenDo map (factor.square covers a).right = C.thenDo finish (factor.square covers b).right :=
      (congrArg (C.thenDo map) (factor.transition_right covers arrow).symm).trans
        ((C.assoc _ _ _).symm.trans (congrArg (fun arrow => C.thenDo arrow (factor.square covers b).right) right))
    exact (factor.square covers a).unique start _ (factor.transition_lift_agreement covers arrow start finish compatible) map left reaches

private theorem transition_id (a : Fin (n+1)) :
    factor.transition covers ((Nerve.ordinal n).id a) = C.id (factor.square covers a).apex := by
  apply pullback_ext (factor.square covers a)
  · rw [factor.transition_left, B.diagram.map_id]
    exact (C.then_id _).trans (C.id_then _).symm
  · exact (factor.transition_right covers _).trans (C.id_then _).symm

private theorem transition_comp {a b c : Fin (n+1)} (first : (Nerve.ordinal n).Hom a b) (last : (Nerve.ordinal n).Hom b c) :
    factor.transition covers ((Nerve.ordinal n).thenDo first last) =
      C.thenDo (factor.transition covers first) (factor.transition covers last) := by
  apply pullback_ext (factor.square covers c)
  · calc
      _ = C.thenDo (factor.square covers a).left (B.diagram.map ((Nerve.ordinal n).thenDo first last)) :=
        factor.transition_left covers _
      _ = C.thenDo (factor.square covers a).left (C.thenDo (B.diagram.map first) (B.diagram.map last)) :=
        congrArg (C.thenDo (factor.square covers a).left) (B.diagram.map_comp first last)
      _ = C.thenDo (C.thenDo (factor.square covers a).left (B.diagram.map first)) (B.diagram.map last) :=
        (C.assoc _ _ _).symm
      _ = C.thenDo (C.thenDo (factor.transition covers first) (factor.square covers b).left) (B.diagram.map last) :=
        congrArg (fun arrow => C.thenDo arrow (B.diagram.map last)) (factor.transition_left covers first).symm
      _ = C.thenDo (factor.transition covers first) (C.thenDo (factor.square covers b).left (B.diagram.map last)) := C.assoc _ _ _
      _ = C.thenDo (factor.transition covers first) (C.thenDo (factor.transition covers last) (factor.square covers c).left) :=
        congrArg (C.thenDo (factor.transition covers first)) (factor.transition_left covers last).symm
      _ = _ := (C.assoc _ _ _).symm
  · exact (factor.transition_right covers _).trans
      (((C.assoc _ _ _).trans ((congrArg (C.thenDo (factor.transition covers first))
        (factor.transition_right covers last)).trans (factor.transition_right covers first))).symm)

variable (acyclicWeak : ∀ {X Y : C.Obj} (arrow : C.Hom X Y), V arrow → M.weak arrow)
variable (cancelRight : ∀ {X Y Z : C.Obj} (first : C.Hom X Y) (last : C.Hom Y Z),
  M.weak last → M.weak (C.thenDo first last) → M.weak first)

def column : Column M n where
  diagram :=
    { obj := fun row => (factor.square covers row).apex
      map := factor.transition covers
      map_id := factor.transition_id covers
      map_comp := factor.transition_comp covers }
  marked {a b} arrow := by
    apply cancelRight (factor.transition covers arrow) (factor.square covers b).left
      (acyclicWeak _ (factor.atRow covers b).property)
    rw [factor.transition_left]
    exact M.compose (acyclicWeak _ (factor.atRow covers a).property) (B.marked arrow)

def outgoing : Column.Hom (factor.column covers acyclicWeak cancelRight) B where
  component row := (factor.square covers row).left
  natural arrow := factor.transition_left covers arrow

private theorem incoming_agreement (row : Fin (n+1)) :
    C.thenDo (original.component row) (B.diagram.map (toTerminal row)) =
      C.thenDo (C.thenDo (A.diagram.map (toTerminal row)) factor.upper) factor.lower :=
  (original.natural (toTerminal row)).symm.trans
    ((congrArg (C.thenDo (A.diagram.map (toTerminal row))) factor.factors.symm).trans (C.assoc _ _ _).symm)

def incomingAt (row : Fin (n+1)) : C.Hom (A.diagram.obj row) (factor.square covers row).apex :=
  (factor.square covers row).lift (original.component row) (C.thenDo (A.diagram.map (toTerminal row)) factor.upper)
    (factor.incoming_agreement row)

theorem incoming_left (row : Fin (n+1)) :
    C.thenDo (factor.incomingAt covers row) (factor.square covers row).left = original.component row :=
  (factor.square covers row).lift_left _ _ _

theorem incoming_right (row : Fin (n+1)) :
    C.thenDo (factor.incomingAt covers row) (factor.square covers row).right =
      C.thenDo (A.diagram.map (toTerminal row)) factor.upper :=
  (factor.square covers row).lift_right _ _ _

def incoming : Column.Hom A (factor.column covers acyclicWeak cancelRight) where
  component := factor.incomingAt covers
  natural {a b} arrow := by
    apply pullback_ext (factor.square covers b)
    · calc
        _ = C.thenDo (A.diagram.map arrow) (C.thenDo (factor.incomingAt covers b) (factor.square covers b).left) := C.assoc _ _ _
        _ = C.thenDo (A.diagram.map arrow) (original.component b) :=
          congrArg (C.thenDo (A.diagram.map arrow)) (factor.incoming_left covers b)
        _ = C.thenDo (original.component a) (B.diagram.map arrow) := original.natural arrow
        _ = C.thenDo (C.thenDo (factor.incomingAt covers a) (factor.square covers a).left) (B.diagram.map arrow) :=
          congrArg (fun f => C.thenDo f (B.diagram.map arrow)) (factor.incoming_left covers a).symm
        _ = C.thenDo (factor.incomingAt covers a) (C.thenDo (factor.square covers a).left (B.diagram.map arrow)) := C.assoc _ _ _
        _ = C.thenDo (factor.incomingAt covers a) (C.thenDo (factor.transition covers arrow) (factor.square covers b).left) :=
          congrArg (C.thenDo (factor.incomingAt covers a)) (factor.transition_left covers arrow).symm
        _ = _ := (C.assoc _ _ _).symm
    · calc
        _ = C.thenDo (A.diagram.map arrow) (C.thenDo (factor.incomingAt covers b) (factor.square covers b).right) := C.assoc _ _ _
        _ = C.thenDo (A.diagram.map arrow) (C.thenDo (A.diagram.map (toTerminal b)) factor.upper) :=
          congrArg (C.thenDo (A.diagram.map arrow)) (factor.incoming_right covers b)
        _ = C.thenDo (C.thenDo (A.diagram.map arrow) (A.diagram.map (toTerminal b))) factor.upper := (C.assoc _ _ _).symm
        _ = C.thenDo (A.diagram.map (toTerminal a)) factor.upper :=
          congrArg (fun f => C.thenDo f factor.upper) (map_toTerminal A arrow)
        _ = C.thenDo (factor.incomingAt covers a) (factor.square covers a).right := (factor.incoming_right covers a).symm
        _ = C.thenDo (factor.incomingAt covers a) (C.thenDo (factor.transition covers arrow) (factor.square covers b).right) :=
          congrArg (C.thenDo (factor.incomingAt covers a)) (factor.transition_right covers arrow).symm
        _ = _ := (C.assoc _ _ _).symm

/-- Factor an objectwise marked arrow through the whole column assembled from the chosen
pullbacks of its terminal-row denominator. -/
def extend (marked : (Column.marking M n).weak original) : Factorization V original where
  middle := factor.column covers acyclicWeak cancelRight
  incoming := factor.incoming covers acyclicWeak cancelRight
  outgoing := factor.outgoing covers acyclicWeak cancelRight
  incomingMarked row := by
    apply cancelRight (factor.incomingAt covers row) (factor.square covers row).left
      (acyclicWeak _ (factor.atRow covers row).property)
    rw [factor.incoming_left]
    exact marked row
  outgoingAcyclic row := (factor.atRow covers row).property
  factors := Column.hom_ext (factor.incoming_left covers)

end TerminalFactor

end SyntacticCwF.Hammock.ColumnFactorization

namespace SyntacticCwF.HoTTComprehension.Judgmental.HammockColumnFactorization

open SyntacticCwF.Hammock (Column)
open SyntacticCwF.Hammock.ColumnFactorization (Factorization TerminalFactor terminalRow)
open HammockRoofWords (contextualMarking sliceMarking)

variable {n : Nat}

/-- The original contextual Brown factorization extends to every degree of the written
hammock, with displayed stably weak outgoing legs. -/
noncomputable def contextual {A B : Column contextualMarking n} (original : Column.Hom A B)
    (marked : (Column.marking contextualMarking n).weak original) : Factorization RoofDenominator original := by
  let rowMap := original.component (terminalRow n)
  let chosen := (sourceMappingPath rowMap).factor
  have combined : Weak (comp chosen.incoming chosen.endpoint) := chosen.factors.symm ▸ marked (terminalRow n)
  have outgoingWeak : Weak chosen.endpoint :=
    (weak_two_of_three chosen.incoming chosen.endpoint).2.1 (sourceMappingPath_incoming_weak rowMap) combined
  let terminal : TerminalFactor RoofDenominator original :=
    ⟨chosen.total, chosen.incoming, chosen.endpoint, (roofDenominator_iff_acyclic _).mpr ⟨⟨chosen.display⟩, outgoingWeak⟩,
      chosen.factors⟩
  exact terminal.extend sectionHypercoverSystem (fun _ denominator => WeakUnderPullback.weak denominator.2)
    (fun first last right total => (weak_two_of_three first last).2.2 right total) marked

/-- All rows in a fibrant slice use its actual chosen acyclic pullbacks, with the
original over-base equations on the factorization. -/
noncomputable def fibre (base : TelescopeContext) {A B : Column (sliceMarking base) n} (original : Column.Hom A B)
    (marked : (Column.marking (sliceMarking base) n).weak original) : Factorization (fun {_ _} f => FibrantSlice.Marked f) original := by
  let rowMap := original.component (terminalRow n)
  let chosen := FibrantSlice.factor rowMap
  have combined : FibrantSlice.Weak (chosen.incoming.thenMap chosen.endpoint) := chosen.factors.symm ▸ marked (terminalRow n)
  have outgoingWeak : FibrantSlice.Weak chosen.endpoint :=
    (weak_two_of_three chosen.incoming.value chosen.endpoint.value).2.1 chosen.weak combined
  let terminal : TerminalFactor (fun {_ _} f => FibrantSlice.Marked f) original :=
    ⟨chosen.middle, chosen.incoming, chosen.endpoint, ⟨chosen.display, outgoingWeak⟩, chosen.factors⟩
  exact terminal.extend (FibrantSlice.hypercovers base) (fun _ denominator => denominator.2)
    (fun first last right total => (weak_two_of_three first.value last.value).2.2 right total) marked

end SyntacticCwF.HoTTComprehension.Judgmental.HammockColumnFactorization

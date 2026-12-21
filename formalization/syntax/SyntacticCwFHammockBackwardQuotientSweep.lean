import SyntacticCwFHammockMarkedHorizontalChart

namespace SyntacticCwF.Hammock.BackwardQuotientSweep

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofNerves
open SignatureSimplicialRealization (Simplicial)
open NatCubical.SimpleFunctions (ReductionPath)
open WholeForwardSweep (timed expand horizontal)

universe u
noncomputable section

section Words

variable {C D : SortCategory.{u,u}} {M : Marking C}

/-- Only literal backward identity deletions and backward compositions,
    with an arbitrary finite prefix. Forward occurrences remain named. -/
inductive BackwardStep : {X Y : C.Obj} → Word M X Y → Word M X Y → Prop where
  | drop {X Y : C.Obj} (tail : Word M X Y) :
      BackwardStep (.cons .backward (Edge.identity M .backward X) tail) tail
  | fuse {X Y Z T : C.Obj} (f : Edge M .backward X Y) (g : Edge M .backward Y Z) (tail : Word M Z T) :
      BackwardStep (.cons .backward f (.cons .backward g tail)) (.cons .backward (Edge.join M f g) tail)
  | inside {X Y Z : C.Obj} {d : Direction} (f : Edge M d X Y) {a b : Word M Y Z} :
      BackwardStep a b → BackwardStep (.cons d f a) (.cons d f b)

theorem BackwardStep.step {A B : C.Obj} {a b : Word M A B} (p : BackwardStep a b) : Word.Step a b := by
  induction p with
  | drop tail => exact .drop .backward tail
  | fuse f g tail => exact .fuse f g tail
  | inside f _ ih => exact .inside f ih

theorem BackwardStep.map (N : Marking D) (F : RoofLocalization.Functor C D)
    (keeps : ∀ {a b} (f : C.Hom a b), M.weak f → N.weak (F.map f))
    {X Y : C.Obj} {a b : Word M X Y} (p : BackwardStep a b) :
    BackwardStep (a.map N F keeps) (b.map N F keeps) := by
  induction p with
  | drop tail =>
    change BackwardStep (.cons .backward (Edge.map M N F keeps (Edge.identity M .backward _)) _) _
    rw [Edge.map_identity]
    exact .drop _
  | fuse f g tail =>
    change BackwardStep (.cons .backward (Edge.map M N F keeps f) (.cons .backward (Edge.map M N F keeps g) _))
      (.cons .backward (Edge.map M N F keeps (Edge.join M f g)) _)
    rw [Edge.map_join]
    exact .fuse _ _ _
  | inside f _ ih => exact .inside (Edge.map M N F keeps f) ih

end Words

variable {C : SortCategory.{u,u}} (V : Marking C) (X Y : C.Obj)

private abbrev Raw := rawMappingSpace V X Y

private abbrev Grade (n : Nat) := Quot (BackwardStep (M := Column.marking V n)
  (X := Column.constant V n X) (Y := Column.constant V n Y))

private abbrev take {n : Nat} (w : (Raw V X Y).grade n) : Grade V X Y n :=
  Quot.mk _ w

/-- Actual simplicial quotient of the original raw hammock by the
    entire family of backward-only horizontal reductions. -/
def quotient : Simplicial.{u} where
  grade := Grade V X Y
  restrict shape := Quot.lift (fun w => take V X Y ((Raw V X Y).restrict shape w)) fun _ _ p =>
    Quot.sound (p.map (Column.marking V _) (Column.restrictFunctor V shape) (fun _ h => Column.restrict_marked shape h))
  ident p := by
    induction p using Quot.ind with
    | mk w => exact congrArg (take V X Y) ((Raw V X Y).ident w)
  comp low high p := by
    induction p using Quot.ind with
    | mk w => exact congrArg (take V X Y) ((Raw V X Y).comp low high w)

def project : Simplicial.Map (Raw V X Y) (quotient V X Y) :=
  ⟨take V X Y, fun _ _ => rfl⟩

def normalize : Simplicial.Map (quotient V X Y) (mappingSpace V X Y) where
  apply := Quot.lift Word.reduce (fun _ _ p => Word.reduce_eq_of_steps (.single p.step))
  natural shape p := by
    induction p using Quot.ind with
    | mk w => exact (normalization V X Y).natural shape w

theorem normalize_project :
    (project V X Y).thenMap (normalize V X Y) = normalization V X Y := rfl

variable (W : Marking C) (wide : ∀ {a b} (f : C.Hom a b), W.weak f)
  (F : MovingRoofs.Replacement V W)
  (keeps : ∀ {a b : (UnrestrictedArrowSquares.category W).Obj}
    (q : (UnrestrictedArrowSquares.category W).Hom a b), (ForwardFactorSweep.squares V W).weak q →
      V.weak (F.selected.map q))

section Reductions

/-- Every time slice preserves backward reduction while all forward
    sweeps take place. This is a genuine word reduction on outputs. -/
theorem timed_step {n : Nat} (time : Nerve.OrdinalMap n 1) :
    ∀ {A B : Column V n} {a b : Word (Column.marking V n) A B}, BackwardStep a b →
      Word.Step (timed V W wide F keeps time a) (timed V W wide F keeps time b)
  | _, _, _, _, .drop _ => .drop .backward _
  | _, _, _, _, .fuse f g _ => .fuse f g _
  | _, _, _, _, @BackwardStep.inside _ _ _ _ _ .backward head _ _ step =>
    .inside head (timed_step time step)
  | _, _, _, _, @BackwardStep.inside _ _ _ _ _ .forward _ _ _ step => by
    simp only [timed]
    exact (timed_step time step).append_left _

theorem expand_step {n : Nat} :
    ∀ {A B : Column V n} {a b : Word (Column.marking V n) A B}, BackwardStep a b →
      Word.Step (expand V W wide F keeps a) (expand V W wide F keeps b)
  | _, _, _, _, .drop _ => .drop .backward _
  | _, _, _, _, .fuse f g _ => .fuse f g _
  | _, _, _, _, @BackwardStep.inside _ _ _ _ _ .backward head _ _ step =>
    .inside head (expand_step step)
  | _, _, _, _, @BackwardStep.inside _ _ _ _ _ .forward _ _ _ step => by
    simp only [expand]
    exact (expand_step step).append_left _

end Reductions

/-- The literal expanded endpoint descends to the quotient. -/
def toHorizontal : Simplicial.Map (quotient V X Y) (horizontal V X Y).domain where
  apply := Quot.lift (WholeForwardSweep.expanded V W wide F keeps X Y).apply
    (fun _ _ p => Subtype.ext (Word.reduce_eq_of_steps (.single (expand_step V W wide F keeps p))))
  natural shape p := by
    induction p using Quot.ind with
    | mk w => exact (WholeForwardSweep.expanded V W wide F keeps X Y).natural shape w

/-- The actual hammock of the category of originally marked arrows
    receives every backward-normalized original ladder. -/
def toMarked : Simplicial.Map (quotient V X Y) (mappingSpace (MarkedHorizontalChart.all V) X Y) :=
  (toHorizontal V X Y W wide F keeps).thenMap (MarkedHorizontalChart.inverse V X Y).inv

theorem enterMarked_reads :
    (toMarked V X Y W wide F keeps).thenMap (MarkedHorizontalChart.inclusion V X Y) =
      (toHorizontal V X Y W wide F keeps).thenMap (horizontal V X Y).include_ := by
  rw [← MarkedHorizontalChart.comparison_inclusion]
  change (toHorizontal V X Y W wide F keeps).thenMap
    ((((MarkedHorizontalChart.inverse V X Y).inv).thenMap (MarkedHorizontalChart.comparison V X Y)).thenMap
      (horizontal V X Y).include_) = _
  have read : ((MarkedHorizontalChart.inverse V X Y).inv).thenMap (MarkedHorizontalChart.comparison V X Y) =
      Simplicial.Map.identity (horizontal V X Y).domain := (MarkedHorizontalChart.inverse V X Y).inv_forward
  exact congrArg (fun g => (toHorizontal V X Y W wide F keeps).thenMap
    (g.thenMap (horizontal V X Y).include_)) read

/-- A simultaneous expansion of all forwards, strictly compatible
    with every backward reduction before completion. -/
def homotopy :
    Simplicial.Homotopy (normalize V X Y)
      ((toHorizontal V X Y W wide F keeps).thenMap (horizontal V X Y).include_) where
  value p time := Quot.lift (fun w => Word.reduce (timed V W wide F keeps time w))
    (fun _ _ step => Word.reduce_eq_of_steps (.single (timed_step V W wide F keeps time step))) p
  zero p := by
    induction p using Quot.ind with
    | mk w => exact WholeForwardSweep.zero V W wide F keeps w
  one p := by
    induction p using Quot.ind with
    | mk w => exact WholeForwardSweep.one V W wide F keeps w
  natural shape p time := by
    induction p using Quot.ind with
    | mk w => exact (WholeForwardSweep.homotopy V W wide F keeps X Y).natural shape w time

/-- The same quotient homotopy now ends in the literal entrance from
    the actual original marked-arrow category. -/
def markedHomotopy :
    Simplicial.Homotopy (normalize V X Y)
      ((toMarked V X Y W wide F keeps).thenMap (MarkedHorizontalChart.inclusion V X Y)) :=
  (enterMarked_reads V X Y W wide F keeps).symm ▸ homotopy V X Y W wide F keeps

end
end SyntacticCwF.Hammock.BackwardQuotientSweep

namespace NatCubical.Glue.Sections.SignatureNativeFixedSpanForwardFactorSweep

open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model)
open SignatureNativeEndpointSpanReedyFunctor (ReedySpan)
open SyntacticCwF.Hammock

universe u
noncomputable section

/-- The original fixed native sweeping operation descends along every
    backward deletion and fusion into the actual marked-only hammock. -/
abbrev backwardQuotientHomotopy {K : Context.{u}} {ends : Bool → Model K} (X Y : ReedySpan ends) :=
  BackwardQuotientSweep.markedHomotopy (SignatureNativeFixedSpanHammockEntrance.originalMarks ends) X Y
    (SignatureNativeFixedSpanMappingPaths.allWeak ends) (fun _ => trivial)
    (SignatureNativeFixedSpanMovingRoofReplacement.replacement ends) (keeps ends)

end
end NatCubical.Glue.Sections.SignatureNativeFixedSpanForwardFactorSweep

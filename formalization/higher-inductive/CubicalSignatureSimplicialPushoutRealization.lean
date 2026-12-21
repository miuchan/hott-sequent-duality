import CubicalSignatureSimplicialSpanPushout
import CubicalSignatureSimplicialFibrantReduction

namespace NatCubical.Glue.Sections.SignatureSimplicialPushoutRealization

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Inverse)
open RoofNerves.Nerve (OrdinalMap constantTime)
open SignatureSimplicialRealization (Simplicial Realization Bisimplicial)
open SignatureSimplicialFiltrationLifting (Pushout)
open SignatureSimplicialDoubleMappingCylinder (Span SpanMap Cocone At cylinder outerFace left right join
  outer_join join_zero join_one join_middle augment map component augment_square)
open SignatureSimplicialSpanPushout (Vertices Grade Link pushout cocone linked descend)

universe u v w

noncomputable section

variable (S : Span.{u})

abbrev MonicLeft := ∀ d, Function.Injective (S.toLeft.apply (n := d))

private abbrev LeftLift {d : Nat} (point : S.left.grade d) := ∃ x : S.centre.grade d, S.toLeft.apply x = point

private theorem firstName {d : Nat} (mono : MonicLeft S) (point : S.centre.grade d)
    (has : LeftLift S (S.toLeft.apply point)) : Classical.choose has = point :=
  mono d (Classical.choose_spec has)

private def centreVertex {d : Nat} : Vertices S d → Vertices S d
  | .inl point => by
    classical
    exact if has : LeftLift S point then .inr (S.toRight.apply (Classical.choose has)) else .inl point
  | .inr point => .inr point

private theorem centreVertex_link {d : Nat} (mono : MonicLeft S) {x y : Vertices S d} (link : Link S d x y) :
    centreVertex S x = centreVertex S y := by
  cases link with
  | edge point =>
    let has : LeftLift S (S.toLeft.apply point) := ⟨point, rfl⟩
    simp only [centreVertex, dite_eq_left has, firstName S mono point has]

private def centreRead (mono : MonicLeft S) {d : Nat} : Grade S d → Vertices S d :=
  Quot.lift (centreVertex S) (fun _ _ link => centreVertex_link S mono link)

private theorem centreReads {d : Nat} (point : Vertices S d) :
    Quot.mk (Link S d) (centreVertex S point) = Quot.mk (Link S d) point := by
  cases point with
  | inl point =>
    by_cases has : LeftLift S point
    · rw [centreVertex, dite_eq_left has]
      exact (linked S (Classical.choose has)).symm.trans
        (congrArg (SignatureSimplicialSpanPushout.left S) (Classical.choose_spec has))
    · simp only [centreVertex, dite_eq_right has]
  | inr point => rfl

private def embedVertex {n d : Nat} : Vertices S d → At S n d
  | .inl x => left S x
  | .inr y => right S y

def columnSection (mono : MonicLeft S) (d : Nat) :
    Simplicial.Map ((Bisimplicial.inner (pushout S)).col d) ((cylinder S).col d) where
  apply point := embedVertex S (centreRead S mono point)
  natural a point := by
    change embedVertex S (centreRead S mono point) = outerFace S a (embedVertex S (centreRead S mono point))
    cases centreRead S mono point <;> rfl

theorem columnSection_reads (mono : MonicLeft S) (d : Nat) :
    (columnSection S mono d).thenMap ((augment (cocone S)).col d) = Simplicial.Map.identity _ := by
  apply Simplicial.Map.ext
  intro n point
  have reads (vertices : Vertices S d) : ((augment (cocone S)).col d).apply
      (n := n) (embedVertex S vertices) = Quot.mk (Link S d) vertices := by cases vertices <;> rfl
  rw [show ((columnSection S mono d).thenMap ((augment (cocone S)).col d)).apply point =
    ((augment (cocone S)).col d).apply (embedVertex S (centreRead S mono point)) from rfl, reads]
  induction point using Quot.ind with
  | mk x => exact centreReads S x

private def later {n : Nat} (first next : OrdinalMap n 1) : OrdinalMap n 1 where
  value i := ⟨max (first.value i).val (next.value i).val,
    Nat.max_lt.mpr ⟨(first.value i).isLt, (next.value i).isLt⟩⟩
  mono le := Nat.max_le.mpr ⟨Nat.le_trans (first.mono le) (Nat.le_max_left _ _),
    Nat.le_trans (next.mono le) (Nat.le_max_right _ _)⟩

private theorem later_zero_left {n : Nat} (time : OrdinalMap n 1) : later (constantTime n false) time = time :=
  SignatureSimplicialOrdinals.ext (fun i => Fin.ext (Nat.zero_max (time.value i).val))

private theorem later_one_left {n : Nat} (time : OrdinalMap n 1) :
    later (constantTime n true) time = constantTime n true :=
  SignatureSimplicialOrdinals.ext (fun i => Fin.ext (Nat.max_eq_left (Nat.le_of_lt_succ (time.value i).isLt)))

private theorem later_zero_right {n : Nat} (time : OrdinalMap n 1) : later time (constantTime n false) = time :=
  SignatureSimplicialOrdinals.ext (fun i => Fin.ext (Nat.max_zero (time.value i).val))

private theorem later_one_right {n : Nat} (time : OrdinalMap n 1) :
    later time (constantTime n true) = constantTime n true :=
  SignatureSimplicialOrdinals.ext (fun i => Fin.ext (Nat.max_eq_right (Nat.le_of_lt_succ (time.value i).isLt)))

private def sweep {n d : Nat} (time : OrdinalMap n 1) : At S n d → At S n d
  | ⟨.left, point⟩ => by
    classical
    exact if has : LeftLift S point then join S (Classical.choose has) time else left S point
  | ⟨.right, point⟩ => right S point
  | ⟨.middle previous _ _, point⟩ => join S point (later previous time)

private theorem sweep_join {d n : Nat} (mono : MonicLeft S) (point : S.centre.grade d) (position time : OrdinalMap n 1) :
    sweep S time (join S point position) = join S point (later position time) := by
  by_cases zero : position = constantTime n false
  · subst position
    let has : LeftLift S (S.toLeft.apply point) := ⟨point, rfl⟩
    simp only [join_zero, later_zero_left, sweep, dite_eq_left has, firstName S mono point has]
  · by_cases one : position = constantTime n true
    · subst position
      simp only [join_one, later_one_left, sweep]
    · rw [join_middle S point position zero one]
      rfl

private theorem sweep_outer {d m n : Nat} (mono : MonicLeft S) (a : OrdinalMap m n) (time : OrdinalMap n 1)
    (point : At S n d) :
    sweep S (a.comp time) (outerFace S a point) = outerFace S a (sweep S time point) := by
  rcases point with ⟨slot, point⟩
  cases slot with
  | left =>
    change sweep S (a.comp time) (left S point) = outerFace S a (sweep S time (left S point))
    by_cases has : LeftLift S point
    · simpa only [sweep, dite_eq_left has] using (outer_join S a (Classical.choose has) time).symm
    · simp only [sweep, dite_eq_right has]
      rfl
  | right => rfl
  | middle previous _ _ =>
    exact (sweep_join S mono point (a.comp previous) (a.comp time)).trans
      (outer_join S a point (later previous time)).symm

/-- The augmentation in a fixed inner degree retracts its star components.
    The existence of a unique left edge at a vertex is where monicity enters. -/
def columnContraction (mono : MonicLeft S) (d : Nat) : Simplicial.Homotopy
    (Simplicial.Map.identity ((cylinder S).col d)) (((augment (cocone S)).col d).thenMap (columnSection S mono d)) where
  value point time := sweep S time point
  zero point := by
    rcases point with ⟨slot, point⟩
    cases slot with
    | left =>
      by_cases has : LeftLift S point
      · simp only [sweep, dite_eq_left has, join_zero]
        exact congrArg (left S) (Classical.choose_spec has)
      · simp only [sweep, dite_eq_right has]
        rfl
    | right => rfl
    | middle time zero one => exact (congrArg (join S point) (later_zero_right time)).trans (join_middle S point time zero one)
  one point := by
    rcases point with ⟨slot, point⟩
    cases slot with
    | left =>
      change sweep S _ (left S point) = embedVertex S (centreVertex S (.inl point))
      by_cases has : LeftLift S point
      · simp only [sweep, centreVertex, dite_eq_left has, join_one]
        rfl
      · simp only [sweep, centreVertex, dite_eq_right has]
        rfl
    | right => rfl
    | middle time _ _ => exact (congrArg (join S point) (later_one_right time)).trans (join_one S point)
  natural a point time := sweep_outer S mono a time point

variable {E : SortCategory.{v,w}} (eval : Realization.{u,v,w} E)

/-- Columnwise contractions invert the actual augmentation for a monic span. -/
def augmentInverse (mono : MonicLeft S) : Inverse (eval.functor.map (augment (cocone S)).diagonal) :=
  eval.columns _ fun d =>
    ⟨eval.functor.map (columnSection S mono d),
      (eval.functor.map_comp _ _).symm.trans ((eval.homotopy (columnContraction S mono d)).symm.trans (eval.functor.map_id _)),
      (eval.functor.map_comp _ _).symm.trans
        ((congrArg eval.functor.map (columnSection_reads S mono d)).trans (eval.functor.map_id _))⟩

variable {S} {T : Span.{u}} (f : SpanMap S T)

/-- An objectwise equivalence of spans induces a realized equivalence of
    their actual double mapping cylinders before any monicity is required. -/
def cylinderInverse (centre : Inverse (eval.functor.map f.centre)) (left : Inverse (eval.functor.map f.left))
    (right : Inverse (eval.functor.map f.right)) : Inverse (eval.functor.map (map f).diagonal) :=
  eval.rows _ fun n => eval.sums (component f (n := n)) fun slot => by
    cases slot with
    | left => exact left
    | right => exact right
    | middle _ _ _ => exact centre

variable {P Q : Simplicial.{u}} (source : Cocone S P) (target : Cocone T Q)

private def exactPushoutInverse {S : Span.{u}} {Z : Simplicial.{u}} (out : Cocone S Z)
    (property : Pushout S.toLeft S.toRight out.left out.right) : Inverse (eval.functor.map (descend out)) := by
  let can := cocone S
  let readBack := property.glue can.left can.right can.agrees
  have readsLeft := property.readsLeft can.left can.right can.agrees
  have readsRight := property.readsRight can.left can.right can.agrees
  exact eval.strictInverse (descend out) readBack
    ((SignatureSimplicialSpanPushout.universal S).unique _ _ readsLeft readsRight)
    (property.unique _ _ (congrArg (fun map => map.thenMap (descend out)) readsLeft)
      (congrArg (fun map => map.thenMap (descend out)) readsRight))

private def actualAugmentInverse {S : Span.{u}} {Z : Simplicial.{u}} (out : Cocone S Z)
    (property : Pushout S.toLeft S.toRight out.left out.right) (mono : MonicLeft S) :
    Inverse (eval.functor.map (augment out).diagonal) := by
  have reads : (augment (cocone S)).diagonal.thenMap (descend out) = (augment out).diagonal := by
    apply Simplicial.Map.ext
    rintro d ⟨slot, point⟩
    cases slot <;> rfl
  exact (congrArg eval.functor.map reads) ▸
    eval.composed (augmentInverse S eval mono) (exactPushoutInverse eval out property)

/-- Native gluing for two actual pushouts with monic left attaching legs.
    Each horizontal comparison is a strict map of pushout cocones. -/
def preservesPushout
    (sourcePushout : Pushout S.toLeft S.toRight source.left source.right)
    (targetPushout : Pushout T.toLeft T.toRight target.left target.right)
    (sourceMono : MonicLeft S) (targetMono : MonicLeft T)
    (centre : Inverse (eval.functor.map f.centre)) (left : Inverse (eval.functor.map f.left))
    (right : Inverse (eval.functor.map f.right)) (compare : Simplicial.Map P Q)
    (readsLeft : source.left.thenMap compare = f.left.thenMap target.left)
    (readsRight : source.right.thenMap compare = f.right.thenMap target.right) : Inverse (eval.functor.map compare) := by
  have reads := augment_square f source target compare readsLeft readsRight
  have square : E.thenDo (eval.functor.map (map f).diagonal) (eval.functor.map (augment target).diagonal) =
      E.thenDo (eval.functor.map (augment source).diagonal) (eval.functor.map compare) :=
    (eval.functor.map_comp _ _).symm.trans ((congrArg eval.functor.map reads).trans (eval.functor.map_comp _ _))
  exact GuardedCarrierReflection.InvertibleSquare.bottom square
    (actualAugmentInverse eval source sourcePushout sourceMono)
    (actualAugmentInverse eval target targetPushout targetMono)
    (cylinderInverse eval f centre left right)

/-- The canonical pushout comparison for the actual Kan-completion realization. -/
def nativePushout (monoS : MonicLeft S) (monoT : MonicLeft T)
    (centre : Inverse (SignatureSimplicialKanRealization.evaluation.map f.centre))
    (left : Inverse (SignatureSimplicialKanRealization.evaluation.map f.left))
    (right : Inverse (SignatureSimplicialKanRealization.evaluation.map f.right)) :
    Inverse (SignatureSimplicialKanRealization.evaluation.map (SignatureSimplicialSpanPushout.induced f)) :=
  preservesPushout SignatureSimplicialFibrantReduction.nativeRealization f (cocone S) (cocone T)
    (SignatureSimplicialSpanPushout.universal S) (SignatureSimplicialSpanPushout.universal T)
    monoS monoT centre left right (SignatureSimplicialSpanPushout.induced f) rfl rfl


/-- A pushout of a degreewise monomorphism is again degreewise monic.
    The canonical centre reads back each original right vertex. -/
theorem pushoutRightInjective (S : Span.{u}) {Z : Simplicial.{u}} (out : Cocone S Z)
    (property : Pushout S.toLeft S.toRight out.left out.right) (mono : MonicLeft S) (d : Nat) :
    Function.Injective (out.right.apply (n := d)) := by
  let can := cocone S
  let readBack := property.glue can.left can.right can.agrees
  have readRight := property.readsRight can.left can.right can.agrees
  intro a b same
  have source : (can.right.apply a : Grade S d) = can.right.apply b := by
    have read (x : S.right.grade d) : readBack.apply (out.right.apply x) = can.right.apply x :=
      congrArg (fun g : Simplicial.Map S.right (pushout S) => g.apply x) readRight
    exact (read a).symm.trans ((congrArg readBack.apply same).trans (read b))
  exact Sum.inr.inj (congrArg (centreRead S mono) source)

/-- In particular, pushing a realized weak equivalence across a degreewise
    monomorphism leaves the other leg invertible in the actual pushout. -/
def pushoutAlongMono {A B C Z : Simplicial.{u}} (attach : Simplicial.Map A B) (weak : Simplicial.Map A C)
    (fromB : Simplicial.Map B Z) (fromC : Simplicial.Map C Z)
    (actual : Pushout attach weak fromB fromC)
    (mono : ∀ d, Function.Injective (attach.apply (n := d)))
    (inverted : Inverse (eval.functor.map weak)) : Inverse (eval.functor.map fromB) := by
  let first : Span := ⟨A, B, A, attach, Simplicial.Map.identity A⟩
  let next : Span := ⟨A, B, C, attach, weak⟩
  let comparison : SpanMap first next := ⟨Simplicial.Map.identity A, Simplicial.Map.identity B, weak, rfl, rfl⟩
  let old : Cocone first B := ⟨Simplicial.Map.identity B, attach, rfl⟩
  let new : Cocone next Z := ⟨fromB, fromC, actual.square⟩
  let trivial : Pushout first.toLeft first.toRight old.left old.right :=
    ⟨rfl, fun f _ _ => f, fun _ _ _ => rfl, fun _ _ reads => reads, fun _ _ reads _ => reads⟩
  exact preservesPushout eval comparison old new trivial actual mono mono
    (eval.strictInverse (Simplicial.Map.identity A) (Simplicial.Map.identity A) rfl rfl)
    (eval.strictInverse (Simplicial.Map.identity B) (Simplicial.Map.identity B) rfl rfl)
    inverted fromB rfl actual.square

abbrev nativePushoutAlongMono {A B C Z : Simplicial.{u}} :=
  pushoutAlongMono SignatureSimplicialFibrantReduction.nativeRealization (A := A) (B := B) (C := C) (Z := Z)

end
end NatCubical.Glue.Sections.SignatureSimplicialPushoutRealization

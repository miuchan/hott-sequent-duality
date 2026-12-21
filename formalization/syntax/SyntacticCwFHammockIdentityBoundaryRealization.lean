import SyntacticCwFHammockIdentitySubsets
import SyntacticCwFHammockSuccessorRealization
import CubicalSignatureSimplicialFiniteUnion

namespace SyntacticCwF.Hammock.IdentitySubsets

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor Inverse)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial Realization)
open NatCubical.Glue.Sections.SignatureSimplicialBoundaryProduct (Subobject)
open NatCubical.Glue.Sections.SignatureSimplicialFiniteUnion
  (Preserves restrictMap finiteUnion finiteIntersection finiteUnion_iff finiteIntersection_iff
    keepsFiniteUnion keepsFiniteIntersection restrictInverseOfIff finiteUnionInverse)
open FixedShapes (wordSigns)
open LengthFiltration (chartFamily cellsMap boundariesMap)

universe u v w

noncomputable section

variable {C : SortCategory.{u,u}} {M : Marking C}

/-- Test whether a specified original position is a literal identity column. -/
def UnitAt : Nat → {A B : C.Obj} → Word M A B → Prop
  | _, _, _, .nil _ => False
  | 0, _, _, .cons _ arrow _ => arrow.IsUnit
  | j+1, _, _, .cons _ _ rest => UnitAt j rest

theorem unitAt_map {D : SortCategory.{u,u}} (N : Marking D) (F : Functor C D)
    (keeps : ∀ {A B} (arrow : C.Hom A B), M.weak arrow → N.weak (F.map arrow))
    {A B : C.Obj} (word : Word M A B) {position : Nat} (inside : UnitAt position word) :
    UnitAt position (word.map N F keeps) := by
  induction word generalizing position with
  | nil => cases position <;> exact inside
  | cons direction arrow rest ih =>
    cases position with
    | zero =>
      obtain ⟨same, exactUnit⟩ := inside
      cases same
      have unit : arrow = Edge.identity M direction _ := eq_of_heq exactUnit
      cases unit
      exact ⟨rfl, heq_of_eq (Edge.map_identity M N F keeps direction _)⟩
    | succ p => exact ih inside

theorem unitAt_ofHasUnit {A B : C.Obj} (word : Word M A B) :
    word.HasUnit ↔ ∃ j : Fin word.length, UnitAt j.val word := by
  induction word with
  | nil =>
    constructor
    · exact False.elim
    · rintro ⟨j, _⟩
      exact j.elim0
  | cons direction arrow rest ih =>
    constructor
    · rintro (head | tail)
      · exact ⟨⟨0, Nat.succ_pos _⟩, head⟩
      · obtain ⟨j, holds⟩ := ih.mp tail
        exact ⟨j.succ, holds⟩
    · rintro ⟨j, holds⟩
      cases j using Fin.cases with
      | zero => exact Or.inl holds
      | succ j => exact Or.inr (ih.mpr ⟨j, holds⟩)

private def flagLayout : List Direction → (Nat → Bool) → Layout
  | [], _ => []
  | sign :: rest, flags => (sign, flags 0) :: flagLayout rest (fun j => flags (j+1))

private def selected {k : Nat} (positions : List (Fin k)) (j : Nat) : Bool := by
  classical
  exact decide (∃ p ∈ positions, p.val = j)

/-- Keep the original signs and insert identities exactly at the listed positions. -/
def positionLayout {k : Nat} (positions : List (Fin k)) (signs : List Direction) : Layout :=
  flagLayout signs (selected positions)

private theorem flagLayout_signs (signs : List Direction) (flags : Nat → Bool) : (flagLayout signs flags).signs = signs := by
  induction signs generalizing flags with
  | nil => rfl
  | cons sign rest ih => exact congrArg (List.cons sign) (ih _)

theorem positionLayout_signs {k : Nat} (positions : List (Fin k)) (signs : List Direction) :
    (positionLayout positions signs).signs = signs := flagLayout_signs signs _

private theorem fits_flags {A B : C.Obj} (word : Word M A B) (flags : Nat → Bool) :
    Fits (flagLayout (wordSigns word) flags) word ↔ ∀ j, j < word.length → flags j = true → UnitAt j word := by
  induction word generalizing flags with
  | nil =>
    constructor
    · intro _ j lower _
      exact (Nat.not_lt_zero j lower).elim
    · intro _
      trivial
  | cons direction arrow rest ih =>
    change (direction = direction ∧ (flags 0 = true → arrow.IsUnit) ∧
      Fits (flagLayout (wordSigns rest) (fun j => flags (j+1))) rest) ↔ _
    rw [ih]
    constructor
    · rintro ⟨_, atHead, atTail⟩ j lower requested
      cases j with
      | zero => exact atHead requested
      | succ j => exact atTail j (Nat.lt_of_succ_lt_succ lower) requested
    · intro every
      exact ⟨rfl, every 0 (Nat.succ_pos _), fun j inside ask => every (j+1) (Nat.succ_lt_succ inside) ask⟩

private theorem selected_iff {k : Nat} (positions : List (Fin k)) (j : Nat) :
    selected positions j = true ↔ ∃ p ∈ positions, p.val = j := by
  classical
  simp [selected]

/-- Simultaneous unit tests at an arbitrary finite set are exactly a single
    original padding with all those positional flags set. -/
theorem fits_positions {A B : C.Obj} {k : Nat} (positions : List (Fin k)) (word : Word M A B) (length : word.length = k) :
    Fits (positionLayout positions (wordSigns word)) word ↔ ∀ j ∈ positions, UnitAt j.val word := by
  rw [positionLayout, fits_flags]
  constructor
  · intro all j found
    exact all j.val (length.symm ▸ j.isLt) ((selected_iff positions j.val).mpr ⟨j, found, rfl⟩)
  · intro all j _ reads
    obtain ⟨p, found, rfl⟩ := (selected_iff positions j).mp reads
    exact all p found

private theorem flagLayout_filter_empty (signs : List Direction) :
    (flagLayout signs (fun _ => false)).filter Prod.snd = [] := by
  induction signs with
  | nil => rfl
  | cons sign rest ih => simpa [flagLayout] using ih

private theorem flagLayout_filter_single (signs : List Direction) (j : Nat) (inside : j < signs.length) :
    ((flagLayout signs (fun i => decide (i = j))).filter Prod.snd).length = 1 := by
  induction signs generalizing j with
  | nil => exact (Nat.not_lt_zero j inside).elim
  | cons sign rest ih =>
    cases j with
    | zero => simp [flagLayout, flagLayout_filter_empty]
    | succ j =>
      have shifted : (fun i : Nat => decide (i+1 = j+1)) = (fun i => decide (i = j)) := by funext i; simp
      simpa [flagLayout, shifted] using ih j (Nat.lt_of_succ_lt_succ inside)

/-- Each singleton mask from the complete positional family inserts precisely one identity. -/
theorem singletonLayout_count {k : Nat} (j : Fin k) (signs : List Direction) (length : signs.length = k) :
    ((positionLayout [j] signs).filter Prod.snd).length = 1 := by
  have flags : selected [j] = (fun i => decide (i = j.val)) := by
    funext i
    apply Bool.eq_iff_iff.mpr
    rw [selected_iff]
    simp [eq_comm]
  rw [positionLayout, flags]
  exact flagLayout_filter_single signs j.val (length.symm ▸ j.isLt)

/-- The list of singleton positions is exhaustive and contains no duplicates. -/
theorem singletonPositions_regular (k : Nat) : (List.finRange k).Nodup ∧ ∀ j : Fin k, j ∈ List.finRange k := by
  refine ⟨?_, List.mem_finRange⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.finRange_succ, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro found
      obtain ⟨j, _, impossible⟩ := List.mem_map.mp found
      exact Fin.succ_ne_zero j impossible
    · rw [List.Nodup, List.pairwise_map]
      exact ih.imp fun distinct equal => distinct (Fin.succ_inj.mp equal)

section Simplicial

variable (M) (A B : C.Obj) (k : Nat)

/-- The actual unreduced alternating chart restricted at the selected
    original identity positions. -/
def positionalFace (positions : List (Fin (k+1))) : Subobject (chartFamily M A B k).cells where
  holds point := ∀ j ∈ positions, UnitAt j.val point.2.val.val
  restrict shape point has := fun j found =>
    unitAt_map _ (Column.restrictFunctor M shape) (fun _ weak => Column.restrict_marked shape weak)
      point.2.val.val (has j found)

/-- Each positional face is literally the original padding image in its own signed chart. -/
theorem positionalFace_padding (positions : List (Fin (k+1))) {n : Nat}
    (point : (chartFamily M A B k).cells.grade n) :
    (positionalFace M A B k positions).holds point ↔
      ∃ small, Padding (positionLayout positions (wordSigns point.2.val.val)) small point.2.val.val :=
  (fits_positions positions point.2.val.val point.2.val.property).symm.trans fits_iff

/-- The library attachment boundary read in its original alternating cells. -/
def unitBoundary : Subobject (chartFamily M A B k).cells where
  holds point := point.2.val.val.HasUnit
  restrict shape point inside := (LengthFiltration.alternatingBoundary M A B (k+1)).restrict shape point.2 inside

/-- All singletons cover the exact attaching boundary, including a word
    with multiple unit columns in each of the appropriate pieces. -/
theorem singletonUnion_iff {n : Nat} (point : (chartFamily M A B k).cells.grade n) :
    (finiteUnion (fun j => positionalFace M A B k [j]) (List.finRange (k+1))).holds point ↔
      (unitBoundary M A B k).holds point := by
  rw [finiteUnion_iff]
  change (∃ j ∈ List.finRange (k+1), ∀ i ∈ [j], UnitAt i.val point.2.val.val) ↔ point.2.val.val.HasUnit
  constructor
  · rintro ⟨j, _, all⟩
    exact (unitAt_ofHasUnit point.2.val.val).mpr ⟨Fin.cast point.2.val.property.symm j, all j List.mem_cons_self⟩
  · intro inside
    obtain ⟨j, has⟩ := (unitAt_ofHasUnit point.2.val.val).mp inside
    let named : Fin (k+1) := Fin.cast point.2.val.property j
    have insideNamed : UnitAt named.val point.2.val.val := has
    exact ⟨named, List.mem_finRange named, fun i found => (List.mem_singleton.mp found).symm ▸ insideNamed⟩

/-- The intersection of any list of singleton images is the actual
    simultaneous padded face, with its original positions retained. -/
theorem singletonIntersection_iff (positions : List (Fin (k+1))) {n : Nat}
    (point : (chartFamily M A B k).cells.grade n) :
    (finiteIntersection (fun j => positionalFace M A B k [j]) positions).holds point ↔
      (positionalFace M A B k positions).holds point := by
  rw [finiteIntersection_iff]
  exact ⟨fun all j found => all j found j List.mem_cons_self,
    fun all j found i only => (List.mem_singleton.mp only).symm ▸ all j found⟩

/-- Move the original bundled chart boundary into the subobject of cells. -/
def boundaryChart : Simplicial.Map (chartFamily M A B k).boundaries (unitBoundary M A B k).domain :=
  ⟨fun point => ⟨⟨point.1, point.2.val⟩, point.2.property⟩, fun _ _ => rfl⟩

def boundaryChartBack : Simplicial.Map (unitBoundary M A B k).domain (chartFamily M A B k).boundaries :=
  ⟨fun point => ⟨point.val.1, ⟨point.val.2, point.property⟩⟩, fun _ _ => rfl⟩

end Simplicial

section Maps

variable {D : SortCategory.{u,u}} (N : Marking D) (F : Functor C D)
  (keeps : ∀ {A B} (arrow : C.Hom A B), M.weak arrow → N.weak (F.map arrow)) (A B : C.Obj) (k : Nat)

private def retagWord {n : Nat} {a b a' b' : Column N n} (source : a = a') (target : b = b')
    (word : Word (Column.marking N n) a b) : Word (Column.marking N n) a' b' := by
  cases source
  cases target
  exact word

private theorem retag_unitAt {n : Nat} {a b a' b' : Column N n} (source : a = a') (target : b = b')
    (word : Word (Column.marking N n) a b) (position : Nat) :
    UnitAt position (retagWord N source target word) ↔ UnitAt position word := by
  cases source
  cases target
  rfl

/-- The original chart map preserves every simultaneous literal unit test. -/
theorem keepsPositions (positions : List (Fin (k+1))) :
    Preserves (cellsMap M N F keeps A B k) (positionalFace M A B k positions) (positionalFace N (F.obj A) (F.obj B) k positions) :=
  fun {n} point has j found => by
    let w := point.2.val.val
    let source := Column.map_constant N F keeps n A
    let target := Column.map_constant N F keeps n B
    have named := unitAt_map (Column.marking N n) (Column.mapFunctor N F keeps n)
      (fun _ weak => Column.map_marked N F keeps weak) w (has j found)
    exact (retag_unitAt N source target _ j.val).mpr named

/-- The actual original restriction of the chart comparison to a padded face. -/
def positionalMap (positions : List (Fin (k+1))) :=
  restrictMap (cellsMap M N F keeps A B k) (keepsPositions N F keeps A B k positions)

private theorem keepsBoundary : Preserves (cellsMap M N F keeps A B k) (unitBoundary M A B k) (unitBoundary N (F.obj A) (F.obj B) k) :=
  fun point has => ((boundariesMap M N F keeps A B k).apply ⟨point.1, ⟨point.2, has⟩⟩).2.property

variable {E : SortCategory.{v,w}} (eval : Realization.{u,v,w} E)

/-- Inversion on the nonempty simultaneous padded faces implies inversion
    on the literal attaching boundary used in the original length pushout. -/
def boundaryInverseOfPaddedFaces
    (padded : ∀ positions : List (Fin (k+1)), positions ≠ [] →
      Inverse (eval.functor.map (positionalMap N F keeps A B k positions))) :
    Inverse (eval.functor.map (boundariesMap M N F keeps A B k)) := by
  let cells := cellsMap M N F keeps A B k
  let family : ∀ j : Fin (k+1), Preserves cells (positionalFace M A B k [j]) (positionalFace N (F.obj A) (F.obj B) k [j]) :=
    fun j => keepsPositions N F keeps A B k [j]
  let all := List.finRange (k+1)
  let masks := finiteUnionInverse eval cells family all (fun positions positive _ =>
    restrictInverseOfIff eval cells (keepsPositions N F keeps A B k positions)
      (keepsFiniteIntersection cells family positions)
      (fun x => (singletonIntersection_iff M A B k positions x).symm)
      (fun x => (singletonIntersection_iff N (F.obj A) (F.obj B) k positions x).symm) (padded positions positive))
  let boundary := restrictInverseOfIff eval cells (keepsFiniteUnion cells family all) (keepsBoundary N F keeps A B k)
    (singletonUnion_iff M A B k) (singletonUnion_iff N (F.obj A) (F.obj B) k) masks
  exact eval.composed (eval.composed
    (eval.strictInverse (boundaryChart M A B k) (boundaryChartBack M A B k) rfl rfl) boundary)
    (eval.strictInverse (boundaryChartBack N (F.obj A) (F.obj B) k) (boundaryChart N (F.obj A) (F.obj B) k) rfl rfl)


/-- The marked functor on full reduced hammocks is inverted when the zero
    stage, each chart, and each nonempty simultaneous padded face are inverted. -/
def realizedInverseOfPaddedCharts (zero : Inverse (eval.functor.map (LengthFiltration.boundedMap M N F keeps A B 0)))
    (charts : ∀ k, Inverse (eval.functor.map (cellsMap M N F keeps A B k)))
    (padded : ∀ k (positions : List (Fin (k+1))), positions ≠ [] →
      Inverse (eval.functor.map (positionalMap N F keeps A B k positions))) :
    Inverse (eval.functor.map (mapMappingSpace N F keeps A B)) :=
  LengthFiltration.realizedInverseOfCharts M N F keeps A B eval zero charts
    (fun k => boundaryInverseOfPaddedFaces N F keeps A B k eval (padded k))

/-- For functors that reflect equality of the actual endpoints, no
    length-zero hypothesis remains in the padded-chart comparison. -/
def realizedInverseOfPaddedChartsOfReflectsEquality (reflect : F.obj A = F.obj B → A = B)
    (charts : ∀ k, Inverse (eval.functor.map (cellsMap M N F keeps A B k)))
    (padded : ∀ k (positions : List (Fin (k+1))), positions ≠ [] →
      Inverse (eval.functor.map (positionalMap N F keeps A B k positions))) :
    Inverse (eval.functor.map (mapMappingSpace N F keeps A B)) :=
  let zero := LengthFiltration.boundedZeroInverse M N F keeps A B reflect
  realizedInverseOfPaddedCharts N F keeps A B eval
    (eval.strictInverse _ zero.inv zero.forward_inv zero.inv_forward) charts padded

end Maps
end
end SyntacticCwF.Hammock.IdentitySubsets

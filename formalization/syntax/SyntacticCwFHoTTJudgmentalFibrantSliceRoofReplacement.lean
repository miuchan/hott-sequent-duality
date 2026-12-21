import SyntacticCwFHoTTJudgmentalFibrantSliceRoofs
import CubicalSignatureCocycleNerveInitiality
import CubicalSignatureMarkedComma

namespace SyntacticCwF.HoTTComprehension.Judgmental.FibrantSlice.SectionRoofReplacement

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (Cocycle Pullback)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Transformation)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection
open NatCubical.Glue.Sections.SignatureCocycleNerveInitiality (Contraction constant)

variable {B : TelescopeContext} (E : Object B)

local infixr:70 " ≫ " => Judgmental.comp
private abbrev D := Judgmental.category

/-- Actual weak-denominator section roofs in the fibrant slice. Their
    apex already has its stated display over the base. -/
abbrev WeakSectionRoof := Cocycle (D := category B) (fun {_ _} f => Weak f) (terminal B) E

abbrev weakSections : SortCategory :=
  Cocycle.category (D := category B) (fun {_ _} f => Weak f) (terminal B) E

abbrev acyclicSections : SortCategory :=
  Cocycle.category (D := category B) (fun {_ _} f => Marked f) (terminal B) E

/-- The joint arrow of a section roof is its right arrow: the target
    itself is a product with the terminal slice object. -/
abbrev FunctionalSectionRoof := {roof : WeakSectionRoof E // Display roof.right}

abbrev functionalSections : SortCategory where
  Obj := FunctionalSectionRoof E
  Hom first next := (weakSections E).Hom first.val next.val
  id roof := (weakSections E).id roof.val
  thenDo f g := (weakSections E).thenDo f g
  id_then f := (weakSections E).id_then f
  then_id f := (weakSections E).then_id f
  assoc f g h := (weakSections E).assoc f g h

def functionalInclusion : Functor (functionalSections E) (weakSections E) where
  obj := Subtype.val
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A left leg to the terminal slice object is displayed, because it
    is exactly the existing displayed projection of its apex. -/
theorem sectionLeft_display (roof : WeakSectionRoof E) : Display roof.left :=
  (toTerminal_unique roof.left).symm ▸ toTerminal_display roof.apex

def acyclicInclusion : Functor (acyclicSections E) (weakSections E) where
  obj roof := ⟨roof.apex, roof.left, roof.right, roof.cover.2⟩
  map f := ⟨f.value, f.left, f.right⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Reclassifying a weak section as acyclic changes neither original
    leg, the apex, nor the arrows between roofs. -/
def markSections : Functor (weakSections E) (acyclicSections E) where
  obj roof := ⟨roof.apex, roof.left, roof.right, sectionLeft_display E roof, roof.cover⟩
  map f := ⟨f.value, f.left, f.right⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem weak_acyclic_inverse : (markSections E).comp (acyclicInclusion E) = Nerve.identity (weakSections E) := rfl

theorem acyclic_weak_inverse : (acyclicInclusion E).comp (markSections E) = Nerve.identity (acyclicSections E) := rfl

/-- The actual product of the terminal slice base and the target;
    the functional criterion is therefore exactly the stated right
    display, with no chosen comparison of fibres. -/
def terminalProduct :
    Pullback (D := category B) (toTerminal (terminal B)) (toTerminal E) where
  apex := E
  left := toTerminal E
  right := Arrow.identity E
  square := (toTerminal_unique _).trans (toTerminal_unique _).symm
  lift _ right _ := right
  lift_left first _ _ := (toTerminal_unique _).trans (toTerminal_unique first).symm
  lift_right _ right _ := (category B).then_id right
  unique _ _ _ candidate _ read := ((category B).then_id candidate).symm.trans read

private theorem through {A C F G : TelescopeContext} (a : Judgmental.Arrow A C)
    {b : Judgmental.Arrow C F} {c : Judgmental.Arrow F G} {d : Judgmental.Arrow C G}
    (reads : b ≫ c = d) : (a ≫ b) ≫ c = a ≫ d :=
  (D.assoc a b c).trans (congrArg (Judgmental.comp a) reads)

private theorem fromPrefix {A C F G : TelescopeContext} {a : Judgmental.Arrow A C}
    {b : Judgmental.Arrow C F} (c : Judgmental.Arrow F G) {d : Judgmental.Arrow A F}
    (reads : a ≫ b = d) : a ≫ b ≫ c = d ≫ c :=
  (D.assoc a b c).symm.trans (congrArg (fun k => k ≫ c) reads)

private theorem pullback_ext {A C F R : TelescopeContext}
    {a : Judgmental.Arrow A F} {b : Judgmental.Arrow C F}
    (p : Pullback (D := D) a b) {first next : Judgmental.Arrow R p.apex}
    (left : first ≫ p.left = next ≫ p.left) (right : first ≫ p.right = next ≫ p.right) : first = next := by
  have agrees : (next ≫ p.left) ≫ a = (next ≫ p.right) ≫ b :=
    (through next p.square).trans (D.assoc next p.right b).symm
  exact (p.unique _ _ agrees first left right).trans (p.unique _ _ agrees next rfl rfl).symm

variable {E}

private noncomputable def selected (roof : WeakSectionRoof E) :
    {path : SourceMappingPath roof.right.value // Judgmental.Weak path.incoming} :=
  ⟨sourceMappingPath roof.right.value, sourceMappingPath_incoming_weak roof.right.value⟩

/-- The actual source-oriented ambient mapping path of the original
    right leg, with its same whole path coordinate. -/
noncomputable abbrev replacementPath (roof : WeakSectionRoof E) : SourceMappingPath roof.right.value :=
  (selected roof).val

theorem replacementPath_exact (roof : WeakSectionRoof E) :
    replacementPath roof = sourceMappingPath roof.right.value := rfl

attribute [irreducible] selected

/-- Over the base, the replacement projects by the selected target
    leg followed by the existing displayed target projection. -/
noncomputable def model (roof : WeakSectionRoof E) : Object B :=
  let p := replacementPath roof
  ⟨p.square.apex, p.factor.endpoint ≫ E.projection,
    ⟨p.targetDisplay.compose (Classical.choice E.displayed)⟩⟩

noncomputable def right (roof : WeakSectionRoof E) : Arrow (model roof) E :=
  ⟨(replacementPath roof).factor.endpoint, rfl⟩

noncomputable def left (roof : WeakSectionRoof E) : Arrow (model roof) (terminal B) :=
  toTerminal (model roof)

/-- The reflexive graph is an arrow over the original base even
    though the ambient domain retraction is not used as a slice map. -/
noncomputable def graph (roof : WeakSectionRoof E) : Arrow roof.apex (model roof) :=
  let p := replacementPath roof
  ⟨p.incoming, (fromPrefix E.projection p.incoming_target).trans roof.right.over⟩

theorem graph_right (roof : WeakSectionRoof E) : (graph roof).thenMap (right roof) = roof.right :=
  Arrow.ext (replacementPath roof).incoming_target

theorem graph_left (roof : WeakSectionRoof E) : (graph roof).thenMap (left roof) = roof.left :=
  (toTerminal_unique _).trans (toTerminal_unique roof.left).symm

theorem graph_weak (roof : WeakSectionRoof E) : Weak (graph roof) := (selected roof).property

private theorem left_weak (roof : WeakSectionRoof E) : Weak (left roof) := by
  have reads : (graph roof).value ≫ (left roof).value = roof.left.value := congrArg Arrow.value (graph_left roof)
  exact (weak_two_of_three (graph roof).value (left roof).value).2.1 (graph_weak roof)
    (reads.symm ▸ roof.cover)

/-- The replacement is functional in the fixed slice, with the
    actual displayed target leg of the original mapping path. -/
noncomputable def replaceObject (roof : WeakSectionRoof E) : FunctionalSectionRoof E :=
  ⟨⟨model roof, left roof, right roof, left_weak roof⟩, ⟨(replacementPath roof).targetDisplay⟩⟩

private theorem move_fits {first next : WeakSectionRoof E} (move : (weakSections E).Hom first next) :
    ((replacementPath first).square.left ≫ move.value.value) ≫ next.right.value =
      (replacementPath first).square.right ≫ (contextualPath E.total).source :=
  (through (replacementPath first).square.left (congrArg Arrow.value move.right)).trans
    (replacementPath first).square.square

/-- Lift a refinement with its exact original domain and the
    identical whole path coordinate in the original fixed target. -/
noncomputable def movedValue {first next : WeakSectionRoof E} (move : (weakSections E).Hom first next) :
    Judgmental.Arrow (model first).total (model next).total :=
  (replacementPath next).square.lift ((replacementPath first).square.left ≫ move.value.value)
    (replacementPath first).square.right (move_fits move)

theorem moved_domain {first next : WeakSectionRoof E} (move : (weakSections E).Hom first next) :
    movedValue move ≫ (replacementPath next).square.left = (replacementPath first).square.left ≫ move.value.value :=
  (replacementPath next).square.lift_left _ _ (move_fits move)

theorem moved_path {first next : WeakSectionRoof E} (move : (weakSections E).Hom first next) :
    movedValue move ≫ (replacementPath next).square.right = (replacementPath first).square.right :=
  (replacementPath next).square.lift_right _ _ (move_fits move)

private theorem moved_target {first next : WeakSectionRoof E} (move : (weakSections E).Hom first next) :
    movedValue move ≫ (right next).value = (right first).value :=
  fromPrefix (contextualPath E.total).target (moved_path move)

noncomputable def moved {first next : WeakSectionRoof E} (move : (weakSections E).Hom first next) :
    Arrow (model first) (model next) :=
  ⟨movedValue move, fromPrefix E.projection (moved_target move)⟩

/-- Both old section legs commute with each strict refinement of
    the replaced roofs. -/
noncomputable def replaceMove {first next : WeakSectionRoof E} (move : (weakSections E).Hom first next) :
    (functionalSections E).Hom (replaceObject first) (replaceObject next) :=
  ⟨moved move, (toTerminal_unique _).trans (toTerminal_unique (left first)).symm, Arrow.ext (moved_target move)⟩

private theorem moved_id (roof : WeakSectionRoof E) : movedValue ((weakSections E).id roof) = D.id (model roof).total := by
  let move := (weakSections E).id roof
  let p := (replacementPath roof).square
  have first : movedValue move ≫ p.left = D.id p.apex ≫ p.left :=
    (moved_domain move).trans ((D.then_id p.left).trans (D.id_then p.left).symm)
  have next : movedValue move ≫ p.right = D.id p.apex ≫ p.right :=
    (moved_path move).trans (D.id_then p.right).symm
  exact pullback_ext p first next

private theorem moved_comp {first next last : WeakSectionRoof E}
    (a : (weakSections E).Hom first next) (b : (weakSections E).Hom next last) :
    movedValue ((weakSections E).thenDo a b) = movedValue a ≫ movedValue b := by
  let p := (replacementPath last).square
  have firstRead : (movedValue a ≫ movedValue b) ≫ p.left =
      (replacementPath first).square.left ≫ a.value.value ≫ b.value.value :=
    (through (movedValue a) (moved_domain b)).trans
      ((fromPrefix b.value.value (moved_domain a)).trans
        (D.assoc (replacementPath first).square.left a.value.value b.value.value))
  have lastRead : (movedValue a ≫ movedValue b) ≫ p.right = (replacementPath first).square.right :=
    (through (movedValue a) (moved_path b)).trans (moved_path a)
  exact pullback_ext p ((moved_domain ((weakSections E).thenDo a b)).trans firstRead.symm)
    ((moved_path ((weakSections E).thenDo a b)).trans lastRead.symm)

/-- A single replacement functor keeps the original section endpoints
    while making the target leg a display. -/
noncomputable def replace (E : Object B) : Functor (weakSections E) (functionalSections E) where
  obj := replaceObject
  map := replaceMove
  map_id roof := Cocycle.Refinement.ext (D := category B) (fun {_ _} f => Weak f) (Arrow.ext (moved_id roof))
  map_comp a b := Cocycle.Refinement.ext (D := category B) (fun {_ _} f => Weak f) (Arrow.ext (moved_comp a b))

theorem graph_natural {first next : WeakSectionRoof E} (move : (weakSections E).Hom first next) :
    move.value.thenMap (graph next) = (graph first).thenMap (moved move) := by
  let original := replacementPath first
  let newer := replacementPath next
  let P := contextualPath E.total
  apply Arrow.ext
  apply pullback_ext newer.square
  · have firstRead : (move.value.value ≫ newer.incoming) ≫ newer.square.left = move.value.value :=
      (through move.value.value newer.incoming_source).trans (D.then_id move.value.value)
    have nextRead : (original.incoming ≫ movedValue move) ≫ newer.square.left = move.value.value :=
      (through original.incoming (moved_domain move)).trans
        ((fromPrefix move.value.value original.incoming_source).trans (D.id_then move.value.value))
    exact firstRead.trans nextRead.symm
  · have firstRead : (move.value.value ≫ newer.incoming) ≫ newer.square.right = first.right.value ≫ P.refl :=
      (through move.value.value newer.incoming_path).trans (fromPrefix P.refl (congrArg Arrow.value move.right))
    have nextRead : (original.incoming ≫ movedValue move) ≫ newer.square.right = first.right.value ≫ P.refl :=
      (through original.incoming (moved_path move)).trans original.incoming_path
    exact firstRead.trans nextRead.symm

noncomputable def weakUnit (E : Object B) :
    Transformation (Nerve.identity (weakSections E)) ((replace E).comp (functionalInclusion E)) where
  component roof := ⟨graph roof, graph_left roof, graph_right roof⟩
  natural move := Cocycle.Refinement.ext (D := category B) (fun {_ _} f => Weak f) (graph_natural move)

noncomputable def functionalUnit (E : Object B) :
    Transformation (Nerve.identity (functionalSections E)) ((functionalInclusion E).comp (replace E)) where
  component roof := ⟨graph roof.val, graph_left roof.val, graph_right roof.val⟩
  natural move := Cocycle.Refinement.ext (D := category B) (fun {_ _} f => Weak f) (graph_natural move)

/-- The comparison is actual simplicial homotopy in every dimension
    of the two strict roof nerves. -/
noncomputable def weakHomotopy (E : Object B) := Nerve.transformationHomotopy (weakUnit E)

noncomputable def functionalHomotopy (E : Object B) := Nerve.transformationHomotopy (functionalUnit E)


/-- View the same actual functional section as an acyclic section by
    its already displayed terminal leg. -/
def functionalAcyclic (E : Object B) : Functor (functionalSections E) (acyclicSections E) :=
  (functionalInclusion E).comp (markSections E)

noncomputable def replaceAcyclic (E : Object B) : Functor (acyclicSections E) (functionalSections E) :=
  (acyclicInclusion E).comp (replace E)

/-- The strict graph refinements of the actual acyclic section roofs.
    Reclassifying the mark neither changes the apex nor either leg. -/
noncomputable def acyclicUnit (E : Object B) :
    Transformation (Nerve.identity (acyclicSections E)) ((replaceAcyclic E).comp (functionalAcyclic E)) := by
  let compare := LocalizedEquivalence.postcomp (LocalizedEquivalence.precomp (acyclicInclusion E) (weakUnit E))
    (markSections E)
  have start : ((acyclicInclusion E).comp (Nerve.identity (weakSections E))).comp (markSections E) =
      Nerve.identity (acyclicSections E) := acyclic_weak_inverse E
  exact start ▸ compare

noncomputable def functionalAcyclicUnit (E : Object B) :
    Transformation (Nerve.identity (functionalSections E)) ((functionalAcyclic E).comp (replaceAcyclic E)) := by
  have same : (functionalAcyclic E).comp (replaceAcyclic E) = (functionalInclusion E).comp (replace E) :=
    congrArg (fun f => ((functionalInclusion E).comp f).comp (replace E)) (weak_acyclic_inverse E)
  exact same.symm ▸ functionalUnit E

/-- Both all-degree simplicial homotopies for the original marked
    section roof nerves. -/
noncomputable def acyclicHomotopy (E : Object B) := Nerve.transformationHomotopy (acyclicUnit E)

noncomputable def functionalAcyclicHomotopy (E : Object B) := Nerve.transformationHomotopy (functionalAcyclicUnit E)

namespace FunctionalComma

variable (seed : WeakSectionRoof E)

/-- The actual strict under-comma for the functional inclusion in the
    fixed fibrant slice, retaining every permitted strict refinement. -/
noncomputable abbrev comma : SortCategory := MarkedComma.category (functionalInclusion E) seed

private noncomputable def overComparison (E : Object B) :
    Transformation (functionalInclusion E) (((functionalInclusion E).comp (replace E)).comp (functionalInclusion E)) where
  component roof := (weakUnit E).component roof.val
  natural move := (weakUnit E).natural move

noncomputable def middle : Functor (comma seed) (comma seed) :=
  MarkedComma.replace (functionalInclusion E) seed ((functionalInclusion E).comp (replace E)) (overComparison E)

/-- The center is the actual chosen functional replacement of the
    given weak section roof. -/
noncomputable def centre : (comma seed).Obj :=
  ⟨(replace E).obj seed, (weakUnit E).component seed⟩

noncomputable def fromOriginal : Transformation (Nerve.identity (comma seed)) (middle seed) where
  component point := ⟨(functionalUnit E).component point.model, rfl⟩
  natural move := Subtype.ext ((functionalUnit E).natural move.val)

noncomputable def fromCentre : Transformation (constant (comma seed) (comma seed) (centre seed)) (middle seed) where
  component point := ⟨(replace E).map point.route, ((weakUnit E).natural point.route).symm⟩
  natural {first next} move := by
    apply Subtype.ext
    have read : (functionalSections E).thenDo ((functionalSections E).id (centre seed).model)
        ((replace E).map next.route) = (replace E).map next.route :=
      (functionalSections E).id_then _
    exact read.trans ((congrArg (replace E).map move.property.symm).trans
      ((replace E).map_comp first.route move.val))

/-- An actual all-degree contraction of the functional under-comma
    over each weak section roof, without passing through components. -/
noncomputable def contraction : Contraction (comma seed) :=
  ⟨centre seed, .trans (.step (Nerve.transformationHomotopy (fromOriginal seed)))
    (.reverse (.step (Nerve.transformationHomotopy (fromCentre seed))))⟩

end FunctionalComma

end SyntacticCwF.HoTTComprehension.Judgmental.FibrantSlice.SectionRoofReplacement

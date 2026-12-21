import SyntacticCwFHoTTJudgmentalBrownAxioms
import CubicalSignatureHypercoverSpanComposition
import CubicalSignatureCocycleNerveInitiality

namespace SyntacticCwF.MarkedFactorizations

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.SignatureCocycleNerveInitiality (Contraction constant)
open NatCubical.Glue.Sections.SignatureHypercoverSpanComposition (pair refine refine_left refine_right detect)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Cocycle HypercoverSystem)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor Transformation)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves

universe u v

variable {C : SortCategory.{u,v}} (W : ∀ {A B : C.Obj}, C.Hom A B → Prop)
  {X Y : C.Obj} (f : C.Hom X Y)

local infixr:70 " ≫ " => C.thenDo

/-- A strict factorization of one fixed arrow, with its original
    denominator marked. -/
structure Factor where
  apex : C.Obj
  incoming : C.Hom X apex
  denominator : C.Hom apex Y
  marked : W denominator
  factors : incoming ≫ denominator = f

variable {W f}

/-- A move preserves both specified arrows of the original factor. -/
structure Move (first next : Factor W f) where
  value : C.Hom first.apex next.apex
  incoming : first.incoming ≫ value = next.incoming
  denominator : value ≫ next.denominator = first.denominator

namespace Move

theorem ext {first next : Factor W f} {a b : Move first next} (same : a.value = b.value) : a = b := by
  cases a
  cases b
  cases same
  rfl

end Move

/-- Strict factorizations and original commuting moves form an
    ordinary category. -/
def category (W : ∀ {A B : C.Obj}, C.Hom A B → Prop) (f : C.Hom X Y) : SortCategory.{max u v,v} where
  Obj := Factor W f
  Hom := Move
  id first := ⟨C.id first.apex, C.then_id _, C.id_then _⟩
  thenDo a b := ⟨a.value ≫ b.value,
    (C.assoc _ _ _).symm.trans ((congrArg (fun h => h ≫ b.value) a.incoming).trans b.incoming),
    (C.assoc _ _ _).trans ((congrArg (C.thenDo a.value) b.denominator).trans a.denominator)⟩
  id_then f := Move.ext (C.id_then f.value)
  then_id f := Move.ext (C.then_id f.value)
  assoc a b c := Move.ext (C.assoc a.value b.value c.value)

private def denominatorRoof (first : Factor W f) : Cocycle (D := C) W Y Y :=
  ⟨first.apex, first.denominator, first.denominator, first.marked⟩

private def denominatorMove {first next : Factor W f} (move : Move first next) :
    Cocycle.Refinement W (denominatorRoof first) (denominatorRoof next) :=
  ⟨move.value, move.denominator, move.denominator⟩

variable (system : HypercoverSystem (D := C) W) (center : Factor W f)

/-- The selected middle construction uses the original two
    denominators as the two legs of its chosen pullback. -/
abbrev chosen (first : Factor W f) :=
  pair system (denominatorRoof first) (denominatorRoof center)

private theorem incoming_agrees (first : Factor W f) :
    first.incoming ≫ first.denominator = center.incoming ≫ center.denominator :=
  first.factors.trans center.factors.symm

/-- The new incoming map pairs the two actual original incoming maps.
    Its outgoing denominator is marked by actual pullback and composition. -/
def middle (first : Factor W f) : Factor W f := by
  let p := chosen system center first
  let paired := p.lift first.incoming center.incoming (incoming_agrees center first)
  refine ⟨p.apex, paired, p.left ≫ first.denominator,
    system.composition (system.baseChange first.denominator center.denominator center.marked).property first.marked, ?_⟩
  exact (C.assoc paired p.left first.denominator).symm.trans
    ((congrArg (fun h => h ≫ first.denominator)
      (p.lift_left first.incoming center.incoming (incoming_agrees center first))).trans first.factors)

theorem middle_incoming_left (first : Factor W f) :
    (middle system center first).incoming ≫ (chosen system center first).left = first.incoming :=
  (chosen system center first).lift_left _ _ (incoming_agrees center first)

theorem middle_incoming_right (first : Factor W f) :
    (middle system center first).incoming ≫ (chosen system center first).right = center.incoming :=
  (chosen system center first).lift_right _ _ (incoming_agrees center first)

private def middleValue {first next : Factor W f} (move : Move first next) :
    C.Hom (middle system center first).apex (middle system center next).apex :=
  (refine system (denominatorMove move) (Cocycle.Refinement.identity W (denominatorRoof center))).value

theorem middleValue_left {first next : Factor W f} (move : Move first next) :
    middleValue system center move ≫ (chosen system center next).left = (chosen system center first).left ≫ move.value :=
  refine_left system (denominatorMove move) (Cocycle.Refinement.identity W (denominatorRoof center))

theorem middleValue_right {first next : Factor W f} (move : Move first next) :
    middleValue system center move ≫ (chosen system center next).right = (chosen system center first).right :=
  (refine_right system (denominatorMove move) (Cocycle.Refinement.identity W (denominatorRoof center))).trans (C.then_id _)

/-- A middle move retains exactly its two original pullback reads and
    commutes with the original incoming map into the middle factor. -/
def middleMove {first next : Factor W f} (move : Move first next) :
    Move (middle system center first) (middle system center next) := by
  let left := middle system center first
  let nextFactor := middle system center next
  let mapped := middleValue system center move
  let p := chosen system center first
  let q := chosen system center next
  refine ⟨mapped, ?_, ?_⟩
  · apply detect q
    · have throughLeft : left.incoming ≫ mapped ≫ q.left = left.incoming ≫ p.left ≫ move.value :=
        congrArg (C.thenDo left.incoming) (middleValue_left system center move)
      have paired : (left.incoming ≫ p.left) ≫ move.value = first.incoming ≫ move.value :=
        congrArg (fun h => h ≫ move.value) (middle_incoming_left system center first)
      exact (C.assoc left.incoming mapped q.left).trans
        (throughLeft.trans ((C.assoc left.incoming p.left move.value).symm.trans
          (paired.trans (move.incoming.trans (middle_incoming_left system center next).symm))))
    · exact (C.assoc left.incoming mapped q.right).trans
        ((congrArg (C.thenDo left.incoming) (middleValue_right system center move)).trans
          ((middle_incoming_right system center first).trans (middle_incoming_right system center next).symm))
  · change mapped ≫ q.left ≫ next.denominator = p.left ≫ first.denominator
    exact (C.assoc mapped q.left next.denominator).symm.trans
      ((congrArg (fun h => h ≫ next.denominator) (middleValue_left system center move)).trans
        ((C.assoc p.left move.value next.denominator).trans
          (congrArg (C.thenDo p.left) move.denominator)))

def middleFunctor : Functor (category W f) (category W f) where
  obj := middle system center
  map := middleMove system center
  map_id first := by
    apply Move.ext
    apply detect (chosen system center first)
    · exact (middleValue_left system center ((category W f).id first)).trans
        ((C.then_id _).trans (C.id_then _).symm)
    · exact (middleValue_right system center ((category W f).id first)).trans (C.id_then _).symm
  map_comp {first next last} a b := by
    apply Move.ext
    apply detect (chosen system center last)
    · have one : (middleValue system center a ≫ middleValue system center b) ≫ (chosen system center last).left =
          (chosen system center first).left ≫ (a.value ≫ b.value) :=
        (C.assoc _ _ _).trans ((congrArg (C.thenDo (middleValue system center a)) (middleValue_left system center b)).trans
          ((C.assoc _ _ _).symm.trans ((congrArg (fun k => k ≫ b.value) (middleValue_left system center a)).trans
            (C.assoc (chosen system center first).left a.value b.value))))
      exact (middleValue_left system center ((category W f).thenDo a b)).trans one.symm
    · have one : (middleValue system center a ≫ middleValue system center b) ≫ (chosen system center last).right =
          (chosen system center first).right :=
        (C.assoc _ _ _).trans ((congrArg (C.thenDo (middleValue system center a)) (middleValue_right system center b)).trans
          (middleValue_right system center a))
      exact (middleValue_right system center ((category W f).thenDo a b)).trans one.symm

/-- The actual left projection gives the natural strict refinement
    from the middle factor to the original one. -/
def toOriginal : Transformation (middleFunctor system center) (Nerve.identity (category W f)) where
  component first := ⟨(chosen system center first).left, middle_incoming_left system center first, rfl⟩
  natural move := Move.ext (middleValue_left system center move)

/-- The actual right projection gives the natural strict refinement
    from the middle factor to the specified centre. -/
def toCenter : Transformation (middleFunctor system center) (constant (category W f) (category W f) center) where
  component first := ⟨(chosen system center first).right, middle_incoming_right system center first,
    (chosen system center first).square.symm⟩
  natural {first _} move :=
    Move.ext ((middleValue_right system center move).trans (C.then_id (chosen system center first).right).symm)

/-- One specified marked factor yields an explicit contraction of the
    entire actual strict factorization nerve in every degree. -/
def contraction : Contraction (category W f) :=
  ⟨center, .trans (.reverse (.step (Nerve.transformationHomotopy (toOriginal system center))))
    (.step (Nerve.transformationHomotopy (toCenter system center)))⟩

end SyntacticCwF.MarkedFactorizations

namespace SyntacticCwF.HoTTComprehension.Judgmental.MarkedFactorizationContraction

open SyntacticCwF.MarkedFactorizations (Factor contraction)
open NatCubical.Glue.Sections.SignatureCocycleNerveInitiality (Contraction)

variable {X Y : TelescopeContext} (f : Arrow X Y)

private theorem brownEndpointWeak (weak : Weak f) : Weak (sourceMappingPath f).factor.endpoint :=
  (weak_two_of_three (sourceMappingPath f).incoming (sourceMappingPath f).factor.endpoint).2.1
    (sourceMappingPath_incoming_weak f) ((sourceMappingPath f).factor.factors.symm ▸ weak)

/-- For an actual contextual weak arrow, the chosen Brown
    factorization itself is an acyclic-display factor. -/
noncomputable def brownCenter (weak : Weak f) : Factor (C := Judgmental.category) RoofDenominator f :=
  let chosen := (sourceMappingPath f).factor
  ⟨chosen.total, chosen.incoming, chosen.endpoint,
    (roofDenominator_iff_acyclic chosen.endpoint).mpr ⟨⟨chosen.display⟩, brownEndpointWeak f weak⟩, chosen.factors⟩

/-- The actual fixed weak-arrow factorization nerve contracts at its
    chosen Brown factor, using the same hypercover pullbacks. -/
noncomputable def brownContraction (weak : Weak f) :
    Contraction (SyntacticCwF.MarkedFactorizations.category (C := Judgmental.category) RoofDenominator f) :=
  contraction sectionHypercoverSystem (brownCenter f weak)

/-- For a fixed weak arrow every marked factor has weak incoming
    substitution as well, by its original strict factorization law. -/
theorem incoming_weak (weak : Weak f) (factor : Factor (C := Judgmental.category) RoofDenominator f) : Weak factor.incoming := by
  have reads : comp factor.incoming factor.denominator = f := factor.factors
  have combined : Weak (comp factor.incoming factor.denominator) :=
    Eq.mp (congrArg (fun arrow : Arrow X Y => Weak arrow) reads.symm) weak
  exact (weak_two_of_three factor.incoming factor.denominator).2.2 (WeakUnderPullback.weak factor.marked.2) combined

end SyntacticCwF.HoTTComprehension.Judgmental.MarkedFactorizationContraction

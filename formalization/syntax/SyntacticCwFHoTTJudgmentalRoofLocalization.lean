import SyntacticCwFHoTTJudgmentalBrownAxioms
import CubicalSignatureHypercoverLocalization

namespace SyntacticCwF.HoTTComprehension.Judgmental.RoofComponents

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Cocycle)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Functor Inverse)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves

universe u v

variable {X Y : TelescopeContext}

/-- The morphisms are the connected components of the actual strict
    refinement category. By the Brown axioms its marks are exactly
    the acyclic displays of the written context category. -/
noncomputable abbrev category : SortCategory :=
  SignatureHypercoverLocalization.category sectionHypercoverSystem

noncomputable def graph : Functor Judgmental.category category :=
  SignatureHypercoverLocalization.includeGraphs sectionHypercoverSystem

private theorem homotopyInvertsDenominator (f : Arrow X Y) (marked : RoofDenominator f) :
    Nonempty (Inverse (E := homotopyCategory) (homotopyQuotient.map f)) :=
  (weak_iff_iso f).mp (WeakUnderPullback.weak marked.2)

private theorem graphInvertsDenominator (f : Arrow X Y) (marked : RoofDenominator f) :
    Nonempty (Inverse (E := category) (graph.map f)) :=
  ⟨SignatureHypercoverLocalization.inverts sectionHypercoverSystem f marked⟩

/-- The graph of contextual reflexivity is the inverse of the graph
    of its original marked source projection. -/
theorem graphInvertsReflexivity (Y : TelescopeContext) :
    Nonempty (Inverse (E := category) (graph.map (contextualPath Y).refl)) := by
  let P := contextualPath Y
  let source := graph.map P.source
  let diagonal := graph.map P.refl
  obtain ⟨inverse⟩ := graphInvertsDenominator P.source (contextualSource_denominator Y)
  have reads : category.thenDo diagonal source = category.id Y :=
    (graph.map_comp P.refl P.source).symm.trans
      ((congrArg graph.map P.refl_source).trans (graph.map_id Y))
  have identifies : diagonal = inverse.inv :=
    Inverse.cancel_right inverse (reads.trans inverse.inv_forward.symm)
  exact ⟨⟨source, reads, (congrArg (category.thenDo source) identifies).trans inverse.forward_inv⟩⟩

/-- Evaluate components as fractions in the actual contextual homotopy
    quotient, with the original objects literally retained. -/
noncomputable def toHomotopy : Functor category homotopyCategory :=
  SignatureHypercoverLocalization.extend sectionHypercoverSystem homotopyQuotient homotopyInvertsDenominator

/-- The converse sends the class of an original substitution to its
    strict graph roof. -/
noncomputable def fromHomotopy : Functor homotopyCategory category :=
  actualContextualPathObjects.descend graph graphInvertsReflexivity

theorem graph_toHomotopy : graph.comp toHomotopy = homotopyQuotient :=
  SignatureHypercoverLocalization.factorizes sectionHypercoverSystem homotopyQuotient homotopyInvertsDenominator

theorem homotopy_fromHomotopy : homotopyQuotient.comp fromHomotopy = graph :=
  actualContextualPathObjects.descend_agrees graph graphInvertsReflexivity

theorem roundtrip_roofs : toHomotopy.comp fromHomotopy = Nerve.identity category := by
  have agrees : graph.comp (toHomotopy.comp fromHomotopy) = graph :=
    (congrArg (fun F => F.comp fromHomotopy) graph_toHomotopy).trans homotopy_fromHomotopy
  exact (SignatureHypercoverLocalization.extend_unique sectionHypercoverSystem graph graphInvertsDenominator
    (toHomotopy.comp fromHomotopy) agrees).trans
      (SignatureHypercoverLocalization.extend_unique sectionHypercoverSystem graph graphInvertsDenominator
        (Nerve.identity category) rfl).symm

theorem roundtrip_homotopy : fromHomotopy.comp toHomotopy = Nerve.identity homotopyCategory := by
  let inverse : ∀ Y, Nonempty (Inverse (E := homotopyCategory) (homotopyQuotient.map (contextualPath Y).refl)) :=
    fun Y => (weak_iff_iso _).mp (actualContextualPathObjects.refl_weak Y)
  have agrees : homotopyQuotient.comp (fromHomotopy.comp toHomotopy) = homotopyQuotient :=
    (congrArg (fun F => F.comp toHomotopy) homotopy_fromHomotopy).trans graph_toHomotopy
  exact (actualContextualPathObjects.descend_unique homotopyQuotient inverse
    (fromHomotopy.comp toHomotopy) agrees).trans
      (actualContextualPathObjects.descend_unique homotopyQuotient inverse
        (Nerve.identity homotopyCategory) rfl).symm

private theorem congrMap {C D : SortCategory} {F G : Functor C D} (equal : F = G)
    {A B : C.Obj} (f : C.Hom A B) : HEq (F.map f) (G.map f) := by
  cases equal
  rfl

theorem restore_roof (f : category.Hom X Y) : fromHomotopy.map (toHomotopy.map f) = f :=
  eq_of_heq (congrMap roundtrip_roofs f)

theorem restore_homotopy (f : homotopyCategory.Hom X Y) : toHomotopy.map (fromHomotopy.map f) = f :=
  eq_of_heq (congrMap roundtrip_homotopy f)

theorem toHomotopy_graph (f : Arrow X Y) : toHomotopy.map (graph.map f) = homotopyQuotient.map f :=
  eq_of_heq (congrMap graph_toHomotopy f)

theorem fromHomotopy_graph (f : Arrow X Y) : fromHomotopy.map (homotopyQuotient.map f) = graph.map f :=
  rfl

/-- Read the actual fraction of the original strict roof's two legs.
    Any chosen inverse of the left leg in the homotopy quotient gives
    exactly the same morphism. -/
theorem reads_fraction (roof : Cocycle (D := Judgmental.category) RoofDenominator X Y)
    (inverse : Inverse (E := homotopyCategory) (homotopyQuotient.map roof.left)) :
    toHomotopy.map (SignatureHypercoverLocalization.ofRoof roof) =
      homotopyCategory.thenDo inverse.inv (homotopyQuotient.map roof.right) :=
  SignatureHypercoverLocalization.evaluate_inverse homotopyQuotient homotopyInvertsDenominator roof inverse

/-- A strict section of the original marked leg computes the same
    contextual homotopy fraction on the original right leg. -/
theorem reads_section (roof : Cocycle (D := Judgmental.category) RoofDenominator X Y)
    (sectionMap : Arrow X roof.apex) (reads : comp sectionMap roof.left = Judgmental.category.id X) :
    toHomotopy.map (SignatureHypercoverLocalization.ofRoof roof) =
      homotopyQuotient.map (comp sectionMap roof.right) := by
  let F := homotopyQuotient
  let H := homotopyCategory
  obtain ⟨inverse⟩ := homotopyInvertsDenominator roof.left roof.cover
  have mapped : H.thenDo (F.map sectionMap) (F.map roof.left) = H.id X :=
    (F.map_comp sectionMap roof.left).symm.trans ((congrArg F.map reads).trans (F.map_id X))
  have identifies : inverse.inv = F.map sectionMap :=
    Inverse.cancel_right inverse (inverse.inv_forward.trans mapped.symm)
  exact (reads_fraction roof inverse).trans
    ((congrArg (fun arrow => H.thenDo arrow (F.map roof.right)) identifies).trans (F.map_comp sectionMap roof.right).symm)

/-- The original strict roofs form the same component exactly when
    their evaluated contextual homotopy fractions are equal. -/
theorem fraction_eq_iff (before after : Cocycle (D := Judgmental.category) RoofDenominator X Y) :
    toHomotopy.map (SignatureHypercoverLocalization.ofRoof before) =
        toHomotopy.map (SignatureHypercoverLocalization.ofRoof after) ↔
      Nonempty (Nerve.EdgePath (strictRoofCategory X Y) before after) := by
  constructor
  · intro same
    exact Quotient.exact (s := SignatureHypercoverLocalization.connected (strictRoofCategory X Y))
      ((restore_roof (SignatureHypercoverLocalization.ofRoof before)).symm.trans
        ((congrArg fromHomotopy.map same).trans (restore_roof (SignatureHypercoverLocalization.ofRoof after))))
  · intro paths
    exact congrArg toHomotopy.map (Quotient.sound paths)

/-- Every contextual homotopy class has a representative among the
    original strict roofs. -/
theorem fraction_surjective (f : homotopyCategory.Hom X Y) :
    ∃ roof : Cocycle (D := Judgmental.category) RoofDenominator X Y,
      toHomotopy.map (SignatureHypercoverLocalization.ofRoof roof) = f := by
  obtain ⟨roof, named⟩ := Quotient.exists_rep (fromHomotopy.map f)
  exact ⟨roof, (congrArg toHomotopy.map named).trans (restore_homotopy f)⟩

private def mapInverse {C : SortCategory} {D : SortCategory.{u,v}} (F : Functor C D)
    {A B : C.Obj} {f : C.Hom A B} (inverse : Inverse (E := C) f) :
    Inverse (E := D) (F.map f) :=
  ⟨F.map inverse.inv, (F.map_comp _ _).symm.trans ((congrArg F.map inverse.forward_inv).trans (F.map_id A)),
    (F.map_comp _ _).symm.trans ((congrArg F.map inverse.inv_forward).trans (F.map_id B))⟩

/-- Saturation at the original arrows: precisely contextual homotopy
    equivalences become isomorphisms of strict roof components. -/
theorem weak_iff_graph_iso (f : Arrow X Y) :
    Weak f ↔ Nonempty (Inverse (E := category) (graph.map f)) := by
  constructor
  · intro weak
    obtain ⟨inverse⟩ := (weak_iff_iso f).mp weak
    exact ⟨mapInverse fromHomotopy inverse⟩
  · rintro ⟨inverse⟩
    apply (weak_iff_iso f).mpr
    exact ⟨toHomotopy_graph f ▸ mapInverse toHomotopy inverse⟩

/-- Ordinary localization at all contextual weak equivalences, realized
    by components of the original strict roof categories. -/
theorem universal {D : SortCategory.{u,v}} (F : Functor Judgmental.category D)
    (invertsWeak : ∀ {X Y : TelescopeContext} (f : Arrow X Y), Weak f → Nonempty (Inverse (F.map f))) :
    ∃ factor : Functor category D, graph.comp factor = F ∧
      ∀ other : Functor category D, graph.comp other = F → other = factor :=
  SignatureHypercoverLocalization.universal sectionHypercoverSystem F
    (fun f marked => invertsWeak f (WeakUnderPullback.weak marked.2))

end SyntacticCwF.HoTTComprehension.Judgmental.RoofComponents

import CubicalSignatureRankedRoofComparison

namespace NatCubical.Glue.Sections.SignatureRankedSectionedRoofNerve

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open RoofNerves
open SignatureRankedArrowCalculus (Cotensor Restriction)
open SignatureRankedArrowCalculus.Cotensor (thenCube then_post then_constant then_assoc then_unit unit_then)

universe u v

noncomputable section

variable {C : SortCategory.{u,v}} (T : Cotensor C) (weak : ∀ {P Q : C.Obj}, C.Hom P Q → Prop)
  {X Y : C.Obj}

local notation "Ranked" => SignatureRankedRoofComparison.Roof
local notation "RankedMove" => SignatureRankedRoofComparison.Refinement
local notation "RankedCategory" => SignatureRankedRoofComparison.category

/-- At a fixed exterior rank a section is a whole right inverse of the
original marked leg, read at the same rank as the refinement. -/
structure Section (roof : Ranked T weak X Y) where
  value : T.Cube X roof.apex
  splits : C.thenDo value (T.power.map roof.left) = T.constant X

namespace Section

variable {T weak} {first next : Ranked T weak X Y}

theorem ext {a b : Section T weak first} (reads : a.value = b.value) : a = b := by
  cases a
  cases b
  cases reads
  rfl

/-- Transport the section along an actual parametrized refinement. -/
def transport (chosen : Section T weak first) (refines : RankedMove T weak first next) : Section T weak next where
  value := thenCube T chosen.value refines.value
  splits := (then_post T chosen.value refines.value next.left).trans
    ((congrArg (thenCube T chosen.value) refines.left).trans
      ((then_constant T chosen.value first.left).trans chosen.splits))

def restrict {U : Cotensor C} (σ : Restriction T U) (chosen : Section T weak first) :
    Section U weak ((SignatureRankedRoofComparison.restrictRanked weak σ X Y).obj first) where
  value := σ.cube chosen.value
  splits := (σ.cube_post chosen.value first.left).symm.trans
    ((congrArg σ.cube chosen.splits).trans (σ.constant X))

end Section

structure SectionedRoof (X Y : C.Obj) where
  roof : Ranked T weak X Y
  chosen : Section T weak roof

namespace SectionedRoof

variable {T weak} {first next : SectionedRoof T weak X Y}

theorem ext (roof : first.roof = next.roof) (chosen : HEq first.chosen.value next.chosen.value) : first = next := by
  rcases first with ⟨f, fs⟩
  rcases next with ⟨g, gs⟩
  cases roof
  cases Section.ext (eq_of_heq chosen)
  rfl

def restrict {U : Cotensor C} (σ : Restriction T U) (roof : SectionedRoof T weak X Y) : SectionedRoof U weak X Y :=
  ⟨_, roof.chosen.restrict σ⟩

end SectionedRoof

variable {T weak}

structure Refinement (first next : SectionedRoof T weak X Y) where
  underlying : RankedMove T weak first.roof next.roof
  keeps : thenCube T first.chosen.value underlying.value = next.chosen.value

namespace Refinement

variable {first next last : SectionedRoof T weak X Y}

theorem ext {f g : Refinement first next} (reads : f.underlying.value = g.underlying.value) : f = g := by
  cases f
  cases g
  cases SignatureRankedRoofComparison.Refinement.ext reads
  rfl

def id (roof : SectionedRoof T weak X Y) : Refinement roof roof :=
  ⟨SignatureRankedRoofComparison.Refinement.id roof.roof, then_unit T roof.chosen.value⟩

def comp (f : Refinement first next) (g : Refinement next last) : Refinement first last :=
  ⟨f.underlying.comp g.underlying, (then_assoc T first.chosen.value f.underlying.value g.underlying.value).symm.trans
    ((congrArg (fun value => thenCube T value g.underlying.value) f.keeps).trans g.keeps)⟩

def restrict {U : Cotensor C} (σ : Restriction T U) (f : Refinement first next) :
    Refinement (first.restrict σ) (next.restrict σ) :=
  ⟨(SignatureRankedRoofComparison.restrictRanked weak σ X Y).map f.underlying,
    (σ.cube_then first.chosen.value f.underlying.value).symm.trans (congrArg σ.cube f.keeps)⟩

end Refinement

variable (T weak)

def category (X Y : C.Obj) : SortCategory.{max u v,v} where
  Obj := SectionedRoof T weak X Y
  Hom := Refinement
  id := Refinement.id
  thenDo := Refinement.comp
  id_then f := Refinement.ext (unit_then T f.underlying.value)
  then_id f := Refinement.ext (then_unit T f.underlying.value)
  assoc f g h := Refinement.ext (then_assoc T f.underlying.value g.underlying.value h.underlying.value)

def forget (X Y : C.Obj) : Functor (category T weak X Y) (RankedCategory T weak X Y) where
  obj := SectionedRoof.roof
  map := Refinement.underlying
  map_id _ := rfl
  map_comp _ _ := rfl

variable {T}

def restrictFunctor {U : Cotensor C} (σ : Restriction T U) (X Y : C.Obj) :
    Functor (category T weak X Y) (category U weak X Y) where
  obj roof := roof.restrict σ
  map edge := edge.restrict σ
  map_id roof := Refinement.ext (σ.constant roof.roof.apex)
  map_comp f g := Refinement.ext (σ.cube_then f.underlying.value g.underlying.value)

variable {weak}

def startingVertex (m : Nat) : Fin (m+1) := ⟨0, Nat.zero_lt_succ m⟩

abbrev fromStart {m : Nat} (position : Fin (m+1)) :
    (Nerve.ordinal m).Hom (startingVertex m) position :=
  ⟨Nat.zero_le position.val⟩

variable {m : Nat}

/-- A section of the first roof determines the entire lifted chain by
transport along its original parametrized refinements. -/
def selectSimplex (simplex : Nerve.Simplex (RankedCategory T weak X Y) m)
    (chosen : Section T weak (simplex.obj (startingVertex m))) : Nerve.Simplex (category T weak X Y) m where
  obj position := ⟨simplex.obj position, chosen.transport (simplex.map (fromStart position))⟩
  map {a b} edge := ⟨simplex.map edge, by
    refine (then_assoc T chosen.value (simplex.map (fromStart a)).value (simplex.map edge).value).trans ?_
    exact congrArg (fun move => thenCube T chosen.value move.value)
      ((simplex.map_comp (fromStart a) edge).symm.trans (congrArg simplex.map (Subsingleton.elim _ (fromStart b))))⟩
  map_id position := Refinement.ext (congrArg SignatureRankedRoofComparison.Refinement.value (simplex.map_id position))
  map_comp f g := Refinement.ext (congrArg SignatureRankedRoofComparison.Refinement.value (simplex.map_comp f g))

theorem selectSimplex_forget (simplex : Nerve.Simplex (RankedCategory T weak X Y) m)
    (chosen : Section T weak (simplex.obj (startingVertex m))) :
    Nerve.map (forget T weak X Y) (selectSimplex simplex chosen) = simplex := rfl

theorem selectSimplex_start (simplex : Nerve.Simplex (RankedCategory T weak X Y) m)
    (chosen : Section T weak (simplex.obj (startingVertex m))) :
    ((selectSimplex simplex chosen).obj (startingVertex m)).chosen = chosen := by
  apply Section.ext
  have same := (congrArg simplex.map (Subsingleton.elim (fromStart (startingVertex m)) ((Nerve.ordinal m).id _))).trans
    (simplex.map_id (startingVertex m))
  exact (congrArg (fun move => thenCube T chosen.value move.value) same).trans (then_unit T chosen.value)

theorem simplex_ext {first next : Nerve.Simplex (category T weak X Y) m}
    (objects : first.obj = next.obj)
    (edges : ∀ {a b} (edge : (Nerve.ordinal m).Hom a b), HEq (first.map edge).underlying.value (next.map edge).underlying.value) :
    first = next := by
  cases first with
  | mk firstObj firstMap firstId firstComp =>
    cases next with
    | mk nextObj nextMap nextId nextComp =>
      cases objects
      have maps : @firstMap = @nextMap := by
        funext a b arrow
        exact Refinement.ext (eq_of_heq (edges arrow))
      cases maps
      rfl

theorem selectSimplex_exact (simplex : Nerve.Simplex (category T weak X Y) m) :
    selectSimplex (Nerve.map (forget T weak X Y) simplex) (simplex.obj (startingVertex m)).chosen = simplex := by
  apply simplex_ext
  · funext position
    exact SectionedRoof.ext rfl (heq_of_eq (simplex.map (fromStart position)).keeps)
  · intro a b edge
    rfl

theorem selectSimplex_restrict {U : Cotensor C} (σ : Restriction T U)
    (simplex : Nerve.Simplex (RankedCategory T weak X Y) m) (chosen : Section T weak (simplex.obj (startingVertex m))) :
    Nerve.map (restrictFunctor weak σ X Y) (selectSimplex simplex chosen) =
      selectSimplex (Nerve.map (SignatureRankedRoofComparison.restrictRanked weak σ X Y) simplex) (chosen.restrict σ) := by
  apply simplex_ext
  · funext position
    exact SectionedRoof.ext rfl (heq_of_eq (σ.cube_then chosen.value (simplex.map (fromStart position)).value))
  · intro a b edge
    rfl

/-- Restricting the horizontal ordinal retains the original lifted
chain, with the first section transported to the new first vertex. -/
theorem selectSimplex_ordinal {n : Nat} (index : Nerve.OrdinalMap n m)
    (simplex : Nerve.Simplex (RankedCategory T weak X Y) m) (chosen : Section T weak (simplex.obj (startingVertex m))) :
    Nerve.restrict (selectSimplex simplex chosen) index =
      selectSimplex (Nerve.restrict simplex index) (chosen.transport (simplex.map (fromStart (index.value (startingVertex n))))) := by
  apply simplex_ext
  · funext position
    refine SectionedRoof.ext ?_ ?_
    · rfl
    apply heq_of_eq
    let first := fromStart (index.value (startingVertex n))
    let next := index.functor.map (fromStart position)
    have same : (simplex.map first).comp (simplex.map next) = simplex.map (fromStart (index.value position)) :=
      (simplex.map_comp first next).symm.trans (congrArg simplex.map (Subsingleton.elim _ _))
    exact ((congrArg (fun move => thenCube T chosen.value move.value) same).symm.trans
      (then_assoc T chosen.value (simplex.map first).value (simplex.map next).value).symm)
  · intro a b edge
    rfl

abbrev FirstSection (simplex : Nerve.Simplex (RankedCategory T weak X Y) m) :=
  Section T weak (simplex.obj (startingVertex m))

abbrev ForgetFibre (simplex : Nerve.Simplex (RankedCategory T weak X Y) m) :=
  {selected : Nerve.Simplex (category T weak X Y) m // Nerve.map (forget T weak X Y) selected = simplex}

def chooseSimplex (simplex : Nerve.Simplex (RankedCategory T weak X Y) m) (chosen : FirstSection simplex) : ForgetFibre simplex :=
  ⟨selectSimplex simplex chosen, selectSimplex_forget simplex chosen⟩

def firstSection (simplex : Nerve.Simplex (RankedCategory T weak X Y) m) (chosen : ForgetFibre simplex) : FirstSection simplex :=
  cast (congrArg FirstSection chosen.property) (chosen.val.obj (startingVertex m)).chosen

theorem firstSection_choose (simplex : Nerve.Simplex (RankedCategory T weak X Y) m) (chosen : FirstSection simplex) :
    firstSection simplex (chooseSimplex simplex chosen) = chosen := selectSimplex_start simplex chosen

theorem chooseSimplex_firstSection (simplex : Nerve.Simplex (RankedCategory T weak X Y) m) (chosen : ForgetFibre simplex) :
    chooseSimplex simplex (firstSection simplex chosen) = chosen := by
  rcases chosen with ⟨selected, reads⟩
  cases reads
  exact Subtype.ext (selectSimplex_exact selected)

def restrictFibre {U : Cotensor C} (σ : Restriction T U) {simplex : Nerve.Simplex (RankedCategory T weak X Y) m}
    (chosen : ForgetFibre simplex) : ForgetFibre (Nerve.map (SignatureRankedRoofComparison.restrictRanked weak σ X Y) simplex) :=
  ⟨Nerve.map (restrictFunctor weak σ X Y) chosen.val,
    congrArg (Nerve.map (SignatureRankedRoofComparison.restrictRanked weak σ X Y)) chosen.property⟩

theorem chooseSimplex_restrict {U : Cotensor C} (σ : Restriction T U)
    (simplex : Nerve.Simplex (RankedCategory T weak X Y) m) (chosen : FirstSection simplex) :
    restrictFibre σ (chooseSimplex simplex chosen) =
      chooseSimplex (Nerve.map (SignatureRankedRoofComparison.restrictRanked weak σ X Y) simplex) (chosen.restrict σ) :=
  Subtype.ext (selectSimplex_restrict σ simplex chosen)

end
end NatCubical.Glue.Sections.SignatureRankedSectionedRoofNerve

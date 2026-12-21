import CubicalSignatureAlgebraMapCubes
import CubicalSignatureBrownDenominatorComparison

namespace NatCubical.Glue.Sections.SignatureNativeUniverseMappingPostcompose

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeAlgebraMaps (UniverseField)
open SignatureAlgebraMapCubes (At maps restrict constant thenMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (UniformFillers ContractedFibres)

universe u

noncomputable section

variable {B : Context.{u}} {upper lower : Map B russellUniverse.{u}} {domain : UniverseField.{u}}

set_option hygiene false in
local notation "U" => UniverseField.mk B upper
set_option hygiene false in
local notation "A" => UniverseField.mk B lower
set_option hygiene false in
local notation "Dom" => domain.family.family.total

variable (base : Map domain.base B) (p : UniverseField.MapOver U A (Map.identityMap B))

set_option hygiene false in
local notation "InputMaps" => maps (source := domain) (target := U) base
set_option hygiene false in
local notation "OutputMaps" => maps (source := domain) (target := A) base

/-- Postcomposition preserves the entire exterior cube and the fixed native base. -/
def postcompose (p : UniverseField.MapOver U A (Map.identityMap B)) : Map (InputMaps) (OutputMaps) where
  apply cube := thenMap cube (constant p)
  natural _ _ := rfl

theorem postcompose_apply {d e : Nat}
    (cube : (InputMaps).At d) (argument : (Dom).At e) (probe : (representable d).At e) :
    ((postcompose base p).apply cube).value.apply (argument, probe) =
      p.value.apply (cube.value.apply (argument, probe)) :=
  rfl

private def evaluate {first next : UniverseField.{u}} {change : Map first.base next.base} {d : Nat}
    (cube : At change d) (argument : first.family.family.total.At d) : next.family.family.total.At d :=
  cube.value.apply (argument, genericCube d)

private theorem evaluate_restrict {first next : UniverseField.{u}} {change : Map first.base next.base} {d e : Nat}
    (cube : At change d) (argument : first.family.family.total.At d) (sub : CubeSub d e) :
    next.family.family.total.restrict (evaluate cube argument) sub =
      evaluate (restrict cube sub) (first.family.family.total.restrict argument sub) :=
  (cube.value.natural (argument, genericCube d) sub).trans
    (congrArg (fun name => cube.value.apply (first.family.family.total.restrict argument sub, name))
      (Russell.generic_restrict sub))

private abbrev inputAt {d : Nat} (cube : At (source := domain) (target := U) base d) (argument : (Dom).At d) :=
  evaluate (first := domain) (next := U) cube argument

private abbrev outputAt {d : Nat} (cube : At (source := domain) (target := A) base d) (argument : (Dom).At d) :=
  evaluate (first := domain) (next := A) cube argument

section Evaluation

variable {base p} {d : Nat} {face : Extent d}
  (goal : (OutputMaps).At d) (boundary : Partial (InputMaps) face)

def evaluateBoundary (argument : (Dom).At d) : Partial (U).family.family.total face where
  value sub active := inputAt base (boundary.value sub active) ((Dom).restrict argument sub)
  natural sub next active after := (evaluate_restrict (first := domain) (next := U) (boundary.value sub active) ((Dom).restrict argument sub) next).trans
    ((congrArg (fun cube => inputAt base cube ((Dom).restrict ((Dom).restrict argument sub) next))
      (boundary.natural sub next active after)).trans
      (congrArg (inputAt base (boundary.value (sub.thenDo next) after)) ((Dom).compose argument sub next)))
  congruent := by
    intro degree first next same active after
    exact (congrArg (fun cube : (InputMaps).At degree => inputAt base cube ((Dom).restrict argument first))
      (boundary.congruent same active after)).trans
      (congrArg (inputAt base (boundary.value next after)) ((Dom).congruent argument same))

theorem evaluateBoundary_over (compatible : CubeLifting.OnCube (postcompose base p) goal boundary)
    (argument : (Dom).At d) :
    CubeLifting.OnCube p.value (outputAt base goal argument) (evaluateBoundary boundary argument) := by
  intro e sub active
  let atFace : (Dom).At e := (Dom).restrict argument sub
  have exactFace := congrArg (fun cube : (OutputMaps).At e => outputAt base cube atFace) (compatible sub active)
  exact exactFace.trans (evaluate_restrict (first := domain) (next := A) goal argument sub).symm

theorem evaluateBoundary_pull {e : Nat} (argument : (Dom).At d) (sub : CubeSub d e) :
    (evaluateBoundary boundary argument).pull sub =
      evaluateBoundary (boundary.pull sub) ((Dom).restrict argument sub) := by
  apply eq_of_heq (Partial.values_heq rfl _)
  intro f next before after
  exact congrArg (inputAt base (boundary.value (sub.thenDo next) before)) ((Dom).compose argument sub next).symm

end Evaluation

section Fillings

variable {base p} (uniform : UniformFillers (over := p.value) Cofibrations.original)
  {d : Nat} {face : Extent d} (allowed : Cofibrations.original.allows face)
  (goal : (OutputMaps).At d) (boundary : Partial (InputMaps) face)
  (compatible : CubeLifting.OnCube (postcompose base p) goal boundary)

private theorem restrict_over {C E : Presheaf.{u+1}} {map : Map C E} {n r : Nat} {extent : Extent n}
    {name : E.At n} {part : Partial C extent} (good : CubeLifting.OnCube map name part)
    (sub : CubeSub n r) :
    CubeLifting.OnCube map (E.restrict name sub) (part.pull sub) :=
  fun next active => (good (sub.thenDo next) active).trans (E.compose name sub next).symm

def evaluateFill (argument : (Dom).At d) :
    CubeLifting.Fill p.value (outputAt base goal argument) (evaluateBoundary boundary argument) :=
  uniform.lifts face allowed (outputAt base goal argument) (evaluateBoundary boundary argument)
    (evaluateBoundary_over goal boundary compatible argument)

private theorem fill_eq {C E : Presheaf.{u+1}} {map : Map C E} {rank : Nat}
    (fill : UniformFillers (over := map) Cofibrations.original) {left right : Extent rank}
    {g h : E.At rank} {b : Partial C left} {c : Partial C right}
    (known : g = h) (faces : left = right) (data : HEq b c)
    (allowedLeft : Cofibrations.original.allows left) (allowedRight : Cofibrations.original.allows right)
    (before : CubeLifting.OnCube map g b) (after : CubeLifting.OnCube map h c) :
    (fill.lifts left allowedLeft g b before).value = (fill.lifts right allowedRight h c after).value := by
  cases known
  cases faces
  cases data
  rfl

private theorem evaluateFill_natural {e : Nat} (argument : (Dom).At d) (sub : CubeSub d e) :
    (U).family.family.total.restrict (evaluateFill uniform allowed goal boundary compatible argument).value sub =
      (evaluateFill uniform (Cofibrations.original.pull allowed sub) ((OutputMaps).restrict goal sub)
        (boundary.pull sub) (restrict_over compatible sub) ((Dom).restrict argument sub)).value := by
  let over : CubeLifting.OnCube p.value (outputAt base goal argument) (evaluateBoundary boundary argument) :=
    evaluateBoundary_over goal boundary compatible argument
  exact (uniform.natural allowed _ _ over sub (restrict_over over sub)).trans
    (fill_eq uniform (evaluate_restrict (first := domain) (next := A) goal argument sub) rfl
      (heq_of_eq (evaluateBoundary_pull boundary argument sub)) _ _ (restrict_over over sub)
      (evaluateBoundary_over ((OutputMaps).restrict goal sub) (boundary.pull sub) (restrict_over compatible sub) ((Dom).restrict argument sub)))

private theorem evaluateFill_same {face' : Extent d} {goal' : (OutputMaps).At d} {boundary' : Partial (InputMaps) face'}
    (sameGoal : goal = goal') (sameFace : face = face') (sameBoundary : HEq boundary boundary')
    (allowed' : Cofibrations.original.allows face') (compatible' : CubeLifting.OnCube (postcompose base p) goal' boundary')
    (argument : (Dom).At d) :
    (evaluateFill uniform allowed goal boundary compatible argument).value =
      (evaluateFill uniform allowed' goal' boundary' compatible' argument).value := by
  cases sameGoal
  cases sameFace
  cases sameBoundary
  rfl

private def pointwise {e : Nat} (probe : CubeSub d e) (argument : (Dom).At e) :=
  evaluateFill uniform (Cofibrations.original.pull allowed probe) ((OutputMaps).restrict goal probe)
    (boundary.pull probe) (restrict_over compatible probe) argument

private theorem pointwise_congruent {e : Nat} {first next : CubeSub d e} (same : CubeEquivalent first next)
    (argument : (Dom).At e) :
    (pointwise uniform allowed goal boundary compatible first argument).value =
      (pointwise uniform allowed goal boundary compatible next argument).value := by
  have faceEq := Extent.pull_congruent_extent face same
  exact evaluateFill_same uniform (Cofibrations.original.pull allowed first) ((OutputMaps).restrict goal first)
    (boundary.pull first) (restrict_over compatible first) ((OutputMaps).congruent goal same) faceEq
    (Partial.values_heq (first := boundary.pull first) (next := boundary.pull next) faceEq
      fun sub active after => boundary.congruent (same.after sub) active after)
    (Cofibrations.original.pull allowed next) (restrict_over compatible next) argument

private theorem pointwise_pull {e f : Nat} (first : CubeSub d e) (next : CubeSub e f) (argument : (Dom).At f) :
    (pointwise uniform (Cofibrations.original.pull allowed first) ((OutputMaps).restrict goal first)
      (boundary.pull first) (restrict_over compatible first) next argument).value =
      (pointwise uniform allowed goal boundary compatible (first.thenDo next) argument).value := by
  have faceEq := Extent.pull_compose_extent face first next
  exact evaluateFill_same uniform (Cofibrations.original.pull (Cofibrations.original.pull allowed first) next)
    ((OutputMaps).restrict ((OutputMaps).restrict goal first) next) ((boundary.pull first).pull next)
    (restrict_over (restrict_over compatible first) next) ((OutputMaps).compose goal first next) faceEq
    (Partial.values_heq (first := (boundary.pull first).pull next) (next := boundary.pull (first.thenDo next)) faceEq
      fun sub before after => boundary.congruent (fun name vertex =>
      congrArg (fun moves : CubeSub d _ => (moves name).erase.eval vertex) (cube_compose first next sub).symm) before after)
    (Cofibrations.original.pull allowed (first.thenDo next)) (restrict_over compatible (first.thenDo next)) argument

private theorem pointwise_natural {e f : Nat} (probe : CubeSub d e) (argument : (Dom).At e) (next : CubeSub e f) :
    (U).family.family.total.restrict (pointwise uniform allowed goal boundary compatible probe argument).value next =
      (pointwise uniform allowed goal boundary compatible (probe.thenDo next) ((Dom).restrict argument next)).value :=
  (evaluateFill_natural uniform (Cofibrations.original.pull allowed probe) ((OutputMaps).restrict goal probe)
    (boundary.pull probe) (restrict_over compatible probe) argument next).trans
    (pointwise_pull uniform allowed goal boundary compatible probe next ((Dom).restrict argument next))

private theorem pointwise_agrees {e : Nat} (probe : CubeSub d e) (active : face.holds probe) (argument : (Dom).At e) :
    (pointwise uniform allowed goal boundary compatible probe argument).value =
      inputAt base (boundary.value probe active) argument := by
  have exposed : (face.pull probe).holds CubeSub.identity := by
    change face.holds (probe.thenDo CubeSub.identity)
    rw [cube_right_identity]
    exact active
  let selected := pointwise uniform allowed goal boundary compatible probe argument
  refine (((U).family.family.total.identity selected.value).symm.trans (selected.agrees CubeSub.identity exposed)).trans ?_
  change inputAt base (boundary.value (probe.thenDo CubeSub.identity) exposed) ((Dom).restrict argument CubeSub.identity) = _
  have same : CubeEquivalent (probe.thenDo CubeSub.identity) probe :=
    fun name vertex => congrArg (fun move : CubeSub d e => (move name).erase.eval vertex) (cube_right_identity probe)
  exact (congrArg (fun cube => inputAt base cube ((Dom).restrict argument CubeSub.identity))
    (boundary.congruent same exposed active)).trans
      (congrArg (inputAt base (boundary.value probe active)) ((Dom).identity argument))

/-- Use the chosen native filler at every decoded argument and exterior probe. -/
def fillMaps : (InputMaps).At d where
  value := {
    apply point := Quot.lift (fun probe => (pointwise uniform allowed goal boundary compatible probe point.1).value)
      (fun _ _ same => pointwise_congruent uniform allowed goal boundary compatible same point.1) point.2
    natural point next := by
      rcases point with ⟨argument, probe⟩
      induction probe using Quot.ind with
      | mk probe => exact pointwise_natural uniform allowed goal boundary compatible probe argument next }
  over point := by
    rcases point with ⟨argument, probe⟩
    induction probe using Quot.ind with
    | mk probe =>
      let value := pointwise uniform allowed goal boundary compatible probe argument
      exact (p.over value.value).symm.trans
        ((congrArg (A).over.apply value.over).trans (((OutputMaps).restrict goal probe).over (argument, genericCube _)))

/-- The exact filler selected at a represented exterior probe. -/
theorem fillMaps_apply {e : Nat} (probe : CubeSub d e) (argument : (Dom).At e) :
    (fillMaps uniform allowed goal boundary compatible).value.apply (argument, Quot.mk _ probe) =
      (evaluateFill uniform (Cofibrations.original.pull allowed probe) ((OutputMaps).restrict goal probe)
        (boundary.pull probe) (restrict_over compatible probe) argument).value :=
  rfl

theorem fillMaps_over : (postcompose base p).apply (fillMaps uniform allowed goal boundary compatible) = goal := by
  apply FamilyMap.equal_of_value_eq
  intro rank point
  rcases point with ⟨argument, probe⟩
  induction probe using Quot.ind with
  | mk probe =>
    have whole := (pointwise uniform allowed goal boundary compatible probe argument).over
    exact whole.trans (congrArg (fun named => goal.value.apply (argument, Quot.mk _ named)) (cube_right_identity probe))

theorem fillMaps_agrees {e : Nat} (sub : CubeSub d e) (active : face.holds sub) :
    (InputMaps).restrict (fillMaps uniform allowed goal boundary compatible) sub = boundary.value sub active := by
  apply FamilyMap.equal_of_value_eq
  intro rank point
  rcases point with ⟨argument, probe⟩
  induction probe using Quot.ind with
  | mk probe =>
    have included := face.stable active probe
    refine (pointwise_agrees uniform allowed goal boundary compatible (sub.thenDo probe) included argument).trans ?_
    refine (congrArg (fun cube => inputAt base cube argument) (boundary.natural sub probe active included).symm).trans ?_
    exact congrArg (fun named => (boundary.value sub active).value.apply (argument, Quot.mk _ named))
      (cube_right_identity probe)

theorem fillMaps_natural {e : Nat} (sub : CubeSub d e)
    (nextOver : CubeLifting.OnCube (postcompose base p) ((OutputMaps).restrict goal sub) (boundary.pull sub)) :
    (InputMaps).restrict (fillMaps uniform allowed goal boundary compatible) sub =
      fillMaps uniform (Cofibrations.original.pull allowed sub) ((OutputMaps).restrict goal sub) (boundary.pull sub) nextOver := by
  apply FamilyMap.equal_of_value_eq
  intro rank point
  rcases point with ⟨argument, probe⟩
  induction probe using Quot.ind with
  | mk probe => exact (pointwise_pull uniform allowed goal boundary compatible sub probe argument).symm

end Fillings

/-- Uniform original-face fillers on the native arrow induce uniform fillers
on the actual postcomposition map of whole mapping presheaves. -/
def postcomposeUniform (uniform : UniformFillers (over := p.value) Cofibrations.original) :
    UniformFillers (over := postcompose base p) Cofibrations.original where
  lifts _ allowed goal boundary compatible := ⟨fillMaps uniform allowed goal boundary compatible,
    fillMaps_over uniform allowed goal boundary compatible, fillMaps_agrees uniform allowed goal boundary compatible⟩
  natural allowed goal boundary compatible sub nextOver :=
    fillMaps_natural uniform allowed goal boundary compatible sub nextOver

section SectionFibre

def sectionBase : Presheaf.{u+1} where
  At _ := PUnit.{u+2}
  restrict _ _ := PUnit.unit
  identity _ := rfl
  compose _ _ _ := rfl
  congruent _ _ _ _ := rfl

private def identityName (field : UniverseField.{u}) :
    Map sectionBase (maps (source := field) (target := field) (Map.identityMap field.base)) :=
  ⟨fun _ => constant (FamilyMap.identityFamily field.over), fun _ _ => rfl⟩

/-- The literal cubical pullback of postcomposition along the constant identity map. -/
def sections (p : UniverseField.MapOver U A (Map.identityMap B)) : Presheaf.{u+1} :=
  (postcompose (domain := A) (Map.identityMap B) p).pullback (identityName A)

def sectionProjection (p : UniverseField.MapOver U A (Map.identityMap B)) : Map (sections p) sectionBase :=
  (postcompose (domain := A) (Map.identityMap B) p).pullbackProjection (identityName A)

def sectionCube {d : Nat} (sectionValue : (sections p).At d) :
    At (source := A) (target := U) (Map.identityMap B) d :=
  sectionValue.val.2

theorem sectionCube_exact {d : Nat} (sectionValue : (sections p).At d) :
    thenMap (sectionCube p sectionValue) (constant p) = constant (FamilyMap.identityFamily (A).over) :=
  sectionValue.property

/-- Every strict right inverse on the whole exterior cube gives a section. -/
def ofSectionCube {d : Nat} (cube : At (source := A) (target := U) (Map.identityMap B) d)
    (over : thenMap cube (constant p) = constant (FamilyMap.identityFamily (A).over)) : (sections p).At d :=
  ⟨(PUnit.unit, cube), over⟩

theorem sectionCube_of {d : Nat} (cube : At (source := A) (target := U) (Map.identityMap B) d)
    (over : thenMap cube (constant p) = constant (FamilyMap.identityFamily (A).over)) :
    sectionCube p (ofSectionCube p cube over) = cube := rfl

theorem of_sectionCube {d : Nat} (found : (sections p).At d) :
    ofSectionCube p (sectionCube p found) (sectionCube_exact p found) = found := rfl

theorem sectionCube_restrict {d e : Nat} (found : (sections p).At d) (sub : CubeSub d e) :
    sectionCube p ((sections p).restrict found sub) = restrict (sectionCube p found) sub := rfl

def sectionsUniform (uniform : UniformFillers (over := p.value) Cofibrations.original) :
    UniformFillers (over := sectionProjection p) Cofibrations.original :=
  (postcomposeUniform (domain := A) (Map.identityMap B) p uniform).pullback (identityName A)

def sectionsKan (uniform : UniformFillers (over := p.value) Cofibrations.original) :
    Kan Cofibrations.original (sectionProjection p) :=
  (sectionsUniform p uniform).kan

/-- A chosen section and the natural full vertical contraction of all
strict right inverses come from the same given uniform native lifts. -/
def sectionsContracted (uniform : UniformFillers (over := p.value) Cofibrations.original) :
    ContractedFibres (sectionProjection p) :=
  (sectionsUniform p uniform).contractedFibres

def chosenSection (uniform : UniformFillers (over := p.value) Cofibrations.original) :
    UniverseField.MapOver A U (Map.identityMap B) :=
  SignatureAlgebraMapCubes.atZero (sectionCube p ((sectionsContracted p uniform).centre.apply (d := 0) PUnit.unit))

theorem chosenSection_splits (uniform : UniformFillers (over := p.value) Cofibrations.original) :
    (chosenSection p uniform).thenFamily p = FamilyMap.identityFamily (A).over := by
  let found := (sectionsContracted p uniform).centre.apply (d := 0) PUnit.unit
  let cube := sectionCube p found
  let identity : At (source := A) (target := A) (Map.identityMap B) 0 :=
    constant (FamilyMap.identityFamily (A).over)
  have whole : thenMap cube (constant p) = identity := sectionCube_exact p found
  have zero := congrArg (fun value : At (source := A) (target := A) (Map.identityMap B) 0 =>
    SignatureAlgebraMapCubes.atZero value) whole
  have replace := congrArg (SignatureAlgebraMapCubes.atZero cube).thenFamily
    (SignatureAlgebraMapCubes.atZero_constant p).symm
  exact replace.trans ((SignatureAlgebraMapCubes.thenMap_atZero cube (constant p)).symm.trans
    (zero.trans (SignatureAlgebraMapCubes.atZero_constant (FamilyMap.identityFamily (A).over))))

end SectionFibre

end
end NatCubical.Glue.Sections.SignatureNativeUniverseMappingPostcompose

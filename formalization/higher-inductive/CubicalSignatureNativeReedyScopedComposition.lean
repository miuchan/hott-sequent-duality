import CubicalSignatureNativeReedyScopedLower

namespace NatCubical.Glue.Sections.SignatureNativeReedyScopedComposition

open BoundSides (CubeSub)
open PrincipalMatching (SortCategory Diagram DiagramMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDiagramMatching (Shape)
open BrownOutgoingMatchingKan (Assoc)
open BrownMappingPaths (paths endpoint relativeLower)
open SignatureNativeRelativeReedyReplacement (Prefix actualMatching)
open SignatureNativeReedyAugmentedProfile (Case space augment change augment_change)
open SignatureNativeReedyScopedLower (chosen fillAugmented fill_descends nextSeed nextWall nextFits)

universe u

noncomputable section

variable {J : SortCategory.{u+1,u+1}} {shape : Shape J}
  {original arities : Diagram.{u+1,u+1,u+1} J} {base : DiagramMap original arities}
  {rank : Nat} (raw : Prefix shape original arities base rank) (assoc : Assoc shape)
  (bound : ∀ i, shape.rank i < rank) (cut : Nat)
  (thin : ∀ {i j : shape.Node}, Subsingleton (shape.Edge i j))
  {i j : shape.Node} (edge : shape.Edge i j)
  (kind : Case raw assoc bound cut i) (nextKind : Case raw assoc bound cut j)
  {A B : Presheaf.{u+1}} {parameter : Map (space raw assoc bound cut i kind) A}
  {nextParameter : Map (space raw assoc bound cut j nextKind) B}
  {baseMove : Map A B}
  (arityMove : (change raw assoc bound cut kind nextKind edge).thenMap nextParameter = parameter.thenMap baseMove)

local notation "Given" => augment raw assoc bound cut i kind
local notation "Next" => augment raw assoc bound cut j nextKind
local notation "QMove" => change raw assoc bound cut kind nextKind edge

/-- The original completed refinement over the change of input arity. -/
def mapFamily : FamilyMap ((Given).thenMap parameter) ((Next).thenMap nextParameter) baseMove where
  value := raw.move edge (bound i) (bound j)
  over point := (congrArg (fun move : Map (raw.entry i (bound i)).total (space raw assoc bound cut j nextKind) =>
      nextParameter.apply (move.apply point))
    (augment_change raw assoc bound cut kind nextKind edge)).symm.trans
    (congrArg (fun move => move.apply ((Given).apply point)) arityMove)

private def seedOf {E Q : Presheaf.{u+1}} {over : Map E Q} {d : Nat} (box : Box over d) :
    ((endpoint Q false).pullback over).At d := ⟨(box.cap, box.parameter), box.capAt.symm⟩

private def wallOf {E Q : Presheaf.{u+1}} {over : Map E Q} {d : Nat} (box : Box over d) :
    Partial (paths E) box.extent := ⟨box.side.value, box.side.natural, box.side.congruent⟩

private theorem fitsOf {E Q : Presheaf.{u+1}} {over : Map E Q} {d : Nat} (box : Box over d) :
    CubeLifting.OnCube (relativeLower over) (seedOf box) (wallOf box) :=
  fun sub active => Subtype.ext (Prod.ext (box.lower sub active) (box.sideAt sub active))

private theorem fill_eq {E Q : Presheaf.{u+1}} {over : Map E Q}
    (uniform : BrownDenominators.UniformFillers (over := relativeLower over) Cofibrations.original)
    {d : Nat} {extent : Extent d} (ok : Cofibrations.original.allows extent)
    {seed seed' : ((endpoint Q false).pullback over).At d} {wall wall' : Partial (paths E) extent}
    (seedEq : seed = seed') (wallEq : wall = wall')
    (fit : CubeLifting.OnCube (relativeLower over) seed wall) (fit' : CubeLifting.OnCube (relativeLower over) seed' wall') :
    (uniform.lifts extent ok seed wall fit).value = (uniform.lifts extent ok seed' wall' fit').value := by
  cases seedEq
  cases wallEq
  rfl

variable (ki : cut ≤ shape.rank i) (kj : cut ≤ shape.rank j)
  (operations : ∀ k, cut ≤ shape.rank k → Kan Cofibrations.original (actualMatching raw k (bound k)))
  (extra : Nat) (enough : shape.rank i < cut+extra)
  (parameterKan : Kan Cofibrations.original parameter) (nextKan : Kan Cofibrations.original nextParameter)
  {d : Nat} (box : Box ((augment raw assoc bound cut i kind).thenMap parameter) d)
  (ok : Cofibrations.original.allows box.extent)

local notation "InputMove" => mapFamily raw assoc bound cut edge kind nextKind arityMove
local notation "There" => Nat.lt_trans (shape.descends edge) enough
local notation "OldBox" => DependentSum.secondBox parameterKan box ok
private abbrev successorBox : Box (Next) d :=
  DependentSum.secondBox (first := nextParameter) (second := Next) nextKan
    ((mapFamily raw assoc bound cut edge kind nextKind arityMove).mapBox box) ok
local notation "NextBox" => (successorBox raw assoc bound cut edge kind nextKind arityMove nextKan box ok)

private theorem seed_reads (_chosenRead : (QMove).apply (OldBox).parameter = (NextBox).parameter) :
    nextSeed raw assoc bound cut i kind (seedOf OldBox) edge nextKind = seedOf NextBox :=
  Subtype.ext (Prod.ext rfl _chosenRead)

/-- A strict interior refinement preserves the resulting composition on
    a given box whenever it preserves the whole chosen parameter filler
    on that box. No preservation premise is needed at any other box. -/
theorem compose_at (_chosenRead : (QMove).apply (OldBox).parameter = (NextBox).parameter) :
    (InputMove).value.apply ((chosen raw assoc bound cut (@thin) i ki kind operations extra enough parameter parameterKan).compose box ok) =
      (chosen raw assoc bound cut (@thin) j kj nextKind operations extra There nextParameter nextKan).compose ((InputMove).mapBox box) ok := by
  let seed := seedOf OldBox
  let side := wallOf OldBox
  let fills := fill_descends raw assoc bound cut (@thin) i ki kind box.extent ok seed side (fitsOf OldBox)
    operations extra enough edge kj nextKind
  let nextUniform := SignatureNativeReedyScopedLower.uniform raw assoc bound cut (@thin) j kj nextKind operations extra There
  have second : (nextUniform.lifts box.extent ok (nextSeed raw assoc bound cut i kind seed edge nextKind)
      (nextWall raw bound i box.extent side edge) (nextFits raw assoc bound cut i kind box.extent seed side (fitsOf OldBox) edge nextKind)).value =
      (nextUniform.lifts box.extent ok (seedOf NextBox) (wallOf NextBox) (fitsOf NextBox)).value :=
    fill_eq nextUniform ok (seed_reads raw assoc bound cut edge kind nextKind arityMove parameterKan nextKan box ok _chosenRead) rfl
      (nextFits raw assoc bound cut i kind box.extent seed side (fitsOf OldBox) edge nextKind) (fitsOf NextBox)
  let first := fillAugmented raw assoc bound cut (@thin) i ki kind box.extent ok seed side (fitsOf OldBox) operations extra enough
  exact ((InputMove).value.natural first.value (CubeSub.close true)).symm.trans
    (congrArg (fun path => (raw.entry j (bound j)).total.restrict path (CubeSub.close true)) (fills.trans second))

section Retained

variable (hit : shape.rank j < cut)
  (keptArity : Map (raw.entry j (bound j)).total B)
  (keptSquare : (change raw assoc bound cut kind (.kept hit) edge).thenMap keptArity = parameter.thenMap baseMove)
  (keptKan : Kan Cofibrations.original keptArity)

local notation "KeptChange" => change raw assoc bound cut kind (Case.kept hit) edge
local notation "KeptMove" => mapFamily raw assoc bound cut edge kind (Case.kept hit) keptSquare

/-- At a retained target the augmentation is the identity. The same
    whole-parameter comparison suffices here, with the original target
    operation and no new lower-path operation at that vertex. -/
theorem compose_at_kept
    (selected : (KeptChange).apply (OldBox).parameter =
      (keptKan.cchmFilling.fill ((KeptMove).mapBox box) ok)) :
    (KeptMove).value.apply
      ((chosen raw assoc bound cut (@thin) i ki kind operations extra enough parameter parameterKan).compose box ok) =
      keptKan.compose ((KeptMove).mapBox box) ok := by
  let firstBox := DependentSum.firstBox (first := parameter) (second := Given) box
  let oldFill := parameterKan.cchmFilling.fill firstBox ok
  let result := (chosen raw assoc bound cut (@thin) i ki kind operations extra enough parameter parameterKan).compose box ok
  let step := KeptChange
  have augmentResult : (Given).apply result = parameterKan.compose firstBox ok :=
    SignatureNativeReedyScopedLower.preserves_parameter raw assoc bound cut (@thin) i ki kind operations extra enough
      parameter parameterKan box ok
  have commutes : step.apply ((Given).apply result) = (KeptMove).value.apply result :=
    congrArg (fun move : Map (raw.entry i (bound i)).total (raw.entry j (bound j)).total => move.apply result)
      (augment_change raw assoc bound cut kind (.kept hit) edge)
  exact commutes.symm.trans ((congrArg step.apply augmentResult).trans
    ((congrArg step.apply (parameterKan.cchmFilling.upper firstBox ok)).symm.trans
      ((step.natural oldFill (CubeSub.close true)).symm.trans
        ((congrArg (fun path => (raw.entry j (bound j)).total.restrict path (CubeSub.close true)) selected).trans
          (keptKan.cchmFilling.upper ((KeptMove).mapBox box) ok)))))

end Retained

end
end NatCubical.Glue.Sections.SignatureNativeReedyScopedComposition

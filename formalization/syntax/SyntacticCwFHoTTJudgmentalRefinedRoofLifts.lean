import SyntacticCwFHoTTJudgmentalSectionRoofChange
import SyntacticCwFHoTTJudgmentalFibrantSliceFixedTargetPaths
import CubicalSignatureSimplicialFibrantReduction

namespace SyntacticCwF.HoTTComprehension.Judgmental.FibrantSlice.RefinedRoofLifts

open NatCubical.Glue.Sections.PrincipalMatching (SortCategory)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers
  (Cocycle Pullback)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor Transformation Inverse)
open NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open NatCubical.Glue.Sections.SignatureIdentityTelescopeSectionRoofs (SectionRoof sections)
open NatCubical.Glue.Sections.SignatureSimplicialRealization (Simplicial)
open NatCubical.Glue.Sections.SignatureSimplicialFibrantReduction (nativeRealization)

variable {B : TelescopeContext} {Z Z' E : Object B}
local infixr:70 " ≫ " => Arrow.thenMap

abbrev WeakSections (over : Arrow E Z) : SortCategory := sections (D := category B) Weak (over := over)
abbrev AcyclicSections (over : Arrow E Z) : SortCategory := sections (D := category B) Marked (over := over)

private theorem through {A C D E : Object B} (a : Arrow A C) {b : Arrow C D} {c : Arrow D E}
    {d : Arrow C E} (reads : b ≫ c = d) : (a ≫ b) ≫ c = a ≫ d :=
  ((category B).assoc _ _ _).trans (congrArg (a ≫ ·) reads)

private theorem fromPrefix {A C D E : Object B} {a : Arrow A C} {b : Arrow C D} (c : Arrow D E)
    {d : Arrow A D} (reads : a ≫ b = d) : a ≫ b ≫ c = d ≫ c :=
  ((category B).assoc _ _ _).symm.trans (congrArg (· ≫ c) reads)

private theorem detect {A C D R : Object B} {a : Arrow A D} {b : Arrow C D}
    (p : Pullback (D := category B) a b) {first next : Arrow R p.apex}
    (left : first ≫ p.left = next ≫ p.left) (right : first ≫ p.right = next ≫ p.right) :
    first = next := by
  have fits : (next ≫ p.left) ≫ a = (next ≫ p.right) ≫ b :=
    (through next p.square).trans ((category B).assoc _ _ _).symm
  exact (p.unique _ _ fits first left right).trans (p.unique _ _ fits next rfl rfl).symm

variable {over : Arrow E Z}

def includeAcyclic : Functor (AcyclicSections over) (WeakSections over) where
  obj roof := ⟨⟨roof.val.apex, roof.val.left, roof.val.right, roof.val.cover.2⟩, roof.property⟩
  map f := ⟨f.value, f.left, f.right⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private noncomputable def newLeft (roof : (WeakSections over).Obj) : Arrow (factor roof.val.right).middle Z :=
  (factor roof.val.right).endpoint ≫ over

private theorem graphLeft (roof : (WeakSections over).Obj) :
    (factor roof.val.right).incoming ≫ newLeft roof = roof.val.left :=
  (fromPrefix over (factor roof.val.right).factors).trans roof.property

private theorem newMarked (roof : (WeakSections over).Obj) (display : Display over) : Marked (newLeft roof) := by
  have first := Classical.choice (factor roof.val.right).display
  have total : Weak ((factor roof.val.right).incoming ≫ newLeft roof) := (graphLeft roof).symm ▸ roof.val.cover
  exact ⟨⟨first.compose (Classical.choice display)⟩, (weak_two_of_three _ _).2.1 (factor roof.val.right).weak total⟩

/-- Factor the actual whole lift over its held target. The new left
    leg is acyclic because the target's own projection is a display. -/
noncomputable def replaceObject (display : Display over) (roof : (WeakSections over).Obj) :
    (AcyclicSections over).Obj :=
  ⟨⟨(factor roof.val.right).middle, newLeft roof, (factor roof.val.right).endpoint, newMarked roof display⟩, rfl⟩

/-- Use the same original path coordinate on every strict refinement. -/
noncomputable def replace (display : Display over) : Functor (WeakSections over) (AcyclicSections over) where
  obj := replaceObject display
  map move :=
    ⟨FixedTargetPaths.map move.value move.right,
      fromPrefix over (FixedTargetPaths.map_endpoint move.value move.right),
      FixedTargetPaths.map_endpoint move.value move.right⟩
  map_id roof := Cocycle.Refinement.ext (D := category B) Marked (FixedTargetPaths.map_id roof.val.right)
  map_comp f g := Cocycle.Refinement.ext (D := category B) Marked (FixedTargetPaths.map_comp f.value g.value f.right g.right)

noncomputable def graphUnit (display : Display over) :
    Transformation (Nerve.identity (WeakSections over)) ((replace display).comp includeAcyclic) where
  component roof := ⟨(factor roof.val.right).incoming, graphLeft roof, (factor roof.val.right).factors⟩
  natural move := Cocycle.Refinement.ext (D := category B) Weak (FixedTargetPaths.incoming_natural move.value move.right)

section Change

variable {change : Arrow Z' Z} (p : Pullback (D := category B) change over)
  (weakChange : Weak change) (display : Display over)

/-- Push whole named lifts along the actual map between display
    pullbacks. The new left leg need only be weak. -/
def push : Functor (WeakSections p.left) (WeakSections over) where
  obj roof :=
    ⟨⟨roof.val.apex, roof.val.left ≫ change, roof.val.right ≫ p.right,
      (weak_two_of_three _ _).1 roof.val.cover weakChange⟩,
      (through roof.val.right p.square.symm).trans (fromPrefix change roof.property)⟩
  map f := ⟨f.value, fromPrefix change f.left, fromPrefix p.right f.right⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private noncomputable abbrev chosenPull := Judgmental.SectionRoofChange.pull (hypercovers B) p

private noncomputable abbrev denominatorSquare (roof : (WeakSections over).Obj) :=
  Judgmental.SectionRoofChange.pullApex (change := change) (hypercovers B) ((replace display).obj roof)

private theorem chosenPull_right {first next : (AcyclicSections over).Obj}
    (move : (AcyclicSections over).Hom first next) :
    ((chosenPull p).map move).value ≫
      (Judgmental.SectionRoofChange.pullApex (change := change) (hypercovers B) next).right =
      (Judgmental.SectionRoofChange.pullApex (change := change) (hypercovers B) first).right ≫ move.value :=
  let firstPull := Judgmental.SectionRoofChange.pullApex (change := change) (hypercovers B) first
  let nextPull := Judgmental.SectionRoofChange.pullApex (change := change) (hypercovers B) next
  let fits := firstPull.square.trans (through firstPull.right move.left).symm
  nextPull.lift_right firstPull.left (firstPull.right ≫ move.value) fits

/-- First replace the old weak leg by the actual graph factorization,
    then use the original pullback of its acyclic display. -/
noncomputable def pull : Functor (WeakSections over) (WeakSections p.left) :=
  ((replace display).comp (chosenPull p)).comp includeAcyclic

/-- The original upper pullback projection supplies the comparison
    from push after pull into the actual selected original replacement. -/
noncomputable def pullPushComparison :
    Transformation ((pull p display).comp (push p weakChange)) ((replace display).comp includeAcyclic) where
  component roof := ⟨(denominatorSquare display roof).right, (denominatorSquare display roof).square.symm,
    (Judgmental.SectionRoofChange.pullRoof_right (hypercovers B) p ((replace display).obj roof)).symm⟩
  natural move := Cocycle.Refinement.ext (D := category B) Weak (chosenPull_right p ((replace display).map move))

private theorem graphIntoPullFits (roof : (WeakSections p.left).Obj) :
    roof.val.left ≫ change =
      ((graphUnit display).component ((push p weakChange).obj roof)).value ≫
        (replaceObject display ((push p weakChange).obj roof)).val.left :=
  ((graphUnit display).component ((push p weakChange).obj roof)).left.symm

private noncomputable def graphIntoPull (roof : (WeakSections p.left).Obj) :
    Arrow roof.val.apex ((pull p display).obj ((push p weakChange).obj roof)).val.apex :=
  (denominatorSquare display ((push p weakChange).obj roof)).lift roof.val.left
    ((graphUnit display).component ((push p weakChange).obj roof)).value (graphIntoPullFits p weakChange display roof)

theorem graphIntoPull_left (roof : (WeakSections p.left).Obj) :
    graphIntoPull p weakChange display roof ≫
      ((pull p display).obj ((push p weakChange).obj roof)).val.left = roof.val.left :=
  (denominatorSquare display ((push p weakChange).obj roof)).lift_left _ _ _

theorem graphIntoPull_middle (roof : (WeakSections p.left).Obj) :
    graphIntoPull p weakChange display roof ≫ (denominatorSquare display ((push p weakChange).obj roof)).right =
      ((graphUnit display).component ((push p weakChange).obj roof)).value :=
  (denominatorSquare display ((push p weakChange).obj roof)).lift_right _ _ _

theorem graphIntoPull_right (roof : (WeakSections p.left).Obj) :
    graphIntoPull p weakChange display roof ≫
      ((pull p display).obj ((push p weakChange).obj roof)).val.right = roof.val.right := by
  let old := (push p weakChange).obj roof
  let new := (replace display).obj old
  let h := graphIntoPull p weakChange display roof
  apply detect p
  · exact (through h (((pull p display).obj old).property)).trans
      ((graphIntoPull_left p weakChange display roof).trans roof.property.symm)
  · exact (through h (Judgmental.SectionRoofChange.pullRoof_right (hypercovers B) p new)).trans
      ((fromPrefix new.val.right (graphIntoPull_middle p weakChange display roof)).trans
        ((graphUnit display).component old).right)

/-- The graph and the actual prior denominator pair into the pulled
    pushed replacement. Both original lift coordinates are preserved. -/
noncomputable def pushPullComparison :
    Transformation (Nerve.identity (WeakSections p.left)) ((push p weakChange).comp (pull p display)) where
  component roof := ⟨graphIntoPull p weakChange display roof, graphIntoPull_left p weakChange display roof,
    graphIntoPull_right p weakChange display roof⟩
  natural {first next} move := by
    apply Cocycle.Refinement.ext (D := category B) Weak
    let oldMove := (push p weakChange).map move
    let newMove := (replace display).map oldMove
    let oldFirst := (push p weakChange).obj first
    let oldNext := (push p weakChange).obj next
    let firstGraph := graphIntoPull p weakChange display first
    let nextGraph := graphIntoPull p weakChange display next
    apply detect (denominatorSquare display oldNext)
    · exact (through move.value (graphIntoPull_left p weakChange display next)).trans
        (move.left.trans ((through firstGraph ((chosenPull p).map newMove).left).trans
          (graphIntoPull_left p weakChange display first)).symm)
    · have natural := congrArg Cocycle.Refinement.value ((graphUnit display).natural oldMove)
      exact (through move.value (graphIntoPull_middle p weakChange display next)).trans
        (natural.trans
          ((through firstGraph (chosenPull_right p newMove)).trans
            (fromPrefix newMove.value (graphIntoPull_middle p weakChange display first))).symm)

/-- Push along an arbitrary weak boundary change is inverted on the
    full realized nerves of named weak lifts. No display assumption
    on the original weak boundary map is used. -/
noncomputable def realizedPushInverse :
    Inverse (nativeRealization.functor.map (Simplicial.nerveMap (push p weakChange))) := by
  let r := nativeRealization.nerveFunctor
  let weakPush := push p weakChange
  let weakPull := pull p display
  have unit := nativeRealization.homotopy
    (Simplicial.nerveHomotopy (Nerve.transformationHomotopy (pushPullComparison p weakChange display)))
  have comparison := nativeRealization.homotopy
    (Simplicial.nerveHomotopy (Nerve.transformationHomotopy (pullPushComparison p weakChange display)))
  have graph := nativeRealization.homotopy
    (Simplicial.nerveHomotopy (Nerve.transformationHomotopy (graphUnit display)))
  exact ⟨r.map weakPull, (r.map_comp weakPush weakPull).symm.trans (unit.symm.trans (r.map_id _)),
    (r.map_comp weakPull weakPush).symm.trans (comparison.trans (graph.symm.trans (r.map_id _)))⟩

end Change

end SyntacticCwF.HoTTComprehension.Judgmental.FibrantSlice.RefinedRoofLifts

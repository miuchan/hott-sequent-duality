import CubicalSignatureNativeCheckedTorusRecordedArrows
import CubicalSignatureNativeCheckedTorusSingleBranchMatching

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusSelectedSeedArrows

open PrincipalMatching (SortCategory)
open SignatureNativeCheckedTorusSingleBranchMatching (NoOutgoing OutgoingInitial)
open SignatureNativeCheckedTorusFifthStrict (CheckedBoundary Diagram)
open SignatureNativeCheckedTorusHornReplacement (Original Q atQ)
open SignatureNativeCheckedTorusRecordedArrows (PreservesHorns)
open SignatureNativeCheckedTorusRecordedGuard (horns seedIn)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativeTorusHornAttachment (FilledWedge)
open SignatureNativePrefixRelativeMapSpaces (tensor)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDiagramMatching (Shape)

universe u x y

/-- A strict arrow between two already selected names preserves both
    checked whole J seeds. Its chosen Kan operation is immaterial. -/
theorem boundary {S T : CheckedBoundary.{u}} (first : Original S) (next : Original T)
    (base : Map (Q S) (Q T)) (move : Map S.E T.E)
    (reads : first.map.value.thenMap move = (tensor (Map.identityMap Globular.{u}) base).thenMap next.map.value)
    (firstSeed : (atQ S seedIn).thenMap first.map.value = horns S)
    (nextSeed : (atQ T seedIn).thenMap next.map.value = horns T) : PreservesHorns S T base move :=
  (congrArg (fun name => name.thenMap move) firstSeed.symm).trans
    ((congrArg (atQ S seedIn).thenMap reads).trans
      (congrArg (tensor (Map.identityMap FilledWedge.{u}) base).thenMap nextSeed))

/-- Seed preservation composes on the literal prefix category. -/
theorem compose {C : SortCategory.{x,y}} (D : Diagram.{u,x,y} C) {i j k : C.Obj}
    (first : C.Hom i j) (next : C.Hom j k)
    (firstSeed : PreservesHorns (D.object i) (D.object j) (D.base first) (D.family first).value)
    (nextSeed : PreservesHorns (D.object j) (D.object k) (D.base next) (D.family next).value) :
    PreservesHorns (D.object i) (D.object k) (D.base (C.thenDo first next)) (D.family (C.thenDo first next)).value := by
  unfold PreservesHorns
  rw [D.family_comp, D.base_comp]
  exact (congrArg (fun name => name.thenMap (D.family next).value) firstSeed).trans
    (congrArg (tensor (Map.identityMap FilledWedge.{u}) (D.base first)).thenMap nextSeed)

section Ranked

variable {C : SortCategory.{u+1,u+1}} (D : Diagram.{u,u+1,u+1} C) (shape : Shape C)

/-- The required checker equation on one actual ranked edge. -/
abbrev Equation {i j : shape.Node} (edge : shape.Edge i j) :=
  PreservesHorns (D.object (shape.sort i)) (D.object (shape.sort j)) (D.base (shape.arrow edge)) (D.family (shape.arrow edge)).value

/-- A non-boundary vertex is a leaf or has one coherent designated
    branch on which the J equations hold. -/
inductive Designated (i : shape.Node) : Type (u+1)
  | leaf : NoOutgoing shape i → Designated i
  | branch (initial : OutgoingInitial shape i) : Equation D shape initial.edge → Designated i

variable (names : ∀ i, Original (D.object (shape.sort i)))
  (reads : ∀ {i j} (edge : shape.Edge i j),
    (names i).map.value.thenMap (D.family (shape.arrow edge)).value =
      (tensor (Map.identityMap Globular.{u}) (D.base (shape.arrow edge))).thenMap (names j).map.value)
  (fixed : shape.Node → Prop) [DecidablePred fixed]
  (closed : ∀ {i j}, shape.Edge i j → fixed i → fixed j)
  (selected : ∀ i, fixed i → (atQ (D.object (shape.sort i)) seedIn).thenMap (names i).map.value = horns (D.object (shape.sort i)))
  (test : ∀ i, ¬ fixed i → Designated D shape i)

include reads closed selected test in
/-- Every proper arrow preserves the actual J seed. For boundary arrows
    this follows from exact name preservation alone. For all other
    arrows it suffices to check the designated outgoing branch. -/
theorem complete (i : shape.Node) : ∀ {j : shape.Node} (edge : shape.Edge i j), Equation D shape edge := by
  induction i using (measure shape.rank).wf.induction with
  | h i earlier =>
    intro j edge
    by_cases hit : fixed i
    · exact boundary (names i) (names j) (D.base (shape.arrow edge)) (D.family (shape.arrow edge)).value
        (reads edge) (selected i hit) (selected j (closed edge hit))
    · cases test i hit with
      | leaf no => exact False.elim (no edge)
      | branch initial firstSeed =>
        have factor := initial.factor edge
        cases factor with
        | head => exact firstSeed
        | tail next =>
          unfold Equation
          rw [shape.arrow_compose initial.edge next]
          exact compose D (shape.arrow initial.edge) (shape.arrow next) firstSeed
            (earlier initial.next (shape.descends initial.edge) next)

end Ranked
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusSelectedSeedArrows

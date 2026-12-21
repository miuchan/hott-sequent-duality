import CubicalSignatureNativeCoherentReedyKan

namespace NatCubical.Glue.Sections.SignatureNativeReedyProfiledFilling

open BoundSides (CubeSub)
open PrincipalMatching (SortCategory Diagram DiagramMap)
open PrincipalMatching.ScheduledTarget (composeMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open SignatureNativeRelativeReedyReplacement (Prefix)
open SignatureNativeCoherentReedyKan (edgeFamily)

universe u

noncomputable section

variable {J : SortCategory.{u+1,u+1}} {shape : BrownDiagramMatching.Shape J}
  {original profiles inputs : Diagram.{u+1,u+1,u+1} J} {base : DiagramMap original profiles}
  (index : DiagramMap profiles inputs) {limit : Nat} (diagram : Prefix shape original profiles base limit)

/-- View the same strict diagram over the original inputs after
    forgetting the prescribed exterior profile. -/
def inputDiagram : Prefix shape original inputs (composeMap base index) limit where
  entry i here :=
    let current := diagram.entry i here
    ⟨current.total, current.over.thenMap (index.component (shape.sort i)), current.unit,
      congrArg (fun move => move.thenMap (index.component (shape.sort i))) current.index⟩
  move edge here next := diagram.move edge here next
  over {i j} edge here next := Map.equal_of_apply_eq fun point =>
    (congrArg (fun move : Map (diagram.entry i here).total (profiles.carrier (shape.sort j)) =>
      (index.component (shape.sort j)).apply (move.apply point)) (diagram.over edge here next)).trans
      (index.commutes (shape.arrow edge) ((diagram.entry i here).over.apply point)).symm
  natural edge here next := diagram.natural edge here next
  comp first next here middle last := diagram.comp first next here middle last

abbrev over {i : shape.Node} (here : shape.rank i < limit) := (diagram.entry i here).over

abbrev inputOver {i : shape.Node} (here : shape.rank i < limit) := ((inputDiagram index diagram).entry i here).over

abbrev profileOver (i : shape.Node) := index.component (shape.sort i)

def forget {i : shape.Node} (here : shape.rank i < limit) :
    FamilyMap (inputOver index diagram here) (profileOver index i) (Map.identityMap _) :=
  ⟨over diagram here, fun _ => rfl⟩

def profileEdge {i j : shape.Node} (edge : shape.Edge i j) :
    FamilyMap (profileOver index i) (profileOver index j) (inputs.arrow (shape.arrow edge)) :=
  ⟨profiles.arrow (shape.arrow edge), fun point => (index.commutes (shape.arrow edge) point).symm⟩

theorem box_profile {i j : shape.Node} (edge : shape.Edge i j)
    (here : shape.rank i < limit) (next : shape.rank j < limit) {d : Nat}
    (box : Box (inputOver index diagram here) d) :
    (forget index diagram next).mapBox ((edgeFamily (inputDiagram index diagram) edge here next).mapBox box) =
      (profileEdge index edge).mapBox ((forget index diagram here).mapBox box) := by
  have same : (edgeFamily (inputDiagram index diagram) edge here next).thenFamily (forget index diagram next) =
      (forget index diagram here).thenFamily (profileEdge index edge) :=
    FamilyMap.equal_of_value_eq (fun point => congrArg (fun map => map.apply point) (diagram.over edge here next))
  exact (FamilyMap.mapBox_then _ _ box).trans
    ((congrArg (fun map => map.mapBox box) same).trans (FamilyMap.mapBox_then _ _ box).symm)

variable (profileKan : ∀ i, Kan Cofibrations.original (profileOver index i))

abbrev profileFill {i : shape.Node} (here : shape.rank i < limit) {d : Nat}
    (box : Box (inputOver index diagram here) d) (ok : Cofibrations.original.allows box.extent) :=
  ((profileKan i).cchmFilling).fill ((forget index diagram here).mapBox box) ok

/-- A filling over the original input has the prescribed image in the
    paired profile, even if the projection to the profile is not Kan. -/
structure ProfiledFilling (i : shape.Node) (here : shape.rank i < limit) where
  filling : SignatureNativeCoherentReedyKan.Filling (inputDiagram index diagram) i here
  profile : ∀ {d} (box : Box (inputOver index diagram here) d) (ok : Cofibrations.original.allows box.extent),
    (over diagram here).apply (filling.fill box ok) = profileFill index diagram profileKan here box ok

def fromKan {i : shape.Node} (here : shape.rank i < limit)
    (kan : Kan Cofibrations.original (inputOver index diagram here))
    (keeps : (forget index diagram here).Preserves kan (profileKan i)) :
    ProfiledFilling index diagram profileKan i here where
  filling := {
    fill := kan.cchmFilling.fill
    parameter := kan.cchmFilling.atParameter
    cap := kan.cchmFilling.lower
    wall := kan.cchmFilling.onSide
    natural := kan.cchmFilling.natural }
  profile box ok := FamilyMap.Preserves.filling (forget index diagram here) keeps (fun _ => ⟨.literal 0 false, rfl⟩) box ok

/-- The original input Kan operation is recovered exactly from the
    upper cap of its derived filling. -/
theorem fromKan_upper {i : shape.Node} (here : shape.rank i < limit)
    (kan : Kan Cofibrations.original (inputOver index diagram here))
    (keeps : (forget index diagram here).Preserves kan (profileKan i))
    {d : Nat} (box : Box (inputOver index diagram here) d) (ok : Cofibrations.original.allows box.extent) :
    (diagram.entry i here).total.restrict ((fromKan index diagram profileKan here kan keeps).filling.fill box ok)
      (CubeSub.close true) = kan.compose box ok :=
  kan.cchmFilling.upper box ok

theorem fromKan_exact {i : shape.Node} (here : shape.rank i < limit)
    (kan : Kan Cofibrations.original (inputOver index diagram here))
    (keeps : (forget index diagram here).Preserves kan (profileKan i)) :
    (fromKan index diagram profileKan here kan keeps).filling.toKan = kan := by
  have determined {first next : Kan Cofibrations.original (inputOver index diagram here)}
      (same : @first.compose = @next.compose) : first = next := by
    cases first
    cases next
    cases same
    rfl
  apply determined
  funext d box ok
  exact fromKan_upper index diagram profileKan here kan keeps box ok

end
end NatCubical.Glue.Sections.SignatureNativeReedyProfiledFilling

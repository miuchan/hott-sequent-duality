import CubicalSignatureNativeReedyAnchorExtraction

namespace NatCubical.Glue.Sections.SignatureNativeReedyAugmentedProfile

open SignatureIdentityCompiler (Context)
open PrincipalMatching (SortCategory Diagram DiagramMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDiagramMatching (Shape)
open BrownOutgoingMatchingKan (Assoc Factor)
open BrownBoundaryAnchor (Cone Route atNode at_edge read_at read_profile)
open SignatureNativeRelativeReedyReplacement
  (Prefix predecessorShape predecessorValues predecessorProfiles predecessorMap predecessorCone actualMatching)

universe u

noncomputable section

variable {J : SortCategory.{u+1,u+1}} {shape : Shape J}
  {original arities : Diagram.{u+1,u+1,u+1} J} {base : DiagramMap original arities}
  {rank : Nat} (prior : Prefix shape original arities base rank) (assoc : Assoc shape)
  (bound : ∀ i, shape.rank i < rank) (cut : Nat)

private abbrev valueAt (i : shape.Node) := prior.entry i (bound i)
private abbrev profileAt (i : shape.Node) := arities.carrier (shape.sort i)
private abbrev step {i j : shape.Node} (edge : shape.Edge i j) := arities.arrow (shape.arrow edge)
private abbrev raw {i j : shape.Node} (edge : shape.Edge i j) := prior.move edge (bound i) (bound j)
private abbrev predecessors (i : shape.Node) := predecessorShape prior assoc (Nat.le_of_lt (bound i))

/-- The augmented profile retains the entire carrier on the kept
    boundary, and the actual boundary anchor when one is reached. -/
inductive Case (i : shape.Node) : Type (u+1)
  | kept : shape.rank i < cut → Case i
  | absent : (∀ {j : shape.Node}, shape.Edge i j → ¬ shape.rank j < cut) → Case i
  | anchored : Cone (predecessors prior assoc bound i) cut → Case i

variable (i : shape.Node)

/-- The three literal parameter objects of the augmented diagram. -/
def space : Case prior assoc bound cut i → Context.{u}
  | .kept _ => (valueAt prior bound i).total
  | .absent _ => profileAt (arities := arities) i
  | .anchored cone => SignatureNativeReedyAnchorExtraction.Target prior assoc (bound i) cut cone

/-- Read the original exterior profile from the augmented parameter. -/
def forget (kind : Case prior assoc bound cut i) : Map (space prior assoc bound cut i kind) (profileAt (arities := arities) i) :=
  match kind with
  | .kept _ => (valueAt prior bound i).over
  | .absent _ => Map.identityMap _
  | .anchored cone => ((valueAt prior bound cone.anchor.1).over).pullbackProjection (step (arities := arities) cone.anchor.2)

/-- Read the actual augmented profile of a raw completed value. -/
def augment (kind : Case prior assoc bound cut i) : Map (valueAt prior bound i).total (space prior assoc bound cut i kind) :=
  match kind with
  | .kept _ => Map.identityMap _
  | .absent _ => (valueAt prior bound i).over
  | .anchored cone => SignatureNativeReedyAnchorExtraction.projection prior assoc (bound i) cut cone

theorem augment_forget (kind : Case prior assoc bound cut i) :
    (augment prior assoc bound cut i kind).thenMap (forget prior assoc bound cut i kind) = (valueAt prior bound i).over := by
  cases kind <;> rfl

variable {i}

/-- Read any actual kept successor from a single augmented profile. -/
def read (kind : Case prior assoc bound cut i) {j : shape.Node} (edge : shape.Edge i j) (hit : shape.rank j < cut) :
    Map (space prior assoc bound cut i kind) (valueAt prior bound j).total :=
  match kind with
  | .kept _ => raw prior bound edge
  | .absent missing => False.elim (missing edge hit)
  | .anchored cone => {
      apply := fun point => atNode cone (predecessorValues prior) point.val.2 ⟨j, edge⟩ hit
      natural := fun point sub => ((predecessorValues prior).arrow (cone.route ⟨j, edge⟩ hit).arrow).natural point.val.2 sub }

/-- Every kept read projects to its exact original profile coordinate. -/
theorem read_over (kind : Case prior assoc bound cut i) {j : shape.Node} (edge : shape.Edge i j)
    (hit : shape.rank j < cut) : (read prior assoc bound cut kind edge hit).thenMap (valueAt prior bound j).over =
    (forget prior assoc bound cut i kind).thenMap (step (arities := arities) edge) := by
  cases kind with
  | kept _ => exact prior.over edge (bound i) (bound j)
  | absent missing => exact False.elim (missing edge hit)
  | anchored cone =>
    apply Map.equal_of_apply_eq
    intro d point
    let profile := (predecessorCone prior assoc (Nat.le_of_lt (bound i))).apply point.val.1
    exact read_profile cone (predecessorValues prior) (predecessorProfiles prior) (predecessorMap prior)
      (fun site _ => profile.val site) (fun edge _ _ => profile.property edge) point.val.2 point.property ⟨j, edge⟩ hit

/-- The kept reads of one augmented profile form a strict boundary cone. -/
theorem read_comp (kind : Case prior assoc bound cut i) {j k : shape.Node} (first : shape.Edge i j) (next : shape.Edge j k)
    (atJ : shape.rank j < cut) (atK : shape.rank k < cut) :
    (read prior assoc bound cut kind first atJ).thenMap (raw prior bound next) =
      read prior assoc bound cut kind (shape.compose first next) atK := by
  cases kind with
  | kept _ => exact prior.comp first next (bound i) (bound j) (bound k)
  | absent missing => exact False.elim (missing first atJ)
  | anchored cone =>
    let propEdge : (predecessors prior assoc bound i).Edge ⟨j, first⟩ ⟨k, shape.compose first next⟩ := ⟨next, rfl⟩
    exact Map.equal_of_apply_eq fun point => at_edge cone (predecessorValues prior) propEdge atJ atK point.val.2

/-- The true augmentation reads each original strict map into a kept
    successor, independently of the choice to use an anchor. -/
theorem augment_read (kind : Case prior assoc bound cut i) {j : shape.Node} (edge : shape.Edge i j)
    (hit : shape.rank j < cut) : (augment prior assoc bound cut i kind).thenMap (read prior assoc bound cut kind edge hit) =
    raw prior bound edge := by
  cases kind with
  | kept _ => rfl
  | absent missing => exact False.elim (missing edge hit)
  | anchored cone =>
    exact Map.equal_of_apply_eq fun point =>
      read_at cone (predecessorValues prior) (fun slot _ => (raw prior bound slot.2).apply point)
        (fun {first next} factor _ _ => congrArg (fun move : Map (valueAt prior bound i).total (valueAt prior bound next.1).total => move.apply point)
          ((prior.comp first.2 factor.edge (bound i) (bound first.1) (bound next.1)).trans
            (congrArg (fun edge => prior.move edge (bound i) (bound next.1)) factor.triangle))) ⟨j, edge⟩ hit

private theorem profile_comp {j k : shape.Node} (first : shape.Edge i j) (next : shape.Edge j k) :
    (step (arities := arities) first).thenMap (step (arities := arities) next) = step (arities := arities) (shape.compose first next) :=
  Map.equal_of_apply_eq fun point => (arities.compose (shape.arrow first) (shape.arrow next) point).trans
    (congrArg (fun edge => (arities.arrow edge).apply point) (shape.arrow_compose first next).symm)

/-- Strict augmentation along one original proper arrow. A target anchor
    is itself a reached kept slot of the source, through that arrow. -/
def change {j : shape.Node} (source : Case prior assoc bound cut i) (target : Case prior assoc bound cut j)
    (edge : shape.Edge i j) : Map (space prior assoc bound cut i source) (space prior assoc bound cut j target) :=
  match target with
  | .kept hit => read prior assoc bound cut source edge hit
  | .absent _ => (forget prior assoc bound cut i source).thenMap (step (arities := arities) edge)
  | .anchored cone =>
    let visible := (forget prior assoc bound cut i source).thenMap (step (arities := arities) edge)
    let anchorRead := read prior assoc bound cut source (shape.compose edge cone.anchor.2) cone.present
    have reads : anchorRead.thenMap (valueAt prior bound cone.anchor.1).over =
        visible.thenMap (step (arities := arities) cone.anchor.2) :=
      (read_over prior assoc bound cut source (shape.compose edge cone.anchor.2) cone.present).trans
        (congrArg (forget prior assoc bound cut i source).thenMap (profile_comp edge cone.anchor.2).symm)
    { apply := fun point => ⟨(visible.apply point, anchorRead.apply point), congrArg (fun map => map.apply point) reads⟩
      natural := fun point sub => Subtype.ext (Prod.ext (visible.natural point sub) (anchorRead.natural point sub)) }

/-- Augmented changes retain the original strict profile square. -/
theorem change_forget {j : shape.Node} (source : Case prior assoc bound cut i) (target : Case prior assoc bound cut j)
    (edge : shape.Edge i j) : (change prior assoc bound cut source target edge).thenMap (forget prior assoc bound cut j target) =
      (forget prior assoc bound cut i source).thenMap (step (arities := arities) edge) := by
  cases target with
  | kept hit => exact read_over prior assoc bound cut source edge hit
  | absent _ => rfl
  | anchored _ => rfl

private theorem read_via {j : shape.Node} (source : Case prior assoc bound cut i) (edge : shape.Edge i j)
    (cone : Cone (predecessors prior assoc bound j) cut)
    (slot : (predecessors prior assoc bound j).Node) (hit : (predecessors prior assoc bound j).rank slot < cut)
    (route : Route (predecessors prior assoc bound j) cone.anchor slot) :
    (read prior assoc bound cut source (shape.compose edge cone.anchor.2) cone.present).thenMap
      ((predecessorValues prior).arrow route.arrow) = read prior assoc bound cut source (shape.compose edge slot.2) hit := by
  cases route with
  | here => exact Map.equal_of_apply_eq fun point => (predecessorValues prior).identity _
  | there factor =>
    have exactRoute : shape.compose (shape.compose edge cone.anchor.2) factor.edge = shape.compose edge slot.2 :=
      (assoc edge cone.anchor.2 factor.edge).trans (congrArg (shape.compose edge) factor.triangle)
    exact (read_comp prior assoc bound cut source (shape.compose edge cone.anchor.2) factor.edge cone.present hit).trans
      (congrArg (fun move => read prior assoc bound cut source move hit) exactRoute)

/-- Reading a kept successor after an augmented change is the same
    actual equation as reading it directly along the composite. -/
theorem change_read {j k : shape.Node} (source : Case prior assoc bound cut i) (middle : Case prior assoc bound cut j)
    (first : shape.Edge i j) (next : shape.Edge j k) (hit : shape.rank k < cut) :
    (change prior assoc bound cut source middle first).thenMap (read prior assoc bound cut middle next hit) =
      read prior assoc bound cut source (shape.compose first next) hit := by
  cases middle with
  | kept atJ => exact read_comp prior assoc bound cut source first next atJ hit
  | absent missing => exact False.elim (missing next hit)
  | anchored cone =>
    exact read_via prior assoc bound cut source first cone ⟨k, next⟩ hit (cone.route ⟨k, next⟩ hit)

/-- All strict proper composites of the original diagram are strict
    composites of the augmented changes. -/
theorem change_comp {j k : shape.Node} (source : Case prior assoc bound cut i) (middle : Case prior assoc bound cut j)
    (target : Case prior assoc bound cut k) (first : shape.Edge i j) (next : shape.Edge j k) :
    (change prior assoc bound cut source middle first).thenMap (change prior assoc bound cut middle target next) =
      change prior assoc bound cut source target (shape.compose first next) := by
  have profile := (congrArg (fun move => move.thenMap (step (arities := arities) next))
    (change_forget prior assoc bound cut source middle first)).trans
      (congrArg (forget prior assoc bound cut i source).thenMap (profile_comp first next))
  cases target with
  | kept hit => exact change_read prior assoc bound cut source middle first next hit
  | absent _ => exact profile
  | anchored cone =>
    have branch := (change_read prior assoc bound cut source middle first (shape.compose next cone.anchor.2) cone.present).trans
      (congrArg (fun edge => read prior assoc bound cut source edge cone.present) (assoc first next cone.anchor.2).symm)
    exact Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
      (congrArg (fun f => f.apply point) profile) (congrArg (fun f => f.apply point) branch))

/-- The actual raw arrows commute with the augmented projections. -/
theorem augment_change {j : shape.Node} (source : Case prior assoc bound cut i) (target : Case prior assoc bound cut j)
    (edge : shape.Edge i j) : (augment prior assoc bound cut i source).thenMap (change prior assoc bound cut source target edge) =
        (raw prior bound edge).thenMap (augment prior assoc bound cut j target) := by
  have profile := (congrArg (fun move => move.thenMap (step (arities := arities) edge))
    (augment_forget prior assoc bound cut i source)).trans (prior.over edge (bound i) (bound j)).symm
  cases target with
  | kept hit => exact augment_read prior assoc bound cut source edge hit
  | absent _ => exact profile
  | anchored cone =>
    have branch := (augment_read prior assoc bound cut source (shape.compose edge cone.anchor.2) cone.present).trans
      (prior.comp edge cone.anchor.2 (bound i) (bound j) (bound cone.anchor.1)).symm
    exact Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
      (congrArg (fun f => f.apply point) profile) (congrArg (fun f => f.apply point) branch))

end
end NatCubical.Glue.Sections.SignatureNativeReedyAugmentedProfile

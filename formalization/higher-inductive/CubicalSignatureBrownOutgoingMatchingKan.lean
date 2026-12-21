import CubicalSignatureBrownRelativeLimitKan

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownOutgoingMatchingKan

open BrownDiagramMatching (matching matchingMap matchingCone relativeMatching limit limitMap)
open BrownRelativeLimitKan (limitKan)
open CubicalMaps (Iso)

universe u

noncomputable section

variable {J : SortCategory.{u,u}} (shape : BrownDiagramMatching.Shape J)

abbrev Assoc := ∀ {i j k l : shape.Node} (first : shape.Edge i j) (next : shape.Edge j k) (last : shape.Edge k l),
  shape.compose (shape.compose first next) last = shape.compose first (shape.compose next last)

variable (assoc : Assoc shape) (source : shape.Node)

abbrev Slot := Σ target, shape.Edge source target

structure Factor (a b : Slot shape source) where
  edge : shape.Edge a.1 b.1
  triangle : shape.compose a.2 edge = b.2

private def onward {a b : Slot shape source} (first : Factor shape source a b)
    {c : Slot shape source} (next : Factor shape source b c) : Factor shape source a c :=
  ⟨shape.compose first.edge next.edge,
    (assoc a.2 first.edge next.edge).symm.trans
      ((congrArg (fun move => shape.compose move next.edge) first.triangle).trans next.triangle)⟩

/-- The inverse diagram of all proper arrows out of the root. Its
    proper arrows are the original factorization triangles. -/
def slots : BrownDiagramMatching.Shape J where
  Node := Slot shape source
  sort slot := shape.sort slot.1
  rank slot := shape.rank slot.1
  Edge := Factor shape source
  arrow edge := shape.arrow edge.edge
  compose first next := onward shape assoc source first next
  arrow_compose first next := shape.arrow_compose first.edge next.edge
  descends edge := shape.descends edge.edge

variable (X : Diagram.{u,u,u} J)

private def extendSlot {a : Slot shape source} {j : shape.Node} (edge : shape.Edge a.1 j) : Slot shape source :=
  ⟨j, shape.compose a.2 edge⟩

private def canonical {a : Slot shape source} {j : shape.Node} (edge : shape.Edge a.1 j) :
    Factor shape source a (extendSlot shape source edge) :=
  ⟨edge, rfl⟩

private theorem readsFactor {a b : Slot shape source} (edge : Factor shape source a b)
    {d : Nat} (points : (matching (slots shape assoc source) X a).At d) :
    points.val edge = points.val (canonical shape source edge.edge) := by
  rcases b with ⟨j, named⟩
  rcases edge with ⟨move, equation⟩
  change shape.Edge a.1 j at move
  change shape.compose a.2 move = named at equation
  subst named
  rfl

private def readLocal (a : Slot shape source) :
    Map (matching (slots shape assoc source) X a) (matching shape X a.1) where
  apply values := ⟨fun edge => values.val (canonical shape source edge), fun {j k} first next => by
    let mid := extendSlot shape source (a := a) first
    let into : Factor shape source a mid := @canonical J shape source a j first
    let after := @canonical J shape source mid k next
    exact (values.property into after).trans
      (readsFactor shape assoc source X ((slots shape assoc source).compose into after) values)⟩
  natural _ _ := Subtype.ext rfl

private def packLocal (a : Slot shape source) :
    Map (matching shape X a.1) (matching (slots shape assoc source) X a) where
  apply values := ⟨fun edge => values.val edge.edge, fun first next => values.property first.edge next.edge⟩
  natural _ _ := Subtype.ext rfl

private theorem pack_read (a : Slot shape source) {d : Nat}
    (point : (matching (slots shape assoc source) X a).At d) :
    (packLocal shape assoc source X a).apply ((readLocal shape assoc source X a).apply point) = point :=
  Subtype.ext (funext fun _ => funext fun edge => (readsFactor shape assoc source X edge point).symm)

/-- The successors of an outgoing arrow are exactly the proper
    successors of its target, with their original composites. -/
def localChart (a : Slot shape source) : Iso (matching (slots shape assoc source) X a) (matching shape X a.1) where
  forward := readLocal shape assoc source X a
  backward := packLocal shape assoc source X a
  backward_forward := pack_read shape assoc source X a
  forward_backward _ := Subtype.ext rfl

private def toMatching : Map (limit (slots shape assoc source) X) (matching shape X source) where
  apply points := ⟨fun {j} edge => points.val ⟨j, edge⟩, fun {j _} edge further =>
    points.property (canonical shape source (a := ⟨j, edge⟩) further)⟩
  natural _ _ := Subtype.ext rfl

private def toLimit : Map (matching shape X source) (limit (slots shape assoc source) X) where
  apply points := ⟨fun slot => points.val slot.2, fun {a b} edge =>
    (points.property a.2 edge.edge).trans (by
      rcases b with ⟨b, named⟩
      exact congrArg (fun move => points.val move) edge.triangle)⟩
  natural _ _ := Subtype.ext rfl

/-- The root's compatible matching tuple is literally the inverse
    limit over its outgoing arrows. -/
def matchingChart : Iso (limit (slots shape assoc source) X) (matching shape X source) where
  forward := toMatching shape assoc source X
  backward := toLimit shape assoc source X
  backward_forward _ := Subtype.ext (funext fun ⟨_, _⟩ => rfl)
  forward_backward _ := Subtype.ext (funext fun _ => funext fun _ => rfl)

variable {X} {Y : Diagram.{u,u,u} J} (f : DiagramMap X Y)

private abbrev slotRelative (a : Slot shape source) :=
  (matchingMap (slots shape assoc source) f a).pullback (matchingCone (slots shape assoc source) Y a)
private abbrev targetRelative (a : Slot shape source) :=
  (matchingMap shape f a.1).pullback (matchingCone shape Y a.1)

private def relativeForward (a : Slot shape source) :
    Map (slotRelative shape assoc source f a) (targetRelative shape source f a) where
  apply pair := ⟨(pair.val.1, (readLocal shape assoc source X a).apply pair.val.2),
    Subtype.ext (funext fun _ => funext fun edge =>
      congrArg (fun values => values.val (canonical shape source edge)) pair.property)⟩
  natural _ _ := Subtype.ext rfl

private def relativeBackward (a : Slot shape source) :
    Map (targetRelative shape source f a) (slotRelative shape assoc source f a) where
  apply pair := ⟨(pair.val.1, (packLocal shape assoc source X a).apply pair.val.2),
    Subtype.ext (funext fun _ => funext fun edge => congrArg (fun values => values.val edge.edge) pair.property)⟩
  natural _ _ := Subtype.ext rfl

private def relativeChart (a : Slot shape source) : Iso (slotRelative shape assoc source f a) (targetRelative shape source f a) where
  forward := relativeForward shape assoc source f a
  backward := relativeBackward shape assoc source f a
  backward_forward point := Subtype.ext (Prod.ext rfl (pack_read shape assoc source X a point.val.2))
  forward_backward _ := Subtype.ext rfl

private def switchKan {A B C D : Presheaf.{u}} {map : Map A B} {other : Map C D}
    (domain : Iso A C) (target : Iso B D)
    (commutes : ∀ {d} (x : A.At d), other.apply (domain.forward.apply x) = target.forward.apply (map.apply x))
    (kan : Kan Cofibrations.original other) : Kan Cofibrations.original map := by
  let comparison : FamilyMap map other target.forward := ⟨domain.forward, commutes⟩
  let complete : comparison.Lift := {
    lift _ value _ := domain.backward.apply value
    lift_parameter parameter value over := (target.backward_forward (map.apply (domain.backward.apply value))).symm.trans
      ((congrArg target.backward.apply ((commutes (domain.backward.apply value)).symm.trans
        ((congrArg other.apply (domain.forward_backward value)).trans over))).trans (target.backward_forward parameter))
    lift_value _ value _ := domain.forward_backward value
    ext _ same := (domain.backward_forward _).symm.trans
      ((congrArg domain.backward.apply same).trans (domain.backward_forward _)) }
  exact complete.liftKan kan

/-- Relative matching for the outgoing-arrow diagram is exactly the
    original relative matching at the arrow's target. -/
def slotKan (a : Slot shape source) (kan : Kan Cofibrations.original (relativeMatching shape f a.1)) :
    Kan Cofibrations.original (relativeMatching (slots shape assoc source) f a) :=
  switchKan ⟨Map.identityMap _, Map.identityMap _, fun _ => rfl, fun _ => rfl⟩
    (relativeChart shape assoc source f a) (fun _ => rfl) kan

/-- Relative Kan data at every proper successor supply Kan on the
    root's actual matching map, even when the root itself has no
    assigned matching operation. -/
def matchingKan (kan : ∀ slot : Slot shape source, Kan Cofibrations.original (relativeMatching shape f slot.1)) :
    Kan Cofibrations.original (matchingMap shape f source) :=
  switchKan (matchingChart shape assoc source X).symm (matchingChart shape assoc source Y).symm
    (fun _ => Subtype.ext (funext fun ⟨_, _⟩ => rfl))
    (limitKan f (slots shape assoc source) (fun slot => slotKan shape assoc source f slot (kan slot)))

end
end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownOutgoingMatchingKan

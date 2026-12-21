import CubicalSignatureNativeReedyAugmentedProfile

namespace NatCubical.Glue.Sections.SignatureNativeReedyAugmentedBoundaryReads

open PrincipalMatching (SortCategory Diagram DiagramMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDiagramMatching (Shape)
open BrownOutgoingMatchingKan (Assoc)
open BrownBoundaryAnchor (Cone Route at_anchor)
open SignatureNativeRelativeReedyReplacement (Prefix predecessorShape predecessorValues)
open SignatureNativeReedyAugmentedProfile (Case space forget change read)

universe u

variable {J : SortCategory.{u+1,u+1}} {shape : Shape J}
  {original arities : Diagram.{u+1,u+1,u+1} J} {index : DiagramMap original arities}
  {rank : Nat} (raw : Prefix shape original arities index rank) (assoc : Assoc shape)
  (bound : ∀ i, shape.rank i < rank) (cut : Nat)

private abbrev before (i : shape.Node) := predecessorShape raw assoc (Nat.le_of_lt (bound i))

/-- The anchor read is the literal second projection of the augmented
    parameter, with its original boundary carrier. -/
abbrev anchorCoordinate {i : shape.Node} (cone : Cone (before raw assoc bound i) cut) :=
  (raw.entry cone.anchor.1 (bound cone.anchor.1)).over.pullbackForget (arities.arrow (shape.arrow cone.anchor.2))

/-- Reading the chosen anchor by its identity route gives its actual
    parameter coordinate in every degree. -/
theorem anchor_self {i : shape.Node} (cone : Cone (before raw assoc bound i) cut) :
    read raw assoc bound cut (.anchored cone) cone.anchor.2 cone.present = anchorCoordinate raw assoc bound cut cone :=
  Map.equal_of_apply_eq fun point => at_anchor cone (predecessorValues raw) point.val.2

/-- The original route from the selected retained anchor to another
    kept position determines that entire read. -/
def carriedRead {i j : shape.Node} (cone : Cone (before raw assoc bound i) cut)
    (edge : shape.Edge i j) (hit : shape.rank j < cut) :=
  (predecessorValues raw).arrow (cone.route ⟨j, edge⟩ hit).arrow

theorem read_anchored {i j : shape.Node} (cone : Cone (before raw assoc bound i) cut)
    (edge : shape.Edge i j) (hit : shape.rank j < cut) :
    read raw assoc bound cut (.anchored cone) edge hit =
      (anchorCoordinate raw assoc bound cut cone).thenMap (carriedRead raw assoc bound cut cone edge hit) :=
  rfl

/-- The target anchor receives the exact source read of the composed
    edge into the original fixed boundary. -/
theorem change_anchor {i j : shape.Node} (source : Case raw assoc bound cut i)
    (cone : Cone (before raw assoc bound j) cut) (edge : shape.Edge i j) :
    (change raw assoc bound cut source (.anchored cone) edge).thenMap (anchorCoordinate raw assoc bound cut cone) =
      read raw assoc bound cut source (shape.compose edge cone.anchor.2) cone.present :=
  rfl

/-- Between two anchored scopes, changes of the anchor coordinate are
    literally routed from the source anchor along the original diagram. -/
theorem change_anchored {i j : shape.Node} (first : Cone (before raw assoc bound i) cut)
    (next : Cone (before raw assoc bound j) cut) (edge : shape.Edge i j) :
    (change raw assoc bound cut (.anchored first) (.anchored next) edge).thenMap (anchorCoordinate raw assoc bound cut next) =
      (anchorCoordinate raw assoc bound cut first).thenMap (carriedRead raw assoc bound cut first
        (shape.compose edge next.anchor.2) next.present) :=
  rfl

/-- An unanchored scope cannot map to an anchored scope. -/
theorem no_absent_anchored {i j : shape.Node} (missing : ∀ {k : shape.Node}, shape.Edge i k → ¬shape.rank k < cut)
    (cone : Cone (before raw assoc bound j) cut) (edge : shape.Edge i j) : False :=
  missing (shape.compose edge cone.anchor.2) cone.present

/-- With an unanchored target, only the exterior profile is transported. -/
theorem change_absent {i j : shape.Node} (source : Case raw assoc bound cut i)
    (missing : ∀ {k : shape.Node}, shape.Edge j k → ¬shape.rank k < cut) (edge : shape.Edge i j) :
    change raw assoc bound cut source (.absent missing) edge =
      (forget raw assoc bound cut i source).thenMap (arities.arrow (shape.arrow edge)) :=
  rfl

section Routes

variable {i : shape.Node} {a b : (before raw assoc bound i).Node}
  (route : Route (before raw assoc bound i) a b)

/-- The original comparison between two anchor slots is either an
    original proper edge or the identity of their common original roof. -/
def originalRoute : J.Hom (shape.sort a.1) (shape.sort b.1) :=
  match route with
  | .here => J.id _
  | .there factor => shape.arrow factor.edge

/-- Reading the original route retains its strict factor triangle. -/
theorem originalRoute_composes : J.thenDo (shape.arrow a.2) (originalRoute raw assoc bound route) = shape.arrow b.2 := by
  cases route with
  | here => exact J.then_id _
  | there factor => exact (shape.arrow_compose a.2 factor.edge).symm.trans (congrArg (fun edge => shape.arrow edge) factor.triangle)

end Routes

variable {i j : shape.Node} (first : Cone (before raw assoc bound i) cut)
  (next : Cone (before raw assoc bound j) cut) (edge : shape.Edge i j)

/-- Route from the original source anchor to the original target anchor. -/
abbrev anchorRoute := first.route ⟨next.anchor.1, shape.compose edge next.anchor.2⟩ next.present

abbrev originalAnchor := originalRoute raw assoc bound (anchorRoute raw assoc bound cut first next edge)

/-- The actual earlier anchor arrows and the two fixed legs determine
    the canonical arity transport square before localization. -/
theorem originalAnchor_square : J.thenDo (shape.arrow edge) (shape.arrow next.anchor.2) =
    J.thenDo (shape.arrow first.anchor.2) (originalAnchor raw assoc bound cut first next edge) :=
  (shape.arrow_compose edge next.anchor.2).symm.trans
    (originalRoute_composes raw assoc bound (anchorRoute raw assoc bound cut first next edge)).symm

end NatCubical.Glue.Sections.SignatureNativeReedyAugmentedBoundaryReads

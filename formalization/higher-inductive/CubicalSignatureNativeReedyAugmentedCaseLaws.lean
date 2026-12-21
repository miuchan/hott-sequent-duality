import CubicalSignatureNativeReedyRoofAugmentedProfile
import CubicalSignatureNativeReedyAugmentedBoundaryReads

namespace NatCubical.Glue.Sections.SignatureNativeReedyAugmentedCaseLaws

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentProducts (attachment)
open SignatureNativeSmallAttachmentModels (Model)
open SignatureNativeRoofExteriorProfiles (category)
open SignatureNativeReedyRoofBoundaryKan (complete)
open SignatureNativeRelativeReedyRoofRendering (BoundaryCase)
open SignatureNativeRelativeReedyReplacement (predecessorShape)
open SignatureNativeReedyRoofAugmentedProfile (kind kept)
open SignatureNativeReedyAugmentedProfile (Case)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownOutgoingMatchingKan (Assoc)
open BrownBoundaryAnchor (Cone)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} (arity : Shape P.paths) (cell : Context.{u})
  {X Y : Model (attachment arity cell)}
  (shape : BrownDiagramMatching.Shape (category arity cell X Y)) (assoc : Assoc shape) (cut extra : Nat)
  (bound : ∀ i, shape.rank i < cut + extra)
  (coverage : ∀ i, cut ≤ shape.rank i → BoundaryCase arity cell shape assoc cut extra i (bound i))

local notation "Kind" => kind arity cell shape assoc cut extra bound coverage

/-- A scope reached from the retained boundary remains retained by the
    actual regraded rank on every proper edge. -/
theorem after_kept {i j : shape.Node} (edge : shape.Edge i j) (here : shape.rank i < cut) :
    Kind j = .kept (Nat.lt_trans (shape.descends edge) here) :=
  kept arity cell shape assoc cut extra bound coverage j (Nat.lt_trans (shape.descends edge) here)

private abbrev before (i : shape.Node) := predecessorShape (complete arity cell shape cut extra)
  assoc (Nat.le_of_lt (bound i))

/-- Split an actual interior scope by coverage, retaining the exact
    equality of the selected parameter case. -/
theorem interior_cases (i : shape.Node) (interior : cut ≤ shape.rank i) {Result : Prop}
    (absent : ∀ (missing : ∀ {j : shape.Node}, shape.Edge i j → ¬shape.rank j < cut),
      Kind i = .absent (@missing) → Result)
    (anchored : ∀ (cone : Cone (before arity cell shape assoc cut extra bound i) cut),
      Kind i = .anchored cone → Result) : Result := by
  cases covered : coverage i interior with
  | absent missing =>
    apply absent (@missing)
    unfold kind
    rw [dite_eq_right (Nat.not_lt_of_ge interior), covered]
  | anchored cone =>
    apply anchored cone
    unfold kind
    rw [dite_eq_right (Nat.not_lt_of_ge interior), covered]

/-- In the actual selection a target carrying an anchor is interior. -/
theorem anchored_interior {i : shape.Node} (cone : Cone (before arity cell shape assoc cut extra bound i) cut)
    (found : Kind i = .anchored cone) : cut ≤ shape.rank i := by
  apply Nat.le_of_not_gt
  intro early
  have reads := (kept arity cell shape assoc cut extra bound coverage i early).symm.trans found
  cases reads

/-- A proper edge into an anchored target therefore has an interior
    source too, so the source cannot be an inherited boundary scope. -/
theorem before_anchored {i j : shape.Node} (edge : shape.Edge i j)
    (cone : Cone (before arity cell shape assoc cut extra bound j) cut) (found : Kind j = .anchored cone) :
    cut ≤ shape.rank i :=
  Nat.le_trans (anchored_interior arity cell shape assoc cut extra bound coverage cone found) (Nat.le_of_lt (shape.descends edge))

end
end NatCubical.Glue.Sections.SignatureNativeReedyAugmentedCaseLaws

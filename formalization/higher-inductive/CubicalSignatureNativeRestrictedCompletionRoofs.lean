import CubicalSignatureNativeSmallAttachmentUnderSeed
import CubicalSignatureNativeAttachmentMatchingLift

namespace NatCubical.Glue.Sections.SignatureNativeRestrictedCompletionRoofs

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixUnderSeed (under shape origin initial)
open SignatureNativeSmallAttachmentModels (Model Marked category)
open SignatureNativeSmallAttachmentCompletion (candidate raw)
open SignatureNativeSmallAttachmentProducts (attachment restrictModel restrictSeeded)
open SignatureNativeSmallAttachmentRelativeInitiality (Seeded free mark)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativePrefixRelativeMapSpaces (tensor)
open SignatureNativeAttachmentRoofCompletion (contract contractFromEarlier matchingSeed)
open SignatureNativeKanLeftLifting (Lifts nativeCompletion)
open SignatureCocycleNerveInitiality (Contraction InitialAt)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)
open GuardedDerivedInitiality (Initial)
open OperationalHypercovers (Cocycle)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} (arity : Shape P.paths) {A D : Context.{u}} (along : Map A D)
variable (base : ∀ X : P.models.Obj, Small.{u} (arity.space X))
variable (sourceSize : Small.{u} A) (targetSize : Small.{u} D)
variable (lifts : ∀ X : P.models.Obj, Lifts (tensor (Map.identityMap (arity.space X)) along))

private abbrev namedSize {cell : Context.{u}} (size : Small.{u} cell) (X : P.models.Obj) :=
  SignatureNativeSmallAttachmentProducts.small arity cell (X := X) (base X) size

/-- Use the same chosen completed target display, with its constructor
name restricted along the original shape map. -/
abbrev model (start : P.models.Obj) : Model (attachment arity A) :=
  restrictModel arity along (candidate (attached := attachment arity D) base (namedSize arity base targetSize start))

include lifts in
/-- The restricted constructor retains the concrete original-left-lifting
property. It is the old shape inclusion followed by the actual unit of
the chosen completion, with no replacement of the completed carrier. -/
theorem nameLifts (start : P.models.Obj) : Lifts (model arity along base targetSize start).name.value :=
  SignatureNativeKanLeftLifting.comp (lifts start)
    (nativeCompletion (raw (attachment arity D) start).carrier (base start) (namedSize arity base targetSize start))

/-- When the earlier object is strictly initial, its actual restricted
completion contracts all ordinary marked roof nerves. -/
def initialAt {start : P.models.Obj} (prior : Initial (D := P.models) start) :
    InitialAt (C := category (attachment arity A)) (Marked (attachment arity A)) (model arity along base targetSize start) :=
  fun goal => contract (model arity along base targetSize start) base prior (namedSize arity base sourceSize start)
    (nameLifts arity along base targetSize lifts start) goal

include lifts in
private theorem matchingLifts {start : P.models.Obj}
    (isomorphic : ∀ {X : P.models.Obj} (move : P.models.Hom X start), P.Marked move →
      {chosen : Iso (arity.space X) (arity.space start) // chosen.forward = arity.change move})
    {X : P.models.Obj} (move : P.models.Hom X start) (marked : P.Marked move) :
    Lifts (matchingSeed (model arity along base targetSize start) move).project :=
  let chart := isomorphic move marked
  SignatureNativeAttachmentMatchingLift.product A (model arity along base targetSize start) move chart.val chart.property
    (nameLifts arity along base targetSize lifts start)

/-- The same exact model also continues a previously roof-initial prefix
when the original marked legs induce actual arity isomorphisms. -/
def fromEarlier {start : P.models.Obj}
    (isomorphic : ∀ {X : P.models.Obj} (move : P.models.Hom X start), P.Marked move →
      {chosen : Iso (arity.space X) (arity.space start) // chosen.forward = arity.change move})
    (prior : InitialAt P.Marked start) :
    InitialAt (C := category (attachment arity A)) (Marked (attachment arity A)) (model arity along base targetSize start) :=
  fun goal => contractFromEarlier (model arity along base targetSize start) base goal (namedSize arity base sourceSize)
    (matchingLifts arity along base targetSize lifts isomorphic) (prior goal.old)

variable (seed : P.models.Obj)

/-- The original named-seed model is the literal restriction of the
larger chosen free model, including its selected route from that seed. -/
abbrev seeded : Seeded (attachment arity A) seed :=
  (restrictSeeded arity along seed).obj (free (attachment arity D) seed base (namedSize arity base targetSize seed))

/-- Work under a fixed earlier seed with the original matching marks.
Every literal outgoing roof nerve is contractible, including the maps
that are not strict extensions of the chosen completed fillers. -/
def seededOutgoing (goal : Seeded (attachment arity A) seed) :
    Contraction (Cocycle.category (D := SignatureNativeSmallAttachmentRelativeInitiality.category (attachment arity A) seed)
      (mark (attachment arity A) seed) (seeded arity along base targetSize seed) goal) := by
  let actual := attachment arity A
  let start := seeded arity along base targetSize seed
  let enter := SignatureNativeSmallAttachmentUnderSeed.forwardRoofs actual seed start goal
  let back := SignatureNativeSmallAttachmentUnderSeed.backwardRoofs actual seed
    ((SignatureNativeSmallAttachmentUnderSeed.forward actual seed).obj start)
    ((SignatureNativeSmallAttachmentUnderSeed.forward actual seed).obj goal)
  let liftedArity := shape P seed arity
  let liftBase (X : (under P seed).models.Obj) : Small.{u} (liftedArity.space X) := base X.model
  have centre := initialAt liftedArity along liftBase sourceSize targetSize (fun X => lifts X.model) (initial P seed)
    ((SignatureNativeSmallAttachmentUnderSeed.forward actual seed).obj goal)
  exact centre.retractAlong enter back
    ((SignatureNativeSmallAttachmentUnderSeed.forward_backward_roofs actual seed start goal).symm ▸ .refl _)

end
end NatCubical.Glue.Sections.SignatureNativeRestrictedCompletionRoofs

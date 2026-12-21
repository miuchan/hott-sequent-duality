import CubicalSignatureNativeAttachmentCoveredRoofInitiality
import CubicalSignatureNativePrefixFiniteCellAttachments
import CubicalSignatureNativeSmallTableArities
import CubicalSignatureNativeRawRoofInitiality
import CubicalSignatureNativeSmallAttachmentUnderSeed

namespace NatCubical.Glue.Sections.SignatureNativeFiniteAttachmentRoofs

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixFiniteCellAttachments (coproduct insert route)
open SignatureNativeSmallAttachmentModels (Attachment Model)
open SignatureNativeSmallAttachmentPrefix (extend)
open SignatureNativeSmallAttachmentPrefixPaths (Motion)
open SignatureNativeSmallAttachmentCompletion (candidate)
open SignatureNativeSmallAttachmentCandidateBaseChange (rawComparison rawComparisonIso)
open SignatureNativeAttachmentCoveredRoofInitiality (candidateOutgoing)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeSmallTableArities (sigma_small)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (ContractedFibres)
open SignatureCocycleNerveInitiality (Contraction)
open OperationalHypercovers (Cocycle)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {arity : Shape P.paths} {n : Nat}
variable (parts : Fin n → Attachment arity)

/-- The simultaneous attachment has exactly one original cell label
at each probe. All labels share one completed display later. -/
def joint : Attachment arity where
  total X := coproduct (fun i => (parts i).total X)
  project X := route (fun i => (parts i).project X)
  map f := ⟨⟨fun point => ⟨point.1, ((parts point.1).map f).value.apply point.2⟩,
    fun point sub => congrArg (Sigma.mk point.1) (((parts point.1).map f).value.natural point.2 sub)⟩,
    fun point => ((parts point.1).map f).over point.2⟩
  map_id X := Map.equal_of_apply_eq fun point => congrArg (Sigma.mk point.1)
    (congrArg (fun map => map.apply point.2) ((parts point.1).map_id X))
  map_comp f g := Map.equal_of_apply_eq fun point => congrArg (Sigma.mk point.1)
    (congrArg (fun map => map.apply point.2) ((parts point.1).map_comp f g))

def inclusion (X : P.models.Obj) (i : Fin n) : Map ((parts i).total X) ((joint parts).total X) :=
  insert (fun label => (parts label).total X) i

theorem inclusion_moves {X Y : P.models.Obj} (f : P.models.Hom X Y) (i : Fin n) :
    (inclusion parts X i).thenMap ((joint parts).map f).value = ((parts i).map f).value.thenMap (inclusion parts Y i) := rfl

/-- Each branch gives its actual trajectory on the shared label; the
complete signed line witnesses are preserved by the assembled motion. -/
def jointMotion (moves : ∀ i, Motion (parts i)) : Motion (joint parts) where
  value f := ⟨fun point => ⟨point.1, ((moves point.1).value f).apply point.2⟩,
    fun point sub => congrArg (Sigma.mk point.1) (((moves point.1).value f).natural point.2 sub)⟩
  projects f := Map.equal_of_apply_eq fun point =>
    congrArg (fun map => map.apply point.2) ((moves point.1).projects f)
  lower f := Map.equal_of_apply_eq fun point => congrArg (Sigma.mk point.1)
    (congrArg (fun map => map.apply point.2) ((moves point.1).lower f))
  upper f := Map.equal_of_apply_eq fun point => congrArg (Sigma.mk point.1)
    (congrArg (fun map => map.apply point.2) ((moves point.1).upper f))
  graph f := Map.equal_of_apply_eq fun point => congrArg (Sigma.mk point.1)
    (congrArg (fun map => map.apply point.2) ((moves point.1).graph f))

section Names

/-- Read a particular original declaration without modifying the common
chosen display or any of its Kan operations. -/
def name (model : Model (joint parts)) (i : Fin n) :
    FamilyMap ((parts i).project model.old) model.project (Map.identityMap _) :=
  ⟨(inclusion parts model.old i).thenMap model.name.value,
    fun point => model.name.over ((inclusion parts model.old i).apply point)⟩

def ofNames (display : SignatureNativePrefixUniverseModels.Model arity)
    (names : ∀ i, FamilyMap ((parts i).project display.old) display.projection (Map.identityMap _)) : Model (joint parts) :=
  ⟨display, ⟨route (fun i => (names i).value), fun point => (names point.1).over point.2⟩⟩

theorem name_ofNames (display : SignatureNativePrefixUniverseModels.Model arity)
    (names : ∀ i, FamilyMap ((parts i).project display.old) display.projection (Map.identityMap _)) (i : Fin n) :
    name parts (ofNames parts display names) i = names i := rfl

theorem ofNames_name (model : Model (joint parts)) : ofNames parts model.display (name parts model) = model := by
  cases model with
  | mk display old =>
    apply congrArg (Model.mk display)
    exact FamilyMap.equal_of_value_eq (fun ⟨_, _⟩ => rfl)

/-- A strict map of the simultaneous model preserves precisely each
original selected name over its own actual arity. -/
theorem arrow_iff {X Y : Model (joint parts)} (f : SignatureNativePrefixUniverseModels.Arrow X.display Y.display) :
    X.name.value.thenMap f.value.value = ((joint parts).map f.old).value.thenMap Y.name.value ↔
    ∀ i : Fin n, (name parts X i).value.thenMap f.value.value = ((parts i).map f.old).value.thenMap (name parts Y i).value := by
  constructor
  · intro agrees i
    exact congrArg (inclusion parts X.old i).thenMap agrees
  · intro reads
    apply Map.equal_of_apply_eq
    rintro d ⟨i, point⟩
    exact congrArg (fun map => map.apply point) (reads i)

end Names

section Matching

variable {X Y : P.models.Obj} (f : P.models.Hom X Y)

private abbrev MatchAll := ((joint parts).project Y).pullback (arity.change f)
private abbrev MatchAt (i : Fin n) := ((parts i).project Y).pullback (arity.change f)

private def untag {d : Nat} (point : (MatchAll parts f).At d) : (MatchAt parts f point.val.2.1).At d :=
  ⟨(point.val.1, point.val.2.2), point.property⟩

private def tag {d : Nat} (i : Fin n) (point : (MatchAt parts f i).At d) : (MatchAll parts f).At d :=
  ⟨(point.val.1, ⟨i, point.val.2⟩), point.property⟩

/-- Contracted change-of-model fibres are assembled branchwise at the
literal raw matching map, with the entire chosen contraction and tag
preserved under every exterior restriction. -/
def jointMatching (choice : ∀ i, ContractedFibres (rawComparison (parts i) f)) :
    ContractedFibres (rawComparison (joint parts) f) where
  centre := ⟨fun point => ⟨point.val.2.1, (choice point.val.2.1).centre.apply (untag parts f point)⟩,
    fun ⟨⟨_, ⟨i, _⟩⟩, h⟩ sub => congrArg (Sigma.mk i) ((choice i).centre.natural ⟨(_, _), h⟩ sub)⟩
  sectionAt := fun ⟨⟨_, ⟨i, _⟩⟩, h⟩ => congrArg (tag parts f i) ((choice i).sectionAt ⟨(_, _), h⟩)
  line member := ⟨member.1, (choice member.1).line member.2⟩
  overLine member := congrArg (tag parts f member.1) ((choice member.1).overLine member.2)
  lower member := congrArg (Sigma.mk member.1) ((choice member.1).lower member.2)
  upper member := congrArg (Sigma.mk member.1) ((choice member.1).upper member.2)
  natural member sub := congrArg (Sigma.mk member.1) ((choice member.1).natural member.2 sub)

/-- A literal Cartesian branch supplies a canonical constant vertical
contraction of its own original raw matching comparison. -/
def cartesianMatching (i : Fin n)
    (square : TotalPullback (arity.change f) ((parts i).project Y) ((parts i).project X) ((parts i).map f).value) :
    ContractedFibres (rawComparison (parts i) f) :=
  let chart := rawComparisonIso (parts i) f square
  { centre := chart.backward
    sectionAt := chart.forward_backward
    line := fun member => ((parts i).total X).restrict member CubeSub.weaken
    overLine := fun member => (chart.forward.natural member CubeSub.weaken).symm
    lower := fun member => (restrict_weaken_close _ member false).trans (chart.backward_forward member).symm
    upper := fun member => restrict_weaken_close _ member true
    natural := fun member sub => restrict_weaken_lift _ member sub }

end Matching

theorem small (size : ∀ i X, Small.{u} ((parts i).total X)) (X : P.models.Obj) : Small.{u} ((joint parts).total X) :=
  fun rank => sigma_small ⟨⟨ULift.{u,0} (Fin n), ULift.down, fun p => ⟨⟨p⟩, rfl⟩⟩⟩
    (fun i => size i X rank)

variable (moves : ∀ i, Motion (parts i))
variable (base : ∀ X : P.models.Obj, Small.{u} (arity.space X))
variable (size : ∀ i X, Small.{u} ((parts i).total X))

/-- A finite family of actual attachments, evaluated on a varying earlier
model, is installed with one chosen small Kan completion. The contraction
uses the original marked roof nerves and keeps all branch names. -/
def install (prior : SignatureNativeRawRoofInitiality.Model P)
    (relative : ∀ {X : P.models.Obj} (f : P.models.Hom X prior.object), P.Marked f → Kan Cofibrations.original (arity.change f))
    (covers : ∀ {X : P.models.Obj} (f : P.models.Hom X prior.object), P.Marked f →
      ∀ i, ContractedFibres (rawComparison (parts i) f)) :
    SignatureNativeRawRoofInitiality.Model (extend (joint parts) (jointMotion parts moves)) :=
  ⟨candidate (attached := joint parts) base (small parts size prior.object),
    candidateOutgoing (joint parts) base (small parts size) relative
      (fun f marked => jointMatching parts f (covers f marked)) (jointMotion parts moves) prior.outgoing⟩

/-- For Cartesian original branches no contractibility data needs to
be supplied separately. Every named branch keeps its literal square. -/
def installCartesian (prior : SignatureNativeRawRoofInitiality.Model P)
    (relative : ∀ {X : P.models.Obj} (f : P.models.Hom X prior.object), P.Marked f → Kan Cofibrations.original (arity.change f))
    (squares : ∀ {X : P.models.Obj} (f : P.models.Hom X prior.object), P.Marked f → ∀ i,
      TotalPullback (arity.change f) ((parts i).project prior.object) ((parts i).project X) ((parts i).map f).value) :
    SignatureNativeRawRoofInitiality.Model (extend (joint parts) (jointMotion parts moves)) :=
  install parts moves base size prior relative (fun f marked i => cartesianMatching parts f i (squares f marked i))

section Seed

open SignatureNativeSmallAttachmentRelativeInitiality (Seeded category mark free)

/-- Under a held earlier seed the same joint model has contractible
outgoing original marked roof nerves for arbitrary later routes. -/
def seededOutgoing (seed : P.models.Obj) (target : Seeded (joint parts) seed) :
    Contraction (Cocycle.category (D := category (joint parts) seed) (mark (joint parts) seed)
      (free (joint parts) seed base (small parts size seed)) target) :=
  SignatureNativeSmallAttachmentUnderSeed.contract (joint parts) seed base (small parts size seed) target

end Seed

end
end NatCubical.Glue.Sections.SignatureNativeFiniteAttachmentRoofs

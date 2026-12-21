import CubicalSignatureNativePrefixGuardedEndpointRoofChoices
import CubicalSignatureNativePrefixGuardedEndpointRoofRectification
import CubicalSignatureAdaptiveRoofRowImage

namespace NatCubical.Glue.Sections.SignatureNativePrefixGuardedRoofComma

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixGuardedEndpoints
  (Rule Model Arrow EarlierRoof GuardedRoof forgetRoof forgetRefinement roofFunctor jointMap jointRequest
    pulledValue chosenStrictRoof chosenStrictRoof_earlier LeftCap RightWitness rectifyRoof rectifyRoof_earlier)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open RoofNerves
open OperationalHypercovers (Cocycle)
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {D : Shape old.paths} {entry : Endpoint D} {motion : Motions entry}
  {rule : Rule entry motion} (source target : Model rule)

abbrev guardedMark {X Y : Model rule} (move : Arrow X Y) := old.Marked move.old
abbrev Before := Cocycle.category (D := old.models) old.Marked source.old target.old
abbrev After := Cocycle.category (D := SignatureNativePrefixGuardedEndpoints.category rule) guardedMark source target
abbrev compare := roofFunctor source target

theorem compare_faithful {first next : GuardedRoof source target} {one two : (After source target).Hom first next}
    (same : (compare source target).map one = (compare source target).map two) :
    one = two := by
  apply Cocycle.Refinement.ext (D := SignatureNativePrefixGuardedEndpoints.category rule) guardedMark
  apply Arrow.ext
  exact congrArg Cocycle.Refinement.value same

variable (roof : EarlierRoof source target)

/-- A comparison factor is a strict guarded roof together with its actual
    earlier refinement to the specified receiving roof. -/
structure Factor where
  guarded : GuardedRoof source target
  leg : (Before source target).Hom (forgetRoof source target guarded) roof

def factors : SortCategory where
  Obj := Factor source target roof
  Hom first next := {move : (After source target).Hom first.guarded next.guarded //
    (Before source target).thenDo ((compare source target).map move) next.leg = first.leg}
  id factor := ⟨(After source target).id factor.guarded,
    (congrArg (fun arrow => (Before source target).thenDo arrow factor.leg)
      ((compare source target).map_id factor.guarded)).trans ((Before source target).id_then factor.leg)⟩
  thenDo {_ _ last} first next :=
    ⟨(After source target).thenDo first.val next.val,
      (congrArg (fun arrow => (Before source target).thenDo arrow last.leg)
        ((compare source target).map_comp first.val next.val)).trans
        (((Before source target).assoc ((compare source target).map first.val)
          ((compare source target).map next.val) last.leg).trans
          ((congrArg ((Before source target).thenDo ((compare source target).map first.val)) next.property).trans
            first.property))⟩
  id_then arrow := Subtype.ext ((After source target).id_then arrow.val)
  then_id arrow := Subtype.ext ((After source target).then_id arrow.val)
  assoc first next last := Subtype.ext ((After source target).assoc first.val next.val last.val)

theorem factor_ext {first next : Factor source target roof}
    {one two : (factors source target roof).Hom first next}
    (same : one.val.value.old = two.val.value.old) : one = two := by
  apply Subtype.ext
  apply Cocycle.Refinement.ext (D := SignatureNativePrefixGuardedEndpoints.category rule) guardedMark
  exact Arrow.ext same

/-- A uniqueness test only on values requested by the real constructor
    input. Nothing is required of other fibres of the joint map. -/
abbrev ReachMonic :=
  ∀ {d : Nat} (point : (rule.input.space roof.apex).At d)
    {first next : (entry.family roof.apex).family.total.At d},
    (jointMap source target roof).apply first = (jointRequest source target roof).apply point →
    (jointMap source target roof).apply next = (jointRequest source target roof).apply point →
    first = next

/-- A Cartesian left output square detects the complete source member
    from its prescribed source index and its actual left output. -/
theorem reachMonic_of_left (chosen : (entry.change roof.left).Lift) : ReachMonic source target roof :=
  fun {_} _ {_ _} first next => chosen.ext
    (congrArg (fun pair => pair.val.1.val.2) (first.trans next.symm))
    (congrArg (fun pair => pair.val.1.val.1) (first.trans next.symm))

theorem reachMonic_of_right (chosen : (entry.change roof.right).Lift) : ReachMonic source target roof :=
  fun {_} _ {_ _} first next => chosen.ext
    (congrArg (fun pair => pair.val.2.val.2) (first.trans next.symm))
    (congrArg (fun pair => pair.val.2.val.1) (first.trans next.symm))

section Lift

variable {source target roof}
  (first next : GuardedRoof source target)
  (step : (Before source target).Hom (forgetRoof source target first) (forgetRoof source target next))

private theorem lift_index :
    ((first.apex.value).thenMap (entry.change step.value).value).thenMap
      (entry.family next.apex.old).family.projection =
      (rule.input.change step.value).thenMap (rule.result.map next.apex.old) := by
  apply Map.equal_of_apply_eq
  intro d point
  exact ((entry.change step.value).over (first.apex.value.apply point)).trans
    ((congrArg (D.change step.value).apply (congrArg (fun map => map.apply point) first.apex.over)).trans
      (congrArg (fun map => map.apply point) (rule.result.natural step.value)))

private theorem lift_leg (someTarget : Model rule) (firstLeg : Arrow first.apex someTarget)
    (nextLeg : Arrow next.apex someTarget) (commutes : old.models.thenDo step.value nextLeg.old = firstLeg.old) :
    ((first.apex.value).thenMap (entry.change step.value).value).thenMap (entry.change nextLeg.old).value =
      ((rule.input.change step.value).thenMap (rule.input.change nextLeg.old)).thenMap someTarget.value :=
  (congrArg first.apex.value.thenMap (entry.map_comp step.value nextLeg.old).symm).trans
    ((congrArg (fun arrow => first.apex.value.thenMap (entry.change arrow).value) commutes).trans
      (firstLeg.preserves.trans
        ((congrArg (fun arrow => (rule.input.change arrow).thenMap someTarget.value) commutes.symm).trans
          (congrArg (fun name => name.thenMap someTarget.value) (rule.input.change_comp step.value nextLeg.old)))))

/-- Two strict roof triangles give the exact desired target request. If
    that request determines its value, the earlier refinement is strict. -/
def liftRefinement (monic : ReachMonic source target (forgetRoof source target next)) :
    (After source target).Hom first next where
  value := ⟨step.value, by
    apply Map.equal_of_apply_eq
    intro d point
    let after := (rule.input.change step.value).apply point
    have index := congrArg (fun map => map.apply point) (lift_index first next step)
    have otherIndex := congrArg (fun map => map.apply after) next.apex.over
    have atLeft := congrArg (fun map => map.apply point) (lift_leg first next step source first.left next.left step.left)
    have atRight := congrArg (fun map => map.apply point) (lift_leg first next step target first.right next.right step.right)
    have nextLeft := congrArg (fun map => map.apply after) next.left.preserves
    have nextRight := congrArg (fun map => map.apply after) next.right.preserves
    exact monic after
      (Subtype.ext (Prod.ext (Subtype.ext (Prod.ext atLeft index)) (Subtype.ext (Prod.ext atRight index))))
      (Subtype.ext (Prod.ext (Subtype.ext (Prod.ext nextLeft otherIndex)) (Subtype.ext (Prod.ext nextRight otherIndex))))⟩
  left := Arrow.ext step.left
  right := Arrow.ext step.right

theorem liftRefinement_reads (monic : ReachMonic source target (forgetRoof source target next)) :
    (compare source target).map (liftRefinement first next step monic) = step :=
  Cocycle.Refinement.ext old.Marked rfl

end Lift

section Terminal

variable {source target} (center : GuardedRoof source target)
  (monic : ReachMonic source target (forgetRoof source target center))

private abbrev overCenter := forgetRoof source target center

def terminalFactor : Factor source target (overCenter center) :=
  ⟨center, (Before source target).id (overCenter center)⟩

def terminate (factor : Factor source target (overCenter center)) :
    (factors source target (overCenter center)).Hom factor (terminalFactor center) :=
  ⟨liftRefinement factor.guarded center factor.leg monic,
    (congrArg (fun map => (Before source target).thenDo map ((Before source target).id (overCenter center)))
      (liftRefinement_reads factor.guarded center factor.leg monic)).trans ((Before source target).then_id factor.leg)⟩

theorem terminal_unique {factor : Factor source target (overCenter center)}
    (other : (factors source target (overCenter center)).Hom factor (terminalFactor center)) :
    other = terminate center monic factor := by
  apply Subtype.ext
  apply compare_faithful source target
  exact (((Before source target).then_id ((compare source target).map other.val)).symm.trans other.property).trans
    (liftRefinement_reads factor.guarded center factor.leg monic).symm

def terminalConstant : Functor (factors source target (overCenter center)) (factors source target (overCenter center)) where
  obj _ := terminalFactor center
  map _ := (factors source target (overCenter center)).id (terminalFactor center)
  map_id _ := rfl
  map_comp _ _ := ((factors source target (overCenter center)).id_then _).symm

/-- The comparison comma nerve genuinely contracts in every degree over
    the specified earlier roof. The map is the terminal strict factor. -/
def contractFactors : Nerve.SimplicialHomotopy (Nerve.identity (factors source target (overCenter center)))
    (terminalConstant center) :=
  Nerve.transformationHomotopy {
    component := terminate center monic
    natural _ := (terminal_unique center monic _).trans (terminal_unique center monic _).symm }

end Terminal

variable (monic : ReachMonic source target roof)

/-- A strict lift with the specified projection supplies an actual comma
    contraction under demanded-fibre uniqueness. -/
def contractFromLift (lifted : GuardedRoof source target) (same : forgetRoof source target lifted = roof) :
    Σ constant : Functor (factors source target roof) (factors source target roof),
      Nerve.SimplicialHomotopy (Nerve.identity (factors source target roof)) constant := by
  cases same
  exact ⟨terminalConstant lifted, contractFactors lifted monic⟩

/-- A joint relative uniform operation constructs the terminal lift
    rather than assuming a comparison equivalence. -/
def contractFromUniform (uniform : UniformFillers (over := jointMap source target roof) Cofibrations.original) :
    Σ constant : Functor (factors source target roof) (factors source target roof),
      Nerve.SimplicialHomotopy (Nerve.identity (factors source target roof)) constant :=
  contractFromLift source target roof monic (chosenStrictRoof source target roof uniform)
    (chosenStrictRoof_earlier source target roof uniform)

/-- There is also a terminal lift when the checked relative Kan
    rectification supplies a strict roof from a full right witness. -/
def contractFromWitness (cap : LeftCap roof) (witness : RightWitness roof cap)
    (kan : Kan Cofibrations.original (jointMap source target roof)) :
    Σ constant : Functor (factors source target roof) (factors source target roof),
      Nerve.SimplicialHomotopy (Nerve.identity (factors source target roof)) constant :=
  contractFromLift source target roof monic (rectifyRoof roof cap witness kan)
    (rectifyRoof_earlier roof cap witness kan)

end
end NatCubical.Glue.Sections.SignatureNativePrefixGuardedRoofComma

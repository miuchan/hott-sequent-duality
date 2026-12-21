import CubicalSignatureDegreeProbeFibrations
import CubicalSignatureNativePrefixLoopAttachmentObstruction

namespace NatCubical.Glue.Sections.SignatureNativePrefixLoopStrictObstruction

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixLoopAttachment (projection Loop)
open SignatureNativePrefixLoopAttachmentObstruction (not_kan_over)
open SignatureDegreeProbeFibrations (Bijective labels precompose reflectedKan smallKan displayIso)

universe u

noncomputable section

variable {Base X : Context.{u}} (over : Map X Base) (fibrant : Kan Cofibrations.original over)
  (loop : Loop over)

private def named (degree : Nat) :=
  SignatureDegreeProbeFibrations.projection Base degree

abbrev RawMap (target : Map (labels Base degree) Base) :=
  FamilyMap (projection Base) target (Map.identityMap Base)

abbrev ModelMap (target : Map (labels Base degree) Base) :=
  FamilyMap over target (Map.identityMap Base)

/-- Universal strict maps preserving the entire attached loop are
    required to be unique even just into the Boolean probe fibrations. -/
def InitialOnProbes : Prop :=
  ∀ (degree : Nat) (requested : RawMap (named degree)),
    ∃ extended : ModelMap over (named degree),
      loop.name.value.thenMap extended.value = requested.value ∧
      ∀ other : ModelMap over (named degree),
        loop.name.value.thenMap other.value = requested.value → other = extended

private def fromMap {S T : Context.{u}} {s : Map S Base} {t : Map T Base}
    (move : FamilyMap s t (Map.identityMap Base)) : {f : Map S T // f.thenMap t = s} :=
  ⟨move.value, Map.equal_of_apply_eq move.over⟩

private def toMap {S T : Context.{u}} {s : Map S Base} {t : Map T Base}
    (move : {f : Map S T // f.thenMap t = s}) : FamilyMap s t (Map.identityMap Base) :=
  ⟨move.val, fun point => congrArg (fun name => name.apply point) move.property⟩

private theorem probe_bijection (initial : InitialOnProbes over loop) (degree : Nat) :
    Bijective (precompose loop.name.value (fromMap loop.name).property degree) where
  injective {first next} same := by
    let requested := toMap (precompose loop.name.value (fromMap loop.name).property degree first)
    obtain ⟨expected, _, unique⟩ := initial degree requested
    have left := unique (toMap first) rfl
    have right := unique (toMap next) (congrArg Subtype.val same).symm
    exact Subtype.ext (congrArg FamilyMap.value (left.trans right.symm))
  surjective request := by
    obtain ⟨extended, equal, _⟩ := initial degree (toMap request)
    exact ⟨fromMap extended, Subtype.ext equal⟩

include fibrant in
/-- The raw circle has a missing original open box, so it cannot have
    a strictly universal fibrant replacement with ordinary cubical maps.
    The claimed universal property already fails on concrete fibrant probes. -/
theorem no_strict_initial {d : Nat} (parameter : Base.At d) (initial : InitialOnProbes over loop) : False :=
  not_kan_over parameter ⟨reflectedKan loop.name.value (fromMap loop.name).property (probe_bijection over loop initial) fibrant⟩

def InitialOnSmallDisplays : Prop :=
  ∀ (F : Fibrant.{u+1,u} Base) (requested : FamilyMap (projection Base) F.family.projection (Map.identityMap Base)),
    ∃ extended : FamilyMap over F.family.projection (Map.identityMap Base),
      loop.name.value.thenMap extended.value = requested.value ∧
      ∀ other : FamilyMap over F.family.projection (Map.identityMap Base),
        loop.name.value.thenMap other.value = requested.value → other = extended

private theorem accepts_probes (initial : InitialOnSmallDisplays over loop) : InitialOnProbes over loop := by
  intro rank requested
  let test := displayIso Base rank
  let pulled : FamilyMap (projection Base) (smallKan Base rank).family.projection (Map.identityMap Base) :=
    ⟨requested.value.thenMap test.backward, requested.over⟩
  obtain ⟨lifted, exactLift, unique⟩ := initial (smallKan Base rank) pulled
  let result : ModelMap over (named rank) := ⟨lifted.value.thenMap test.forward, lifted.over⟩
  refine ⟨result, Map.equal_of_apply_eq fun point => ?_, ?_⟩
  · exact (congrArg (fun map => test.forward.apply (map.apply point)) exactLift).trans
      (test.forward_backward (requested.value.apply point))
  · intro other same
    let pulledOther : FamilyMap over (smallKan Base rank).family.projection (Map.identityMap Base) :=
      ⟨other.value.thenMap test.backward, other.over⟩
    have exactOther : loop.name.value.thenMap pulledOther.value = pulled.value :=
      congrArg (fun map => map.thenMap test.backward) same
    have recovered := unique pulledOther exactOther
    apply FamilyMap.equal_of_value_eq
    intro d point
    exact (test.forward_backward (other.value.apply point)).symm.trans
      (congrArg (fun map => test.forward.apply (map.value.apply point)) recovered)

include fibrant in
/-- Restricting the targets to small displayed Kan families still rules
    out a strict initial loop model with ordinary maps over the base. -/
theorem no_small_strict_initial {d : Nat} (parameter : Base.At d)
    (initial : InitialOnSmallDisplays over loop) : False :=
  no_strict_initial over fibrant loop parameter (accepts_probes over loop initial)

end
end NatCubical.Glue.Sections.SignatureNativePrefixLoopStrictObstruction

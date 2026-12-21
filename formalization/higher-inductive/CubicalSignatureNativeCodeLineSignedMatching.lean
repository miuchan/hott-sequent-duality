import CubicalSignatureNativeCodeLineMatchingReindex

namespace NatCubical.Glue.Sections.SignatureNativeCodeLineSignedMatching

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeCodeLinePullbacks (Cylinder endpointMap)
open SignatureNativeCodeLineGeometry (cylinderMap)
open SignatureNativePrefixCodeLineSignedTables (domain parameter value table name name_coordinate)
open SignatureNativeClockEndpoints (endPosition_restrict)
open RelativeMapHomotopy (endPosition)
open SignatureNativeCodeLineTableMatching (matching tableArrow table_coordinate tableUniformMatching)
open SignatureNativeCodeLineMatchingReindex (reindexArrow)
open SmallDisplayedProducts (encodeMap decodeMap decodeMap_encodeMap)
open DependentProduct (Section)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (UniformFillers)

universe u

noncomputable section

variable {A B : Context.{u}} (base : Map A B) (side : Bool)

private theorem slot_ext {d : Nat} {one next : (domain A side).total.At d} (same : one.1 = next.1) : one = next := by
  rcases one with ⟨one, ⟨first⟩⟩
  rcases next with ⟨next, ⟨last⟩⟩
  cases same
  rfl

def slots : FamilyMap (domain A side).projection (domain B side).projection (cylinderMap base) where
  value := ⟨fun point => ⟨(cylinderMap base).apply point.1, point.2⟩,
    fun point sub => slot_ext side ((cylinderMap base).natural point.1 sub)⟩
  over _ := rfl

/-- The clock is unchanged, so each target slot pulls back uniquely to
    the same signed coordinate above the requested source parameter. -/
def slotsLift : (slots base side).Lift where
  lift point slot over := ⟨point, ⟨(congrArg Prod.snd over).symm.trans slot.2.down⟩⟩
  lift_parameter _ _ _ := rfl
  lift_value _ _ over := slot_ext side over.symm
  ext first _ := slot_ext side first

variable {F : Fibrant.{u+1,u} A} {G : Fibrant.{u+1,u} B}
  (f : FamilyMap F.family.projection G.family.projection base)

private abbrev valueMove := reindexArrow f (parameter A side) (parameter B side) (slots base side).value rfl

/-- The map of signed tables induced by a genuine endpoint arrow. -/
def arrow : FamilyMap (table A side F).projection (table B side G).projection (cylinderMap base) :=
  tableArrow (slots base side) (slotsLift base side) (valueMove base side f)

def uniform (fill : UniformFillers (over := matching f) Cofibrations.original) :
    UniformFillers (over := matching (arrow base side f)) Cofibrations.original :=
  tableUniformMatching (slots base side) (slotsLift base side) (valueMove base side f)
    (SignatureNativeCodeLineMatchingReindex.uniform f (parameter A side) (parameter B side) (slots base side).value rfl fill)

private abbrev encodeSource := encodeMap (domain A side) (value A side F).family
private abbrev encodeTarget := encodeMap (domain B side) (value B side G).family
private abbrev decodeTarget := decodeMap (domain B side) (value B side G).family
private abbrev readTarget := G.family.reindexFamilyMap (parameter B side)
private abbrev liftTarget := G.family.reindexLift (parameter B side)
private abbrev readSource := F.family.reindexFamilyMap (parameter A side)

/-- The relative table map respects the original naming on the given
    sign, including every generalized coordinate of the named end. -/
theorem name_natural : (name A side F).thenMap (arrow base side f).value =
    f.value.thenMap (name B side G) := by
  apply Map.equal_of_apply_eq
  intro d point
  let left := (arrow base side f).value.apply ((name A side F).apply point)
  let right := (name B side G).apply (f.value.apply point)
  have bases : left.1 = right.1 := congrArg (fun p => (endpointMap B side).apply p) (f.over point).symm
  have same : (encodeTarget (G := G) side).apply left = (encodeTarget (G := G) side).apply right := by
    refine Sigma.ext bases (Section.dependent_ext bases ?_)
    intro e sub slot before after
    let slotSource := (SignatureNativePrefixCodeLineSignedTables.endpointSlot A side).apply (A.restrict point.1 sub)
    have fitsSource : slotSource.1 = (Cylinder A).restrict ((endpointMap A side).apply point.1) sub :=
      ((endpointMap A side).natural point.1 sub).symm
    have slotEq : (slots base side).value.apply slotSource = slot := by
      apply slot_ext side
      exact ((congrArg (cylinderMap base).apply fitsSource).trans
        ((cylinderMap base).natural ((endpointMap A side).apply point.1) sub).symm).trans before.symm
    let earlier := ((encodeSource (F := F) side).apply ((name A side F).apply point)).2
    let later := ((encodeTarget (G := G) side).apply left).2
    have compared := table_coordinate (slots base side) (slotsLift base side) (valueMove base side f)
      ((name A side F).apply point) sub slotSource fitsSource (congrArg Sigma.fst slotEq |>.trans before)
    have onLeft := (later.apply_arg_eq sub slotEq (congrArg Sigma.fst slotEq |>.trans before) before).symm.trans compared
    apply (liftTarget (G := G) side).ext
    · exact (later.atArgument sub slot before).trans (((encodeTarget (G := G) side).apply right).2.atArgument sub slot after).symm
    · refine (congrArg (readTarget (G := G) side).value.apply onLeft).trans ?_
      refine (SignatureNativeCodeLineMatchingReindex.reads f (parameter A side) (parameter B side)
        (slots base side).value rfl (earlier.apply sub slotSource fitsSource)).trans ?_
      exact (congrArg f.value.apply (name_coordinate A side F point sub slotSource fitsSource)).trans
        ((f.value.natural point sub).symm.trans (name_coordinate B side G (f.value.apply point) sub slot after).symm)
  exact (decodeMap_encodeMap _ _ left).symm.trans
    ((congrArg (decodeTarget (G := G) side).apply same).trans (decodeMap_encodeMap _ _ right))

end
end NatCubical.Glue.Sections.SignatureNativeCodeLineSignedMatching

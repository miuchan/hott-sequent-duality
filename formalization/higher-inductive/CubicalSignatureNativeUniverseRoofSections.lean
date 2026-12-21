import CubicalSignatureNativeUniverseRoofNerveComparison
import CubicalSignatureNativeUniverseMappingPostcompose

namespace NatCubical.Glue.Sections.SignatureNativeUniverseEnrichedRoofs

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model Arrow classify_decodes)
open SignatureNativeUniverseMappingPostcompose (sectionBase)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (UniformFillers ContractedFibres)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths (paths endpoint)

universe u

noncomputable section

variable {B : Context.{u}} {U A : Model B} (p : Arrow U A)

def postcompose (D : Model B) : Map (Cube.presheaf D U) (Cube.presheaf D A) where
  apply cube := cube.thenMap (Cube.constant p)
  natural _ _ := rfl

private def liftUniform {d u a : Map B russellUniverse.{u}} {D : Model B}
    (domain : (Russell.decodeFibrant d) = D) (source : (Russell.decodeFibrant u) = U) (target : (Russell.decodeFibrant a) = A)
    (uniform : UniformFillers (over := p.value) Cofibrations.original) :
    UniformFillers (over := postcompose p D) Cofibrations.original := by
  cases domain
  cases source
  cases target
  exact SignatureNativeUniverseMappingPostcompose.postcomposeUniform
    (upper := u) (lower := a) (domain := ⟨B,d⟩) (Map.identityMap B) p uniform

/-- Uniform lifting for postcomposition, on the actual chosen-model mapping presheaves. -/
def postcomposeUniform (D : Model B) (uniform : UniformFillers (over := p.value) Cofibrations.original) :
    UniformFillers (over := postcompose p D) Cofibrations.original :=
  liftUniform p (Russell.decodeFibrant_classify D) (Russell.decodeFibrant_classify U) (Russell.decodeFibrant_classify A) uniform

private def identityName (A : Model B) : Map sectionBase (Cube.presheaf A A) :=
  ⟨fun _ => Cube.identity A _, fun _ _ => rfl⟩

def sections : Presheaf.{u+1} := (postcompose p A).pullback (identityName A)

def sectionProjection : Map (sections p) sectionBase := (postcompose p A).pullbackProjection (identityName A)

abbrev sectionCube {rank : Nat} (value : (sections p).At rank) : Cube A U rank := value.val.2

theorem sectionCube_splits {rank : Nat} (value : (sections p).At rank) :
    (sectionCube p value).thenMap (Cube.constant p) = Cube.identity A rank :=
  value.property

def sectionsUniform (uniform : UniformFillers (over := p.value) Cofibrations.original) :
    UniformFillers (over := sectionProjection p) Cofibrations.original :=
  (postcomposeUniform p A uniform).pullback (identityName A)

def sectionsContracted (uniform : UniformFillers (over := p.value) Cofibrations.original) :
    ContractedFibres (sectionProjection p) :=
  (sectionsUniform p uniform).contractedFibres

section Simplices

variable {source target : Model B} {m rank : Nat}

private abbrev zeroVertex (m : Nat) : Fin (m+1) := ⟨0, Nat.zero_lt_succ m⟩

/-- The uniform lifts of the original first leg choose a whole sectioned lift of each
    actual roof simplex. Its underlying unsectioned simplex is unchanged. -/
def attach (simplex : (rankedNerve source target m).At rank) : SectionFibre simplex :=
  let first := simplex.obj (zeroVertex m)
  let contract := sectionsContracted first.left (Classical.choice first.cover)
  let point := contract.centre.apply (d := rank) PUnit.unit
  chooseSimplex simplex ⟨sectionCube first.left point, sectionCube_splits first.left point⟩

def attachNerve (source target : Model B) (m : Nat) : Map (rankedNerve source target m) (sectionedNerve source target m) where
  apply simplex := (attach simplex).val
  natural {rank degree} simplex sub := by
    let first := simplex.obj (zeroVertex m)
    let contract := sectionsContracted first.left (Classical.choice first.cover)
    let selected := contract.centre.apply (d := rank) PUnit.unit
    let selected' := contract.centre.apply (d := degree) PUnit.unit
    let restricted := (rankedNerve source target m).restrict simplex sub
    have chosen : (sectionCube first.left selected).restrict sub = sectionCube first.left selected' :=
      congrArg (sectionCube first.left) (contract.centre.natural PUnit.unit sub)
    let leftData : FirstSection restricted :=
      ⟨(sectionCube first.left selected).restrict sub,
        (Cube.thenMap_restrict _ _ sub).symm.trans (congrArg (fun cube => Cube.restrict cube sub) (sectionCube_splits first.left selected))⟩
    let rightData : FirstSection restricted := ⟨sectionCube first.left selected', sectionCube_splits first.left selected'⟩
    exact (SectionedRoof.selectSimplex_restrict simplex (sectionCube first.left selected) (sectionCube_splits first.left selected) sub).trans
      (congrArg (fun value => (chooseSimplex restricted value).val)
        (show leftData = rightData from Subtype.ext chosen))

theorem attachNerve_forget (source target : Model B) (m : Nat) :
    (attachNerve source target m).thenMap (forgetNerve source target m) = Map.identityMap _ :=
  Map.equal_of_apply_eq fun simplex => (attach simplex).property

private theorem choose_congr {first next : (rankedNerve source target m).At rank}
    (same : first = next) {a : FirstSection first} {b : FirstSection next} (values : HEq a.val b.val) :
    (chooseSimplex first a).val = (chooseSimplex next b).val := by
  cases same
  exact congrArg (fun sectionValue => (chooseSimplex first sectionValue).val) (Subtype.ext (eq_of_heq values))

private def restrictChoice (simplex : (rankedNerve source target m).At rank) (chosen : FirstSection simplex)
    {degree : Nat} (sub : CubeSub rank degree) :
    FirstSection ((rankedNerve source target m).restrict simplex sub) :=
  ⟨chosen.val.restrict sub, (Cube.thenMap_restrict _ _ sub).symm.trans
    (congrArg (fun cube => Cube.restrict cube sub) chosen.property)⟩

variable (value : (sectionedNerve source target m).At rank)

private abbrev underlying := (forgetNerve source target m).apply value
private abbrev originalLeg := ((underlying value).obj (zeroVertex m)).left

private def dataSection : (sections (originalLeg value)).At rank :=
  ⟨(PUnit.unit, (value.obj (zeroVertex m)).selected), (value.obj (zeroVertex m)).splits⟩

private def contract := sectionsContracted (originalLeg value) (Classical.choice ((underlying value).obj (zeroVertex m)).cover)

private def moveSection : (sections (originalLeg value)).At (rank+1) :=
  (contract value).line (dataSection value)

private def widen := (rankedNerve source target m).restrict (underlying value) CubeSub.weaken

private def contractedChoice : FirstSection (widen value) :=
  ⟨sectionCube (originalLeg value) (moveSection value), sectionCube_splits (originalLeg value) (moveSection value)⟩

private def contractCube : (sectionedNerve source target m).At (rank+1) :=
  (chooseSimplex (widen value) (contractedChoice value)).val

private theorem contract_face (side : Bool) (desired : FirstSection (underlying value))
    (same : sectionCube (originalLeg value) ((sections (originalLeg value)).restrict (moveSection value)
      (CubeSub.close side : CubeSub (rank+1) rank)) = desired.val) :
    (sectionedNerve source target m).restrict (contractCube value) (CubeSub.close side) =
      (chooseSimplex (underlying value) desired).val := by
  refine (SectionedRoof.selectSimplex_restrict (widen value) (sectionCube (originalLeg value) (moveSection value))
    (sectionCube_splits (originalLeg value) (moveSection value)) (CubeSub.close side)).trans ?_
  exact choose_congr (a := restrictChoice (widen value) (contractedChoice value) (CubeSub.close side))
    (b := desired) (restrict_weaken_close (rankedNerve source target m) (underlying value) side) (heq_of_eq same)

/-- At each simplicial degree, forgetting the parametrized sections is a cubical homotopy
    equivalence, with the other composite contracted by the actual first denominator. -/
def forgetHomotopy (source target : Model B) (m : Nat) :
    Map (sectionedNerve source target m) (paths (sectionedNerve source target m)) where
  apply value := contractCube value
  natural value sub := by
    refine (SectionedRoof.selectSimplex_restrict (widen value) (sectionCube (originalLeg value) (moveSection value))
      (sectionCube_splits (originalLeg value) (moveSection value)) sub.lift).trans ?_
    have bases := restrict_weaken_lift (rankedNerve source target m) (underlying value) sub
    have chosen := congrArg (sectionCube (originalLeg value)) ((contract value).natural (dataSection value) sub)
    exact choose_congr (a := restrictChoice (widen value) (contractedChoice value) sub.lift)
      (b := contractedChoice ((sectionedNerve source target m).restrict value sub)) bases (heq_of_eq chosen)

theorem forgetHomotopy_lower :
    (endpoint _ false).apply ((forgetHomotopy source target m).apply value) =
      (attachNerve source target m).apply (underlying value) := by
  exact contract_face value false
    ⟨sectionCube (originalLeg value) ((contract value).centre.apply PUnit.unit),
      sectionCube_splits (originalLeg value) ((contract value).centre.apply PUnit.unit)⟩
    (congrArg (sectionCube (originalLeg value)) ((contract value).lower (dataSection value)))

theorem forgetHomotopy_upper :
    (endpoint _ true).apply ((forgetHomotopy source target m).apply value) = value := by
  let lift : SectionFibre (underlying value) := ⟨value, rfl⟩
  exact (contract_face value true (firstSection (underlying value) lift)
    (congrArg (sectionCube (originalLeg value)) ((contract value).upper (dataSection value)))).trans
      (congrArg Subtype.val (chooseSimplex_firstSection (underlying value) lift))

end Simplices

end
end NatCubical.Glue.Sections.SignatureNativeUniverseEnrichedRoofs

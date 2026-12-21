import CubicalCCHMGlue
import CubicalSignatureNativeRelativeKanSmallness

namespace NatCubical.Glue.Sections.SignatureNativeFibrewiseSmallGlue

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeRelativeKanSmallness (SmallAt)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

variable {A : Context.{u}} {face : Face A} (raw : Data.{u+1,u+1} A face)

/-- Small names are only required in each displayed fibre, with no
    smallness requirement on the original base or total presheaf. -/
abbrev SmallFibres := ∀ {d : Nat} (parameter : A.At d), SmallAt.{u,u+1} (raw.Value parameter)

variable (small : SmallFibres raw)

private def names {d : Nat} (parameter : A.At d) := Classical.choice (small parameter)

private theorem encode_heq {d : Nat} {first next : A.At d} (base : first = next)
    {x : raw.Value first} {y : raw.Value next} (value : HEq x y) :
    HEq ((names raw small first).encode x) ((names raw small next).encode y) := by
  cases base
  cases value
  rfl

def displayed : Displayed.{u+1,u} A where
  fibre parameter := (names raw small parameter).Carrier
  restrict {d e parameter} value sub :=
    (names raw small (A.restrict parameter sub)).encode (((names raw small parameter).decode value).restrict sub)
  identity {d parameter} value :=
    (encode_heq raw small (A.identity parameter) ((names raw small parameter).decode value).restrict_identity).trans
      (heq_of_eq ((names raw small parameter).encode_decode value))
  compose {d e f parameter} value sub next := by
    change HEq ((names raw small (A.restrict (A.restrict parameter sub) next)).encode
      (((names raw small (A.restrict parameter sub)).decode
        ((names raw small (A.restrict parameter sub)).encode (((names raw small parameter).decode value).restrict sub))).restrict next))
      ((names raw small (A.restrict parameter (sub.thenDo next))).encode (((names raw small parameter).decode value).restrict (sub.thenDo next)))
    rw [(names raw small (A.restrict parameter sub)).decode_encode]
    exact encode_heq raw small (A.compose parameter sub next) (((names raw small parameter).decode value).restrict_compose sub next)
  congruent {d e parameter} value _ _ same :=
    encode_heq raw small (A.congruent parameter same) (((names raw small parameter).decode value).restrict_congruent same)

def decode : FamilyMap (displayed raw small).projection raw.contextMap (Map.identityMap A) where
  value := ⟨fun point => ⟨point.1, (names raw small point.1).decode point.2⟩,
    fun point sub => Sigma.ext rfl
      (heq_of_eq ((names raw small (A.restrict point.1 sub)).decode_encode
        (((names raw small point.1).decode point.2).restrict sub)).symm)⟩
  over _ := rfl

def encode : FamilyMap raw.contextMap (displayed raw small).projection (Map.identityMap A) where
  value := ⟨fun point => ⟨point.1, (names raw small point.1).encode point.2⟩, fun point sub => by
    refine Sigma.ext rfl (heq_of_eq ?_)
    change (names raw small (A.restrict point.1 sub)).encode
      (((names raw small point.1).decode ((names raw small point.1).encode point.2)).restrict sub) =
        (names raw small (A.restrict point.1 sub)).encode (point.2.restrict sub)
    rw [(names raw small point.1).decode_encode]⟩
  over _ := rfl

theorem decode_encode {d : Nat} (point : raw.glued.At d) :
    (decode raw small).value.apply ((encode raw small).value.apply point) = point :=
  Sigma.ext rfl (heq_of_eq ((names raw small point.1).decode_encode point.2))

theorem encode_decode {d : Nat} (point : (displayed raw small).total.At d) :
    (encode raw small).value.apply ((decode raw small).value.apply point) = point :=
  Sigma.ext rfl (heq_of_eq ((names raw small point.1).encode_decode point.2))

def smallIso : Iso (displayed raw small).total raw.glued where
  forward := (decode raw small).value
  backward := (encode raw small).value
  backward_forward := fun point => encode_decode raw small point
  forward_backward := fun point => decode_encode raw small point

def decodeLift : (decode raw small).Lift where
  lift _ point _ := (encode raw small).value.apply point
  lift_parameter _ _ same := same
  lift_value _ point _ := decode_encode raw small point
  ext _ same := (encode_decode raw small _).symm.trans
    ((congrArg (encode raw small).value.apply same).trans (encode_decode raw small _))

/-- Transport the raw CCHM Glue composition through its fibrewise exact
    small chart over the unchanged original context. -/
def fibrantGlue (baseKan : Kan Cofibrations.original raw.baseOver) (partKan : Kan Cofibrations.original raw.partFaceOver)
    (test : face.Test) (presented : ∀ {d} (parameter : A.At d),
      ∃ formula : BoundSides.Dimension d, Extent.atParameter face parameter = Extent.formula formula)
    (extension : Data.FibreExtension (data := raw) (cof := Cofibrations.original)) : Fibrant.{u+1,u} A :=
  ⟨displayed raw small, (decodeLift raw small).liftKan (raw.cchmGlueKan baseKan partKan test presented extension)⟩

end
end NatCubical.Glue.Sections.SignatureNativeFibrewiseSmallGlue

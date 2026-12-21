import CubicalSignatureNativeSmallAttachmentRankedSections

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentRoofSectionContraction

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Attachment Model Marked)
open SignatureNativeSmallAttachmentCompletion (candidate)
open SignatureNativeSmallAttachmentSectionChoices (sections contracted)
open SignatureNativeSmallAttachmentRankedRoofs (substitution)
open SignatureNativeSmallAttachmentSectionedRoofNerve (rankedNerve sectionedNerve forgetNerve)
open SignatureNativeSmallAttachmentRankedSections (toRanked fromRanked toRanked_fromRanked toRanked_restrict fromRanked_restrict)
open SignatureRankedSectionedRoofNerve (startingVertex selectSimplex selectSimplex_exact selectSimplex_restrict
  ForgetFibre chooseSimplex firstSection firstSection_choose chooseSimplex_firstSection restrictFibre)
open SignatureNativeRelativeKanSmallness (Small)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedDerivedInitiality (Initial)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators (ContractedFibres)

universe u

noncomputable section
set_option maxHeartbeats 2200000

variable {B : Context.{u}} {P : Prefix B} {arity : Shape P.paths} {attached : Attachment arity}
  (base : ∀ i : P.models.Obj, Small.{u} (arity.space i))
  {start : P.models.Obj} (small : Small.{u} (attached.total start))
  (initial : Initial (D := P.models) start) (target : Model attached) (m : Nat)

private abbrev source := candidate (attached := attached) (X := start) base small
private abbrev plain := rankedNerve attached (source base small) target m
private abbrev withSections := sectionedNerve attached (source base small) target m
abbrev forget := forgetNerve attached (source base small) target m

variable {target m} {rank : Nat}

private abbrev firstRoof (chain : (plain base small target m).At rank) :=
  chain.obj (startingVertex m)

private abbrev oldSection (chain : (plain base small target m).At rank) :=
  initial.arrow (firstRoof base small chain).apex.old

private theorem oldSplit (chain : (plain base small target m).At rank) :
    P.models.thenDo (oldSection base small initial chain) (firstRoof base small chain).left.old = P.models.id start :=
  (initial.unique _ _).trans (initial.unique _ (P.models.id start)).symm

private abbrev choices (chain : (plain base small target m).At rank) :=
  sections base small (firstRoof base small chain).left (oldSection base small initial chain) (oldSplit base small initial chain)

private abbrev relative (chain : (plain base small target m).At rank) :=
  contracted base small (firstRoof base small chain).left (oldSection base small initial chain)
    (oldSplit base small initial chain) (firstRoof base small chain).cover

private def liftWith (chain : (plain base small target m).At rank)
    (choice : (choices base small initial chain).At rank) : (withSections base small target m).At rank :=
  selectSimplex chain (toRanked base small (firstRoof base small chain) (oldSection base small initial chain)
    (oldSplit base small initial chain) choice)

private theorem liftChange {first next : (plain base small target m).At rank}
    (same : first = next) {a : (choices base small initial first).At rank}
    {b : (choices base small initial next).At rank} (keeps : HEq a b) :
    liftWith base small initial first a = liftWith base small initial next b := by
  cases same
  exact congrArg (liftWith base small initial first) (eq_of_heq keeps)

private theorem lift_restrict {degree : Nat} (chain : (plain base small target m).At rank)
    (value : (choices base small initial chain).At rank) (sub : CubeSub rank degree) :
    (withSections base small target m).restrict (liftWith base small initial chain value) sub =
      liftWith base small initial ((plain base small target m).restrict chain sub)
        ((choices base small initial chain).restrict value sub) :=
  (selectSimplex_restrict (substitution attached sub) chain _).trans
    (congrArg (selectSimplex ((plain base small target m).restrict chain sub))
      (toRanked_restrict base small (firstRoof base small chain) (oldSection base small initial chain)
        (oldSplit base small initial chain) sub value))

/-- A lift of the original chain consists of exactly one actual
relative section cube at its first marked leg. -/
abbrev FirstChoice (chain : (plain base small target m).At rank) := (choices base small initial chain).At rank

def choose (chain : (plain base small target m).At rank) (value : FirstChoice base small initial chain) : ForgetFibre chain :=
  chooseSimplex chain (toRanked base small (firstRoof base small chain) (oldSection base small initial chain)
    (oldSplit base small initial chain) value)

def readChoice (chain : (plain base small target m).At rank) (value : ForgetFibre chain) : FirstChoice base small initial chain :=
  fromRanked base small (firstRoof base small chain) (oldSection base small initial chain)
    (oldSplit base small initial chain) (firstSection chain value) (initial.unique _ _)

theorem choose_readChoice (chain : (plain base small target m).At rank) (value : ForgetFibre chain) :
    choose base small initial chain (readChoice base small initial chain value) = value :=
  (congrArg (chooseSimplex chain) (toRanked_fromRanked base small (firstRoof base small chain) (oldSection base small initial chain)
    (oldSplit base small initial chain) (firstSection chain value) (initial.unique _ _))).trans
    (chooseSimplex_firstSection chain value)

theorem readChoice_choose (chain : (plain base small target m).At rank) (value : FirstChoice base small initial chain) :
    readChoice base small initial chain (choose base small initial chain value) = value :=
  (congrArg (fun chosen => fromRanked base small (firstRoof base small chain) (oldSection base small initial chain)
      (oldSplit base small initial chain) chosen (initial.unique _ _))
    (firstSection_choose chain (toRanked base small (firstRoof base small chain) (oldSection base small initial chain)
      (oldSplit base small initial chain) value))).trans
    (SignatureNativeSmallAttachmentRankedSections.fromRanked_toRanked base small (firstRoof base small chain)
      (oldSection base small initial chain) (oldSplit base small initial chain) value)

theorem choose_restrict {degree : Nat} (chain : (plain base small target m).At rank)
    (value : FirstChoice base small initial chain) (sub : CubeSub rank degree) :
    restrictFibre (substitution attached sub) (choose base small initial chain value) =
      choose base small initial ((plain base small target m).restrict chain sub)
        ((choices base small initial chain).restrict value sub) :=
  Subtype.ext (lift_restrict base small initial chain value sub)

private abbrev original (chain : (withSections base small target m).At rank) :=
  (forget base small target m).apply chain

private def firstNative (chain : (withSections base small target m).At rank) :
    (choices base small initial (original base small chain)).At rank :=
  fromRanked base small (firstRoof base small (original base small chain))
    (oldSection base small initial (original base small chain)) (oldSplit base small initial (original base small chain))
    (chain.obj (startingVertex m)).chosen (initial.unique _ _)

private theorem firstNative_restrict {degree : Nat} (chain : (withSections base small target m).At rank)
    (sub : CubeSub rank degree) :
    firstNative base small initial ((withSections base small target m).restrict chain sub) =
      (choices base small initial (original base small chain)).restrict (firstNative base small initial chain) sub :=
  fromRanked_restrict base small (firstRoof base small (original base small chain))
    (oldSection base small initial (original base small chain)) (oldSplit base small initial (original base small chain))
    (chain.obj (startingVertex m)).chosen (initial.unique _ _) sub

private theorem lift_exact (chain : (withSections base small target m).At rank) :
    liftWith base small initial (original base small chain) (firstNative base small initial chain) = chain :=
  (congrArg (selectSimplex (original base small chain)) (toRanked_fromRanked base small
    (firstRoof base small (original base small chain)) (oldSection base small initial (original base small chain))
    (oldSplit base small initial (original base small chain)) (chain.obj (startingVertex m)).chosen (initial.unique _ _))).trans
    (selectSimplex_exact chain)

private def centered (chain : (plain base small target m).At rank) : (withSections base small target m).At rank :=
  liftWith base small initial chain ((relative base small initial chain).centre.apply (d := rank) PUnit.unit)

private abbrev widened (chain : (withSections base small target m).At rank) :=
  (plain base small target m).restrict (original base small chain) CubeSub.weaken

private def filled (chain : (withSections base small target m).At rank) : (withSections base small target m).At (rank+1) :=
  liftWith base small initial (widened base small chain)
    ((relative base small initial (original base small chain)).line (firstNative base small initial chain))

private theorem atFace (chain : (withSections base small target m).At rank) (side : Bool)
    (value : (choices base small initial (original base small chain)).At rank)
    (reads : (choices base small initial (original base small chain)).restrict
      ((relative base small initial (original base small chain)).line (firstNative base small initial chain)) (CubeSub.close side) = value) :
    (withSections base small target m).restrict (filled base small initial chain) (CubeSub.close side) =
      liftWith base small initial (original base small chain) value :=
  (lift_restrict base small initial (widened base small chain) _ (CubeSub.close side)).trans
    (liftChange base small initial (restrict_weaken_close (plain base small target m) (original base small chain) side) (heq_of_eq reads))

/-- In every simplicial degree the actual exterior presheaf of
sectioned roofs contracts vertically onto the unchanged ranked nerve.
Only the first left leg's given mark is used in its fibre. -/
def forgetContracted (target : Model attached) (m : Nat) : ContractedFibres (forget base small target m) where
  centre := ⟨centered base small initial, fun chain sub =>
    (lift_restrict base small initial chain _ sub).trans
      (congrArg (liftWith base small initial ((plain base small target m).restrict chain sub))
        ((relative base small initial chain).centre.natural PUnit.unit sub))⟩
  sectionAt _ := rfl
  line := filled base small initial
  overLine _ := rfl
  lower chain := atFace base small initial chain false _ ((relative base small initial (original base small chain)).lower
    (firstNative base small initial chain))
  upper chain := (atFace base small initial chain true _ ((relative base small initial (original base small chain)).upper
    (firstNative base small initial chain))).trans (lift_exact base small initial chain)
  natural chain sub :=
    (lift_restrict base small initial (widened base small chain) _ sub.lift).trans
      (liftChange base small initial (restrict_weaken_lift (plain base small target m) (original base small chain) sub)
        (heq_of_eq (((relative base small initial (original base small chain)).natural (firstNative base small initial chain) sub).trans
          (congrArg (relative base small initial (original base small chain)).line (firstNative_restrict base small initial chain sub).symm))))

end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentRoofSectionContraction

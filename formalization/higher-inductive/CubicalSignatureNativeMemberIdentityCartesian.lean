import CubicalSignatureNativeDependentProofGraphTargets
import CubicalFibrantReindexIso

namespace NatCubical.Glue.Sections.SignatureNativeMemberIdentityCartesian

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixIdentityInputs (Input identityArity)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open CubicalMaps (Iso)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S E I : Shape P} (over : Morphism E I) (index : Morphism S I) (ends : Bool → Morphism S E)
  (typed : ∀ side, (ends side).thenMap over = index)
  {X Y : C.Obj} (f : C.Hom X Y)

def ambient : FamilyMap (over.map X) (over.map Y) (I.change f) :=
  ⟨E.change f, fun point => congrArg (fun m => m.apply point) (over.natural f).symm⟩

private abbrev R := identityArity over index ends
private abbrev base := SignatureNativePrefixIdentityInputs.parameter over index ends
private abbrev read {Z : C.Obj} {d : Nat} (point : ((R over index ends).space Z).At d) :=
  SignatureNativePrefixIdentityInputs.read over index ends point
private abbrev write {Z : C.Obj} {d : Nat} (point : Input over index ends Z d) :=
  SignatureNativePrefixIdentityInputs.write over index ends point

def rawComparison : FamilyMap ((base over index ends).map X) ((base over index ends).map Y) (S.change f) :=
  ⟨(R over index ends).change f, fun _ => rfl⟩

variable (cartesian : (ambient over f).Lift)

private theorem wholeFits {d : Nat} (point : (S.space X).At d) (value : ((R over index ends).space Y).At d)
    (fits : ((base over index ends).map Y).apply value = (S.change f).apply point) :
    (over.map Y).apply (read over index ends value).line =
      (I.change f).apply ((I.space X).restrict ((index.map X).apply point) CubeSub.weaken) :=
  ((read over index ends value).projects).trans
    ((congrArg (fun p => (I.space Y).restrict ((index.map Y).apply p) CubeSub.weaken) fits).trans
      ((congrArg (fun map => (I.space Y).restrict (map.apply point) CubeSub.weaken) (index.natural f).symm).trans
        ((I.change f).natural ((index.map X).apply point) CubeSub.weaken)))

private abbrev raised {d : Nat} (point : (S.space X).At d) (value : ((R over index ends).space Y).At d)
    (fits : ((base over index ends).map Y).apply value = (S.change f).apply point) :=
  cartesian.lift ((I.space X).restrict ((index.map X).apply point) CubeSub.weaken) (read over index ends value).line
    (wholeFits over index ends f point value fits)

include typed in
private theorem raised_end {d : Nat} (point : (S.space X).At d) (value : ((R over index ends).space Y).At d)
    (fits : ((base over index ends).map Y).apply value = (S.change f).apply point) (side : Bool) :
    (E.space X).restrict (raised over index ends f cartesian point value fits) (CubeSub.close side) =
      ((ends side).map X).apply point := by
  let current := raised over index ends f cartesian point value fits
  let proofFits := wholeFits over index ends f point value fits
  apply cartesian.ext
  · exact ((over.map X).natural current (CubeSub.close side)).symm.trans
      ((congrArg (fun p => (I.space X).restrict p (CubeSub.close side)) (cartesian.lift_parameter _ _ proofFits)).trans
        ((restrict_weaken_close (I.space X) ((index.map X).apply point) side).trans
          (congrArg (fun map : Morphism S I => (map.map X).apply point) (typed side)).symm))
  · exact ((E.change f).natural current (CubeSub.close side)).symm.trans
      ((congrArg (fun p => (E.space Y).restrict p (CubeSub.close side)) (cartesian.lift_value _ _ proofFits)).trans
        (((read over index ends value).endpoint side).trans
          ((congrArg ((ends side).map Y).apply fits).trans
            (congrArg (fun map => map.apply point) ((ends side).natural f)).symm)))

/-- The actual source proof is constructed by lifting the whole target
    cube, with both prescribed endpoints recovered by uniqueness. -/
def rawLift : (rawComparison over index ends f).Lift where
  lift point value fits := write over index ends
    { parameter := point
      line := raised over index ends f cartesian point value fits
      endpoint := raised_end over index ends typed f cartesian point value fits
      projects := cartesian.lift_parameter _ _ (wholeFits over index ends f point value fits) }
  lift_parameter _ _ _ := rfl
  lift_value point value fits :=
    Subtype.ext (Prod.ext fits.symm (cartesian.lift_value _ _ (wholeFits over index ends f point value fits)))
  ext := by
    intro d a b sameBase sameRead
    apply Subtype.ext
    apply Prod.ext sameBase
    apply cartesian.ext
    · exact (read over index ends a).projects.trans
        ((congrArg (fun p => (I.space X).restrict ((index.map X).apply p) CubeSub.weaken) sameBase).trans
          (read over index ends b).projects.symm)
    · exact congrArg (fun point => point.val.2) sameRead

section Presented

open SignatureNativePrefixDisplayPresentation (Presentation)
open SignatureNativePrefixRelativeIdentityRequests (into toNative into_from from_into)
open SignatureNativePrefixMemberIdentitySemantics (interpreted presentation)

variable (display : Presentation over)

private abbrev represented := presentation display index ends typed
private abbrev compact := interpreted display index ends typed

private def nativeChart (Z : C.Obj) :
    Iso (((compact over index ends typed display).family Z).family.total) ((R over index ends).space Z) where
  forward := ((represented over index ends typed display).read Z).forward.thenMap ((toNative over index ends typed).map Z)
  backward := ((into over index ends typed).map Z).thenMap ((represented over index ends typed display).read Z).backward
  backward_forward point :=
    (congrArg ((represented over index ends typed display).read Z).backward.apply
      (congrArg (fun m : Morphism _ _ => (m.map Z).apply (((represented over index ends typed display).read Z).forward.apply point))
        (from_into over index ends typed))).trans (((represented over index ends typed display).read Z).backward_forward point)
  forward_backward point :=
    (congrArg ((toNative over index ends typed).map Z).apply
      (((represented over index ends typed display).read Z).forward_backward (((into over index ends typed).map Z).apply point))).trans
      (congrArg (fun m : Morphism _ _ => (m.map Z).apply point) (into_from over index ends typed))

private theorem forward_over (Z : C.Obj) {d : Nat}
    (point : ((compact over index ends typed display).family Z).family.total.At d) :
    ((base over index ends).map Z).apply ((nativeChart over index ends typed display Z).forward.apply point) =
      ((compact over index ends typed display).family Z).family.projection.apply point :=
  congrArg (fun m => m.apply point) ((represented over index ends typed display).over Z)

private def forwardFamily (Z : C.Obj) :
    FamilyMap ((compact over index ends typed display).family Z).family.projection ((base over index ends).map Z)
      (Map.identityMap (S.space Z)) :=
  ⟨(nativeChart over index ends typed display Z).forward, forward_over over index ends typed display Z⟩

private def backwardFamily (Z : C.Obj) :
    FamilyMap ((base over index ends).map Z) ((compact over index ends typed display).family Z).family.projection
      (Map.identityMap (S.space Z)) :=
  ⟨(nativeChart over index ends typed display Z).backward, fun point =>
    (forward_over over index ends typed display Z ((nativeChart over index ends typed display Z).backward.apply point)).symm.trans
      (congrArg ((base over index ends).map Z).apply ((nativeChart over index ends typed display Z).forward_backward point))⟩

private def forwardLift (Z : C.Obj) : (forwardFamily over index ends typed display Z).Lift where
  lift _ value _ := (nativeChart over index ends typed display Z).backward.apply value
  lift_parameter _ value fits := ((backwardFamily over index ends typed display Z).over value).trans fits
  lift_value _ _ _ := (nativeChart over index ends typed display Z).forward_backward _
  ext _ same := Function.LeftInverse.injective (fun point => (nativeChart over index ends typed display Z).backward_forward point) same

private def backwardLift (Z : C.Obj) : (backwardFamily over index ends typed display Z).Lift where
  lift _ value _ := (nativeChart over index ends typed display Z).forward.apply value
  lift_parameter _ value fits := (forward_over over index ends typed display Z value).trans fits
  lift_value _ _ _ := (nativeChart over index ends typed display Z).backward_forward _
  ext _ same := Function.LeftInverse.injective (fun point => (nativeChart over index ends typed display Z).forward_backward point) same

private theorem change_reads :
    ((compact over index ends typed display).change f).value.thenMap (nativeChart over index ends typed display Y).forward =
      (nativeChart over index ends typed display X).forward.thenMap ((R over index ends).change f) :=
  Map.equal_of_apply_eq fun point =>
    let reshaped := (((represented over index ends typed display).read X).forward).apply point
    (congrArg ((toNative over index ends typed).map Y).apply
      (((represented over index ends typed display).read Y).forward_backward
        ((SignatureNativePrefixMemberIdentitySemantics.relative over index ends typed).change f |>.apply reshaped))).trans
      (congrArg (fun map => map.apply reshaped) ((toNative over index ends typed).natural f)).symm

set_option maxHeartbeats 1200000 in
/-- Cartesian comparison of the actual represented small proof families,
    transported from the whole native relative input. -/
def presentedLift : ((compact over index ends typed display).change f).Lift := by
  let composite := ((forwardFamily over index ends typed display X).thenFamily (rawComparison over index ends f)).thenFamily
    (backwardFamily over index ends typed display Y)
  have chosen : composite.Lift :=
    ((forwardLift over index ends typed display X).thenLift (rawLift over index ends typed f cartesian)).thenLift
      (backwardLift over index ends typed display Y)
  have exactComposite : composite = (compact over index ends typed display).change f :=
    FamilyMap.equal_of_value_eq fun point =>
      (congrArg (nativeChart over index ends typed display Y).backward.apply
        (congrArg (fun m : Map ((compact over index ends typed display).family X).family.total
          ((R over index ends).space Y) => m.apply point) (change_reads over index ends typed f display)).symm).trans
        ((nativeChart over index ends typed display Y).backward_forward (((compact over index ends typed display).change f).value.apply point))
  exact exactComposite ▸ chosen

end Presented

section Checked

open SignatureKaposiKovacsSyntax (RawTerm Host Scope)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixMemberIdentitySemantics
  (SelectedMember evaluated evaluatedProjection evaluatedIdentity members members_at)

variable {scope : Scope.{u}} {host : Host.{u}} {site : Site P scope} {written first last : RawTerm}
  (code : Meaning host site written) (motion : Motions code.endpoint)
  (a : SelectedMember code motion first) (b : SelectedMember code motion last)
  (f : C.Hom X Y)

/-- An actual Cartesian comparison of the checked ambient display
    induces a Cartesian comparison of the checked member identity. -/
def checkedLift (ambientCartesian : (code.endpoint.change f).Lift) :
    ((evaluatedIdentity code motion a b).change f).Lift :=
  presentedLift (evaluatedProjection code motion) (Morphism.id site.input)
    (members code motion a b) (members_at code motion a b) f ambientCartesian (evaluated code motion)

end Checked

section CheckedGraph

set_option maxHeartbeats 1200000

open SignatureKaposiKovacsSyntax (RawTerm Host Scope)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixMemberIdentitySemantics (SelectedMember evaluatedIdentity)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixUniverseModels (Arrow)
open SignatureNativeDependentProofGraphTargets
  (identityArity identityGraph identityMotion graphArrow graphArrow_marked_iff graphArrow_payload
    originalArrow payloadIso)
open SignatureNativeIndexedMemberProofGraph (decode)

variable {Native : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site Native.paths scope}
  {written first last : RawTerm}
  (code : Meaning host site written) (motion : Motions code.endpoint)
  (a : SelectedMember code motion first) (b : SelectedMember code motion last)
  {U V : Native.models.Obj}
  (payload : Fibrant.{u+1,u} ((identityArity code motion a b).space U))
  (target : Fibrant.{u+1,u} ((identityArity code motion a b).space V))
  (old : Native.models.Hom U V)
  (members : FamilyMap payload.family.projection target.family.projection ((identityArity code motion a b).change old))

private abbrev proofs := evaluatedIdentity code motion a b
private abbrev proofMotion := identityMotion code motion a b

/-- The actual native arrow between the two checked member-identity
    graphs, retaining the original dependent payload comparison. -/
def checkedGraphArrow :
    Arrow (identityGraph code motion a b payload) (identityGraph code motion a b target) :=
  graphArrow (proofs code motion a b) (proofMotion code motion a b) payload target old members

/-- The ambient Cartesian hypothesis suffices to compare the original
    mark of the displayed dependent sum with the mark of its graph. -/
theorem checkedGraph_marked_iff (ambientCartesian : (code.endpoint.change old).Lift) :
    (Native.adjoinUniverse (identityArity code motion a b)).Marked
      (checkedGraphArrow code motion a b payload target old members) ↔
    (Native.adjoinUniverse site.input).Marked
      (originalArrow (proofs code motion a b) (proofMotion code motion a b) payload target old members) :=
  graphArrow_marked_iff (proofs code motion a b) (proofMotion code motion a b) payload target
    old members (checkedLift code motion a b old ambientCartesian)

private abbrev readPayload {Z : Native.models.Obj}
    (family : Fibrant.{u+1,u} ((identityArity code motion a b).space Z)) :=
  (decode (SignatureNativeDependentProofGraphTargets.read (proofs code motion a b)
    (proofMotion code motion a b) family)).thenMap (payloadIso (proofs code motion a b) (proofMotion code motion a b) family).forward

/-- Reading the checked graph arrow recovers the original dependent
    payload map on every generalized cube. -/
theorem checkedGraph_payload :
    (checkedGraphArrow code motion a b payload target old members).value.value.thenMap
      (readPayload code motion a b target) = (readPayload code motion a b payload).thenMap members.value :=
  graphArrow_payload (proofs code motion a b) (proofMotion code motion a b) payload target old members

end CheckedGraph

end
end NatCubical.Glue.Sections.SignatureNativeMemberIdentityCartesian

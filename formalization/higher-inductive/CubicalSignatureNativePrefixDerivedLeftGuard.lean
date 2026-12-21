import CubicalSignatureNativePrefixDerivedArityBrown

namespace NatCubical.Glue.Sections.SignatureNativePrefixDerivedLeftGuard

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Move)
open SignatureNativePrefixTestArities (Tests)
open SignatureNativePrefixSliceTestHomotopies (Laws guardMap guard_weak)
open SignatureNativePrefixCompatibleTestArity (RightProper)
open SignatureNativePrefixTestEndpointCorner (TestLifting)
open SignatureNativeGuardedCellFilling (support pullFace)
open SignatureNativePrefixDerivedPathArity (WithPath map path_weak)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

variable {A K : Context.{u}} {L R D L' R' D' : Object A}
  (face : CofibrantParameterFace Cofibrations.original K) (profile : Map L.total K)

private abbrev guarded := (support (pullFace face profile)).context

private def forget : Map (guarded face profile) L.total := ⟨Subtype.val, fun _ _ => rfl⟩

def onLeft : Object A := ⟨guarded face profile, (forget face profile).thenMap L.project⟩

def restrict (left : Move L D) : Move (onLeft face profile) D :=
  ⟨(forget face profile).thenMap left.val, congrArg (forget face profile).thenMap left.property⟩

variable (left : Move L D) (right : Move R D)

def pathProfile : Map (WithPath left right) K where
  apply point := profile.apply point.val.1.val.1
  natural point sub := profile.natural point.val.1.val.1 sub

/-- The literal guard on the left observation of the derived arity
    is strictly the whole-path compatibility of the guarded left
    operand. On either chart the original complete line is retained. -/
def guardChart :
    Iso ((support (pullFace face (pathProfile profile left right))).context)
      (WithPath (restrict face profile left) right) where
  forward := ⟨fun point => ⟨(⟨(⟨point.val.val.1.val.1, point.property⟩, point.val.val.1.val.2),
    point.val.val.1.property⟩, point.val.val.2), point.val.property⟩, fun _ _ => Subtype.ext rfl⟩
  backward := ⟨fun point => ⟨⟨(⟨(point.val.1.val.1.val, point.val.1.val.2), point.val.1.property⟩, point.val.2), point.property⟩,
    point.val.1.val.1.property⟩, fun _ _ => Subtype.ext rfl⟩
  backward_forward _ := rfl
  forward_backward _ := rfl

variable (profile' : Map L'.total K) (left' : Move L' D') (right' : Move R' D')
  (moveL : Move L L') (moveR : Move R R') (moveD : Move D D')
  (leftEq : left.thenDo moveD = moveL.thenDo left') (rightEq : right.thenDo moveD = moveR.thenDo right')
  (profileEq : moveL.val.thenMap profile' = profile)

include profileEq in
def moveGuard : Move (onLeft face profile) (onLeft face profile') :=
  ⟨guardMap face ⟨moveL.val, profileEq⟩, congrArg (forget face profile).thenMap moveL.property⟩

include leftEq profileEq in
private theorem guardedSquare :
    (restrict face profile left).thenDo moveD = (moveGuard face profile profile' moveL profileEq).thenDo (restrict face profile' left') :=
  Subtype.ext (congrArg (forget face profile).thenMap (congrArg Subtype.val leftEq))

/-- Compare the actual two guarded derived arities with the same
    written external face and with no replacement of its clock. -/
def guardedChange :=
  map (restrict face profile left) right (restrict face profile' left') right'
    (moveGuard face profile profile' moveL profileEq) moveR moveD
    (guardedSquare face profile left profile' left' moveL moveD leftEq profileEq) rightEq

/-- Fixed-profile relative fibrancy of the left charts lets Whitehead
    handle guard restriction, and the whole derived compatibility
    comparison then needs just the right and common slice fibrations. -/
theorem guarded_weak {test : Tests.{u}} (laws : Laws test) (proper : RightProper test) (lifting : TestLifting test)
    (oldProfile : test.relative profile) (newProfile : test.relative profile')
    (oldRight : test.relative R.project) (newRight : test.relative R'.project)
    (oldCommon : test.relative D.project) (newCommon : test.relative D'.project)
    (leftWeak : test.weak moveL.val) (rightWeak : test.weak moveR.val) (commonWeak : test.weak moveD.val) :
    test.weak (guardedChange face profile left right profile' left' right' moveL moveR moveD leftEq rightEq profileEq).val :=
  path_weak (restrict face profile left) right (restrict face profile' left') right'
    (moveGuard face profile profile' moveL profileEq) moveR moveD
    (guardedSquare face profile left profile' left' moveL moveD leftEq profileEq) rightEq laws proper lifting
    oldRight newRight oldCommon newCommon
    (guard_weak laws ⟨moveL.val, profileEq⟩ oldProfile newProfile leftWeak face) rightWeak commonWeak

end
end NatCubical.Glue.Sections.SignatureNativePrefixDerivedLeftGuard

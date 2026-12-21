import CubicalSignatureNativeSignedVerticalPullback
import CubicalSignatureNativeVerticalPullbackPreservation
import CubicalSignatureNativeVaryingSignedPathFunctor

namespace NatCubical.Glue.Sections.SignatureNativeSignedPathEvaluationPullback

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativeFixedCodeLineTransport (Line Move)
open SignatureNativeCodeLineFixedFibre (read fixedEnds install installMove)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open SignatureNativeVaryingReedySpans (transport)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Pullback)
open BrownDenominators (UniformFillers)
open RoofLocalization (Inverse Transformation)
open SignatureNativeVaryingSignedPathFunctor (paths)

universe u
noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}

private abbrev lines := SignatureNativePrefixCodeLineModels.category ends
private abbrev spans := SignatureNativeVaryingReedySpans.category ends

/-- The chosen cube-wise pullback and categorical pullback coincide.
    The incoming arbitrary map need not have a relative mark. -/
structure Chosen {X Y Z : Model ends} (a : Arrow X Z) (b : Arrow Y Z) where
  line : Pullback (D := lines (ends := ends)) a b
  total : TotalPullback a.native.value.value b.native.value.value line.left.native.value.value line.right.native.value.value
  leftMarked : SignatureNativeMixedCodeLineExtension.Marked P ends line.left
  leftEarlier : Inverse (E := P.models) line.left.native.old
  rightEarlier : Inverse (E := P.models) b.native.old

private def idInverse (x : P.models.Obj) : Inverse (E := P.models) (P.models.id x) :=
  ⟨_, P.models.id_then _, P.models.id_then _⟩

private def ofFixed {old : P.models.Obj} {L R : Line (fixedEnds ends old)}
    (v : Move (fixedEnds ends old) L R) {X : Model ends} (a : Arrow X (install ends old R))
    (fill : UniformFillers (over := v.whole.value) Cofibrations.original) :
    Chosen a (installMove v).val where
  line := SignatureNativeSignedVerticalPullback.pullback v a fill
  total := SignatureNativeSignedVerticalPullback.totalPullback v a fill
  leftMarked := SignatureNativeSignedVerticalPullback.left_marked v a fill
  leftEarlier := idInverse X.old
  rightEarlier := idInverse old

/-- Select the original signed path evaluation. -/
def evaluation (ends : Bool → Endpoint S) (side : Bool) :
    Transformation (paths ends) (RoofNerves.Nerve.identity (lines (ends := ends))) :=
  match side with
  | false => SignatureNativeVaryingSignedPathFunctor.lower ends
  | true => SignatureNativeVaryingSignedPathFunctor.upper ends

/-- Either signed evaluation pulls back along any actual line arrow,
    with exactly the given source endpoints and the original mark on
    the pulled evaluation. -/
def choose {X Y : Model ends} (a : Arrow X Y) (side : Bool) :
    Chosen a ((evaluation ends side).component Y) := by
  cases Y with
  | mk native ending =>
    cases native with
    | mk old family =>
      let Y : Model ends := ⟨⟨old, family⟩, ending⟩
      let fixed := read ends Y
      let original : Arrow X (install ends old fixed) := a
      cases side
      · let v := SignatureNativeSignedPathFunctor.lower fixed
        change Chosen original (installMove v).val
        exact ofFixed v original (Classical.choice (SignatureNativeSignedPathFunctor.lower_marked fixed))
      · let v := SignatureNativeSignedPathFunctor.upper fixed
        change Chosen original (installMove v).val
        exact ofFixed v original (Classical.choice (SignatureNativeSignedPathFunctor.upper_marked fixed))

theorem choose_apex_earlier {X Y : Model ends} (a : Arrow X Y) (side : Bool) :
    (choose a side).line.apex.old = X.old := by
  cases Y with
  | mk native endsAt =>
    cases native
    cases side <;> rfl

theorem choose_left_earlier {X Y : Model ends} (a : Arrow X Y) (side : Bool) :
    HEq (choose a side).line.left.native.old (P.models.id X.old) := by
  cases Y with
  | mk native endsAt =>
    cases native
    cases side <;> rfl

theorem choose_right_earlier {X Y : Model ends} (a : Arrow X Y) (side : Bool) :
    HEq (choose a side).line.right.native.old a.native.old := by
  cases Y with
  | mk native endsAt =>
    cases native
    cases side <;> rfl

/-- Whole-trajectory transport preserves the actual pullback of
    either signed path evaluation, over an arbitrary incoming
    earlier arrow. The apex and projections are the literal
    transports of the chosen line pullback. -/
def transported {X Y Z : Model ends} {a : Arrow X Z} {b : Arrow Y Z} (data : Chosen a b) :
    Pullback (D := spans (ends := ends)) ((transport ends).map a) ((transport ends).map b) :=
  SignatureNativeVerticalPullbackPreservation.pullback a b data.line.left data.line.right
    ⟨data.line.square, data.leftEarlier, data.rightEarlier, data.total⟩

end
end NatCubical.Glue.Sections.SignatureNativeSignedPathEvaluationPullback

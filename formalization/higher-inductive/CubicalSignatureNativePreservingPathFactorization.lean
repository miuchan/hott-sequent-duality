import CubicalSignatureNativeAttachmentComponentwisePullback
import CubicalSignatureNativeSmallAttachmentPointwisePath

namespace NatCubical.Glue.Sections.SignatureNativePreservingPathFactorization

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow Marked category)
open SignatureNativePrefixUniverseModels (matchingMap)
open SignatureNativeSmallAttachmentPointwisePath (constant evaluate evaluate_marked constant_kan evaluate_kan split)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Pullback)
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths} (attached : Attachment arity)

private theorem id_kan (X : Model attached) :
    (Arrow.id X).display.value.Preserves X.family.kan X.family.kan := by
  intro d box allowed
  have exactBox : (Arrow.id X).display.value.mapBox box = box :=
    Box.ext_components (congrArg (fun map => map.apply box.parameter) (arity.change_id X.old)) rfl rfl (fun _ _ _ => rfl)
  exact X.family.kan.compose_equal exactBox.symm allowed allowed

/-- Chosen preservation is closed under actual attachment composition,
    including the originally installed earlier arity change. -/
theorem compose_keeps {X Y Z : Model attached} {f : Arrow X Y} {g : Arrow Y Z}
    (first : f.display.value.Preserves X.family.kan Y.family.kan)
    (next : g.display.value.Preserves Y.family.kan Z.family.kan) :
    (f.thenDo g).display.value.Preserves X.family.kan Z.family.kan := by
  intro d box allowed
  have boxes : g.display.value.mapBox (f.display.value.mapBox box) = (f.thenDo g).display.value.mapBox box :=
    Box.ext_components (congrArg (fun map => map.apply box.parameter) (arity.change_comp f.old g.old).symm) rfl rfl
      (fun _ _ _ => rfl)
  exact (congrArg g.value.apply (first box allowed)).trans
    ((next (f.display.value.mapBox box) allowed).trans (Z.family.kan.compose_equal boxes allowed allowed))

variable {X Y : Model attached} (f : Arrow X Y)
  (keeps : f.display.value.Preserves X.family.kan Y.family.kan)

abbrev path := SignatureNativeSmallAttachmentPointwisePath.model attached Y
private abbrev lowerEndpoint := evaluate attached Y false
private abbrev upperEndpoint := evaluate attached Y true

def earlier : Pullback (D := P.models) f.old (lowerEndpoint attached (Y := Y)).old where
  apex := X.old
  left := P.models.id X.old
  right := f.old
  square := (P.models.id_then f.old).trans (P.models.then_id f.old).symm
  lift p _ _ := p
  lift_left p _ _ := P.models.then_id p
  lift_right _ q same := same.trans (P.models.then_id q)
  unique _p _ _ candidate same _ := (P.models.then_id candidate).symm.trans same

private def witness : UniformFillers (over := matchingMap (lowerEndpoint attached (Y := Y)).display) Cofibrations.original :=
  Classical.choice (evaluate_marked attached Y false).2

abbrev matching := (witness attached (Y := Y)).kan

private abbrev pullback := SignatureNativeAttachmentComponentwisePullback.pullback attached f (lowerEndpoint attached (Y := Y))
  (earlier attached f) (matching attached (Y := Y)) keeps (evaluate_kan attached Y false)

/-- The actual named pointwise path factorization of a preserving
    arrow uses the lower endpoint pullback and the original target
    path operation. -/
abbrev model : Model attached := (pullback attached f keeps).apex

abbrev forget : Arrow (model attached f keeps) X := (pullback attached f keeps).left

abbrev pathLeg : Arrow (model attached f keeps) (path attached (Y := Y)) := (pullback attached f keeps).right

def finish : Arrow (model attached f keeps) Y := (pathLeg attached f keeps).thenDo (upperEndpoint attached (Y := Y))

theorem forget_keeps : (forget attached f keeps).display.value.Preserves
    (model attached f keeps).family.kan X.family.kan :=
  SignatureNativeAttachmentComponentwisePullback.left_keeps attached f (lowerEndpoint attached (Y := Y))
    (earlier attached f) (matching attached (Y := Y)) keeps (evaluate_kan attached Y false)

theorem path_keeps : (pathLeg attached f keeps).display.value.Preserves
    (model attached f keeps).family.kan (path attached (Y := Y)).family.kan :=
  SignatureNativeAttachmentComponentwisePullback.right_keeps attached f (lowerEndpoint attached (Y := Y))
    (earlier attached f) (matching attached (Y := Y)) keeps (evaluate_kan attached Y false)

theorem finish_keeps : (finish attached f keeps).display.value.Preserves
    (model attached f keeps).family.kan Y.family.kan :=
  compose_keeps attached (path_keeps attached f keeps) (evaluate_kan attached Y true)

theorem forget_marked : Marked attached (forget attached f keeps) :=
  SignatureNativeAttachmentComponentwisePullback.left_marked attached f (lowerEndpoint attached (Y := Y))
    (earlier attached f) (matching attached (Y := Y)) keeps (evaluate_kan attached Y false)
    (P.identityMarked X.old) (witness attached (Y := Y))

private abbrev constantLeg := f.thenDo (constant attached Y)

private theorem constant_fits (side : Bool) :
    (constantLeg attached f).thenDo (evaluate attached Y side) = f :=
  ((category attached).assoc f (constant attached Y) (evaluate attached Y side)).trans
    ((congrArg f.thenDo (split attached Y side)).trans ((category attached).then_id f))

private theorem graph_square :
    (Arrow.id X).thenDo f = (constantLeg attached f).thenDo (lowerEndpoint attached (Y := Y)) :=
  ((category attached).id_then f).trans (constant_fits attached f false).symm

/-- The original selected roof maps directly to the pointwise
    path model on its constant named path graph. -/
def graph : Arrow X (model attached f keeps) :=
  (pullback attached f keeps).lift (Arrow.id X) (constantLeg attached f) (graph_square attached f)

theorem graph_keeps : (graph attached f keeps).display.value.Preserves
    X.family.kan (model attached f keeps).family.kan :=
  SignatureNativeAttachmentComponentwisePullback.lift_keeps attached f (lowerEndpoint attached (Y := Y))
    (earlier attached f) (matching attached (Y := Y)) keeps (evaluate_kan attached Y false)
    (Arrow.id X) (constantLeg attached f) (graph_square attached f)
    (id_kan attached X) (compose_keeps attached keeps (constant_kan attached Y))

theorem graph_forget : (graph attached f keeps).thenDo (forget attached f keeps) = Arrow.id X :=
  (pullback attached f keeps).lift_left (Arrow.id X) (constantLeg attached f) (graph_square attached f)

theorem graph_path : (graph attached f keeps).thenDo (pathLeg attached f keeps) = constantLeg attached f :=
  (pullback attached f keeps).lift_right (Arrow.id X) (constantLeg attached f) (graph_square attached f)

theorem graph_finish : (graph attached f keeps).thenDo (finish attached f keeps) = f :=
  ((category attached).assoc (graph attached f keeps) (pathLeg attached f keeps) (upperEndpoint attached (Y := Y))).symm.trans
    ((congrArg (fun leg => leg.thenDo (upperEndpoint attached (Y := Y))) (graph_path attached f keeps)).trans
      (constant_fits attached f true))

end
end NatCubical.Glue.Sections.SignatureNativePreservingPathFactorization

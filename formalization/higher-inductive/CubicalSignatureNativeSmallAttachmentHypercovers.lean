import CubicalSignatureNativeSmallAttachmentModels
import CubicalSignatureNativePrefixUniversePullbacks
import CubicalSignatureNativePrefixUniverseMatchingComposition
import CubicalSignatureHypercoverLocalization
import CubicalSignatureLocalizationTransformations

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentHypercovers

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow Marked category)
open SignatureNativePrefixUniverseModels (matchingMap)
open SignatureNativePrefixUniversePullbacks (Components assemble assemble_index assemble_left assemble_right ext_at)
open SignatureNativePrefixUniverseMatchingComposition (identityUniform composeUniform inverseUniform)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open OperationalHypercovers (Pullback Cocycle HypercoverSystem)
open RoofLocalization (Functor Inverse)
open GuardedCarrierReflection

universe u

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths} (attached : Attachment arity)

def displays : Functor (category attached) (SignatureNativePrefixUniverseModels.category arity) where
  obj X := X.display
  map f := f.display
  map_id _ := rfl
  map_comp _ _ := rfl

section Pullbacks

variable {X Y Z : Model attached} (a : Arrow X Z) (b : Arrow Y Z)
  (old : Pullback (D := P.models) a.old b.old) (kan : Kan Cofibrations.original (matchingMap b.display))

private abbrev displayPullback := SignatureNativePrefixUniversePullbacks.model a.display b.display old kan
private abbrev firstDisplay := SignatureNativePrefixUniversePullbacks.left a.display b.display old kan
private abbrev nextDisplay := SignatureNativePrefixUniversePullbacks.right a.display b.display old kan

private theorem named_over {base : P.models.Obj} (Y : Model attached) (f : P.models.Hom base Y.old) :
    ((attached.map f).value.thenMap Y.name.value).thenMap Y.project = (attached.project base).thenMap (arity.change f) :=
  Map.equal_of_apply_eq fun point => (Y.name.over ((attached.map f).value.apply point)).trans ((attached.map f).over point)

private theorem named_comp {base : P.models.Obj} {Y Z : Model attached} (earlier : P.models.Hom base Y.old) (f : Arrow Y Z) :
    ((attached.map earlier).value.thenMap Y.name.value).thenMap f.value =
      (attached.map (P.models.thenDo earlier f.old)).value.thenMap Z.name.value :=
  (congrArg (attached.map earlier).value.thenMap f.reads).trans
    (congrArg (fun map => map.thenMap Z.name.value) (attached.map_comp earlier f.old).symm)

private def components : Components a.display b.display old (attached.total old.apex) where
  index := attached.project old.apex
  first := (attached.map old.left).value.thenMap X.name.value
  next := (attached.map old.right).value.thenMap Y.name.value
  first_over := named_over attached X old.left
  next_over := named_over attached Y old.right
  agrees := (named_comp attached old.left a).trans
    ((congrArg (fun move => (attached.map move).value.thenMap Z.name.value) old.square).trans
      (named_comp attached old.right b).symm)

/-- Name the same full attachment in the pullback chosen by the
    native relative matching cube construction. -/
def model : Model attached where
  display := displayPullback attached a b old kan
  name := ⟨assemble a.display b.display old kan (components attached a b old), fun point =>
    congrArg (fun map => map.apply point) (assemble_index a.display b.display old kan (components attached a b old))⟩

def left : Arrow (model attached a b old kan) X where
  display := firstDisplay attached a b old kan
  reads := assemble_left a.display b.display old kan (components attached a b old)

def right : Arrow (model attached a b old kan) Y where
  display := nextDisplay attached a b old kan
  reads := assemble_right a.display b.display old kan (components attached a b old)

theorem square : (left attached a b old kan).thenDo a = (right attached a b old kan).thenDo b :=
  Arrow.ext old.square
    (congrArg (fun f => f.value.value) (SignatureNativePrefixUniversePullbacks.square a.display b.display old kan))

section Universal

variable {T : Model attached} (p : Arrow T X) (q : Arrow T Y) (agrees : p.thenDo a = q.thenDo b)

private abbrev displayAgrees := congrArg Arrow.display agrees
private abbrev displayLift := SignatureNativePrefixUniversePullbacks.lift a.display b.display old kan p.display q.display
  (displayAgrees attached a b p q agrees)

private theorem displayLift_left : (displayLift attached a b old kan p q agrees).thenMap (firstDisplay attached a b old kan) = p.display :=
  SignatureNativePrefixUniversePullbacks.lift_left a.display b.display old kan p.display q.display (displayAgrees attached a b p q agrees)

private theorem displayLift_right : (displayLift attached a b old kan p q agrees).thenMap (nextDisplay attached a b old kan) = q.display :=
  SignatureNativePrefixUniversePullbacks.lift_right a.display b.display old kan p.display q.display (displayAgrees attached a b p q agrees)

private theorem name_triangle {U R V : Model attached} (oldMap : P.models.Hom U.old R.old)
    (projection : Arrow R V) (f : Arrow U V) (same : P.models.thenDo oldMap projection.old = f.old) :
    (((attached.map oldMap).value.thenMap R.name.value).thenMap projection.value) = U.name.value.thenMap f.value := by
  exact (named_comp attached oldMap projection).trans
    ((congrArg (fun move => (attached.map move).value.thenMap V.name.value) same).trans f.reads.symm)

def lift : Arrow T (model attached a b old kan) where
  display := displayLift attached a b old kan p q agrees
  reads := by
    let moved := displayLift attached a b old kan p q agrees
    let l := left attached a b old kan
    let r := right attached a b old kan
    have leftSquare := displayLift_left attached a b old kan p q agrees
    have rightSquare := displayLift_right attached a b old kan p q agrees
    have leftOld : P.models.thenDo moved.old l.old = p.old := congrArg SignatureNativePrefixUniverseModels.Arrow.old leftSquare
    have rightOld : P.models.thenDo moved.old r.old = q.old := congrArg SignatureNativePrefixUniverseModels.Arrow.old rightSquare
    have leftReads := name_triangle attached (U := T) (R := model attached a b old kan) (V := X) moved.old l p leftOld
    have rightReads := name_triangle attached (U := T) (R := model attached a b old kan) (V := Y) moved.old r q rightOld
    apply Map.equal_of_apply_eq
    intro d point
    apply ext_at a.display b.display old kan
    · exact ((moved.value.over (T.name.value.apply point)).trans
        (congrArg (arity.change moved.old).apply (T.name.over point))).trans
        (((model attached a b old kan).name.over ((attached.map moved.old).value.apply point)).trans
          ((attached.map moved.old).over point)).symm
    · exact (congrArg (fun arrow => arrow.value.value.apply (T.name.value.apply point)) leftSquare).trans
        (congrArg (fun map => map.apply point) leftReads).symm
    · exact (congrArg (fun arrow => arrow.value.value.apply (T.name.value.apply point)) rightSquare).trans
        (congrArg (fun map => map.apply point) rightReads).symm

theorem lift_left : (lift attached a b old kan p q agrees).thenDo (left attached a b old kan) = p := by
  apply Arrow.ext
  · exact congrArg SignatureNativePrefixUniverseModels.Arrow.old (displayLift_left attached a b old kan p q agrees)
  · exact congrArg (fun f => f.value.value) (displayLift_left attached a b old kan p q agrees)

theorem lift_right : (lift attached a b old kan p q agrees).thenDo (right attached a b old kan) = q := by
  apply Arrow.ext
  · exact congrArg SignatureNativePrefixUniverseModels.Arrow.old (displayLift_right attached a b old kan p q agrees)
  · exact congrArg (fun f => f.value.value) (displayLift_right attached a b old kan p q agrees)

theorem lift_unique (other : Arrow T (model attached a b old kan))
    (readsLeft : other.thenDo (left attached a b old kan) = p)
    (readsRight : other.thenDo (right attached a b old kan) = q) : other = lift attached a b old kan p q agrees := by
  have unique := SignatureNativePrefixUniversePullbacks.lift_unique a.display b.display old kan p.display q.display
    (displayAgrees attached a b p q agrees) other.display (congrArg Arrow.display readsLeft) (congrArg Arrow.display readsRight)
  exact Arrow.ext (congrArg SignatureNativePrefixUniverseModels.Arrow.old unique) (congrArg (fun f => f.value.value) unique)

end Universal

/-- The chosen marked pullback respects the entire name and retains
    the original categorical universal property in both projections. -/
def pullback : Pullback (D := category attached) a b where
  apex := model attached a b old kan
  left := left attached a b old kan
  right := right attached a b old kan
  square := square attached a b old kan
  lift := lift attached a b old kan
  lift_left := lift_left attached a b old kan
  lift_right := lift_right attached a b old kan
  unique := lift_unique attached a b old kan

end Pullbacks

/-- The original native matching marks form a roof system on the
    actual geometric attachment models for arbitrary evaluated arity. -/
def hypercovers : HypercoverSystem (D := category attached) (Marked attached) where
  identities X := ⟨P.identityMarked X.old, ⟨identityUniform X.display⟩⟩
  composition {_ _ _} {f g} left right := ⟨P.composeMarked left.1 right.1,
    ⟨composeUniform f.display g.display (Classical.choice left.2) (Classical.choice right.2)⟩⟩
  isomorphisms {_ _} {f} inverse := by
    obtain ⟨given⟩ := inverse
    exact ⟨P.isoMarked ⟨given.inv.old, congrArg Arrow.old given.forward_inv, congrArg Arrow.old given.inv_forward⟩,
      ⟨inverseUniform f.display (mapInverse (displays attached) given)⟩⟩
  baseChange a b marked :=
    let old := P.markedPullback a.old b.old marked.1
    let uniform := Classical.choice marked.2
    ⟨pullback attached a b old.val.cone uniform.kan,
      ⟨old.property, ⟨SignatureNativePrefixUniversePullbacks.leftUniform a.display b.display old.val.cone uniform.kan uniform⟩⟩⟩

end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentHypercovers

import CubicalSignatureNativeRightPathDeformation
import CubicalSignatureNativePrefixRelativeMapSpaces

namespace NatCubical.Glue.Sections.SignatureNativeTaggedRightDeformation

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRelativeMapSpaces (Product)
open SignatureNativeRightPathDeformation
  (Choice strict coherent embed rectify lifted lifted_over strictMotion strictMotion_lower strictMotion_upper
   coherentMotion coherentMotion_lower coherentMotion_upper)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths endpoint applyPaths)

universe u

noncomputable section

variable {R D L J : Context.{u}} (right : Map R D) (left : Map L D) (tag : Map R J)

/-- Remember the originally selected profile of a right operand. -/
def alongTag : Map R (Product D J) where
  apply point := (right.apply point, tag.apply point)
  natural point sub := Prod.ext (right.natural point sub) (tag.natural point sub)

private def requested : Map (Product L J) (Product D J) where
  apply point := (left.apply point.1, point.2)
  natural point sub := Prod.ext (left.natural point.1 sub) rfl

private abbrev requestedLine := coherent (alongTag right tag) (requested (J := J) left)
private abbrev requestedStrict := strict (alongTag right tag) (requested (J := J) left)

/-- The moving common line is paired with the actual constant original
    right profile. This map retains the original whole common line. -/
def rememberChoice : Map (coherent right left) (requestedLine right left tag) where
  apply point := ⟨(point.base, tag.apply point.initial), point.initial,
    (point.witness, J.restrict (tag.apply point.initial) CubeSub.weaken),
    Prod.ext point.lower (restrict_weaken_close J _ false),
    Prod.ext point.upper (restrict_weaken_close J _ true)⟩
  natural point sub := Choice.ext _ _ (Prod.ext rfl (tag.natural point.initial sub)) rfl
    (Prod.ext rfl ((restrict_weaken_lift J (tag.apply point.initial) sub).trans
      (congrArg (fun key => J.restrict key CubeSub.weaken) (tag.natural point.initial sub))))

private def forgetChoice : Map (requestedLine right left tag) (coherent right left) where
  apply point := ⟨point.base.1, point.initial, point.witness.1, congrArg Prod.fst point.lower, congrArg Prod.fst point.upper⟩
  natural _ _ := Choice.ext _ _ rfl rfl rfl

private def rememberStrict : Map (strict right left) (requestedStrict right left tag) where
  apply point := ⟨((point.val.1, tag.apply point.val.2), point.val.2), Prod.ext point.property rfl⟩
  natural point sub := Subtype.ext (Prod.ext (Prod.ext rfl (tag.natural point.val.2 sub)) rfl)

private def forgetStrict : Map (requestedStrict right left tag) (strict right left) where
  apply point := ⟨(point.val.1.1, point.val.2), congrArg Prod.fst point.property⟩
  natural _ _ := Subtype.ext rfl

private theorem remember_embed : (embed right left).thenMap (rememberChoice right left tag) =
    (rememberStrict right left tag).thenMap (embed (alongTag right tag) (requested left)) :=
  Map.equal_of_apply_eq fun _ => Choice.ext _ _ rfl rfl rfl

private theorem forget_embed : (embed (alongTag right tag) (requested left)).thenMap (forgetChoice right left tag) =
    (forgetStrict right left tag).thenMap (embed right left) :=
  Map.equal_of_apply_eq fun _ => Choice.ext _ _ rfl rfl rfl

variable (chosen : Kan Cofibrations.original (alongTag right tag))

/-- Lift the actual common line through the right expression while keeping
    the selected profile fixed on every generalized cube. -/
def strictify : Map (coherent right left) (strict right left) :=
  ((rememberChoice right left tag).thenMap (rectify (alongTag right tag) (requested left) chosen)).thenMap
    (forgetStrict right left tag)

theorem strictify_left {d : Nat} (point : (coherent right left).At d) :
    ((strictify right left tag chosen).apply point).val.1 = point.base := rfl

theorem strictify_tag {d : Nat} (point : (coherent right left).At d) :
    tag.apply ((strictify right left tag chosen).apply point).val.2 = tag.apply point.initial :=
  congrArg Prod.snd ((rectify (alongTag right tag) (requested left) chosen).apply
    ((rememberChoice right left tag).apply point)).property

/-- The entire right lift lies over the original profile and the
    original common comparison, including both actual signs. -/
def rightLine : Map (coherent right left) (paths R) :=
  (rememberChoice right left tag).thenMap (lifted (alongTag right tag) (requested left) chosen)

theorem rightLine_reads {d : Nat} (point : (coherent right left).At d) :
    (alongTag right tag).apply ((rightLine right left tag chosen).apply point) =
      (point.witness, J.restrict (tag.apply point.initial) CubeSub.weaken) :=
  lifted_over (alongTag right tag) (requested left) chosen ((rememberChoice right left tag).apply point)

def strictHomotopy : Map (strict right left) (paths (strict right left)) :=
  ((rememberStrict right left tag).thenMap (strictMotion (alongTag right tag) (requested left) chosen)).thenMap
    (applyPaths (forgetStrict right left tag))

def witnessHomotopy : Map (coherent right left) (paths (coherent right left)) :=
  ((rememberChoice right left tag).thenMap (coherentMotion (alongTag right tag) (requested left) chosen)).thenMap
    (applyPaths (forgetChoice right left tag))

theorem strictHomotopy_lower :
    (strictHomotopy right left tag chosen).thenMap (endpoint _ false) = Map.identityMap _ := by
  apply Map.equal_of_apply_eq
  intro d point
  let remembered := (rememberStrict right left tag).apply point
  exact ((forgetStrict right left tag).natural
    ((strictMotion (alongTag right tag) (requested left) chosen).apply remembered) (CubeSub.close false)).trans
    (congrArg (forgetStrict right left tag).apply (congrArg (fun map => map.apply remembered)
      (strictMotion_lower (alongTag right tag) (requested left) chosen)))

theorem strictHomotopy_upper :
    (strictHomotopy right left tag chosen).thenMap (endpoint _ true) =
      (embed right left).thenMap (strictify right left tag chosen) := by
  apply Map.equal_of_apply_eq
  intro d point
  let remembered := (rememberStrict right left tag).apply point
  let named := (embed (alongTag right tag) (requested left)).apply remembered
  let finish := (rectify (alongTag right tag) (requested left) chosen).thenMap (forgetStrict right left tag)
  have chose : named = (rememberChoice right left tag).apply ((embed right left).apply point) :=
    congrArg (fun map => map.apply point) (remember_embed right left tag).symm
  have reads := congrArg (fun map => map.apply remembered)
    (strictMotion_upper (alongTag right tag) (requested left) chosen)
  exact ((forgetStrict right left tag).natural
    ((strictMotion (alongTag right tag) (requested left) chosen).apply remembered) (CubeSub.close true)).trans
    ((congrArg (forgetStrict right left tag).apply reads).trans (congrArg finish.apply chose))

theorem witnessHomotopy_lower :
    (witnessHomotopy right left tag chosen).thenMap (endpoint _ false) = Map.identityMap _ := by
  apply Map.equal_of_apply_eq
  intro d point
  let remembered := (rememberChoice right left tag).apply point
  exact ((forgetChoice right left tag).natural
    ((coherentMotion (alongTag right tag) (requested left) chosen).apply remembered) (CubeSub.close false)).trans
    (congrArg (forgetChoice right left tag).apply (congrArg (fun map => map.apply remembered)
      (coherentMotion_lower (alongTag right tag) (requested left) chosen)))

theorem witnessHomotopy_upper :
    (witnessHomotopy right left tag chosen).thenMap (endpoint _ true) =
      (strictify right left tag chosen).thenMap (embed right left) := by
  apply Map.equal_of_apply_eq
  intro d point
  let remembered := (rememberChoice right left tag).apply point
  exact ((forgetChoice right left tag).natural
    ((coherentMotion (alongTag right tag) (requested left) chosen).apply remembered) (CubeSub.close true)).trans
    ((congrArg (forgetChoice right left tag).apply (congrArg (fun map => map.apply remembered)
      (coherentMotion_upper (alongTag right tag) (requested left) chosen))).trans
      (congrArg (fun map => map.apply ((rectify (alongTag right tag) (requested left) chosen).apply remembered))
        (forget_embed right left tag)))

end
end NatCubical.Glue.Sections.SignatureNativeTaggedRightDeformation

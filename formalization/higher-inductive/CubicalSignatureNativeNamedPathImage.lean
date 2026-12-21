import CubicalSignatureNativeUniformNameMotion

namespace NatCubical.Glue.Sections.SignatureNativeNamedPathImage

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeUniformNameMotion (LiftsUniform change_restriction endpointRequest trajectory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths)
open BrownMappingPathFibration (relativeEndsMap)

universe u

noncomputable section

variable {S A : Context.{u}} (name : Map S A)

/-- The literal image of the whole name, including its restrictions
    along every original cube substitution. -/
def Image : Context.{u} where
  At d := {value : A.At d // ∃ point : S.At d, name.apply point = value}
  restrict value sub := ⟨A.restrict value.val sub, value.property.elim fun point reads =>
    ⟨S.restrict point sub, (name.natural point sub).symm.trans (congrArg (fun x => A.restrict x sub) reads)⟩⟩
  identity value := Subtype.ext (A.identity value.val)
  compose value first next := Subtype.ext (A.compose value.val first next)
  congruent value _ _ same := Subtype.ext (A.congruent value.val same)

def inclusion : Map (Image name) A := ⟨Subtype.val, fun _ _ => rfl⟩

def onto : Map S (Image name) where
  apply point := ⟨name.apply point, ⟨point, rfl⟩⟩
  natural point sub := Subtype.ext (name.natural point sub)

theorem surjective (d : Nat) : Function.Surjective (@(onto name).apply d) :=
  fun value => value.property.elim fun point reads => ⟨point, Subtype.ext reads⟩

variable {T : Context.{u}} (read : Map S T)
  (saturates : ∀ {d} {left right : S.At d}, name.apply left = name.apply right → read.apply left = read.apply right)

private abbrev preimage {d : Nat} (value : (Image name).At d) : S.At d := Classical.choose value.property

private theorem preimage_reads {d : Nat} (value : (Image name).At d) :
    name.apply (preimage name value) = value.val :=
  Classical.choose_spec value.property

/-- Any observation that agrees on the actual fibres of the name
    descends uniquely through its image. -/
def descend : Map (Image name) T where
  apply value := read.apply (preimage name value)
  natural value sub := (read.natural (preimage name value) sub).trans (saturates
    ((name.natural (preimage name value) sub).symm.trans
      ((congrArg (fun x => A.restrict x sub) (preimage_reads name value)).trans
        (preimage_reads name ((Image name).restrict value sub)).symm)))

theorem descend_reads : (onto name).thenMap (descend name read saturates) = read :=
  Map.equal_of_apply_eq fun point => saturates (preimage_reads name ((onto name).apply point))

theorem equal_of_onto {first next : Map (Image name) T}
    (same : (onto name).thenMap first = (onto name).thenMap next) : first = next := by
  apply Map.equal_of_apply_eq
  intro d value
  obtain ⟨point, rfl⟩ := surjective name d value
  exact congrArg (fun map => map.apply point) same

section Motion

variable {E B : Context.{u}} {over : Map E B} (parameter : Map A B)
  (motion : RelativeMapHomotopy (name.thenMap parameter) over)
  (saturatesMotion : ∀ {d} {left right : S.At d}, name.apply left = name.apply right → motion.line left = motion.line right)

/-- A relative homotopy descends when its whole line agrees on each
    fibre, with the same base request and both endpoint maps. -/
def descendMotion : RelativeMapHomotopy ((inclusion name).thenMap parameter) over where
  line := (descend name (trajectory motion) saturatesMotion).apply
  natural := (descend name (trajectory motion) saturatesMotion).natural
  lineAt value := (motion.lineAt (preimage name value)).trans
    (congrArg (fun x => B.restrict (parameter.apply x) CubeSub.weaken) (preimage_reads name value))

theorem descendMotion_end (side : Bool) :
    (onto name).thenMap ((descendMotion name parameter motion saturatesMotion).atEnd side).value = (motion.atEnd side).value :=
  Map.equal_of_apply_eq fun point => congrArg (fun value => E.restrict value (CubeSub.close side))
    (congrArg (fun map => map.apply point) (descend_reads name (trajectory motion) saturatesMotion))

end Motion

section Repair

variable {E B : Context.{u}} {over : Map E B} {parameter : Map A B}
  (initial : RelativeMapHomotopy parameter over)
  (motion : RelativeMapHomotopy (name.thenMap (endpointRequest initial)) (relativeEndsMap over))
  (saturatesMotion : ∀ {d} {left right : S.At d}, name.apply left = name.apply right → motion.line left = motion.line right)

include saturatesMotion in
/-- Repair the named restriction using only lifting of the image.
    The same repair works even when the original name identifies
    distinct source cubes. -/
theorem repair (lifting : LiftsUniform (inclusion name)) (kan : Kan Cofibrations.original over)
    (starts : (motion.atEnd false).value = name.thenMap (trajectory initial)) :
    ∃ next : RelativeMapHomotopy parameter over,
      (∀ side, (next.atEnd side).value = (initial.atEnd side).value) ∧
        name.thenMap (trajectory next) = (motion.atEnd true).value := by
  let throughImage := descendMotion name (endpointRequest initial) motion saturatesMotion
  have lower : (throughImage.atEnd false).value = (inclusion name).thenMap (trajectory initial) :=
    equal_of_onto name ((descendMotion_end name (endpointRequest initial) motion saturatesMotion false).trans starts)
  obtain ⟨next, sides, face⟩ :=
    change_restriction (inclusion name) initial throughImage lower lifting kan
  exact ⟨next, sides, (congrArg (onto name).thenMap face).trans
    (descendMotion_end name (endpointRequest initial) motion saturatesMotion true)⟩

end Repair

end

end NatCubical.Glue.Sections.SignatureNativeNamedPathImage

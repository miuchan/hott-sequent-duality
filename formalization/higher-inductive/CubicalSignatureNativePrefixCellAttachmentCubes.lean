import CubicalSignatureNativePrefixCellAttachment
import CubicalSignatureNativePrefixSignedClockSystems

namespace NatCubical.Glue.Sections.SignatureNativePrefixCellAttachmentCubes

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixCellAttachment (Identify pushout seed cell glue descend over)
open SignatureNativePrefixRelativeMapSpaces (Product tensor fst ParameterMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

variable {K D S : Context.{u}} (includeGuard : Map K D) (boundary : Map K S) (Q : Context.{u})

abbrev pushed := pushout (tensor includeGuard (Map.identityMap Q)) (tensor boundary (Map.identityMap Q))

private theorem fits : (tensor boundary (Map.identityMap Q)).thenMap (tensor (seed includeGuard boundary) (Map.identityMap Q)) =
    (tensor includeGuard (Map.identityMap Q)).thenMap (tensor (cell includeGuard boundary) (Map.identityMap Q)) :=
  Map.equal_of_apply_eq fun point => Prod.ext (congrArg (fun map => map.apply point.1) (glue includeGuard boundary)) rfl

private def forward : Map (pushed includeGuard boundary Q) (Product (pushout includeGuard boundary) Q) :=
  descend (tensor includeGuard (Map.identityMap Q)) (tensor boundary (Map.identityMap Q))
    (tensor (seed includeGuard boundary) (Map.identityMap Q)) (tensor (cell includeGuard boundary) (Map.identityMap Q))
    (fits includeGuard boundary Q)

private def backward : Map (Product (pushout includeGuard boundary) Q) (pushed includeGuard boundary Q) where
  apply {d} point := Quot.lift (fun site : S.At d ⊕ D.At d =>
    match site with
    | .inl value => Quot.mk _ (Sum.inl (value, point.2))
    | .inr value => Quot.mk _ (Sum.inr (value, point.2))) (fun _ _ same => by
      cases same with
      | guard original =>
        exact Quot.sound (Identify.guard (includeGuard := tensor includeGuard (Map.identityMap Q))
          (boundary := tensor boundary (Map.identityMap Q)) (original, point.2))) point.1
  natural point sub := by
    rcases point with ⟨attached, parameter⟩
    induction attached using Quot.ind with
    | mk site => cases site <;> rfl

/-- Keeping an arbitrary parameter commutes strictly with the cubical
    pushout. Both maps keep the actual parameter cube. -/
def productIso : Iso (pushed includeGuard boundary Q) (Product (pushout includeGuard boundary) Q) where
  forward := forward includeGuard boundary Q
  backward := backward includeGuard boundary Q
  backward_forward point := by
    induction point using Quot.ind with
    | mk site => cases site <;> rfl
  forward_backward point := by
    rcases point with ⟨attached, parameter⟩
    induction attached using Quot.ind with
    | mk site => cases site <;> rfl

theorem parameter_seed : (seed (tensor includeGuard (Map.identityMap Q)) (tensor boundary (Map.identityMap Q))).thenMap
    (productIso includeGuard boundary Q).forward = tensor (seed includeGuard boundary) (Map.identityMap Q) := rfl

theorem parameter_cell : (cell (tensor includeGuard (Map.identityMap Q)) (tensor boundary (Map.identityMap Q))).thenMap
    (productIso includeGuard boundary Q).forward = tensor (cell includeGuard boundary) (Map.identityMap Q) := rfl

section Maps

variable {E : Context.{u}} (old : Map (Product S Q) E) (added : Map (Product D Q) E)
  (agrees : (tensor boundary (Map.identityMap Q)).thenMap old = (tensor includeGuard (Map.identityMap Q)).thenMap added)

def descendProduct : Map (Product (pushout includeGuard boundary) Q) E :=
  (productIso includeGuard boundary Q).backward.thenMap
    (descend (tensor includeGuard (Map.identityMap Q)) (tensor boundary (Map.identityMap Q)) old added agrees)

theorem descendProduct_seed : (tensor (seed includeGuard boundary) (Map.identityMap Q)).thenMap
    (descendProduct includeGuard boundary Q old added agrees) = old := rfl

theorem descendProduct_cell : (tensor (cell includeGuard boundary) (Map.identityMap Q)).thenMap
    (descendProduct includeGuard boundary Q old added agrees) = added := rfl

theorem product_ext {first next : Map (Product (pushout includeGuard boundary) Q) E}
    (onSeed : (tensor (seed includeGuard boundary) (Map.identityMap Q)).thenMap first =
      (tensor (seed includeGuard boundary) (Map.identityMap Q)).thenMap next)
    (onCell : (tensor (cell includeGuard boundary) (Map.identityMap Q)).thenMap first =
      (tensor (cell includeGuard boundary) (Map.identityMap Q)).thenMap next) : first = next := by
  apply Map.equal_of_apply_eq
  rintro d ⟨source, parameter⟩
  induction source using Quot.ind with
  | mk site =>
    cases site with
    | inl site => exact congrArg (fun map => map.apply (site, parameter)) onSeed
    | inr site => exact congrArg (fun map => map.apply (site, parameter)) onCell

variable {R : Context.{u}} (change : Map R Q)

include agrees in
private theorem reindex_eq :
    (tensor boundary (Map.identityMap R)).thenMap ((tensor (Map.identityMap S) change).thenMap old) =
      (tensor includeGuard (Map.identityMap R)).thenMap ((tensor (Map.identityMap D) change).thenMap added) :=
  congrArg (tensor (Map.identityMap K) change).thenMap agrees

theorem descendProduct_reindex :
    (tensor (Map.identityMap (pushout includeGuard boundary)) change).thenMap (descendProduct includeGuard boundary Q old added agrees) =
      descendProduct includeGuard boundary R ((tensor (Map.identityMap S) change).thenMap old)
        ((tensor (Map.identityMap D) change).thenMap added) (reindex_eq includeGuard boundary Q old added agrees change) := by
  apply product_ext includeGuard boundary R <;> rfl

end Maps

section Relative

variable {A E : Context.{u}} (overS : Map S A) (overD : Map D A)
  (fits : boundary.thenMap overS = includeGuard.thenMap overD) (target : Map E A)

/-- Relative maps from a whole parameterized attachment correspond to the
    two maps on the seed and cell agreeing on the actual guard. -/
structure BoundaryMaps where
  old : ParameterMap (K := Q) overS target
  added : ParameterMap (K := Q) overD target
  agrees : (tensor boundary (Map.identityMap Q)).thenMap old.val =
    (tensor includeGuard (Map.identityMap Q)).thenMap added.val

namespace BoundaryMaps

variable {overS overD target}

def read (map : ParameterMap (K := Q) (over includeGuard boundary overS overD fits) target) :
    BoundaryMaps includeGuard boundary Q overS overD target where
  old := ⟨(tensor (seed includeGuard boundary) (Map.identityMap Q)).thenMap map.val,
    congrArg (tensor (seed includeGuard boundary) (Map.identityMap Q)).thenMap map.property⟩
  added := ⟨(tensor (cell includeGuard boundary) (Map.identityMap Q)).thenMap map.val,
    congrArg (tensor (cell includeGuard boundary) (Map.identityMap Q)).thenMap map.property⟩
  agrees := congrArg (fun move => move.thenMap map.val) (SignatureNativePrefixCellAttachmentCubes.fits includeGuard boundary Q)

def name (faces : BoundaryMaps includeGuard boundary Q overS overD target) :
    ParameterMap (K := Q) (over includeGuard boundary overS overD fits) target :=
  ⟨descendProduct includeGuard boundary Q faces.old.val faces.added.val faces.agrees,
    product_ext includeGuard boundary Q faces.old.property faces.added.property⟩

theorem read_name (faces : BoundaryMaps includeGuard boundary Q overS overD target) :
    read includeGuard boundary Q fits (name includeGuard boundary Q fits faces) = faces := by
  cases faces
  rfl

theorem name_read (map : ParameterMap (K := Q) (over includeGuard boundary overS overD fits) target) :
    name includeGuard boundary Q fits (read includeGuard boundary Q fits map) = map :=
  Subtype.ext (product_ext includeGuard boundary Q rfl rfl)

end BoundaryMaps

end Relative

section Ranks

open BoundSides (CubeSub)
open SignatureAlgebraMapCubes (Parameters forget time)
open SignatureNativePrefixSignedClockSystems (ClockCube)
open SignatureNativePrefixRelativeMapSpaces (Space parameterInclusion)

variable {A E : Context.{u}} (overS : Map S A) (overD : Map D A)
  (fits : boundary.thenMap overS = includeGuard.thenMap overD) (target : Map E A)

private def liftClock (T : Context.{u}) (rank : Nat) : Map (Parameters T rank) (Product T (ClockCube.{u} rank)) :=
  ⟨fun point => (point.1, ⟨point.2⟩), fun _ _ => rfl⟩

private def dropClock (T : Context.{u}) (rank : Nat) : Map (Product T (ClockCube.{u} rank)) (Parameters T rank) :=
  ⟨fun point => (point.1, point.2.down), fun _ _ => rfl⟩

structure CubeBoundary (rank : Nat) where
  old : (Space overS target).At rank
  added : (Space overD target).At rank
  agrees : (parameterInclusion boundary rank).thenMap old.val = (parameterInclusion includeGuard rank).thenMap added.val

namespace CubeBoundary

variable {overS overD target} {rank : Nat}

theorem ext {first next : CubeBoundary includeGuard boundary overS overD target rank}
    (old : first.old = next.old) (added : first.added = next.added) : first = next := by
  cases first
  cases next
  cases old
  cases added
  rfl

def read (cube : (Space (over includeGuard boundary overS overD fits) target).At rank) :
    CubeBoundary includeGuard boundary overS overD target rank where
  old := ⟨(parameterInclusion (seed includeGuard boundary) rank).thenMap cube.val,
    congrArg (parameterInclusion (seed includeGuard boundary) rank).thenMap cube.property⟩
  added := ⟨(parameterInclusion (cell includeGuard boundary) rank).thenMap cube.val,
    congrArg (parameterInclusion (cell includeGuard boundary) rank).thenMap cube.property⟩
  agrees := Map.equal_of_apply_eq fun point => congrArg cube.val.apply (Prod.ext
    (congrArg (fun move => move.apply point.1) (glue includeGuard boundary)) rfl)

def name (faces : CubeBoundary includeGuard boundary overS overD target rank) :
    (Space (over includeGuard boundary overS overD fits) target).At rank :=
  let parameter := ClockCube.{u} rank
  let old := (dropClock S rank).thenMap faces.old.val
  let added := (dropClock D rank).thenMap faces.added.val
  let original : BoundaryMaps includeGuard boundary parameter overS overD target :=
    ⟨⟨old, congrArg (dropClock S rank).thenMap faces.old.property⟩,
      ⟨added, congrArg (dropClock D rank).thenMap faces.added.property⟩,
      congrArg (dropClock K rank).thenMap faces.agrees⟩
  let assigned := BoundaryMaps.name includeGuard boundary parameter fits original
  ⟨(liftClock (pushout includeGuard boundary) rank).thenMap assigned.val,
    congrArg (liftClock (pushout includeGuard boundary) rank).thenMap assigned.property⟩

theorem read_name (faces : CubeBoundary includeGuard boundary overS overD target rank) :
    read includeGuard boundary fits (name includeGuard boundary fits faces) = faces := by
  cases faces
  rfl

theorem name_read (cube : (Space (over includeGuard boundary overS overD fits) target).At rank) :
    name includeGuard boundary fits (read includeGuard boundary fits cube) = cube := by
  apply Subtype.ext
  apply Map.equal_of_apply_eq
  rintro d ⟨source, clock⟩
  induction source using Quot.ind with
  | mk site => cases site <;> rfl

def restrict (faces : CubeBoundary includeGuard boundary overS overD target rank) {d : Nat} (sub : CubeSub rank d) :
    CubeBoundary includeGuard boundary overS overD target d :=
  ⟨(Space overS target).restrict faces.old sub, (Space overD target).restrict faces.added sub,
    congrArg (time K sub).thenMap faces.agrees⟩

end CubeBoundary

def cubeBoundaries : Context.{u} where
  At := CubeBoundary includeGuard boundary overS overD target
  restrict := fun {_ _} faces sub => CubeBoundary.restrict includeGuard boundary faces sub
  identity point := CubeBoundary.ext includeGuard boundary ((Space overS target).identity point.old)
    ((Space overD target).identity point.added)
  compose point first next := CubeBoundary.ext includeGuard boundary ((Space overS target).compose point.old first next)
    ((Space overD target).compose point.added first next)
  congruent := fun {_ _} point {before after} same => CubeBoundary.ext includeGuard boundary
    (first := CubeBoundary.restrict includeGuard boundary point before)
    (next := CubeBoundary.restrict includeGuard boundary point after)
    ((Space overS target).congruent point.old same) ((Space overD target).congruent point.added same)

/-- At every rank the actual relative mapping cube is exactly its pair
    of named component maps with the original guard equation. -/
def relativeIso : Iso (Space (over includeGuard boundary overS overD fits) target)
    (cubeBoundaries includeGuard boundary overS overD target) where
  forward := ⟨CubeBoundary.read includeGuard boundary fits, fun _ _ => CubeBoundary.ext includeGuard boundary rfl rfl⟩
  backward := ⟨CubeBoundary.name includeGuard boundary fits, fun point sub => by
    have readSame := (CubeBoundary.read_name includeGuard boundary fits
      (CubeBoundary.restrict includeGuard boundary point sub)).symm
    have original := congrArg (fun a => CubeBoundary.restrict includeGuard boundary a sub)
      (CubeBoundary.read_name includeGuard boundary fits point)
    have transposed : CubeBoundary.read includeGuard boundary fits
        ((Space (over includeGuard boundary overS overD fits) target).restrict (CubeBoundary.name includeGuard boundary fits point) sub) =
      CubeBoundary.restrict includeGuard boundary (CubeBoundary.read includeGuard boundary fits
        (CubeBoundary.name includeGuard boundary fits point)) sub := CubeBoundary.ext includeGuard boundary rfl rfl
    exact (CubeBoundary.name_read includeGuard boundary fits _).symm.trans
      (congrArg (CubeBoundary.name includeGuard boundary fits) (transposed.trans (original.trans readSame))) |>.trans
        (CubeBoundary.name_read includeGuard boundary fits _)⟩
  backward_forward := CubeBoundary.name_read includeGuard boundary fits
  forward_backward := CubeBoundary.read_name includeGuard boundary fits

end Ranks

end
end NatCubical.Glue.Sections.SignatureNativePrefixCellAttachmentCubes

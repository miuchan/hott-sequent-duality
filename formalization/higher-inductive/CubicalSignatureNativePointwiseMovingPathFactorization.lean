import CubicalSignatureNativePointwiseKanPullback
import CubicalSignatureNativePointwiseWholePathKan
import CubicalSignatureKaposiKovacsDisplayedMotiveChange

namespace NatCubical.Glue.Sections.SignatureNativePointwiseMovingPathFactorization

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths applyPaths endpoint)
open SignatureNativePointwiseKanPullback (firstLeg nextLeg first_preserves next_preserves)

universe u

variable {A B Q E F : Presheaf.{u}} {p : Map E A} {q : Map F B} {f : Map A B}
  (move : FamilyMap p q f) (source : Map Q A) (motion : Map Q (paths B))
  (lower : motion.thenMap (endpoint B false) = source.thenMap f)

private abbrev fromSource := move.pullbackChange source (source.thenMap f) (Map.identityMap Q) rfl

private abbrev fromPath := (SignatureNativePointwiseWholePathKan.evaluate q false).pullbackChange
  motion (source.thenMap f) (Map.identityMap Q) lower

/-- Members of the moving factor retain a source value and a whole
    target path with the prescribed base path and lower value. -/
abbrev Total := SignatureNativePointwiseKanPullback.Carrier (fromSource move source) (fromPath (q := q) source motion lower)

abbrev project := SignatureNativePointwiseKanPullback.over (fromSource move source) (fromPath (q := q) source motion lower)

abbrev first := (firstLeg (fromSource move source) (fromPath (q := q) source motion lower)).thenFamily (p.pullbackFamilyMap source)

abbrev trajectory := (nextLeg (fromSource move source) (fromPath (q := q) source motion lower)).thenFamily
  ((applyPaths q).pullbackFamilyMap motion)

abbrev last := (trajectory move source motion lower).thenFamily (SignatureNativePointwiseWholePathKan.evaluate q true)

variable (pKan : Kan Cofibrations.original p) (qKan : Kan Cofibrations.original q)
  (keeps : move.Preserves pKan qKan)

private abbrev sourceKan := (p.pullbackLift source).liftKan pKan
private abbrev pathsKan := SignatureNativePointwiseWholePathKan.chosen q qKan
private abbrev motionKan := ((applyPaths q).pullbackLift motion).liftKan (pathsKan qKan)
private abbrev commonKan := (q.pullbackLift (source.thenMap f)).liftKan qKan
include keeps in
private theorem sourceKeeps : (fromSource move source).Preserves (sourceKan source pKan) (commonKan source qKan) :=
  FamilyMap.pullbackChange_preserves move source (source.thenMap f) (Map.identityMap Q) rfl keeps
private theorem motionKeeps : (fromPath (q := q) source motion lower).Preserves (motionKan motion qKan) (commonKan source qKan) :=
  FamilyMap.pullbackChange_preserves (SignatureNativePointwiseWholePathKan.evaluate q false)
    motion (source.thenMap f) (Map.identityMap Q) lower (SignatureNativePointwiseWholePathKan.evaluate_preserves q qKan false)

/-- Choose composition on the source point and on the entire target
    path, then use their strict agreement at the lower endpoint. -/
abbrev chosen := SignatureNativePointwiseKanPullback.chosen
  (fromSource move source) (fromPath (q := q) source motion lower) (sourceKan source pKan) (motionKan motion qKan)
  (commonKan source qKan) (sourceKeeps move source pKan qKan keeps) (motionKeeps source motion lower qKan)

/-- The moving factor keeps the original source operations, without
    modifying its previously chosen absolute structure. -/
theorem first_preserves :
    (first move source motion lower).Preserves (chosen move source motion lower pKan qKan keeps) pKan :=
  FamilyMap.Preserves.thenFamily
    (SignatureNativePointwiseKanPullback.first_preserves (fromSource move source) (fromPath (q := q) source motion lower)
      (sourceKan source pKan) (motionKan motion qKan) (commonKan source qKan)
      (sourceKeeps move source pKan qKan keeps) (motionKeeps source motion lower qKan))
    ((p.pullbackLift source).liftKan_preserves pKan)

/-- The operation preserves the entire target trace at once. -/
theorem trajectory_preserves :
    (trajectory move source motion lower).Preserves (chosen move source motion lower pKan qKan keeps) (pathsKan qKan) :=
  FamilyMap.Preserves.thenFamily
    (next_preserves (fromSource move source) (fromPath (q := q) source motion lower)
      (sourceKan source pKan) (motionKan motion qKan) (commonKan source qKan)
      (sourceKeeps move source pKan qKan keeps) (motionKeeps source motion lower qKan))
    (((applyPaths q).pullbackLift motion).liftKan_preserves (pathsKan qKan))

/-- The actual last endpoint also preserves the original target operation. -/
theorem last_preserves :
    (last move source motion lower).Preserves (chosen move source motion lower pKan qKan keeps) qKan :=
  FamilyMap.Preserves.thenFamily (trajectory_preserves move source motion lower pKan qKan keeps)
    (SignatureNativePointwiseWholePathKan.evaluate_preserves q qKan true)

theorem relative_joint {d : Nat} {a b : (Total move source motion lower).At d}
    (index : (project move source motion lower).apply a = (project move source motion lower).apply b)
    (value : (first move source motion lower).value.apply a = (first move source motion lower).value.apply b)
    (path : (trajectory move source motion lower).value.apply a = (trajectory move source motion lower).value.apply b) : a = b := by
  have base (c : (Total move source motion lower).At d) : c.val.2.val.1 = c.val.1.val.1 :=
    congrArg (fun point => point.val.1) c.property
  exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext index value))
    (Subtype.ext (Prod.ext ((base a).trans (index.trans (base b).symm)) path)))

section Into

variable {N R : Presheaf.{u}} {n : Map N R} {a : Map R Q}
  (map : FamilyMap n (project move source motion lower) a) (given : Kan Cofibrations.original n)

/-- A map into the moving factor preserves its choice if its exact
    source value and whole path components preserve theirs. -/
theorem jointly_preserves
    (left : (map.thenFamily (first move source motion lower)).Preserves given pKan)
    (trace : (map.thenFamily (trajectory move source motion lower)).Preserves given (pathsKan qKan)) :
    map.Preserves given (chosen move source motion lower pKan qKan keeps) := by
  intro d box ok
  apply relative_joint move source motion lower
  · exact (map.over (given.compose box ok)).trans ((congrArg a.apply (given.atUpper box ok)).trans
      ((map.mapBox_upper box).trans ((chosen move source motion lower pKan qKan keeps).atUpper _ ok).symm))
  · exact (left box ok).trans (pKan.compose_equal (FamilyMap.mapBox_then map (first move source motion lower) box) _ _)
      |>.trans (first_preserves move source motion lower pKan qKan keeps (map.mapBox box) ok).symm
  · exact (trace box ok).trans ((pathsKan qKan).compose_equal (FamilyMap.mapBox_then map (trajectory move source motion lower) box) _ _)
      |>.trans (trajectory_preserves move source motion lower pKan qKan keeps (map.mapBox box) ok).symm

end Into

end NatCubical.Glue.Sections.SignatureNativePointwiseMovingPathFactorization

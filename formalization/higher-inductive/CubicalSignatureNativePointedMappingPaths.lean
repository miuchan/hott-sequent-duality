import CubicalSignatureNativePointedRoofs
import CubicalSignatureNativeUniverseMappingPaths

namespace NatCubical.Glue.Sections.SignatureNativePointedMappingPaths

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseMappingPaths
  (literal unpack pack pack_unpack model model_family readTriples nameTriples triples first last
    nativeFirst nativeLast nativeFirstUniform trajectory trajectory_last)
open SignatureNativePointedRoofs (Model Arrow Marked Roof Refinement)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (ContractedFibres)

universe u

noncomputable section

section Geometry

variable {B P : Context.{u}} {X Y : Fibrant.{u+1,u} B}
  (f : SignatureNativeUniverseRoofs.Arrow X Y)
  (base : Map P B) (start : Map P X.family.total)
  (atStart : start.thenMap X.family.projection = base)
  (h : RelativeMapHomotopy base Y.family.projection)
  (lower : (h.atEnd false).value = start.thenMap f.value)

private def literalMap : Map P (literal f) where
  apply point := ⟨(start.apply point, h.line point),
    Subtype.ext (Prod.ext
      (congrArg (fun name => name.apply point) lower)
      ((h.lineAt point).trans (congrArg (fun name => B.restrict (name.apply point) CubeSub.weaken) atStart.symm)))⟩
  natural point sub := Subtype.ext (Prod.ext (start.natural point sub) (h.natural point sub))

private def retagFamily {S T : Fibrant.{u+1,u} B} (same : S = T) :
    SignatureNativeUniverseRoofs.Arrow S T := by
  cases same
  exact FamilyMap.identityFamily S.family.projection

private theorem retag_cancel {S T : Fibrant.{u+1,u} B} (same : S = T) {d : Nat} (point : S.family.total.At d) :
    (retagFamily same.symm).value.apply ((retagFamily same).value.apply point) = point := by
  cases same
  rfl

private theorem read_name_triples {d : Nat} (point : (triples f).family.total.At d) :
    (readTriples f).value.apply ((nameTriples f).value.apply point) = point :=
  retag_cancel (model_family f).symm point

/-- Name a coherent line with its actual source value in the existing
small native mapping-path model. -/
def factor : Map P (model f).family.family.total :=
  (literalMap f base start atStart h lower).thenMap ((unpack f).thenMap (nameTriples f).value)

private theorem factor_unpack {d : Nat} (point : P.At d) :
    (readTriples f).value.apply ((factor f base start atStart h lower).apply point) =
      (unpack f).apply ((literalMap f base start atStart h lower).apply point) :=
  read_name_triples f _

theorem factor_first :
    (factor f base start atStart h lower).thenMap (nativeFirst f).value = start := by
  apply Map.equal_of_apply_eq
  intro d point
  refine (congrArg (first f).value.apply (factor_unpack f base start atStart h lower point)).trans ?_
  exact congrArg (fun value : (literal f).At d => value.val.1)
    (pack_unpack f ((literalMap f base start atStart h lower).apply point))

theorem factor_trajectory {d : Nat} (point : P.At d) :
    (trajectory f).line ((readTriples f).value.apply ((factor f base start atStart h lower).apply point)) = h.line point :=
  (congrArg (trajectory f).line (factor_unpack f base start atStart h lower point)).trans
    (congrArg (fun value : (literal f).At d => value.val.2)
      (pack_unpack f ((literalMap f base start atStart h lower).apply point)))

theorem factor_last :
    (factor f base start atStart h lower).thenMap (nativeLast f).value = (h.atEnd true).value := by
  apply Map.equal_of_apply_eq
  intro d point
  refine (congrArg (fun name => name.value.apply
    ((readTriples f).value.apply ((factor f base start atStart h lower).apply point))) (trajectory_last f).symm).trans ?_
  exact congrArg (fun cube => Y.family.total.restrict cube (CubeSub.close true)) (factor_trajectory f base start atStart h lower point)

theorem factor_over :
    (factor f base start atStart h lower).thenMap (model f).over = base := by
  apply Map.equal_of_apply_eq
  intro d point
  exact ((nativeFirst f).over ((factor f base start atStart h lower).apply point)).symm.trans
    ((congrArg (fun name => X.family.projection.apply (name.apply point)) (factor_first f base start atStart h lower)).trans
      (congrArg (fun name => name.apply point) atStart))

/-- A comparison of the actual source maps and complete path cubes suffices
to compare the maps into the named factorization. -/
theorem factor_along {Q : Context.{u}} (probe : Map Q P)
    (nextBase : Map Q B) (nextStart : Map Q X.family.total) (atNext : nextStart.thenMap X.family.projection = nextBase)
    (nextLine : RelativeMapHomotopy nextBase Y.family.projection)
    (nextLower : (nextLine.atEnd false).value = nextStart.thenMap f.value)
    (names : probe.thenMap start = nextStart)
    (lines : ∀ {d}, (point : Q.At d) → h.line (probe.apply point) = nextLine.line point) :
    probe.thenMap (factor f base start atStart h lower) = factor f nextBase nextStart atNext nextLine nextLower := by
  apply Map.equal_of_apply_eq
  intro d point
  apply congrArg ((unpack f).thenMap (nameTriples f).value).apply
  exact Subtype.ext (Prod.ext (congrArg (fun name => name.apply point) names) (lines point))

end Geometry

section Pointed

variable {B : Context.{u}} {source target : Model B}

private theorem point_section (model : Model B) :
    model.point.thenMap model.family.family.projection = Map.identityMap B :=
  Map.equal_of_apply_eq model.sectionAt

/-- A decoded native map together with a whole vertical path from the
image of the distinguished point to the distinguished target point. -/
structure CoherentMap (source target : Model B) where
  arrow : SignatureNativeUniverseRoofs.Arrow source.family target.family
  homotopy : RelativeMapHomotopy (Map.identityMap B) target.family.family.projection
  lower : (homotopy.atEnd false).value = source.point.thenMap arrow.value
  upper : (homotopy.atEnd true).value = target.point

namespace CoherentMap

variable (value : CoherentMap source target)

def apex : Model B where
  family := (model value.arrow).family
  point := factor value.arrow (Map.identityMap B) source.point (point_section source) value.homotopy value.lower
  sectionAt point := congrArg (fun name => name.apply point)
    (factor_over value.arrow (Map.identityMap B) source.point (point_section source) value.homotopy value.lower)

def left : Arrow value.apex source :=
  ⟨nativeFirst value.arrow, factor_first value.arrow (Map.identityMap B) source.point (point_section source) value.homotopy value.lower⟩

def right : Arrow value.apex target :=
  ⟨nativeLast value.arrow, (factor_last value.arrow (Map.identityMap B) source.point (point_section source)
    value.homotopy value.lower).trans value.upper⟩

theorem left_marked : Marked value.left := ⟨nativeFirstUniform value.arrow⟩

/-- The actual mapping-path apex keeps the chosen pointed coherence.
Its projections now preserve the two points strictly. -/
def toRoof : Roof source target := ⟨value.apex, value.left, value.right, value.left_marked⟩

theorem point_trajectory {d : Nat} (point : B.At d) :
    (trajectory value.arrow).line ((readTriples value.arrow).value.apply (value.apex.point.apply point)) =
      value.homotopy.line point :=
  factor_trajectory value.arrow (Map.identityMap B) source.point (point_section source) value.homotopy value.lower point

end CoherentMap

end Pointed

section Reverse

variable {B : Context.{u}} {source target : Model B} (roof : Roof source target)

private def fibres : ContractedFibres roof.left.value.value :=
  (Classical.choice roof.cover).contractedFibres

/-- The underlying map of the roof is the read of the original right
leg along the chosen unpointed section of the marked left leg. -/
def selectedArrow : SignatureNativeUniverseRoofs.Arrow source.family target.family :=
  (SignatureNativeUniverseRoofs.markedSection roof.left.value roof.cover).thenFamily roof.right.value

/-- Apply the actual right leg to the chosen vertical contraction in
the entire source apex. The line lies over the same base cube. -/
def roofTrajectory : RelativeMapHomotopy roof.apex.family.family.projection target.family.family.projection where
  line point := roof.right.value.value.apply ((fibres roof).line point)
  lineAt point := by
    let left := roof.left.value
    let right := roof.right.value
    let fibreLine := (fibres roof).line point
    exact (right.over fibreLine).trans ((left.over fibreLine).symm.trans
      ((congrArg source.family.family.projection.apply ((fibres roof).overLine point)).trans
        ((source.family.family.projection.natural (left.value.apply point) CubeSub.weaken).symm.trans
          (congrArg (fun base => B.restrict base CubeSub.weaken) (left.over point)))))
  natural point sub := (roof.right.value.value.natural ((fibres roof).line point) sub.lift).trans
    (congrArg roof.right.value.value.apply ((fibres roof).natural point sub))

theorem roofTrajectory_lower :
    ((roofTrajectory roof).atEnd false).value = roof.left.value.value.thenMap (selectedArrow roof).value := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (roof.right.value.value.natural ((fibres roof).line point) (CubeSub.close false)).trans
    (congrArg roof.right.value.value.apply ((fibres roof).lower point))

theorem roofTrajectory_upper :
    ((roofTrajectory roof).atEnd true).value = roof.right.value.value := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (roof.right.value.value.natural ((fibres roof).line point) (CubeSub.close true)).trans
    (congrArg roof.right.value.value.apply ((fibres roof).upper point))

private def atPoint : RelativeMapHomotopy (Map.identityMap B) target.family.family.projection where
  line point := (roofTrajectory roof).line (roof.apex.point.apply point)
  lineAt point := ((roofTrajectory roof).lineAt (roof.apex.point.apply point)).trans
    (congrArg (fun base => B.restrict base CubeSub.weaken) (roof.apex.sectionAt point))
  natural point sub := ((roofTrajectory roof).natural (roof.apex.point.apply point) sub).trans
    (congrArg (roofTrajectory roof).line (roof.apex.point.natural point sub))

/-- Read an actual pointed roof as a coherent map. The chosen section
need only preserve the base, and the apex point supplies its coherence. -/
def ofRoof : CoherentMap source target where
  arrow := selectedArrow roof
  homotopy := atPoint roof
  lower := (congrArg roof.apex.point.thenMap (roofTrajectory_lower roof)).trans
    (congrArg (fun name => name.thenMap (selectedArrow roof).value) roof.left.point_eq)
  upper := (congrArg roof.apex.point.thenMap (roofTrajectory_upper roof)).trans roof.right.point_eq

theorem ofRoof_line {d : Nat} (point : B.At d) :
    (ofRoof roof).homotopy.line point =
      roof.right.value.value.apply ((Classical.choice roof.cover).contractedFibres.line (roof.apex.point.apply point)) :=
  rfl

/-- The roof factors through its coherent map's native mapping path by
a strictly pointed arrow, using the whole chosen line at every apex cube. -/
def roofFactor : Arrow roof.apex (ofRoof roof).apex where
  value :=
    ⟨factor (selectedArrow roof) roof.apex.family.family.projection roof.left.value.value
      (Map.equal_of_apply_eq roof.left.value.over) (roofTrajectory roof) (roofTrajectory_lower roof),
      fun point => congrArg (fun name => name.apply point) (factor_over (selectedArrow roof)
        roof.apex.family.family.projection roof.left.value.value (Map.equal_of_apply_eq roof.left.value.over)
        (roofTrajectory roof) (roofTrajectory_lower roof))⟩
  point_eq := factor_along (selectedArrow roof) roof.apex.family.family.projection roof.left.value.value
    (Map.equal_of_apply_eq roof.left.value.over) (roofTrajectory roof) (roofTrajectory_lower roof)
    roof.apex.point (Map.identityMap B) source.point (point_section source)
    (ofRoof roof).homotopy (ofRoof roof).lower roof.left.point_eq (fun _ => rfl)

theorem roofFactor_trajectory {d : Nat} (point : roof.apex.family.family.total.At d) :
    (trajectory (selectedArrow roof)).line
      ((readTriples (selectedArrow roof)).value.apply ((roofFactor roof).value.value.apply point)) =
      (roofTrajectory roof).line point :=
  factor_trajectory (selectedArrow roof) roof.apex.family.family.projection roof.left.value.value
    (Map.equal_of_apply_eq roof.left.value.over) (roofTrajectory roof) (roofTrajectory_lower roof) point

theorem roofFactor_left : (roofFactor roof).thenMap (ofRoof roof).left = roof.left := by
  apply Arrow.ext
  apply FamilyMap.equal_of_value_eq
  intro d point
  exact congrArg (fun name => name.apply point)
    (factor_first (selectedArrow roof) roof.apex.family.family.projection roof.left.value.value
      (Map.equal_of_apply_eq roof.left.value.over) (roofTrajectory roof) (roofTrajectory_lower roof))

theorem roofFactor_right : (roofFactor roof).thenMap (ofRoof roof).right = roof.right := by
  apply Arrow.ext
  apply FamilyMap.equal_of_value_eq
  intro d point
  exact congrArg (fun name => name.apply point)
    ((factor_last (selectedArrow roof) roof.apex.family.family.projection roof.left.value.value
      (Map.equal_of_apply_eq roof.left.value.over) (roofTrajectory roof) (roofTrajectory_lower roof)).trans
        (roofTrajectory_upper roof))

/-- Both triangles are strictly preserved in the original pointed roof category. -/
def toMappingPath : Refinement roof (ofRoof roof).toRoof :=
  ⟨roofFactor roof, roofFactor_left roof, roofFactor_right roof⟩

theorem toMappingPath_represents :
    SignatureHypercoverLocalization.ofRoof (ofRoof roof).toRoof =
      SignatureHypercoverLocalization.ofRoof roof :=
  (SignatureHypercoverLocalization.refine_eq (toMappingPath roof)).symm

end Reverse

end
end NatCubical.Glue.Sections.SignatureNativePointedMappingPaths

import CubicalSignatureNativeCodeLinePathRestrictions

namespace NatCubical.Glue.Sections.SignatureNativeCodeLinePathUniformity

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open SignatureNativeMovingLowerPaths (trajectory nameMap_trajectory lower_reads lowerRequest lowerPack lowerUnpack lowerPack_unpack firstUniform)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths applyPaths endpoint relativeLower relativeLowerUniform)
open SignatureNativeCodeLinePathRestrictions (compare compare_trajectory)

universe u

noncomputable section

variable {S A : Context.{u}} (line : NaturalTypeLine S A) (family : Model A)
  (cap : Map S (line.endType family false).family.total)
  (capAt : cap.thenMap (line.endType family false).family.projection = Map.identityMap S)

private abbrev Lower := (SignatureNativeMovingLowerPaths.model line family cap capAt).family

variable {d : Nat} {extent : Extent d} (site : S.At d)
  (boundary : Partial (Lower line family cap capAt).total extent)
  (onBase : CubeLifting.OnCube (Lower line family cap capAt).projection site boundary)

private abbrev carrierBoundary := CubeLifting.mapPartial (trajectory line family cap) boundary
private abbrev request := (lowerRequest line family cap capAt).apply site

include onBase in
private theorem onRequest :
    CubeLifting.OnCube (relativeLower family.family.projection) (request line family cap capAt site)
      (carrierBoundary line family cap capAt boundary) := by
  intro e probe active
  let piece := boundary.value probe active
  have over : piece.1 = S.restrict site probe := onBase probe active
  apply Subtype.ext
  apply Prod.ext
  · exact (lower_reads line family cap piece).trans
      ((congrArg (fun value => (line.endInclude family false).value.apply (cap.apply value)) over).trans
        (((cap.thenMap (line.endInclude family false).value).natural site probe).symm))
  · exact (congrArg line.line over).trans (line.natural site probe).symm

/-- The actual uniform lift of compact lower-endpoint paths uses this
    ambient box, with the entire prescribed partial trajectory as its wall. -/
def ambientBox : Box family.family.projection d where
  parameter := line.line site
  extent := extent
  cap := (line.endInclude family false).value.apply (cap.apply site)
  side :=
    ⟨(carrierBoundary line family cap capAt boundary).value,
      (carrierBoundary line family cap capAt boundary).natural, (carrierBoundary line family cap capAt boundary).congruent⟩
  capAt := (request line family cap capAt site).property.symm
  sideAt probe active := congrArg (fun r => r.val.2) (onRequest line family cap capAt site boundary onBase probe active)
  lower probe active := congrArg (fun r => r.val.1) (onRequest line family cap capAt site boundary onBase probe active)

theorem uniform_trajectory (allowed : Cofibrations.original.allows extent) :
    (trajectory line family cap).apply
        (((firstUniform line family cap capAt).lifts extent allowed site boundary onBase).value) =
      family.kan.cchmFilling.fill (ambientBox line family cap capAt site boundary onBase) allowed := by
  let physical := (relativeLowerUniform family.family.projection family.kan).lifts extent allowed
    (request line family cap capAt site) (carrierBoundary line family cap capAt boundary)
    (onRequest line family cap capAt site boundary onBase)
  let packed := (⟨(site, physical.value), physical.over⟩ :
    (SignatureNativeMovingLowerPaths.lowerLiteral line family cap capAt).At d)
  change (trajectory line family cap).apply ((lowerUnpack line family cap capAt).apply packed) = physical.value
  exact congrArg (fun point => point.val.2) (lowerPack_unpack line family cap capAt packed)
section Comparison

variable {T B : Context.{u}} (next : NaturalTypeLine T B) (change : Map T S) (along : Map B A)
  (whole : ∀ {d} (point : T.At d), along.apply (next.line point) = line.line (change.apply point))
  (nextCap : Map T (next.endType (family.reindex along) false).family.total)
  (nextAt : nextCap.thenMap (next.endType (family.reindex along) false).family.projection = Map.identityMap T)
  (caps : (nextCap.thenMap (next.endInclude (family.reindex along) false).value).thenMap
      (family.family.reindexFamilyMap along).value = change.thenMap (cap.thenMap (line.endInclude family false).value))

private abbrev lowerMap := compare line next change along whole family cap nextCap capAt nextAt caps

variable {d : Nat} {extent : Extent d} (current : T.At d)
  (provided : Partial (Lower next (family.reindex along) nextCap nextAt).total extent)
  (covers : CubeLifting.OnCube (Lower next (family.reindex along) nextCap nextAt).projection current provided)

private abbrev changedPartial := CubeLifting.mapPartial (lowerMap line family cap capAt next change along whole nextCap nextAt caps).value provided

include covers in
private theorem changed_covers :
    CubeLifting.OnCube (Lower line family cap capAt).projection (change.apply current)
      (changedPartial line family cap capAt next change along whole nextCap nextAt caps provided) :=
  fun probe active =>
    ((lowerMap line family cap capAt next change along whole nextCap nextAt caps).over (provided.value probe active)).trans
      ((congrArg change.apply (covers probe active)).trans (change.natural current probe).symm)

include whole caps in
private theorem ambient_boxes :
    (family.family.reindexFamilyMap along).mapBox (ambientBox next (family.reindex along) nextCap nextAt current provided covers) =
      ambientBox line family cap capAt (change.apply current)
        (changedPartial line family cap capAt next change along whole nextCap nextAt caps provided)
        (changed_covers line family cap capAt next change along whole nextCap nextAt caps current provided covers) := by
  apply Box.ext_components
  · exact whole current
  · rfl
  · exact congrArg (fun map => map.apply current) caps
  · intro e probe before after
    exact (congrArg (fun map => map.apply (provided.value probe before))
      (compare_trajectory line next change along whole family cap nextCap capAt nextAt caps)).symm

/-- The Cartesian comparison carries the original selected uniform
    lift. It preserves the chosen ambient whole filler on every request. -/
theorem compare_uniform (allowed : Cofibrations.original.allows extent) :
    (lowerMap line family cap capAt next change along whole nextCap nextAt caps).value.apply
      (((firstUniform next (family.reindex along) nextCap nextAt).lifts extent allowed current provided covers).value) =
    (((firstUniform line family cap capAt).lifts extent allowed (change.apply current)
      (changedPartial line family cap capAt next change along whole nextCap nextAt caps provided)
      (changed_covers line family cap capAt next change along whole nextCap nextAt caps current provided covers)).value) := by
  let first := (firstUniform next (family.reindex along) nextCap nextAt).lifts extent allowed current provided covers
  let bdy := changedPartial line family cap capAt next change along whole nextCap nextAt caps provided
  let over : CubeLifting.OnCube (Lower line family cap capAt).projection (change.apply current) bdy :=
    changed_covers line family cap capAt next change along whole nextCap nextAt caps current provided covers
  let second := (firstUniform line family cap capAt).lifts extent allowed (change.apply current) bdy over
  let project := lowerMap line family cap capAt next change along whole nextCap nextAt caps
  apply SignatureNativeMovingLowerPaths.ext line family cap
  · exact (project.over first.value).trans ((congrArg change.apply first.over).trans second.over.symm)
  · have chosen := FamilyMap.Preserves.filling (family.family.reindexFamilyMap along) (family.reindex_preserves along) (fun _ => ⟨.literal 0 false, rfl⟩)
        (ambientBox next (family.reindex along) nextCap nextAt current provided covers) allowed
    exact (congrArg (fun map => map.apply first.value)
      (compare_trajectory line next change along whole family cap nextCap capAt nextAt caps)).trans
      ((congrArg (family.family.reindexFamilyMap along).value.apply
        (uniform_trajectory next (family.reindex along) nextCap nextAt current provided covers allowed)).trans
        (chosen.trans ((family.kan.cchmFilling.fill_equal
          (ambient_boxes line family cap capAt next change along whole nextCap nextAt caps current provided covers) allowed allowed).trans
            (uniform_trajectory line family cap capAt (change.apply current) bdy over allowed).symm)))

/-- Passing from the uniform lift to the actual chosen composition is natural
    for this same Cartesian comparison. -/
theorem compare_kan :
    (lowerMap line family cap capAt next change along whole nextCap nextAt caps).Preserves
      (SignatureNativeMovingLowerPaths.model next (family.reindex along) nextCap nextAt).kan
      (SignatureNativeMovingLowerPaths.model line family cap capAt).kan :=
  BrownDenominators.UniformFillers.kan_preserves_of_lifts
    (lowerMap line family cap capAt next change along whole nextCap nextAt caps)
    (firstUniform next (family.reindex along) nextCap nextAt) (firstUniform line family cap capAt)
    (fun allowed current wall named _ =>
      compare_uniform line family cap capAt next change along whole nextCap nextAt caps current wall named allowed)

include whole caps in
/-- The compact fixed-lower family itself strictly commutes with ambient and
    arity base change, including its chosen Kan operation. -/
theorem reindex_model :
    SignatureNativeMovingLowerPaths.model next (family.reindex along) nextCap nextAt =
      (SignatureNativeMovingLowerPaths.model line family cap capAt).reindex change :=
  SignatureNativeCodeLinePathRestrictions.strict_of_preserves
    line next change along whole family cap nextCap capAt nextAt caps
    (compare_kan line family cap capAt next change along whole nextCap nextAt caps)

end Comparison


end
end NatCubical.Glue.Sections.SignatureNativeCodeLinePathUniformity

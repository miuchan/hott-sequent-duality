import CubicalSignatureNativeUniverseMappingPaths
import CubicalSignatureAlgebraMapPathPostcomposition
import CubicalSignatureCarrierAdjointification

namespace NatCubical.Glue.Sections.SignatureNativeRelativeMappingPathContraction

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseMappingPaths (triples first last graph graph_first graph_last trajectory trajectory_first trajectory_last
  firstUniform lastKan literal unpack pack pack_unpack)
open RelativeMapHomotopy (precompose postcomposePath concatenate concatenate_left concatenate_right)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (ContractedFibres UniformFillers)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CarrierAdjointification
  (NaturalPath fibresOfSplitHomotopy)

universe u

noncomputable section

/-- A whole path of natural family maps with both ends specified exactly. -/
structure Path {K S T : Context.{u}} (overS : Map S K) (overT : Map T K) (lower upper : Map S T) where
  whole : RelativeMapHomotopy overS overT
  starts : (whole.atEnd false).value = lower
  ends : (whole.atEnd true).value = upper

namespace Path

variable {K S T R : Context.{u}} {overS : Map S K} {overT : Map T K} {overR : Map R K}
  {lower middle upper : Map S T}

def reverse (path : Path overS overT lower upper) : Path overS overT upper lower where
  whole := path.whole.reverse
  starts := (Map.equal_of_apply_eq fun point => path.whole.reverse_end point false).trans path.ends
  ends := (Map.equal_of_apply_eq fun point => path.whole.reverse_end point true).trans path.starts

def pre (path : Path overS overT lower upper) (map : FamilyMap overR overS (Map.identityMap K)) :
    Path overR overT (map.value.thenMap lower) (map.value.thenMap upper) :=
  let hom := path.whole.precompose map.value
  ⟨⟨hom.line, fun point => (hom.lineAt point).trans (congrArg (fun q => K.restrict q CubeSub.weaken) (map.over point)), hom.natural⟩,
    congrArg map.value.thenMap path.starts, congrArg map.value.thenMap path.ends⟩

def post (path : Path overS overT lower upper) (map : FamilyMap overT overR (Map.identityMap K)) :
    Path overS overR (lower.thenMap map.value) (upper.thenMap map.value) :=
  ⟨postcomposePath map path.whole,
    (congrArg FamilyMap.value (RelativeMapHomotopy.postcomposePath_end map path.whole false)).trans
      (congrArg (fun f => f.thenMap map.value) path.starts),
    (congrArg FamilyMap.value (RelativeMapHomotopy.postcomposePath_end map path.whole true)).trans
      (congrArg (fun f => f.thenMap map.value) path.ends)⟩

def append (kan : Kan Cofibrations.original overT) (left : Path overS overT lower middle)
    (right : Path overS overT middle upper) : Path overS overT lower upper :=
  let joins : left.whole.atEnd true = right.whole.atEnd false := FamilyMap.equal_of_value_eq fun point =>
    congrArg (fun f => f.apply point) (left.ends.trans right.starts.symm)
  ⟨concatenate kan left.whole right.whole joins,
    (congrArg FamilyMap.value (concatenate_left kan left.whole right.whole joins)).trans left.starts,
    (congrArg FamilyMap.value (concatenate_right kan left.whole right.whole joins)).trans right.ends⟩

def constant (map : FamilyMap overS overT (Map.identityMap K)) : Path overS overT map.value map.value where
  whole := ⟨fun point => T.restrict (map.value.apply point) CubeSub.weaken,
    fun point => (overT.natural (map.value.apply point) CubeSub.weaken).symm.trans
      (congrArg (K.restrict · CubeSub.weaken) (map.over point)),
    fun point sub => (restrict_weaken_lift T (map.value.apply point) sub).trans
      (congrArg (T.restrict · CubeSub.weaken) (map.value.natural point sub))⟩
  starts := Map.equal_of_apply_eq fun point => restrict_weaken_close T (map.value.apply point) false
  ends := Map.equal_of_apply_eq fun point => restrict_weaken_close T (map.value.apply point) true

def centreMap (projection : FamilyMap overS overT (Map.identityMap K))
    (contracted : ContractedFibres projection.value) : FamilyMap overT overS (Map.identityMap K) :=
  ⟨contracted.centre, fun point =>
    (projection.over (contracted.centre.apply point)).symm.trans (congrArg overT.apply (contracted.sectionAt point))⟩

def contraction (projection : FamilyMap overS overT (Map.identityMap K))
    (contracted : ContractedFibres projection.value) :
    Path overS overS (projection.value.thenMap (centreMap projection contracted).value) (Map.identityMap S) :=
  ⟨⟨contracted.line, fun point => (projection.over (contracted.line point)).symm.trans
      ((congrArg overT.apply (contracted.overLine point)).trans
        ((overT.natural (projection.value.apply point) CubeSub.weaken).symm.trans
          (congrArg (K.restrict · CubeSub.weaken) (projection.over point)))), contracted.natural⟩,
    Map.equal_of_apply_eq contracted.lower, Map.equal_of_apply_eq contracted.upper⟩

end Path

/-- Relative homotopy inverse data. Every homotopy stays over the same
    external parameter, with no fibrancy assumption on that parameter. -/
structure QuasiInverse {K : Context.{u}} {E D : Fibrant.{u+1,u} K}
    (f : FamilyMap E.family.projection D.family.projection (Map.identityMap K)) where
  inverse : FamilyMap D.family.projection E.family.projection (Map.identityMap K)
  unit : Path E.family.projection E.family.projection (f.value.thenMap inverse.value) (Map.identityMap _)
  counit : Path D.family.projection D.family.projection (inverse.value.thenMap f.value) (Map.identityMap _)

namespace QuasiInverse

variable {K : Context.{u}} {E D T : Fibrant.{u+1,u} K}
  {f : FamilyMap E.family.projection D.family.projection (Map.identityMap K)}
  {g : FamilyMap D.family.projection T.family.projection (Map.identityMap K)}

def ofUniform (uniform : UniformFillers (over := f.value) Cofibrations.original) :
    QuasiInverse (E := E) (D := D) f := by
  let contracted := uniform.contractedFibres
  let inverse := Path.centreMap f contracted
  have split : inverse.value.thenMap f.value = Map.identityMap _ :=
    Map.equal_of_apply_eq contracted.sectionAt
  exact ⟨inverse, Path.contraction f contracted,
    split.symm ▸ Path.constant (FamilyMap.identityFamily D.family.projection)⟩

def thenMap (first : QuasiInverse (E := E) (D := D) f) (next : QuasiInverse (E := D) (D := T) g) :
    QuasiInverse (E := E) (D := T) (f.thenFamily g) where
  inverse := next.inverse.thenFamily first.inverse
  unit := ((next.unit.pre f).post first.inverse).append E.kan first.unit
  counit := ((first.counit.pre next.inverse).post g).append T.kan next.counit

/-- A commutative triangle with originally uniform composite and final leg
    gives an actual relative homotopy inverse for its intervening map. -/
def ofUniformTriangle (composite : UniformFillers (over := (f.thenFamily g).value) Cofibrations.original)
    (final : UniformFillers (over := g.value) Cofibrations.original) : QuasiInverse (E := E) (D := D) f := by
  let p := composite.contractedFibres
  let q := final.contractedFibres
  let cp := Path.centreMap (f.thenFamily g) p
  let inverse := g.thenFamily cp
  let move := inverse.thenFamily f
  let qpath := Path.contraction g q
  have fixes : move.value.thenMap g.value = g.value :=
    Map.equal_of_apply_eq fun point => p.sectionAt (g.value.apply point)
  have equalCentre : move.value.thenMap (g.value.thenMap q.centre) = g.value.thenMap q.centre :=
    congrArg (·.thenMap q.centre) fixes
  have fromCentre : Path D.family.projection D.family.projection (g.value.thenMap q.centre) move.value :=
    equalCentre ▸ qpath.pre move
  exact ⟨inverse, Path.contraction (f.thenFamily g) p, fromCentre.reverse.append D.kan qpath⟩

/-- The contraction of the actual mapping-path last leg recovers a
    relative inverse. The unit reads its contracted lift of the graph, and
    the counit reads the whole trajectory of the chosen right section. -/
def ofLastUniform (uniform : UniformFillers (over := (last f).value) Cofibrations.original) :
    QuasiInverse (E := E) (D := D) f := by
  let contracted := uniform.contractedFibres
  let selected := Path.centreMap (last f) contracted
  let inverse := selected.thenFamily (first f)
  let unit := ((Path.contraction (last f) contracted).pre (graph f)).post (first f)
  have unitFirst : ((graph f).value.thenMap ((last f).value.thenMap contracted.centre)).thenMap (first f).value =
      f.value.thenMap inverse.value :=
    congrArg (·.thenMap inverse.value) (congrArg FamilyMap.value (graph_last f))
  have unitLast : ((graph f).value.thenMap (Map.identityMap _)).thenMap (first f).value = Map.identityMap _ :=
    congrArg FamilyMap.value (graph_first f)
  let trajectoryPath : Path (triples f).family.projection D.family.projection
      ((first f).value.thenMap f.value) (last f).value :=
    ⟨trajectory f, congrArg FamilyMap.value (trajectory_first f), congrArg FamilyMap.value (trajectory_last f)⟩
  have counitLast : selected.value.thenMap (last f).value = Map.identityMap D.family.total :=
    Map.equal_of_apply_eq contracted.sectionAt
  exact ⟨inverse, unitLast ▸ unitFirst ▸ unit, counitLast ▸ trajectoryPath.pre selected⟩

end QuasiInverse

variable {K : Context.{u}} {E D : Fibrant.{u+1,u} K}
  (f : FamilyMap E.family.projection D.family.projection (Map.identityMap K))

private abbrev p := (triples f).family.projection

private def postLeft (point : Map (triples f).family.total (triples f).family.total)
    (atLeft : point.thenMap (first f).value = (first f).value) :
    FamilyMap (p f) (p f) (Map.identityMap K) :=
  ⟨point, fun x => ((first f).over (point.apply x)).symm.trans
    ((congrArg E.family.projection.apply (congrArg (fun name => name.apply x) atLeft)).trans ((first f).over x))⟩

private def leftPath : Path (p f) (p f) ((first f).value.thenMap (graph f).value) (Map.identityMap _) := by
  let contract := (firstUniform f).contractedFibres
  let picked := (first f).value.thenMap contract.centre
  let sectionGraph := (first f).value.thenMap (graph f).value
  let common : Path (p f) (p f) picked (Map.identityMap _) :=
    ⟨⟨contract.line, fun x => ((first f).over (contract.line x)).symm.trans
      ((congrArg E.family.projection.apply (contract.overLine x)).trans
        (((E.family.projection.natural ((first f).value.apply x) CubeSub.weaken).symm).trans
          (congrArg (fun q => K.restrict q CubeSub.weaken) ((first f).over x)))), contract.natural⟩,
      Map.equal_of_apply_eq contract.lower, Map.equal_of_apply_eq contract.upper⟩
  have graphFixes : sectionGraph.thenMap (first f).value = (first f).value :=
    congrArg (first f).value.thenMap (congrArg FamilyMap.value (graph_first f))
  let fromGraph := common.pre (postLeft f sectionGraph graphFixes)
  have pickedAgain : sectionGraph.thenMap picked = picked := congrArg (fun name => name.thenMap contract.centre) graphFixes
  let intoCommon : Path (p f) (p f) picked sectionGraph := pickedAgain ▸ fromGraph
  exact intoCommon.reverse.append (triples f).kan common

namespace QuasiInverse

variable {f} (given : QuasiInverse (E := E) (D := D) f)

private def namedCounit : Map D.family.total (literal f) where
  apply point := ⟨(given.inverse.value.apply point, given.counit.whole.line point), Subtype.ext (Prod.ext
    (congrArg (fun map => map.apply point) given.counit.starts)
    ((given.counit.whole.lineAt point).trans
      (congrArg (K.restrict · CubeSub.weaken) (given.inverse.over point).symm)))⟩
  natural point sub := Subtype.ext (Prod.ext (given.inverse.value.natural point sub) (given.counit.whole.natural point sub))

/-- The whole counit names an actual section of the last small path projection. -/
def rightSection : FamilyMap D.family.projection (p f) (Map.identityMap K) where
  value := (given.namedCounit).thenMap (unpack f)
  over point := given.inverse.over point

private theorem section_first : given.rightSection.value.thenMap (first f).value = given.inverse.value :=
  Map.equal_of_apply_eq fun point =>
    congrArg (fun raw : (literal f).At _ => raw.val.1) (pack_unpack f (given.namedCounit.apply point))

theorem rightSection_last : given.rightSection.value.thenMap (last f).value = Map.identityMap D.family.total := by
  apply Map.equal_of_apply_eq
  intro d point
  let selected := given.rightSection.value.apply point
  have reads : (trajectory f).line selected = given.counit.whole.line point :=
    congrArg (fun raw : (literal f).At d => raw.val.2) (pack_unpack f (given.namedCounit.apply point))
  exact (congrArg (fun map => map.value.apply selected) (trajectory_last f)).symm.trans
    ((congrArg (D.family.total.restrict · (CubeSub.close true)) reads).trans
      (congrArg (fun map => map.apply point) given.counit.ends))

private def rightPath : Path (p f) (p f) ((last f).value.thenMap given.rightSection.value) (Map.identityMap _) := by
  let left := leftPath f
  let centre := (last f).thenFamily given.rightSection
  let start := (left.pre centre).reverse
  let move : Path (p f) D.family.projection ((first f).value.thenMap f.value) (last f).value :=
    ⟨trajectory f, congrArg FamilyMap.value (trajectory_first f), congrArg FamilyMap.value (trajectory_last f)⟩
  let travel := ((move.post given.inverse).post (graph f)).reverse
  have joins : centre.value.thenMap ((first f).value.thenMap (graph f).value) =
      ((last f).value.thenMap given.inverse.value).thenMap (graph f).value :=
    congrArg (fun map : Map D.family.total E.family.total =>
      (last f).value.thenMap (map.thenMap (graph f).value)) given.section_first
  let unit := (given.unit.pre (first f)).post (graph f)
  exact (((joins ▸ start).append (triples f).kan travel).append (triples f).kan unit).append (triples f).kan left

/-- The actual small relative homotopy fibres admit uniform extension
    against every original CCHM face. Neither the supplied counit nor the
    inverse is required to be strict. -/
def lastUniform : UniformFillers (over := (last f).value) Cofibrations.original :=
  let path := given.rightPath
  let rectified := fibresOfSplitHomotopy (last f).value given.rightSection.value
    (fun point => congrArg (fun map => map.apply point) given.rightSection_last)
    (⟨path.whole.line, path.whole.natural, fun point => congrArg (fun map => map.apply point) path.starts,
        fun point => congrArg (fun map => map.apply point) path.ends⟩ :
      NaturalPath ((last f).value.thenMap given.rightSection.value) (Map.identityMap _)) (lastKan f)
  rectified.toUniformFillers (lastKan f)

end QuasiInverse

variable (inverse : FamilyMap D.family.projection E.family.projection (Map.identityMap K))
  (split : inverse.value.thenMap f.value = Map.identityMap D.family.total)
  (deformation : RelativeMapHomotopy E.family.projection E.family.projection)
  (lower : (deformation.atEnd false).value = f.value.thenMap inverse.value)
  (upper : (deformation.atEnd true).value = Map.identityMap E.family.total)

def sectionMap : FamilyMap D.family.projection (p f) (Map.identityMap K) := inverse.thenFamily (graph f)

include split in
theorem sectionAt : (sectionMap f inverse).value.thenMap (last f).value = Map.identityMap D.family.total :=
  (congrArg inverse.value.thenMap (congrArg FamilyMap.value (graph_last f))).trans split

private def rightPath : Path (p f) (p f) ((last f).value.thenMap (sectionMap f inverse).value) (Map.identityMap _) := by
  let fromLeft := leftPath f
  let centre := (last f).thenFamily (sectionMap f inverse)
  let firstPart := (fromLeft.post centre).reverse
  have equalStart : ((first f).value.thenMap (graph f).value).thenMap centre.value =
      ((first f).value.thenMap f.value).thenMap (sectionMap f inverse).value :=
    congrArg (fun (move : Map E.family.total D.family.total) => (first f).value.thenMap (move.thenMap (sectionMap f inverse).value))
      (congrArg FamilyMap.value (graph_last f))
  let deformationPath : Path E.family.projection E.family.projection (f.value.thenMap inverse.value) (Map.identityMap _) :=
    ⟨deformation, lower, upper⟩
  let finishPart : Path (p f) (p f) (((first f).value.thenMap f.value).thenMap (sectionMap f inverse).value)
      ((first f).value.thenMap (graph f).value) := (deformationPath.pre (first f)).post (graph f)
  exact (firstPart.append (triples f).kan (equalStart.symm ▸ finishPart)).append (triples f).kan fromLeft

/-- A strict relative section and an actual relative homotopy make the
    last leg of the small relative mapping path uniformly lifting.
    The indexing presheaf need not admit an absolute Kan operation. -/
def lastUniform : UniformFillers (over := (last f).value) Cofibrations.original :=
  let path := rightPath f inverse deformation lower upper
  let rectified := fibresOfSplitHomotopy (last f).value (sectionMap f inverse).value
    (fun point => congrArg (fun map => map.apply point) (sectionAt f inverse split))
    (⟨path.whole.line, path.whole.natural, fun point => congrArg (fun map => map.apply point) path.starts,
      fun point => congrArg (fun map => map.apply point) path.ends⟩ :
      NaturalPath ((last f).value.thenMap (sectionMap f inverse).value) (Map.identityMap _)) (lastKan f)
  rectified.toUniformFillers (lastKan f)

end
end NatCubical.Glue.Sections.SignatureNativeRelativeMappingPathContraction

import CubicalNativeRecursiveSystemTerms

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms

open FormationCompiler (Comparison Derivation)
open ScheduledRussellProducts (Small)
open DependentPaths (Ambient endpointSite genericSite generic_endpoint)
open BoundSides (CubeSub)
open CutBoundary (FullWall upperWallCut upperWallFrame upperWallCut_projects)

variable {c : Presheaf.{0}} {n width : Nat} {scope : Telescope c n} {decls : VariableDeclarations scope} {host : Host}
  (guards : Fin width → WrittenFace scope) {ambient : Ambient c}

private abbrev faces := fun i => (guards i).interpret

private theorem upperProjection (decls : VariableDeclarations scope) (guard : WrittenFace scope)
    (full : FullWall guard) (ambient : Ambient c) :
    let cut := (upperWallCut decls guard full).geometry.map
    (upperWallFrame decls guard full ambient).map.value.thenMap
        (ambient.family.reindexFamilyMap (endpointSite c true)).value =
      (successiveProjection ambient guard.interpret.includeInterval cut).map.value := by
  let cut := (upperWallCut decls guard full).geometry.map
  let onLine := successiveProjection ambient guard.interpret.includeInterval cut
  let through := upperWallCut_projects decls guard full
  let named : Comparison ((ambient.reindex guard.interpret.includeInterval).reindex cut) ambient (endpointSite c true) :=
    through ▸ onLine
  have unchanged {map moved : Map c (Russell.UATransport.intervalProduct c)}
      (same : map = moved) (comp : Comparison ((ambient.reindex guard.interpret.includeInterval).reindex cut) ambient map) :
      (same ▸ comp : Comparison ((ambient.reindex guard.interpret.includeInterval).reindex cut) ambient moved).map.value =
        comp.map.value := by cases same; rfl
  exact (Comparison.compareAlong_totalMap (change := Map.identityMap c)
    (Comparison.canonical ambient (endpointSite c true)) named).trans (unchanged through onLine)

/-- Compute the full side from the actual dependent Kan family,
using the literal wall arrow and its selected upper structural cut. -/
theorem selected_upper_member {cap : Section (ambient.reindex (endpointSite c false))}
    {walls : DependentKan.Sides (faces guards) ambient} (valid : DependentKan.Valid (faces guards) cap walls)
    (index : Fin width) (full : FullWall (guards index)) :
    DependentPiSigma.convert (upperWallFrame decls (guards index) full ambient).identityIso
      ((walls index).pull (upperWallCut decls (guards index) full).geometry.map) = DependentKan.compose valid := by
  let face := (guards index).interpret
  let line := walls index
  let cut := (upperWallCut decls (guards index) full).geometry.map
  let compare := upperWallFrame decls (guards index) full ambient
  let upper := DependentPiSigma.convert compare.identityIso (line.pull cut)
  let project := (ambient.family.reindexFamilyMap (endpointSite c true)).value
  let intoLine := Comparison.canonical (ambient.reindex face.includeInterval) cut
  apply section_eq_of_member
  apply Map.equal_of_apply_eq
  intro d site
  let active : face.face.context.At d := ⟨site, full site⟩
  have projects : project.apply (upper.member.apply site) = (DependentKan.sideMember face line).apply (cut.apply site) := by
    have control := congrArg
      (fun (map : Map ((ambient.reindex face.includeInterval).reindex cut).family.total ambient.family.total) =>
        map.apply ((line.pull cut).member.apply site))
      (upperProjection decls (guards index) full ambient)
    exact (congrArg project.apply (compare.identityIso_forward ((line.pull cut).member.apply site))).trans
      (control.trans (congrArg (ambient.family.reindexFamilyMap face.includeInterval).value.apply
        (Section.recover_value intoLine (line.along cut) site)))
  have endpoint : cut.apply site =
      (Russell.UATransport.intervalProduct face.face.context).restrict (genericSite face.face.context active)
        (CubeSub.close true) := (generic_endpoint face.face.context active true).symm
  have row := DependentKan.compose_on_row valid site (CubeSub.identity : CubeSub d d) index
    (full (c.restrict site CubeSub.identity))
  rw [ambient.family.total.identity] at row
  have same : (⟨c.restrict site CubeSub.identity, full (c.restrict site CubeSub.identity)⟩ : face.face.context.At d) = active :=
    Subtype.ext (c.identity site)
  rw [same] at row
  apply (ambient.family.reindexLift (endpointSite c true)).ext
  · exact (upper.indexed site).trans ((DependentKan.compose valid).indexed site).symm
  · exact projects.trans ((congrArg (DependentKan.sideMember face line).apply endpoint).trans
      (((DependentKan.sideMember face line).natural (genericSite face.face.context active) (CubeSub.close true)).symm.trans
        row.symm))

/-- The reduct keeps the recursive wall proof, its actual upper mixed
cut, and the canonical comparison of the two dependent pullbacks. -/
def upperProof (decls : VariableDeclarations scope) (form : Derivation _ ambient)
    (index : Fin width) (full : FullWall (guards index))
    {value : Section (ambient.reindex (faces guards index).includeInterval)}
    (proof : NativeJudgement true (.dimension (.face scope (faces guards index).face)) value) : NativeCutProof scope :=
  let cut := upperWallCut decls (guards index) full
  let comparison := upperWallFrame decls (guards index) full ambient
  pack (.convert (.pull form (endpointSite c true)) comparison.identityIso (.substitute rfl cut.geometry.code proof))

def upperTerm (form : Derivation _ ambient) (index : Fin width) (full : FullWall (guards index))
    {value : Section (ambient.reindex (faces guards index).includeInterval)}
    {proof : NativeJudgement true (.dimension (.face scope (faces guards index).face)) value}
    (written : Term host (.dimension (.face scope (faces guards index).face))
      (decls.faceExtension (faces guards index).face).dimensionExtension (pack proof)) :
    Term host scope decls (upperProof guards decls form index full proof) :=
  let cut := upperWallCut decls (guards index) full
  .present (.pull form (endpointSite c true)) (upperWallFrame decls (guards index) full ambient)
    (.cut scope decls cut.geometry.code written)

/-- Principal full-face computation for recursively typed native
Kan terms, including systems used as the cap or the selected wall.
No host wall-recheck or conversion-registry hypothesis is used. -/
theorem kanFull_exact (form : Derivation _ ambient)
    {cap : Section (ambient.reindex (endpointSite c false))} {walls : DependentKan.Sides (faces guards) ambient}
    {capProof : NativeJudgement true scope cap}
    {wallProofs : ∀ i, NativeJudgement true (.dimension (.face scope (faces guards i).face)) (walls i)}
    (valid : DependentKan.Valid (faces guards) cap walls) (index : Fin width) (full : FullWall (guards index)) :
    (pack (.kan (faces guards) form capProof wallProofs valid)).inferredMember =
      (upperProof guards decls form index full (wallProofs index)).inferredMember :=
  congrArg (fun member => InferredMember.mk _ member (.pull form (endpointSite c true)))
    (selected_upper_member (decls := decls) guards valid index full).symm

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RecursiveSystemTerms

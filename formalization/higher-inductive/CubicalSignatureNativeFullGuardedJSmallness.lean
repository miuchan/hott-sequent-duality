import CubicalSignatureNativeRelativeKanSmallness
import CubicalSignatureNativeFullGuardedJInstallation
import CubicalSignatureNativeSmallTableArities

namespace NatCubical.Glue.Sections.SignatureNativeFullGuardedJSmallness

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativeRawLocalizedElaboration (Checked)
open SignatureNativePrefixExpressions (Shape Morphism indices totals)
open SignatureNativePrefixArityLimits (pullback pathShape)
open SignatureNativePrefixEvaluatedFibreLifts (Cartesian)
open SignatureNativePrefixFillerArities (fillers)
open SignatureNativePrefixRuleCompilation (guardShape guardInclusion)
open SignatureNativePrefixResolutionDescent (Guard)
open SignatureNativePrefixBasedMotiveSite (opened)
open SignatureNativePrefixNativeResolvedCall (chosen display meaning motion)
open SignatureNativePrefixResolvedMemberJCall (name)
open SignatureNativeRawMemberJCoherence (carrierArgument)
open SignatureNativeFullGuardedJReflexivity (resolution prescribe presentation)
open SignatureNativePrefixTables (tabulate)
open SignatureNativeGuardedCellFilling (inclusion)
open SignatureNativeRelativeKanSmallness (Small SmallAt)

universe u

noncomputable section

variable {A : Context.{u}}

/-- A small display over a lower-universe base has a lower-universe
    total presheaf, with names built from the actual dependent fibres. -/
theorem displayedSmall (display : Displayed.{u+1,u} A) (small : Small.{u} A) :
    Small.{u} display.total := by
  intro d
  obtain ⟨base⟩ := small d
  let Names : Type u := Σ name : base.names, display.fibre (base.read name)
  refine ⟨⟨Names, fun names => ⟨base.read names.1, names.2⟩, ?_⟩⟩
  rintro ⟨parameter, value⟩
  obtain ⟨name, rfl⟩ := base.covers parameter
  exact ⟨⟨name, value⟩, rfl⟩

private theorem pullbackSmall {S T Q : Context.{u}} (first : Map S Q) (next : Map T Q)
    (left : Small.{u} S) (right : Small.{u} T) : Small.{u} (next.pullback first) :=
  fun d => SmallAt.of_injective Subtype.val (fun _ _ exactRead => Subtype.ext exactRead) ((left d).product (right d))

variable {B : Context.{u}} {P : Prefix B}

private theorem smallPullback {L R D : Shape P.paths} (first : Morphism L D) (next : Morphism R D)
    (X : P.models.Obj) (left : Small.{u} (L.space X)) (right : Small.{u} (R.space X)) :
    Small.{u} ((pullback first next).space X) :=
  pullbackSmall (first.map X) (next.map X) left right

private theorem guardedSmall {S : Shape P.paths} {K : Context.{u}}
    (parameter : Morphism S (SignatureNativePrefixExpressions.external P.paths K)) (face : Guard K)
    (X : P.models.Obj) (small : Small.{u} (S.space X)) :
    Small.{u} ((guardShape S parameter face).space X) :=
  fun d => SmallAt.of_injective Subtype.val (fun _ _ same => Subtype.ext same) (small d)

private theorem fillerSmall {S V Q : Shape P.paths} (over : Morphism V Q) (cap : Morphism S V)
    (trace : Morphism S (pathShape Q))
    (atStart : cap.thenMap over = trace.thenMap (SignatureNativePrefixArityLimits.endpointMorphism Q false))
    (X : P.models.Obj) (source : Small.{u} (S.space X)) (value : Small.{u} (V.space X)) :
    Small.{u} ((fillers over cap trace atStart).space X) :=
  fun d => SmallAt.of_injective Subtype.val (fun _ _ same => Subtype.ext same)
    ((source d).product (value (d+1)))

/-- The actual Cartesian motive embeds into the parameter × the native
    member. Its codes and the comparison index contribute no extra
    independent cube names. -/
theorem cartesianSmall {R T V Q : Shape P.paths}
    {base : Morphism R T} {over : Morphism V Q} {index : Morphism T Q} {read : Morphism R V}
    (cartesian : Cartesian base over index read) (X : P.models.Obj)
    (parameters : Small.{u} (T.space X)) (values : Small.{u} (V.space X)) :
    Small.{u} (R.space X) :=
  fun d => SmallAt.of_injective (fun point => ((base.map X).apply point, (read.map X).apply point))
    (fun _ _ same => (cartesian.lifts X).ext (congrArg Prod.fst same) (congrArg Prod.snd same))
    ((parameters d).product (values d))

/-- Smallness of the actual old external base suffices for the two
    native carriers because their underlying displays have small fibres. -/
theorem nativeTotalSmall (X : P.models.Obj) (base : Small.{u} B) : Small.{u} ((totals P.paths).space X) :=
  displayedSmall (P.carrier.obj X).total.family base

/-- The index names can also bound the native total directly, even if
    the external base is large. A total cube over a named index lives
    in the small displayed fibre at that index's external base. -/
theorem nativeTotalSmallOfIndex (X : P.models.Obj) (small : Small.{u} ((indices P.paths).space X)) :
    Small.{u} ((totals P.paths).space X) := by
  intro d
  obtain ⟨index⟩ := small d
  let model := P.carrier.obj X
  let Names : Type u := Σ name : index.names, model.total.family.fibre (index.read name).1
  refine ⟨⟨Names, fun names => ⟨(index.read names.1).1, names.2⟩, ?_⟩⟩
  intro value
  obtain ⟨name, reaches⟩ := index.covers (model.projection.value.apply value)
  have parameter : (index.read name).1 = value.1 :=
    (congrArg Sigma.fst reaches).trans (model.projection.over value)
  let branch := cast (congrArg (fun base : B.At d => model.total.family.fibre base) parameter.symm) value.2
  have same : (⟨(index.read name).1, branch⟩ : model.total.family.total.At d) = value :=
    Sigma.ext parameter (cast_heq _ _)
  exact ⟨⟨name, branch⟩, same⟩

variable {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {domain first motive method last proof : RawTerm} {type : CodeRead host site domain}
  (earlier : Checked (first := first) (motive := motive) (method := method) (last := last) (proof := proof) type)
  (face : Guard scope.base) (X : P.models.Obj)

private abbrev selectedMotive := chosen type earlier.start earlier.call
private abbrev motiveNames := earlier.prepared.names (selectedMotive earlier)
private abbrev motiveDisplay := display type earlier.start earlier.call earlier.prepared.code.index (motiveNames earlier)

private theorem basedSmall (siteSmall : Small.{u} (site.input.space X)) (totalSmall : Small.{u} ((totals P.paths).space X)) :
    Small.{u} ((opened type earlier.start).input.space X) :=
  fillerSmall _ _ _ _ X siteSmall totalSmall

private theorem motiveSmall (siteSmall : Small.{u} (site.input.space X)) (totalSmall : Small.{u} ((totals P.paths).space X)) :
    Small.{u} ((SignatureNativePrefixResolvedMemberJ.motiveTotal type earlier.start
      (meaning type earlier.start earlier.call earlier.prepared.code.index (motiveNames earlier))
      (motion type earlier.start earlier.call earlier.prepared.code.index (motiveNames earlier))).space X) :=
  cartesianSmall (motiveDisplay earlier).cartesian X (basedSmall earlier X siteSmall totalSmall) totalSmall

/-- Size of the actual checked J resolution depends on small original
    inputs and native member cubes. It does not depend on the size of
    the index carrier separately. -/
theorem jResolutionSmall (siteSmall : Small.{u} (site.input.space X)) (totalSmall : Small.{u} ((totals P.paths).space X)) :
    Small.{u} (earlier.evaluate.resolution.arity.space X) :=
  smallPullback (name type earlier.start earlier.call earlier.represented)
    (carrierArgument type earlier.start earlier.call earlier.prepared.code.index
      (motiveNames earlier) earlier.prepared.method earlier.prepared.typed) X siteSmall
    (fillerSmall _ _ _ _ X (basedSmall earlier X siteSmall totalSmall) (motiveSmall earlier X siteSmall totalSmall))

private abbrev guardRoof := SignatureNativeGuardedLocalizedJReflexivity.roof earlier face

theorem guardResolutionSmall (siteSmall : Small.{u} (site.input.space X)) (totalSmall : Small.{u} ((totals P.paths).space X)) :
    Small.{u} ((guardRoof earlier face).resolution.arity.space X) :=
  smallPullback (guardInclusion site.input site.parameter face) earlier.evaluate.resolution.toArgument X
    (guardedSmall site.parameter face X siteSmall) (jResolutionSmall earlier X siteSmall totalSmall)

abbrev tableStore := tabulate (inclusion face)
  (SignatureNativeGuardResolutionExtension.coordinate site.parameter face (guardRoof earlier face).resolution)

private abbrev extended := SignatureNativeGuardResolutionExtension.extend site.parameter face (guardRoof earlier face).resolution

private theorem extendedSmall (siteSmall : Small.{u} (site.input.space X)) (tableSmall : Small.{u} ((tableStore earlier face).space X)) :
    Small.{u} ((extended earlier face).arity.space X) :=
  smallPullback (SignatureNativeGuardTableAnchor.anchor site.parameter face)
    (SignatureNativeGuardResolutionExtension.projectTable site.parameter face (guardRoof earlier face).resolution)
    X siteSmall tableSmall

/-- The full pinned argument is a subset of the ordinary pullback of
    its table extension and global J choices. The guard inequalities
    and witnesses do not add independent cube names. -/
theorem pinnedSmall (siteSmall : Small.{u} (site.input.space X)) (totalSmall : Small.{u} ((totals P.paths).space X))
    (extensionSmall : Small.{u} ((extended earlier face).arity.space X)) :
    Small.{u} ((resolution earlier face).arity.space X) :=
  fun d => SmallAt.of_injective Subtype.val (fun _ _ same => Subtype.ext same)
    ((smallPullback (extended earlier face).toArgument earlier.evaluate.resolution.toArgument X
      extensionSmall (jResolutionSmall earlier X siteSmall totalSmall)) d)

theorem fullResolutionSmallOfTable (siteSmall : Small.{u} (site.input.space X)) (totalSmall : Small.{u} ((totals P.paths).space X))
    (tableSmall : Small.{u} ((tableStore earlier face).space X)) :
    Small.{u} ((resolution earlier face).arity.space X) :=
  pinnedSmall earlier face X siteSmall totalSmall (extendedSmall earlier face X siteSmall tableSmall)

/-- The guard table is needed only over each original argument.
    The original guard inclusion is monic, so no smallness assumption
    on the ambient external profile is needed. -/
theorem fullResolutionSmall (siteSmall : Small.{u} (site.input.space X))
    (totalSmall : Small.{u} ((totals P.paths).space X)) : Small.{u} ((resolution earlier face).arity.space X) :=
  pinnedSmall earlier face X siteSmall totalSmall
    (SignatureNativeSmallTableArities.guard_full_small site.parameter face (guardRoof earlier face).resolution
      X siteSmall (guardResolutionSmall earlier face X siteSmall totalSmall))

/-- The actual compact guard target is a small display over the same
    full argument. Both base and total are now small enough for the
    original-universe relative Kan construction. -/
theorem fullResultSmall (siteSmall : Small.{u} (site.input.space X)) (totalSmall : Small.{u} ((totals P.paths).space X)) :
    Small.{u} ((presentation earlier face).family X).family.total :=
  displayedSmall ((presentation earlier face).family X).family (fullResolutionSmall earlier face X siteSmall totalSmall)

end
end NatCubical.Glue.Sections.SignatureNativeFullGuardedJSmallness

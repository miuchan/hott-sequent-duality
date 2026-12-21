import CubicalSignatureNativeTorusStructuralQuotient
import CubicalSignatureNativeTorusAttachmentLifting
import CubicalSignatureNativeUniformNameMotion

namespace NatCubical.Glue.Sections.SignatureNativeSqueezedAttachmentUniform

open SignatureIdentityCompiler (Context)
open SignatureNativeUniformNameMotion (LiftsUniform)
open SignatureNativeGuardedCellFilling (faceContext inclusion pullFace extend extend_on_face extend_over)
open SignatureNativeTorusHornAttachment (hornInclusion)
open SignatureNativeTorusStructuralClock (quotientHorn quotient_horn_reads squashSquare includeSquare)
open SignatureNativePrefixCellAttachment (pushout seed cell glue)
open SignatureNativePrefixCellAttachmentCubes (descendProduct descendProduct_cell descendProduct_seed product_ext)
open SignatureNativePrefixRelativeMapSpaces (Product tensor fst)
open SignatureNativeRawTorusProduct (ClockSquare squareBoundary boundaryInclusion)
open SignatureNativeTorusAttachmentLifting (hornLifts)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u

noncomputable section

private abbrev withQ (Q : Context.{u}) {S T : Context.{u}} (f : Map S T) := tensor f (Map.identityMap Q)

/-- Uniform lifting survives the split quotient of the target horn
    square since the retained horn embeds back unchanged. -/
theorem horn (Q : Context.{u}) : LiftsUniform (withQ Q quotientHorn.{u}) := by
  intro E B over uniform start request agrees
  let toFull := withQ Q includeSquare.{u}
  let fromFull := withQ Q squashSquare.{u}
  have retract : toFull.thenMap fromFull = Map.identityMap _ := by
    apply Map.equal_of_apply_eq
    intro d p
    exact Prod.ext (Subtype.ext p.1.property) rfl
  have retains : (withQ Q quotientHorn.{u}).thenMap toFull = withQ Q hornInclusion.{u} :=
    Map.equal_of_apply_eq fun p => Prod.ext (congrArg (fun map => map.apply p.1) quotient_horn_reads) rfl
  have fits : start.thenMap over = (withQ Q hornInclusion.{u}).thenMap (fromFull.thenMap request) := by
    refine agrees.trans ?_
    exact (congrArg (fun map => (withQ Q quotientHorn.{u}).thenMap (map.thenMap request)) retract).symm.trans
      (congrArg (fun map => map.thenMap (fromFull.thenMap request)) retains)
  obtain ⟨fill, onHorn, overReads⟩ := hornLifts Q over uniform.kan start (fromFull.thenMap request) fits
  exact ⟨toFull.thenMap fill, (congrArg (fun map => map.thenMap fill) retains).trans onHorn,
    (congrArg toFull.thenMap overReads).trans (congrArg (fun map => map.thenMap request) retract)⟩

/-- Attaching the fifth square along its original full boundary is
    a uniform lifting step, including with exterior parameters. -/
theorem boundary (Q : Context.{u}) : LiftsUniform (withQ Q boundaryInclusion.{u}) := by
  intro E B over uniform start goal agrees
  let support := pullFace squareBoundary.{u} (fst ClockSquare Q)
  let chart : Map (faceContext support) (Product (faceContext squareBoundary.{u}) Q) :=
    ⟨fun p => (⟨p.val.1, p.property⟩, p.val.2), fun _ _ => rfl⟩
  let encode : Map (Product (faceContext squareBoundary.{u}) Q) (faceContext support) :=
    ⟨fun p => ⟨(p.1.val, p.2), p.1.property⟩, fun _ _ => rfl⟩
  have fits : (chart.thenMap start).thenMap over = (inclusion support).thenMap goal :=
    congrArg chart.thenMap agrees
  let fill := extend support uniform goal (chart.thenMap start) fits
  refine ⟨fill, ?_, extend_over support uniform goal (chart.thenMap start) fits⟩
  exact congrArg encode.thenMap (extend_on_face support uniform goal (chart.thenMap start) fits)

section Attach

variable {K D S : Context.{u}} (guard : Map K D) (attaches : Map K S) (Q : Context.{u})

/-- Push out a uniform lifting step under any enclosing cell name. -/
theorem pushout_seed (lifts : LiftsUniform (withQ Q guard)) :
    LiftsUniform (withQ Q (seed guard attaches)) := by
  intro E B over uniform start request agrees
  let old := withQ Q (seed guard attaches)
  let new := withQ Q (cell guard attaches)
  let named := (withQ Q attaches).thenMap start
  let target := new.thenMap request
  have equality : (withQ Q attaches).thenMap old = (withQ Q guard).thenMap new :=
    Map.equal_of_apply_eq fun p => Prod.ext (congrArg (fun f => f.apply p.1) (glue guard attaches)) rfl
  have fits : named.thenMap over = (withQ Q guard).thenMap target :=
    (congrArg (withQ Q attaches).thenMap agrees).trans (congrArg (fun map => map.thenMap request) equality)
  obtain ⟨chosen, along, reads⟩ := lifts over uniform named target fits
  let fill := descendProduct guard attaches Q start chosen along.symm
  have onOld : old.thenMap fill = start := descendProduct_seed guard attaches Q start chosen along.symm
  have onNew : new.thenMap fill = chosen := descendProduct_cell guard attaches Q start chosen along.symm
  exact ⟨fill, onOld, product_ext guard attaches Q
    ((congrArg (fun map => map.thenMap over) onOld).trans agrees)
    ((congrArg (fun map => map.thenMap over) onNew).trans reads)⟩

end Attach

private theorem comp {A B C : Context.{u}} {i : Map A B} {j : Map B C}
    (first : LiftsUniform i) (second : LiftsUniform j) : LiftsUniform (i.thenMap j) := by
  intro E P over uniform start req agrees
  obtain ⟨middle, names, projecting⟩ := first over uniform start (j.thenMap req) agrees
  obtain ⟨complete, extendsName, result⟩ := second over uniform middle req projecting
  exact ⟨complete, (congrArg i.thenMap extendsName).trans names, result⟩

open SignatureNativeTorusStructuralQuotient (firstSeed filledSeed fifthBoundary wedge)

/-- The literal relative attachment of both squeezed horns and the
    fifth cell lifts against all uniform original-face fillers. -/
theorem wedge_to_fifth (Q : Context.{u}) :
    LiftsUniform (withQ Q (wedge.{u}.thenMap (seed boundaryInclusion.{u} fifthBoundary.{u}))) := by
  have first : LiftsUniform (withQ Q firstSeed.{u}) := pushout_seed _ _ Q (horn Q)
  have second : LiftsUniform (withQ Q filledSeed.{u}) := pushout_seed _ _ Q (horn Q)
  have last : LiftsUniform (withQ Q (seed boundaryInclusion.{u} fifthBoundary.{u})) := pushout_seed _ _ Q (boundary Q)
  have identical : (withQ Q firstSeed.{u}).thenMap
      ((withQ Q filledSeed.{u}).thenMap (withQ Q (seed boundaryInclusion.{u} fifthBoundary.{u}))) =
      withQ Q (wedge.{u}.thenMap (seed boundaryInclusion.{u} fifthBoundary.{u})) := rfl
  rw [← identical]
  intro E B over uniform start request agrees
  exact comp first (comp second last) over uniform start request agrees

end
end NatCubical.Glue.Sections.SignatureNativeSqueezedAttachmentUniform

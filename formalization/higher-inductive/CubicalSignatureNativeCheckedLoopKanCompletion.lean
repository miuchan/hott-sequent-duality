import CubicalSignatureNativeCheckedLoopCoherentFree
import CubicalSignatureNativeRelativeKanMappingUniform
import CubicalSignatureNativeRelativeKanSmallness

namespace NatCubical.Glue.Sections.SignatureNativeCheckedLoopKanCompletion

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCheckedPointedLoop (AdmitsPoint installed)
open SignatureNativeCheckedLoopDisplays (Models Attached underlying fromDisplay readAttachment read_from)
open SignatureNativeCheckedLoopCoherentFree (StrictOver ZeroFibre restrictionMap targetFibre requested zeroArrow)
open SignatureNativePrefixLoopAttachment (Identify attachment projection vertex names signed)
open SignatureNativePrefixRecursiveCellTower (Object Move)
open SignatureNativeRelativeKanSmallness (Small SmallAt nativeModel nativeChart nativeChart_over
  nativeSeedUnit nativeSeedUnit_reads nativeSeedUnit_over nativeSeedUnit_mono)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (UniformFillers ContractedFibres)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}}
  (site : Site P.paths scope) (host : Host.{u}) (accepted : AdmitsPoint site host)
  (X : P.models.Obj) (size : Small.{u} (site.input.space X))

private abbrev A := site.input.space X

def raw : Object (A site X) := ⟨attachment _, projection _⟩

include size in
theorem raw_small : Small.{u} (raw site X).total := by
  intro d
  let clock : SmallAt.{u, 0} (Quot (@Identify d)) :=
    ⟨⟨ULift.{u,0} (Quot (@Identify d)), fun (code : ULift.{u,0} (Quot (@Identify d))) => code.down,
      fun (value : Quot (@Identify d)) => ⟨ULift.up value, rfl⟩⟩⟩
  exact (size d).product clock

def display : SignatureNativeCheckedPointedDisplays.Underlying site :=
  ⟨X, nativeModel (raw site X) size (raw_small site X size)⟩

def unit : Attached site (display site X size) where
  value := nativeSeedUnit (raw site X) size (raw_small site X size)
  over point := congrArg (fun map => map.apply point) (nativeSeedUnit_over (raw site X) size (raw_small site X size))

/-- The completion of the actual point-loop attachment is represented
    in the original checked telescope by changing its selected universe. -/
def source : Models site host accepted :=
  fromDisplay site host accepted (display site X size) (unit site X size)

theorem source_reads : readAttachment site host accepted (source site host accepted X size) = unit site X size :=
  read_from site host accepted (display site X size) (unit site X size)

theorem source_unit_mono : SignatureNativePrefixLoopPairLifting.Mono
    (readAttachment site host accepted (source site host accepted X size)).value := by
  rw [source_reads]
  exact fun _ => nativeSeedUnit_mono (raw site X) size (raw_small site X size)

variable (target : Models site host accepted) (f : P.models.Hom X (underlying site host accepted target).old)

private abbrev over := (targetFibre site host accepted (source := source site host accepted X size) (target := target) f).family.projection

private def sourceSlice : Object (A site X) :=
  ⟨(display site X size).family.family.total, (display site X size).projection⟩

private abbrev targetSlice : Object (A site X) := ⟨_, over site host accepted X size target f⟩

/-- The ordinary restriction of the written loop model lifts every
    original cofibrant face over every earlier arrow and actual target. -/
def uniform : UniformFillers
    (over := restrictionMap site host accepted (source := source site host accepted X size) (target := target) f)
    Cofibrations.original := by
  change UniformFillers (over := SignatureNativePrefixCoherentLoopLifting.restriction
    (sourceSlice site X size).project (over site host accepted X size target f)
      (SignatureNativePrefixLoopAttachment.Loop.read (readAttachment site host accepted (source site host accepted X size)))) _
  rw [source_reads]
  let seed := raw site X
  let small := sourceSlice site X size
  let incoming : Move seed small := ⟨(unit site X size).value, Map.equal_of_apply_eq (unit site X size).over⟩
  have lifts := SignatureNativeRelativeKanMappingUniform.uniformOfIso seed
    (targetSlice site host accepted X size target f) (small := small)
    (nativeChart seed size (raw_small site X size)) (nativeChart_over seed size (raw_small site X size))
    incoming (nativeSeedUnit_reads seed size (raw_small site X size))
    (targetFibre site host accepted (source := source site host accepted X size) (target := target) f).kan
  have exactRestriction : SignatureNativePrefixCoherentLoopLifting.restriction
      (sourceSlice site X size).project (over site host accepted X size target f)
        (SignatureNativePrefixLoopAttachment.Loop.read (unit site X size)) =
      SignatureNativePrefixRelativeMapSpaces.restrict seed.project (over site host accepted X size target f)
        small.project incoming.val incoming.property := by
    apply Map.equal_of_apply_eq
    intro d cube
    apply Subtype.ext
    apply Map.equal_of_apply_eq
    intro e point
    exact congrArg (fun map => cube.val.apply (map.apply point.1, point.2))
      (congrArg FamilyMap.value (SignatureNativePrefixLoopAttachment.Loop.name_read (unit site X size)))
  rw [exactRestriction]
  exact lifts

def contracted : ContractedFibres
    (restrictionMap site host accepted (source := source site host accepted X size) (target := target) f) :=
  (uniform site host accepted X size target f).contractedFibres

def centre : ZeroFibre site host accepted (source := source site host accepted X size) (target := target) f :=
  let fill := contracted site host accepted X size target f
  let goal := requested site host accepted (source := source site host accepted X size) (target := target) f
  ⟨fill.centre.apply goal, fill.sectionAt goal⟩

/-- In the original model category the centre yields a strict arrow
    over the prescribed earlier arrow, reading the original loop. -/
def arrow : StrictOver site host accepted (source := source site host accepted X size) (target := target) f :=
  zeroArrow site host accepted (source := source site host accepted X size) (target := target) f
    (centre site host accepted X size target f)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedLoopKanCompletion

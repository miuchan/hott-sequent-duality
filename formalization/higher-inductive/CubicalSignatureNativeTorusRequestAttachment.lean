import CubicalSignatureNativeTorusHornRequestImage
import CubicalSignatureNativeCheckedTorusRecordedGuard
import CubicalSignatureNativeSqueezedAttachmentUniform

namespace NatCubical.Glue.Sections.SignatureNativeTorusRequestAttachment

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeTorusCompositeSource (PrefixRead)
open SignatureNativeTorusCheckedFillers (data)
open SignatureNativeTorusCheckedHornNames (names selected selected_reads selected_over wedgeMap fillerMap)
open SignatureNativeTorusHornRequestImage (slice request evaluate request_reads guard_iff)
open SignatureNativeRelativeKanBoxArity (boxes)
open SignatureNativeNamedPathImage (Image onto)
open SignatureNativeTorusHornAttachment (Names FilledWedge namedWedge filler horn hornInclusion boundary)
open SignatureNativeRawTorusProduct (Wedge Circle ClockSquare boundaryInclusion)
open SignatureNativeTorusCommonAttachments (faceMap globular)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativePrefixRelativeMapSpaces (Product tensor snd)
open SignatureNativeGuardedCellFilling (faceContext extend extend_on_face extend_over)
open SignatureNativePrefixCellAttachment (pushout seed cell glue descend ext)
open SignatureNativePrefixCellAttachmentCubes (descendProduct product_ext)
open SignatureNativeUniformNameMotion (LiftsUniform)
open SignatureNativeRelativeKanSmallness (Small SmallAt pushout_small)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} (reader : PrefixRead host scope)

private abbrev Q := scope.total
private abbrev Square := Product ClockSquare.{u} (Q (scope := scope))

private def Orders : Context.{u} where
  At d := Bool × (Square (scope := scope)).At d
  restrict p sub := (p.1, (Square (scope := scope)).restrict p.2 sub)
  identity p := Prod.ext rfl ((Square (scope := scope)).identity p.2)
  compose p first next := Prod.ext rfl ((Square (scope := scope)).compose p.2 first next)
  congruent := fun {_ _} p {_ _} same => Prod.ext rfl ((Square (scope := scope)).congruent p.2 same)

def ordered : Map (Orders (scope := scope)) (boxes (slice reader)) where
  apply p := (request reader p.1).apply p.2
  natural p sub := (request reader p.1).natural p.2 sub

/-- Both orders share one literal image of admissible ambient J requests.
    Full equality of requests across the two orders is retained. -/
abbrev Requests := Image (ordered reader)

def requestIn (order : Bool) : Map (Square (scope := scope)) (Requests reader) :=
  (⟨fun p => (order, p), fun _ _ => rfl⟩ : Map (Square (scope := scope)) (Orders (scope := scope))).thenMap
    (onto (ordered reader))

def requestEval : Map (Requests reader) (data reader).total :=
  (SignatureNativeNamedPathImage.inclusion (ordered reader)).thenMap (evaluate reader)

theorem request_in_reads (order : Bool) :
    (requestIn reader order).thenMap (requestEval reader) = fillerMap reader order :=
  request_reads reader order

def visible : CofibrantParameterFace Cofibrations.original (Requests reader) where
  extent p := p.val.val.extent
  pull _ _ := rfl
  allows p := p.val.property
  test _ _ := Classical.propDecidable _

abbrev guard := SignatureNativeGuardedCellFilling.inclusion (visible reader)

theorem guard_lifts : LiftsUniform (guard reader) := by
  intro E B over uniform onFace target agrees
  let filled := extend (visible reader) uniform target onFace agrees
  exact ⟨filled, extend_on_face (visible reader) uniform target onFace agrees,
    extend_over (visible reader) uniform target onFace agrees⟩

abbrev WedgeImage := Image (wedgeMap reader)

def wedgeIn : Map (Product Wedge.{u} (Q (scope := scope))) (WedgeImage reader) := onto (wedgeMap reader)

def wedgeEval : Map (WedgeImage reader) (data reader).total :=
  SignatureNativeNamedPathImage.inclusion (wedgeMap reader)

private theorem request_visible (order : Bool) {d : Nat} (tick : ClockSquare.{u}.At d)
    (param : (Q (scope := scope)).At d) :
    (visible reader).Holds ((requestIn reader order).apply (tick, param)) ↔ horn.{u}.Holds tick :=
  guard_iff reader order tick param

private theorem guard_is_wedge {d : Nat} (p : (faceContext (visible reader)).At d) :
    ∃ wedgeProbe : (Product Wedge.{u} (Q (scope := scope))).At d,
      (wedgeMap reader).apply wedgeProbe = (requestEval reader).apply p.val := by
  obtain ⟨⟨order, ⟨tick, param⟩⟩, equal⟩ := SignatureNativeNamedPathImage.surjective (ordered reader) d p.val
  have active : (visible reader).Holds ((requestIn reader order).apply (tick, param)) := equal.symm ▸ p.property
  let wall := (⟨tick, (request_visible reader order tick param).mp active⟩ : (faceContext horn.{u}).At d)
  refine ⟨((boundary order).apply wall, param), ?_⟩
  have readerSide := congrArg (fun map => map.apply (wall, param)) ((names reader).agrees order)
  exact readerSide.trans
    ((congrArg (fun map => map.apply (tick, param)) (request_in_reads reader order)).symm.trans
      (congrArg (requestEval reader).apply equal))

/-- The full guard of a requested composition attaches to the literal
    original wedge observation. Equality of requests therefore makes
    both orders agree on the quotient guard. -/
def attachGuard : Map (faceContext (visible reader)) (WedgeImage reader) where
  apply p := ⟨(requestEval reader).apply p.val, guard_is_wedge reader p⟩
  natural p sub := Subtype.ext ((requestEval reader).natural p.val sub)

abbrev Horns := pushout (guard reader) (attachGuard reader)

def hornsEval : Map (Horns reader) (data reader).total :=
  descend (guard reader) (attachGuard reader) (wedgeEval reader) (requestEval reader) rfl

abbrev quotientWedge := (wedgeIn reader).thenMap (seed (guard reader) (attachGuard reader))
abbrev quotientFiller (order : Bool) := (requestIn reader order).thenMap (cell (guard reader) (attachGuard reader))

private def onGuard (order : Bool) : Map (Product (faceContext horn.{u}) (Q (scope := scope)))
    (faceContext (visible reader)) where
  apply p := ⟨(requestIn reader order).apply (p.1.val, p.2),
    (request_visible reader order p.1.val p.2).mpr p.1.property⟩
  natural p sub := Subtype.ext ((requestIn reader order).natural (p.1.val, p.2) sub)

private theorem on_guard_wedge (order : Bool) :
    (onGuard reader order).thenMap (attachGuard reader) =
      (tensor (boundary order) (Map.identityMap (Q (scope := scope)))).thenMap (wedgeIn reader) := by
  apply Map.equal_of_apply_eq
  intro d p
  apply Subtype.ext
  exact (congrArg (fun map => map.apply (p.1.val, p.2)) (request_in_reads reader order)).trans
    ((congrArg (fun map => map.apply p) ((names reader).agrees order)).symm)

private def hornNames : Names (Q (scope := scope)) (Horns reader) where
  onWedge := quotientWedge reader
  onFiller := quotientFiller reader
  agrees order :=
    (congrArg (fun map => map.thenMap (seed (guard reader) (attachGuard reader))) (on_guard_wedge reader order)).symm.trans
      (congrArg (onGuard reader order).thenMap (glue (guard reader) (attachGuard reader)))

/-- Quotient the actual two-horn attachment through the common
    admissible-request image and its whole visible guard. -/
def hornsQuotient : Map (Product FilledWedge.{u} (Q (scope := scope))) (Horns reader) :=
  (hornNames reader).name

theorem horns_reads : (hornsQuotient reader).thenMap (hornsEval reader) = selected reader := by
  apply Names.map_ext
  · exact (congrArg (fun data => data.onWedge.thenMap (hornsEval reader))
      (Names.read_name (hornNames reader))).trans (congrArg Names.onWedge (selected_reads reader)).symm
  · intro order
    exact (congrArg (fun data => (data.onFiller order).thenMap (hornsEval reader))
      (Names.read_name (hornNames reader))).trans
      ((request_in_reads reader order).trans (congrArg (fun data => data.onFiller order) (selected_reads reader)).symm)

private abbrev withQ {A B : Context.{u}} (f : Map A B) := tensor f (Map.identityMap (Q (scope := scope)))
private abbrev oldBoundary := faceMap globular.{u}
private abbrev oldSeed := seed boundaryInclusion oldBoundary.{u}
private abbrev oldCell := cell boundaryInclusion oldBoundary.{u}

abbrev fifthGuard := withQ (scope := scope) boundaryInclusion.{u}
abbrev fifthBoundary := (withQ (scope := scope) oldBoundary.{u}).thenMap (hornsQuotient reader)

/-- The whole written fifth cell is attached along its literal
    four-face map after the actual common request quotient. -/
abbrev Fifth := pushout (fifthGuard (scope := scope)) (fifthBoundary reader)

def quotient : Map (Product Globular.{u} (Q (scope := scope))) (Fifth reader) :=
  descendProduct boundaryInclusion oldBoundary (Q (scope := scope))
    ((hornsQuotient reader).thenMap (seed (fifthGuard (scope := scope)) (fifthBoundary reader)))
    (cell (fifthGuard (scope := scope)) (fifthBoundary reader))
    (glue (fifthGuard (scope := scope)) (fifthBoundary reader))

theorem quotient_seed :
    (withQ (scope := scope) oldSeed.{u}).thenMap (quotient reader) =
      (hornsQuotient reader).thenMap (seed (fifthGuard (scope := scope)) (fifthBoundary reader)) := rfl

theorem quotient_cell :
    (withQ (scope := scope) oldCell.{u}).thenMap (quotient reader) =
      cell (fifthGuard (scope := scope)) (fifthBoundary reader) := rfl

private theorem seed_lifts {K D A : Context.{u}} {attach : Map K A} {onGuard : Map K D}
    (lift : LiftsUniform onGuard) : LiftsUniform (seed onGuard attach) := by
  intro E B over uniform old want reads
  have fits : (attach.thenMap old).thenMap over = onGuard.thenMap ((cell onGuard attach).thenMap want) :=
    (congrArg attach.thenMap reads).trans (congrArg (fun map => map.thenMap want) (glue onGuard attach))
  obtain ⟨onCell, agree, exactCell⟩ := lift over uniform (attach.thenMap old) ((cell onGuard attach).thenMap want) fits
  exact ⟨descend onGuard attach old onCell agree.symm, rfl, ext onGuard attach reads exactCell⟩

theorem horn_seed_lifts :
    LiftsUniform (seed (fifthGuard (scope := scope)) (fifthBoundary reader)) :=
  seed_lifts (SignatureNativeSqueezedAttachmentUniform.boundary (Q (scope := scope)))

/-- The new name shape is attached from its literal wedge image by two
    successive uniform lifting steps. -/
theorem wedge_seed_lifts :
    LiftsUniform ((seed (guard reader) (attachGuard reader)).thenMap
      (seed (fifthGuard (scope := scope)) (fifthBoundary reader))) := by
  intro E B over uniform old target reads
  let fifthSeed := seed (fifthGuard (scope := scope)) (fifthBoundary reader)
  obtain ⟨hornLift, onWedge, atHorns⟩ := seed_lifts (guard_lifts reader)
    over uniform old (fifthSeed.thenMap target) reads
  obtain ⟨full, onHorns, atFifth⟩ := seed_lifts (SignatureNativeSqueezedAttachmentUniform.boundary (Q (scope := scope)))
    over uniform hornLift target atHorns
  exact ⟨full, (congrArg (seed (guard reader) (attachGuard reader)).thenMap onHorns).trans onWedge, atFifth⟩

private theorem horns_onto {d : Nat} : Function.Surjective (@(hornsQuotient reader).apply d) := by
  intro point
  induction point using Quot.ind with
  | mk point =>
    cases point with
    | inl old =>
      obtain ⟨w, exactWedge⟩ := SignatureNativeNamedPathImage.surjective (wedgeMap reader) d old
      have reads := congrArg (fun names => names.onWedge.apply w) (Names.read_name (hornNames reader))
      exact ⟨(namedWedge.apply w.1, w.2), reads.trans (congrArg (seed (guard reader) (attachGuard reader)).apply exactWedge)⟩
    | inr raw =>
      obtain ⟨⟨order, probe⟩, exactBox⟩ := SignatureNativeNamedPathImage.surjective (ordered reader) d raw
      have reads := congrArg (fun names => (names.onFiller order).apply probe) (Names.read_name (hornNames reader))
      exact ⟨((filler order).apply probe.1, probe.2),
        reads.trans (congrArg (cell (guard reader) (attachGuard reader)).apply exactBox)⟩

theorem quotient_onto {d : Nat} : Function.Surjective (@(quotient reader).apply d) := by
  intro point
  induction point using Quot.ind with
  | mk point =>
    cases point with
    | inl old =>
      obtain ⟨p, seen⟩ := horns_onto reader old
      exact ⟨(oldSeed.apply p.1, p.2), congrArg (seed (fifthGuard (scope := scope)) (fifthBoundary reader)).apply seen⟩
    | inr new =>
      exact ⟨(oldCell.apply new.1, new.2), rfl⟩

private theorem index_fits :
    (fifthBoundary reader).thenMap ((hornsEval reader).thenMap (data reader).over) =
      (fifthGuard (scope := scope)).thenMap (snd ClockSquare.{u} (Q (scope := scope))) := by
  let wall := withQ (scope := scope) oldBoundary.{u}
  have functorial := congrArg (fun (map : Map (Product FilledWedge.{u} (Q (scope := scope))) (data reader).total) =>
    wall.thenMap (map.thenMap (data reader).over)) (horns_reads reader)
  exact functorial.trans (congrArg wall.thenMap (selected_over reader))

/-- The literal parameter projection uses the original arity on both
    the recorded horn requests and the written fifth cell. -/
def index : Map (Fifth reader) (Q (scope := scope)) :=
  descend (fifthGuard (scope := scope)) (fifthBoundary reader) ((hornsEval reader).thenMap (data reader).over)
    (snd ClockSquare.{u} (Q (scope := scope))) (index_fits reader)

theorem quotient_index : (quotient reader).thenMap (index reader) = snd Globular.{u} (Q (scope := scope)) := by
  apply product_ext boundaryInclusion oldBoundary (Q (scope := scope))
  · exact (congrArg (fun map => map.thenMap (data reader).over) (horns_reads reader)).trans (selected_over reader)
  · rfl

/-- Smallness follows from the old parameter and the original small
    coordinate charts by images and two literal pushouts. -/
theorem small (parameters : Small.{u} (Q (scope := scope))) : Small.{u} (Fifth reader) := by
  let clockSmall := SignatureNativeRawTorusInitiality.clockSmall.{u}
  let squareSmall : Small.{u} (Square (scope := scope)) :=
    fun d => ((clockSmall d).product (clockSmall d)).product (parameters d)
  let boolSmall : SmallAt.{u} Bool := ⟨⟨ULift.{u} Bool, ULift.down, fun b => ⟨⟨b⟩, rfl⟩⟩⟩
  have requestSmall : Small.{u} (Requests reader) := fun d =>
    SmallAt.of_surjective (onto (ordered reader)).apply (SignatureNativeNamedPathImage.surjective (ordered reader) d)
      (boolSmall.product (squareSmall d))
  let circleSmall := SignatureNativeRawTorusInitiality.circleSmall.{u}
  have wedgeSmall : Small.{u} (WedgeImage reader) := fun d =>
    SmallAt.of_surjective (wedgeIn reader).apply (SignatureNativeNamedPathImage.surjective (wedgeMap reader) d)
      ((SmallAt.of_injective Subtype.val (fun _ _ => Subtype.ext) ((circleSmall d).product (circleSmall d))).product
        (parameters d))
  exact pushout_small (fifthGuard (scope := scope)) (fifthBoundary reader)
    (pushout_small (guard reader) (attachGuard reader) wedgeSmall requestSmall) squareSmall

section Factor

variable {E : Context.{u}} (name : Map (Product Globular.{u} (Q (scope := scope))) E)
  (hornName : Map (Horns reader) E)
  (reads : (hornsQuotient reader).thenMap hornName = (withQ (scope := scope) oldSeed.{u}).thenMap name)

private abbrev written := (withQ (scope := scope) oldCell.{u}).thenMap name

include reads in
private theorem fifth_glue :
    (fifthBoundary reader).thenMap hornName = (fifthGuard (scope := scope)).thenMap (written name) :=
  (congrArg (withQ (scope := scope) oldBoundary.{u}).thenMap reads).trans
    (congrArg (fun map => (withQ (scope := scope) map).thenMap name) (glue boundaryInclusion oldBoundary))

/-- A whole name descends as soon as its horn restriction factors
    through the actual common request attachment. The fifth cell
    retains its original complete reading. -/
def factor : Map (Fifth reader) E :=
  descend (fifthGuard (scope := scope)) (fifthBoundary reader) hornName (written name)
    (fifth_glue reader name hornName reads)

theorem factor_reads : (quotient reader).thenMap (factor reader name hornName reads) = name := by
  apply product_ext boundaryInclusion oldBoundary (Q (scope := scope))
  · exact reads
  · rfl

end Factor

section Recorded

open SignatureNativeCheckedTorusFifthStrict (CheckedBoundary)
open SignatureNativeCheckedTorusRecordedGuard (Recorded)

variable (S : CheckedBoundary.{u}) (named : Recorded S)

/-- Read a selected name on the actual request-labelled two horns
    together with its unchanged written fifth cell. -/
def read : Map (Fifth S.reader) S.E :=
  factor S.reader named.map.value (hornsEval S.reader) ((horns_reads S.reader).trans named.selected_seed.symm)

theorem read_exact : (quotient S.reader).thenMap (read S named) = named.map.value :=
  factor_reads S.reader named.map.value (hornsEval S.reader) ((horns_reads S.reader).trans named.selected_seed.symm)

/-- The factored reading retains the exact original parameter for
    every generalized quotient probe. -/
def readFamily : FamilyMap (index S.reader) S.projection (Map.identityMap (Q (scope := S.scope))) where
  value := read S named
  over := by
    intro d p
    obtain ⟨root, rfl⟩ := quotient_onto S.reader p
    exact (congrArg (fun map => S.projection.apply (map.apply root)) (read_exact S named)).trans
      ((named.map.over root).trans (congrArg (fun map => map.apply root) (quotient_index S.reader)).symm)

end Recorded

end
end NatCubical.Glue.Sections.SignatureNativeTorusRequestAttachment

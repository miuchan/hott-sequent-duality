import CubicalSignatureNativeLoggedKanCover
import CubicalSignatureNativeTorusRequestAttachment
import CubicalSignatureNativePushoutReadInjection
import CubicalSignatureNativeRawTorusInitiality

namespace NatCubical.Glue.Sections.SignatureNativeTorusLoggedNameCover

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeCheckedTorusFifthStrict (CheckedBoundary)
open SignatureNativeCheckedTorusRecordedGuard (Recorded)
open SignatureNativeTorusCheckedFillers (ambient data)
open SignatureNativeTorusHornRequestImage (slice)
open SignatureNativeTorusRequestAttachment (WedgeImage wedgeEval Requests requestEval attachGuard guard Horns hornsEval
  visible Fifth fifthGuard fifthBoundary read read_exact quotient index)
open SignatureNativeRelativeKanBoxArity (boxes)
open SignatureNativeRelativeKanSmallness (Small SmallAt boxes_small)
open SignatureNativeRawTorusProduct (ClockSquare squareBoundary)
open SignatureNativePrefixRelativeMapSpaces (Product fst)
open SignatureNativeGuardedCellFilling (faceContext pullFace inclusion)
open SignatureNativePrefixCellAttachment (pushout seed cell descend glue ext)
open SignatureNativeLoggedKanCover (labelled labelled_generic_read extendLabels extendLabels_reads extendLabels_off)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u

noncomputable section

variable (S : CheckedBoundary.{u})

private abbrev Q := S.scope.total
private abbrev prior := slice S.reader
abbrev Cell := Product ClockSquare.{u} (Q S)

/-- Separate the three sorts of visible names, allowing an empty default
    in dimensions where the original carrier may be empty. -/
abbrev Labels (n : Nat) := Option (S.E.At n ⊕ ((boxes (prior S)).At n ⊕ (Cell S).At n))

private abbrev wedgeTag (n : Nat) (p : S.E.At n) : Labels S n := some (.inl p)
private abbrev boxTag (n : Nat) (p : (boxes (prior S)).At n) : Labels S n := some (.inr (.inl p))
private abbrev cellTag (n : Nat) (p : (Cell S).At n) : Labels S n := some (.inr (.inr p))

open SignatureNativeLoggedKanCover (Tables cover project tag graph chosen run run_on run_projects run_off)

abbrev carrier := cover (Labels S) (prior S)
abbrev projection := project (Labels S) (prior S)
abbrev kan := chosen (Labels S) (prior S) (ambient S.reader) (boxTag S)

abbrev wedgeGraph := graph (Labels S) (prior S) (wedgeTag S)
abbrev runBox := run (Labels S) (prior S) (ambient S.reader) (boxTag S) (wedgeTag S)

private abbrev onWedge := (wedgeEval S.reader).thenMap (wedgeGraph S).value
private abbrev onRequest := (SignatureNativeNamedPathImage.inclusion (SignatureNativeTorusRequestAttachment.ordered S.reader)).thenMap (runBox S)

private theorem hornsFit : (attachGuard S.reader).thenMap (onWedge S) = (guard S.reader).thenMap (onRequest S) :=
  Map.equal_of_apply_eq fun point =>
    (run_on (Labels S) (prior S) (ambient S.reader) (boxTag S) (wedgeTag S) point.val.val point.property).symm

/-- Lift both named J horns using actual logged composition. Full
    request equality, including equality across orders, is retained. -/
def horns : Map (Horns S.reader) (carrier S) :=
  descend (guard S.reader) (attachGuard S.reader) (onWedge S) (onRequest S) (hornsFit S)

theorem horns_projects : (horns S).thenMap (projection S) = hornsEval S.reader := by
  apply ext (guard S.reader) (attachGuard S.reader)
  · rfl
  · exact Map.equal_of_apply_eq fun p => run_projects (Labels S) (prior S) (ambient S.reader) (boxTag S) (wedgeTag S) p.val

private theorem onWedge_tag {d : Nat} (point : (WedgeImage S.reader).At d) :
    ((onWedge S).apply point).2 d (genericCube d) = wedgeTag S d point.val :=
  labelled_generic_read (Labels S) (wedgeTag S) point.val

private theorem onRequest_tag {d : Nat} (point : (Requests S.reader).At d) (away : ¬ (visible S.reader).Holds point) :
    ((onRequest S).apply point).2 d (genericCube d) = boxTag S d point.val :=
  run_off (Labels S) (prior S) (ambient S.reader) (boxTag S) (wedgeTag S) point.val away

private theorem request_off {d : Nat} {point : (Requests S.reader).At d}
    (away : ¬ ∃ inside : (faceContext (visible S.reader)).At d, (guard S.reader).apply inside = point) :
    ¬ (visible S.reader).Holds point := fun visible => away ⟨⟨point, visible⟩, rfl⟩

theorem horns_injective (d : Nat) : Function.Injective (@(horns S).apply d) := by
  apply SignatureNativePushoutReadInjection.injective _ _ _ _ (hornsFit S)
  · intro a b same
    exact Subtype.ext (congrArg Prod.fst same)
  · intro p q awayP awayQ same
    apply Subtype.ext
    have tags := (onRequest_tag S p (request_off S awayP)).symm.trans
      ((congrArg (fun value => value.2 d (genericCube d)) same).trans
        (onRequest_tag S q (request_off S awayQ)))
    exact Sum.inl.inj (Sum.inr.inj (Option.some.inj tags))
  · intro w r away same
    have tags := (onWedge_tag S w).symm.trans
      ((congrArg (fun value => value.2 d (genericCube d)) same).trans
        (onRequest_tag S r (request_off S away)))
    cases tags

private theorem horns_tag {d : Nat} (p : (Horns S.reader).At d) :
    (∃ old, ((horns S).apply p).2 d (genericCube d) = wedgeTag S d old) ∨
      ∃ box, ((horns S).apply p).2 d (genericCube d) = boxTag S d box := by
  classical
  induction p using Quot.ind with
  | mk point =>
    cases point with
    | inl old => exact Or.inl ⟨old.val, onWedge_tag S old⟩
    | inr request =>
      by_cases active : (visible S.reader).Holds request
      · let wall := (⟨request, active⟩ : (faceContext (visible S.reader)).At d)
        have reads := congrArg (fun m => m.apply wall) (hornsFit S)
        exact Or.inl ⟨((attachGuard S.reader).apply wall).val, (congrArg (fun p => p.2 d (genericCube d)) reads).symm.trans
          (onWedge_tag S ((attachGuard S.reader).apply wall))⟩
      · exact Or.inr ⟨request.val, onRequest_tag S request active⟩

private abbrev four : CofibrantParameterFace Cofibrations.original (Cell S) :=
  pullFace squareBoundary.{u} (fst ClockSquare (Q S))

private def frame : Map (faceContext (four S)) (Product (faceContext squareBoundary.{u}) (Q S)) :=
  ⟨fun p => (⟨p.val.1, p.property⟩, p.val.2), fun _ _ => rfl⟩

private def unframe : Map (Product (faceContext squareBoundary.{u}) (Q S)) (faceContext (four S)) :=
  ⟨fun p => ⟨(p.1.val, p.2), p.1.property⟩, fun _ _ => rfl⟩

private abbrev fifthName := (fifthBoundary S.reader).thenMap (horns S)
private abbrev cellWall := ((frame S).thenMap (fifthName S)).thenMap (tag (Labels S) (prior S))
private abbrev outsideCell := labelled (Labels S) (cellTag S)
private abbrev raisedLabels := extendLabels (Labels S) (four S) (cellWall S) (outsideCell S)

variable (body : Recorded S)

private abbrev originalCell := (cell (fifthGuard (scope := S.scope)) (fifthBoundary S.reader)).thenMap (read S body)

/-- The retained fifth cell gets its own tag outside its four original
    faces. On the faces it reads the already labelled horns exactly. -/
def fifthCell : Map (Cell S) (carrier S) where
  apply point := ((originalCell S body).apply point, (raisedLabels S).apply point)
  natural point sub := Prod.ext ((originalCell S body).natural point sub) ((raisedLabels S).natural point sub)

private theorem cellFits : (fifthBoundary S.reader).thenMap (horns S) =
    (fifthGuard (scope := S.scope)).thenMap (fifthCell S body) := by
  apply Map.equal_of_apply_eq
  intro d point
  apply Prod.ext
  · have old := congrArg (fun map => map.apply ((fifthBoundary S.reader).apply point)) (horns_projects S)
    have push := congrArg (fun map => (read S body).apply (map.apply point)) (glue (fifthGuard (scope := S.scope)) (fifthBoundary S.reader))
    exact old.trans push
  · have exactLabels := congrArg (fun map => map.apply ((unframe S).apply point))
      (extendLabels_reads (Labels S) (four S) (cellWall S) (outsideCell S))
    exact exactLabels.symm

/-- The chosen named attachment on the marked logged cover. On the
    old carrier its image recovers the original entire selected name. -/
def selectedName : Map (Fifth S.reader) (carrier S) :=
  descend (fifthGuard (scope := S.scope)) (fifthBoundary S.reader) (horns S) (fifthCell S body) (cellFits S body)

theorem selected_projects :
    (selectedName S body).thenMap (projection S) = read S body := by
  apply ext (fifthGuard (scope := S.scope)) (fifthBoundary S.reader)
  · exact horns_projects S
  · rfl

private theorem fifth_off {d : Nat} {point : (Cell S).At d}
    (away : ¬ ∃ wall, (fifthGuard (scope := S.scope)).apply wall = point) : ¬ (four S).Holds point :=
  fun yes => away ⟨(⟨point.1, yes⟩, point.2), rfl⟩

private theorem cell_tag {d : Nat} (point : (Cell S).At d) (away : ¬ (four S).Holds point) :
    ((fifthCell S body).apply point).2 d (genericCube d) = cellTag S d point :=
  (extendLabels_off (Labels S) (four S) (cellWall S) (outsideCell S) point away).trans
    (labelled_generic_read (Labels S) (cellTag S) point)

/-- The new chosen name has exactly the structural request quotient as
    its image. In particular, the two orders can coincide only as
    already accounted for by the common literal request. -/
theorem selected_injective (d : Nat) : Function.Injective (@(selectedName S body).apply d) := by
  apply SignatureNativePushoutReadInjection.injective _ _ _ _ (cellFits S body) (horns_injective S d)
  · intro p q awayP awayQ same
    have labels := (cell_tag S body p (fifth_off S awayP)).symm.trans
      ((congrArg (fun point => point.2 d (genericCube d)) same).trans (cell_tag S body q (fifth_off S awayQ)))
    exact Sum.inr.inj (Sum.inr.inj (Option.some.inj labels))
  · intro old next away same
    rcases horns_tag S old with ⟨wedge, reads⟩ | ⟨request, reads⟩
    all_goals
      have labels := reads.symm.trans ((congrArg (fun point => point.2 d (genericCube d)) same).trans
        (cell_tag S body next (fifth_off S away)))
      cases labels


open BrownDenominators (UniformFillers)
open SignatureNativeTorusRecordedModels (Globular)
open SignatureNativePrefixRelativeMapSpaces (snd tensor)
open SignatureNativeCheckedTorusRecordedGuard (seedIn)
open SignatureNativeTorusHornAttachment (Names)
open SignatureNativeTorusRequestAttachment (hornsQuotient requestIn quotient_index quotient_seed readFamily)

/-- The raw cover is marked independently of its logged chosen Kan. -/
def marked : UniformFillers (over := projection S) Cofibrations.original :=
  SignatureNativeLoggedKanCover.uniform (Labels S) (prior S) (fun _ => none)

theorem preserves : (SignatureNativeLoggedKanCover.projection (Labels S) (prior S)).Preserves
    (kan S) (ambient S.reader) := SignatureNativeLoggedKanCover.preserves _ _ _ _

private theorem option_small {A : Type (u+1)} (small : SmallAt.{u,u+1} A) : SmallAt.{u,u+1} (Option A) := by
  obtain ⟨covering⟩ := small
  refine ⟨⟨Option covering.names, Option.map covering.read, ?_⟩⟩
  intro point
  cases point with
  | none => exact ⟨none, rfl⟩
  | some point => obtain ⟨pre, rfl⟩ := covering.covers point; exact ⟨some pre, rfl⟩

/-- The extra labels fit in the same small universe as the original
    carrier and the admissible relative boxes over its small arity. -/
theorem small (base : Small.{u} (Q S)) (old : Small.{u} S.E) : Small.{u} (carrier S) := by
  apply SignatureNativeLoggedKanCover.cover_small (Labels S) (prior S) old
  intro n
  let clock := SignatureNativeRawTorusInitiality.clockSmall.{u}
  exact option_small ((old n).sum ((boxes_small (prior S) base old n).sum
    (((clock n).product (clock n)).product (base n))))

/-- Present the logged candidate by the original parameter and a
    degreewise injective map on its exact request quotient. -/
def nameFamily : FamilyMap (index S.reader) (SignatureNativeLoggedKanCover.over (Labels S) (prior S))
    (Map.identityMap (Q S)) where
  value := selectedName S body
  over point := (congrArg (fun m : Map (Fifth S.reader) S.E => S.projection.apply (m.apply point)) (selected_projects S body)).trans
    ((readFamily S body).over point)

/-- The original written whole name in the marked cover, read via the
    injective quotient formed by the common request image. -/
def liftedName : FamilyMap (snd Globular.{u} (Q S)) (SignatureNativeLoggedKanCover.over (Labels S) (prior S))
    (Map.identityMap (Q S)) where
  value := (quotient S.reader).thenMap (selectedName S body)
  over point := ((nameFamily S body).over ((quotient S.reader).apply point)).trans
    (congrArg (fun m => m.apply point) (quotient_index S.reader))

theorem lifted_projects : (liftedName S body).value.thenMap (projection S) = body.map.value :=
  (congrArg (quotient S.reader).thenMap (selected_projects S body)).trans (read_exact S body)

open SignatureNativeNamedPathImage (Image onto)
open CubicalMaps (Iso)

private def selectedImage : Map (Fifth S.reader) (Image (liftedName S body).value) where
  apply point := ⟨(selectedName S body).apply point, by
    obtain ⟨raw, seen⟩ := SignatureNativeTorusRequestAttachment.quotient_onto S.reader point
    exact ⟨raw, congrArg (selectedName S body).apply seen⟩⟩
  natural point sub := Subtype.ext ((selectedName S body).natural point sub)

private theorem same_quotient {d : Nat} {p q : (Product Globular.{u} (Q S)).At d}
    (same : (liftedName S body).value.apply p = (liftedName S body).value.apply q) :
    (quotient S.reader).apply p = (quotient S.reader).apply q :=
  selected_injective S body d same

private def readImage : Map (Image (liftedName S body).value) (Fifth S.reader) :=
  SignatureNativeNamedPathImage.descend (liftedName S body).value (quotient S.reader) (same_quotient S body)

/-- The observed image of the protected whole name is exactly the
    request-and-fifth attachment, with its entire natural parameter. -/
def imageIso : Iso (Fifth S.reader) (Image (liftedName S body).value) where
  forward := selectedImage S body
  backward := readImage S body
  backward_forward point := by
    obtain ⟨raw, rfl⟩ := SignatureNativeTorusRequestAttachment.quotient_onto S.reader point
    exact congrArg (fun map => map.apply raw)
      (SignatureNativeNamedPathImage.descend_reads (liftedName S body).value (quotient S.reader) (same_quotient S body))
  forward_backward point := by
    obtain ⟨raw, rfl⟩ := SignatureNativeNamedPathImage.surjective (liftedName S body).value _ point
    apply Subtype.ext
    exact congrArg (selectedName S body).apply (congrArg (fun map => map.apply raw)
      (SignatureNativeNamedPathImage.descend_reads (liftedName S body).value (quotient S.reader) (same_quotient S body)))

theorem image_name : (imageIso S body).forward.thenMap
    (SignatureNativeNamedPathImage.inclusion (liftedName S body).value) = selectedName S body := rfl

private abbrev liftedHorns := (tensor seedIn (Map.identityMap (Q S))).thenMap (liftedName S body).value

/-- The lifted wedge uses exactly the old whole wedge names, tagged
    through the one strict graph. -/
theorem lifted_wedge : (Names.read (liftedHorns S body)).onWedge =
    (SignatureNativeTorusCheckedHornNames.wedgeMap S.reader).thenMap (wedgeGraph S).value := by
  have openHorns : liftedHorns S body = (hornsQuotient S.reader).thenMap (horns S) := by
    have ret := congrArg (fun map => map.thenMap (selectedName S body)) (quotient_seed S.reader)
    exact ret
  rw [openHorns]
  -- The named wedge is the old branch of the actual pushout.
  rfl

/-- Before reflecting the old wedge into a native chart, the supplied
    lifted horn is already the actual logged composition of the graph
    of the checked original request. -/
theorem lifted_horn (order : Bool) : (Names.read (liftedHorns S body)).onFiller order =
    (SignatureNativeTorusHornRequestImage.request S.reader order).thenMap (runBox S) := by
  have openHorns : liftedHorns S body = (hornsQuotient S.reader).thenMap (horns S) :=
    congrArg (fun map => map.thenMap (selectedName S body)) (quotient_seed S.reader)
  rw [openHorns]
  cases order <;> rfl

end
end NatCubical.Glue.Sections.SignatureNativeTorusLoggedNameCover

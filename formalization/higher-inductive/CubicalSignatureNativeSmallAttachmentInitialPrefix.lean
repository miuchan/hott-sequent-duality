import CubicalSignatureNativeSmallAttachmentInitiality

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentInitialPrefix

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow category Marked)
open SignatureNativeSmallAttachmentCompletion (candidate candidates completion completionObject completionMap lift lift_comp
  lift_source_change unit unit_natural)
open SignatureNativeSmallAttachmentInitiality (unitInverse liftAtIdentity)
open SignatureNativeSmallAttachmentHomotopy (Localized includeMaps)
open SignatureNativeRelativeKanSmallness (Small)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedDerivedInitiality (Initial)
open GuardedCarrierReflection
open RoofLocalization (Functor Inverse)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {arity : Shape P.paths} (attached : Attachment arity)
  (base : ∀ X : P.models.Obj, Small.{u} (arity.space X)) (raw : ∀ X : P.models.Obj, Small.{u} (attached.total X))

abbrev Earlier := Localization.category (D := P.models) P.Marked
private abbrev includeEarlier := Localization.includeMaps (D := P.models) P.Marked

variable (inverted : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y), P.Marked f →
  Inverse ((includeMaps attached).map ((candidates base raw).map f)))

/-- A candidate functor that inverts the earlier marks descends to the
    earlier localization. Its target uses the original display marks. -/
def localizedCandidates : Functor (Earlier (P := P)) (Localized attached) :=
  Localization.descend (D := P.models) (fun {_ _} f => P.Marked f)
    ((candidates base raw).comp (includeMaps attached)) inverted

private theorem candidateReads {X Y : P.models.Obj} (f : P.models.Hom X Y) :
    (localizedCandidates attached base raw inverted).map ((includeEarlier (P := P)).map f) =
      (includeMaps attached).map ((candidates base raw).map f) := rfl

private abbrev designated (Y : Model attached) := lift base (raw Y.old) (Y := Y) (P.models.id Y.old)

private theorem designated_natural {X Y : Model attached} (f : Arrow X Y) :
    ((candidates base raw).map f.old).thenDo (designated attached base raw Y) =
      (designated attached base raw X).thenDo (completionMap base f) := by
  exact (lift_source_change base (raw X.old) (raw Y.old) f.old (P.models.id Y.old)).trans
    ((congrArg (lift base (raw X.old) (Y := Y)) ((P.models.then_id f.old).trans (P.models.id_then f.old).symm)).trans
      (lift_comp base (raw X.old) (P.models.id X.old) f).symm)

variable {start : P.models.Obj} (prior : Initial (D := Earlier (P := P)) start)

private abbrev liftFromPrefix (Y : Model attached) : (Localized attached).Hom (candidate base (raw start)) (completionObject base Y) :=
  (Localized attached).thenDo ((localizedCandidates attached base raw inverted).map (prior.arrow Y.old))
    ((includeMaps attached).map (designated attached base raw Y))

private theorem liftFromPrefix_natural {X Y : Model attached} (f : Arrow X Y) :
    (Localized attached).thenDo (liftFromPrefix attached base raw inverted prior X)
      ((includeMaps attached).map (completionMap base f)) = liftFromPrefix attached base raw inverted prior Y := by
  let L := Localized attached
  let Q := includeMaps attached
  let F := localizedCandidates attached base raw inverted
  let mark := (includeEarlier (P := P)).map f.old
  let u := Q.map (designated attached base raw X)
  let v := Q.map (designated attached base raw Y)
  have square : L.thenDo u (Q.map (completionMap base f)) = L.thenDo (F.map mark) v :=
    (Q.map_comp _ _).symm.trans ((congrArg Q.map (designated_natural attached base raw f).symm).trans
      ((Q.map_comp _ _).trans (congrArg (fun map => L.thenDo map v) (candidateReads attached base raw inverted f.old).symm)))
  have old : (Earlier (P := P)).thenDo (prior.arrow X.old) mark = prior.arrow Y.old := prior.unique _ _
  exact (L.assoc _ _ _).trans ((congrArg (L.thenDo (F.map (prior.arrow X.old))) square).trans
    ((L.assoc _ _ _).symm.trans (congrArg (fun map => L.thenDo map v)
      ((F.map_comp _ _).symm.trans (congrArg F.map old)))))

private theorem liftFromPrefix_at_start : liftFromPrefix attached base raw inverted prior (candidate base (raw start)) =
    (includeMaps attached).map (unit base (candidate base (raw start))) := by
  let L := Localized attached
  let F := localizedCandidates attached base raw inverted
  let c := (includeMaps attached).map (designated attached base raw (candidate base (raw start)))
  have atStart : F.map (prior.arrow start) = L.id (candidate base (raw start)) :=
    (congrArg F.map (prior.unique _ ((Earlier (P := P)).id start)).symm).trans (F.map_id start)
  exact (congrArg (fun map => L.thenDo map c) atStart).trans
    ((L.id_then c).trans (liftAtIdentity attached base (raw start)))

/-- The earlier object need only be initial after localization when
    the completed candidates send earlier marks to invertible maps. -/
def localizedInitial : Initial (D := Localized attached) (candidate base (raw start)) :=
  Localization.initialOfLocalizedReplacement (D := category attached) (fun {_ _} f => Marked attached f) (completion base)
    (unit base) (liftFromPrefix attached base raw inverted prior) (unitInverse attached base) (unit_natural base)
    (liftFromPrefix_natural attached base raw inverted prior) (liftFromPrefix_at_start attached base raw inverted prior)

end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentInitialPrefix

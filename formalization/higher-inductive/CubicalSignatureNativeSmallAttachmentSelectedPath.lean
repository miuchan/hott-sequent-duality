import CubicalSignatureNativeSmallAttachmentPointwisePath
import CubicalSignatureLocalizedRoofRefinements
import CubicalSignatureLocalizedInitialCone

namespace NatCubical.Glue.Sections.SignatureNativeSmallAttachmentSelectedPath

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow Marked category)
open SignatureNativeSmallAttachmentPointwisePath (model constant evaluate evaluate_marked split witness witness_evaluate)
open SignatureNativeSmallAttachmentHomotopy (FixesAttachment)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open GuardedCarrierReflection
open SignatureLocalizedRoofRefinements (StrictLift)

universe u v w

noncomputable section

variable {K : Context.{u}} {P : Prefix K} {arity : Shape P.paths} {attached : Attachment arity}
  {S : SortCategory.{v,w}} (present : Functor S (category attached)) (strict : StrictLift present)
  (weak : ∀ {X Y : S.Obj}, S.Hom X Y → Prop)
  (agrees : ∀ {X Y : S.Obj} (arrow : S.Hom X Y), Marked attached (present.map arrow) ↔ weak arrow)
  {X path : S.Obj} (reads : present.obj path = model attached (present.obj X))

private abbrev geometry := category attached
private abbrev maps := Localization.includeMaps weak

private def rawConstant : Arrow (present.obj X) (present.obj path) :=
  MarkedComma.castArrow (A := geometry (attached := attached)) rfl reads.symm (constant attached (present.obj X))

private def rawEval (side : Bool) : Arrow (present.obj path) (present.obj X) :=
  MarkedComma.castArrow (A := geometry (attached := attached)) reads.symm rfl (evaluate attached (present.obj X) side)

def cap : S.Hom X path := strict.lift (rawConstant present reads)
def endpoint (side : Bool) : S.Hom path X := strict.lift (rawEval present reads side)

private theorem cast_comp {A : SortCategory} {X Y Y' Z : A.Obj}
    (same : Y = Y') (first : A.Hom X Y) (next : A.Hom Y Z) :
    A.thenDo (MarkedComma.castArrow (A := A) rfl same first) (MarkedComma.castArrow (A := A) same rfl next) =
      A.thenDo first next := by cases same; rfl

private theorem comp_eq {A : SortCategory} {X Y Z : A.Obj} {first first' : A.Hom X Y} {next next' : A.Hom Y Z}
    (left : first = first') (right : next = next') : A.thenDo first next = A.thenDo first' next' := by
  cases left
  cases right
  rfl

include strict in
private theorem reflect {first next : S.Hom X X} (same : present.map first = present.map next) :
    first = next :=
  (strict.recovers first).symm.trans ((congrArg strict.lift same).trans (strict.recovers next))

theorem split_cap (side : Bool) : S.thenDo (cap present strict reads) (endpoint present strict reads side) = S.id X := by
  apply reflect present strict
  exact (present.map_comp _ _).trans
    ((comp_eq (A := geometry (attached := attached)) (strict.reads (rawConstant present reads)) (strict.reads (rawEval present reads side))).trans
      ((cast_comp (A := geometry (attached := attached)) reads.symm (constant attached (present.obj X)) (evaluate attached (present.obj X) side)).trans
        ((split attached (present.obj X) side).trans (present.map_id X).symm)))

private theorem cast_marked {Y Y' Z : Model attached} (same : Y = Y') (arrow : Arrow Y Z)
    (marked : Marked attached arrow) : Marked attached (MarkedComma.castArrow (A := geometry (attached := attached)) same rfl arrow) := by
  cases same
  exact marked

include agrees in
theorem endpoint_marked (side : Bool) : weak (endpoint present strict reads side) := by
  apply (agrees _).mp
  exact (strict.reads (rawEval present reads side)).symm ▸
    cast_marked reads.symm _ (evaluate_marked attached (present.obj X) side)

include agrees in
/-- The pointwise path display gives two equal marked evaluations
    inside the selected localization. -/
theorem endpoints_equal :
    (maps weak).map (endpoint present strict reads false) = (maps weak).map (endpoint present strict reads true) :=
  Localization.equal_of_marked_section (D := S) weak (endpoint present strict reads false) (endpoint present strict reads true)
    (cap present strict reads) (endpoint_marked present strict weak agrees reads false)
    (split_cap present strict reads false) (split_cap present strict reads true)

variable {Y : S.Obj} (base : P.models.Hom (present.obj Y).old (present.obj X).old)
  (line : RelativeMapHomotopy ((present.obj Y).project.thenMap (arity.change base)) (present.obj X).project)
  (fixed : FixesAttachment attached (present.obj X) base line)

private def witnessArrow : Arrow (present.obj Y) (present.obj path) :=
  MarkedComma.castArrow (A := geometry (attached := attached)) rfl reads.symm
    (witness attached (present.obj X) base line fixed)

private def link : S.Hom Y path := strict.lift (witnessArrow present reads base line fixed)

include fixed in
private theorem reads_link (side : Bool) (arrow : S.Hom Y X) (older : (present.map arrow).old = base)
    (whole : (present.map arrow).value = (line.atEnd side).value) :
    S.thenDo (link present strict reads base line fixed) (endpoint present strict reads side) = arrow := by
  have same : present.map (S.thenDo (link present strict reads base line fixed) (endpoint present strict reads side)) =
      present.map arrow :=
    (present.map_comp _ _).trans
      ((comp_eq (A := geometry (attached := attached)) (strict.reads (witnessArrow present reads base line fixed))
        (strict.reads (rawEval present reads side))).trans
        ((cast_comp (A := geometry (attached := attached)) reads.symm (witness attached (present.obj X) base line fixed)
          (evaluate attached (present.obj X) side)).trans (witness_evaluate attached (present.obj X) base line fixed side _ older whole)))
  exact (strict.recovers _).symm.trans ((congrArg strict.lift same).trans (strict.recovers _))

include strict agrees reads fixed in
/-- A stationary relative homotopy of the full named shape gives an
    equality of the two actual selected localized arrows. -/
theorem equal_of_relative (first next : S.Hom Y X)
    (firstBase : (present.map first).old = base) (nextBase : (present.map next).old = base)
    (lower : (present.map first).value = (line.atEnd false).value)
    (upper : (present.map next).value = (line.atEnd true).value) :
    (maps weak).map first = (maps weak).map next :=
  ((congrArg (maps weak).map (reads_link present strict reads base line fixed false first firstBase lower).symm).trans
    ((maps weak).map_comp _ _)).trans
      ((congrArg ((Localization.category weak).thenDo ((maps weak).map (link present strict reads base line fixed)))
        (endpoints_equal present strict weak agrees reads)).trans
        (((maps weak).map_comp _ _).symm.trans
          (congrArg (maps weak).map (reads_link present strict reads base line fixed true next nextBase upper))))

section Roofs

open OperationalHypercovers (Cocycle)

variable {T : S.Obj} {before after : Cocycle weak T X}
  (compare : S.Hom before.apex after.apex)
  (left : S.thenDo compare after.left = before.left)
  (earlier : P.models.Hom (present.obj before.apex).old (present.obj X).old)
  (hom : RelativeMapHomotopy ((present.obj before.apex).project.thenMap (arity.change earlier)) (present.obj X).project)
  (stationary : FixesAttachment attached (present.obj X) earlier hom)

include strict agrees reads stationary left in
/-- A strict left triangle and a right-leg homotopy fixing the complete
    name suffice for equality of already selected fractions. -/
theorem fraction_equal
    (fromBefore : (present.map before.right).old = earlier)
    (fromAfter : (present.map (S.thenDo compare after.right)).old = earlier)
    (lower : (present.map before.right).value = (hom.atEnd false).value)
    (upper : (present.map (S.thenDo compare after.right)).value = (hom.atEnd true).value) :
    Localization.fraction weak before = Localization.fraction weak after :=
  Localization.fraction_over weak ((maps weak).map compare)
    (((maps weak).map_comp _ _).symm.trans (congrArg (maps weak).map left))
    (((maps weak).map_comp _ _).symm.trans
      (equal_of_relative present strict weak agrees reads earlier hom stationary before.right
        (S.thenDo compare after.right) fromBefore fromAfter lower upper).symm)

end Roofs

end
end NatCubical.Glue.Sections.SignatureNativeSmallAttachmentSelectedPath

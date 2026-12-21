import CubicalSignatureNativeExpandedPointLoopGeometry
import CubicalSignatureMarkedRestrictionComparison

namespace NatCubical.Glue.Sections.SignatureNativeExpandedPointLoopEquivalence

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeExpandedAttachmentDownstream (Reflexive)
open SignatureNativeExpandedPointLoopGeometry (readArrow writeArrow read_writeArrow write_readArrow read_marks)
open SignatureNativeExpandedPointLoopWrite (native circle geometric write)
open SignatureNativeExpandedPointLoopRead (read read_write)
open SignatureNativeSmallAttachmentModels (Arrow Marked)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation Inverse)
open GuardedCarrierReflection
open RoofNerves

universe u x y z

noncomputable section

set_option maxHeartbeats 1000000

private theorem congrPair {A : Sort x} {B : Sort y} {C : Sort z} (f : A → B → C) {a a' : A} {b b' : B}
    (left : a = a') (right : b = b') : f a b = f a' b' := by
  cases left
  cases right
  rfl

section Cast

variable {C : SortCategory.{x,y}} {a b c a' b' c' : C.Obj}

private abbrev cast (source : a = a') (target : b = b') (f : C.Hom a b) :=
  MarkedComma.castArrow (A := C) source target f

private theorem cast_id (same : a = a') : cast same same (C.id a) = C.id a' := by
  cases same
  rfl

private theorem cast_comp (first : C.Hom a b) (next : C.Hom b c)
    (source : a = a') (middle : b = b') (target : c = c') :
    cast source target (C.thenDo first next) = C.thenDo (cast source middle first) (cast middle target next) := by
  cases source
  cases middle
  cases target
  rfl

private abbrev up (same : a' = a) := cast rfl same.symm (C.id a)
private abbrev down (same : a' = a) := cast same.symm rfl (C.id a)

private theorem up_natural (source : a' = a) (target : b' = b) (f : C.Hom a b) :
    C.thenDo f (up target) = C.thenDo (up source) (cast source.symm target.symm f) := by
  cases source
  cases target
  exact (C.then_id _).trans (C.id_then _).symm

private theorem down_natural (source : a' = a) (target : b' = b) (f : C.Hom a b) :
    C.thenDo (cast source.symm target.symm f) (down target) = C.thenDo (down source) f := by
  cases source
  cases target
  exact (C.then_id _).trans (C.id_then _).symm

private theorem up_down (same : a' = a) : C.thenDo (up same) (down same) = C.id a := by
  cases same
  exact C.id_then _

private theorem down_up (same : a' = a) : C.thenDo (down same) (up same) = C.id a' := by
  cases same
  exact C.id_then _

private theorem cast_marked (mark : ∀ {X Y}, C.Hom X Y → Prop)
    (source : a = a') (target : b = b') (f : C.Hom a b) :
    mark (cast source target f) ↔ mark f := by
  cases source
  cases target
  rfl

end Cast

variable {B : Context.{u}} (P : Prefix B) (host : Host.{u}) (reflexive : Reflexive host)

private abbrev G := geometric P
private abbrev N := (native P host reflexive).models

def forget : Functor (N P host reflexive) (G P) where
  obj := read P host reflexive
  map := readArrow P host reflexive
  map_id _ := Arrow.ext rfl rfl
  map_comp _ _ := Arrow.ext rfl rfl

private theorem faithful {X Y : (N P host reflexive).Obj} {f g : (N P host reflexive).Hom X Y}
    (same : (forget P host reflexive).map f = (forget P host reflexive).map g) : f = g :=
  (write_readArrow P host reflexive f).symm.trans
    ((congrArg (writeArrow P host reflexive) same).trans (write_readArrow P host reflexive g))

private abbrev comparison (X : (G P).Obj) := read_write P host reflexive X

private abbrev retag {X Y : (G P).Obj} (m : (G P).Hom X Y) :=
  cast (comparison P host reflexive X).symm (comparison P host reflexive Y).symm m

/-- The actual reading and writing of complete circles preserve strict
    equality of the two original model maps. -/
def realize : Functor (G P) (N P host reflexive) where
  obj := write P host reflexive
  map f := writeArrow P host reflexive (retag P host reflexive f)
  map_id X := faithful P host reflexive
    ((read_writeArrow P host reflexive (retag P host reflexive ((G P).id X))).trans
      ((cast_id (comparison P host reflexive X).symm).trans ((forget P host reflexive).map_id _).symm))
  map_comp f g := faithful P host reflexive
    ((read_writeArrow P host reflexive (retag P host reflexive ((G P).thenDo f g))).trans
      ((cast_comp f g _ _ _).trans
        ((congrPair (G P).thenDo (read_writeArrow P host reflexive (retag P host reflexive f)).symm
          (read_writeArrow P host reflexive (retag P host reflexive g)).symm).trans
          ((forget P host reflexive).map_comp _ _).symm)))

private theorem forget_realize {X Y : (G P).Obj} (f : (G P).Hom X Y) :
    ((realize P host reflexive).comp (forget P host reflexive)).map f = retag P host reflexive f :=
  read_writeArrow P host reflexive _

private def unit : Transformation (Nerve.identity (G P)) ((realize P host reflexive).comp (forget P host reflexive)) where
  component X := up (comparison P host reflexive X)
  natural {X Y} f := (up_natural (comparison P host reflexive X) (comparison P host reflexive Y) f).trans
    (congrArg ((G P).thenDo (up (comparison P host reflexive X))) (forget_realize P host reflexive f).symm)

private def unitInverse (X : (G P).Obj) : Inverse ((unit P host reflexive).component X) :=
  ⟨down (comparison P host reflexive X), up_down (comparison P host reflexive X), down_up (comparison P host reflexive X)⟩

private abbrev checkedComparison (X : (N P host reflexive).Obj) :=
  comparison P host reflexive (read P host reflexive X)

private def evaluateAt (X : (N P host reflexive).Obj) :
    (N P host reflexive).Hom (write P host reflexive (read P host reflexive X)) X :=
  writeArrow P host reflexive (down (checkedComparison P host reflexive X))

private def evaluate : Transformation ((forget P host reflexive).comp (realize P host reflexive)) (Nerve.identity (N P host reflexive)) where
  component := evaluateAt P host reflexive
  natural {X Y} f := by
    let F := forget P host reflexive
    apply faithful P host reflexive
    exact (F.map_comp _ _).trans
      ((congrPair (G P).thenDo (forget_realize P host reflexive (F.map f))
        (read_writeArrow P host reflexive (down (checkedComparison P host reflexive Y)))).trans
        ((down_natural (checkedComparison P host reflexive X) (checkedComparison P host reflexive Y) (F.map f)).trans
          ((congrArg (fun map => (G P).thenDo map (F.map f))
            (read_writeArrow P host reflexive (down (checkedComparison P host reflexive X))).symm).trans
            (F.map_comp _ _).symm)))

private def evaluateInverse (X : (N P host reflexive).Obj) : Inverse ((evaluate P host reflexive).component X) := by
  let outward := writeArrow P host reflexive (up (checkedComparison P host reflexive X))
  let F := forget P host reflexive
  refine ⟨outward, faithful P host reflexive ?_, faithful P host reflexive ?_⟩
  · exact (F.map_comp _ _).trans
      ((congrPair (G P).thenDo (read_writeArrow P host reflexive (down (checkedComparison P host reflexive X)))
        (read_writeArrow P host reflexive (up (checkedComparison P host reflexive X)))).trans
        ((down_up (checkedComparison P host reflexive X)).trans (F.map_id _).symm))
  · exact (F.map_comp _ _).trans
      ((congrPair (G P).thenDo (read_writeArrow P host reflexive (up (checkedComparison P host reflexive X)))
        (read_writeArrow P host reflexive (down (checkedComparison P host reflexive X)))).trans
        ((up_down (checkedComparison P host reflexive X)).trans (F.map_id _).symm))

/-- The checked identity continuation and the literal raw circle
    have inverse model functors up to natural isomorphism. -/
def equivalence : LocalizedEquivalence.Data (G P) (N P host reflexive) where
  forward := realize P host reflexive
  backward := forget P host reflexive
  unit := unit P host reflexive
  counit := evaluate P host reflexive
  unitInverse := unitInverse P host reflexive
  counitInverse := evaluateInverse P host reflexive

private abbrev rawMarks {X Y : (G P).Obj} (f : (G P).Hom X Y) := Marked (circle P) f
private abbrev checkedMarks {X Y} (f : (N P host reflexive).Hom X Y) := (native P host reflexive).Marked f

theorem realize_marks {X Y : (G P).Obj} (f : (G P).Hom X Y) :
    checkedMarks P host reflexive ((realize P host reflexive).map f) ↔ rawMarks P f :=
  (read_marks P host reflexive ((realize P host reflexive).map f)).symm.trans
    ((Iff.of_eq (congrArg (fun arrow => rawMarks P arrow) (forget_realize P host reflexive f))).trans
      (cast_marked (rawMarks P) (comparison P host reflexive X).symm
        (comparison P host reflexive Y).symm f))

private def idTrans (A : SortCategory.{u+1,u+1}) : Transformation (Nerve.identity A) (Nerve.identity A) where
  component := A.id
  natural f := (A.then_id f).trans (A.id_then f).symm

private def idInv (A : SortCategory.{u+1,u+1}) (X : A.Obj) : Inverse (A.id X) :=
  ⟨A.id X, A.id_then _, A.id_then _⟩

/-- The actual checked continuation and plain circle attachment compare
    by equivalence in the localization at their original marks. -/
def localized : LocalizedEquivalence.Data
    (Localization.category (rawMarks P)) (Localization.category (checkedMarks P host reflexive)) :=
  MarkedRestrictionComparison.equivalence (rawMarks P) (checkedMarks P host reflexive)
    (realize P host reflexive) (forget P host reflexive) (Nerve.identity _)
    (fun f marked => (read_marks P host reflexive f).2 marked)
    (unit P host reflexive) (idTrans _) (evaluate P host reflexive)
    (fun X => mapInverse (Localization.includeMaps (rawMarks P)) (unitInverse P host reflexive X))
    (fun X => mapInverse (Localization.includeMaps (checkedMarks P host reflexive)) (idInv _ X))
    (fun X => mapInverse (Localization.includeMaps (checkedMarks P host reflexive)) (evaluateInverse P host reflexive X))
    (fun _ {_ _} f marked => Localization.inverts (checkedMarks P host reflexive) ((realize P host reflexive).map f)
      ((realize_marks P host reflexive f).2 marked))

end
end NatCubical.Glue.Sections.SignatureNativeExpandedPointLoopEquivalence

import CubicalSignatureMarkedDiagramRows
import SyntacticCwFHammockRelativeRoundTrip

namespace NatCubical.Glue.Sections.SignatureNativeRelativeProfileComparison

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation Inverse)
open GuardedCarrierReflection
open RoofNerves
open SignatureSimplicialFibrantReduction (nativeRealization)
open SyntacticCwF.Hammock (Marking mapMappingSpace mapMappingSpace_comp)
open SyntacticCwF.Hammock.RelativeRoundTrip (inverseOfUnits)

universe u j

noncomputable section

variable {C D Q : SortCategory.{u,u}}

/-- Strict profile extraction with a strict section and a marked
natural comparison to the section. -/
structure Chart (M : Marking C) (W : Marking Q) where
  read : Functor C Q
  install : Functor Q C
  keep_read : ∀ {X Y} (f : C.Hom X Y), M.weak f → W.weak (read.map f)
  keep_install : ∀ {X Y} (f : Q.Hom X Y), W.weak f → M.weak (install.map f)
  unit : Transformation (Nerve.identity C) (read.comp install)
  unit_marked : ∀ X, M.weak (unit.component X)
  round : install.comp read = Nerve.identity Q

private def identify {C : SortCategory} {F : Functor C C} (same : F = Nerve.identity C) :
    Transformation (Nerve.identity C) F := by
  cases same
  exact ⟨C.id, fun f => (C.then_id f).trans (C.id_then f).symm⟩

private theorem identify_marked {C : SortCategory} (M : Marking C) {F : Functor C C}
    (same : F = Nerve.identity C) (X : C.Obj) : M.weak ((identify same).component X) := by
  cases same
  exact M.identity X

variable {M : Marking C} {N : Marking D} {W : Marking Q}

def Chart.hammockInverse (A : Chart M W) (X Y : C.Obj) :
    Inverse (nativeRealization.functor.map (mapMappingSpace W A.read A.keep_read X Y)) :=
  inverseOfUnits nativeRealization M W A.read A.install A.keep_read A.keep_install A.unit A.unit_marked
    (identify A.round) (identify_marked W A.round) X Y

def Chart.rowInverse (A : Chart M W) (J : SortCategory.{j,j}) :
    Inverse (nativeRealization.nerveFunctor.map (SignatureMarkedDiagramRows.map J M W A.read A.keep_read)) :=
  SignatureMarkedDiagramRows.realizedInverse J M W A.keep_read A.keep_install A.unit A.unit_marked
    (identify A.round) (identify_marked W A.round)

private def invertRetag {C D : SortCategory.{u,u}} {M : Marking C} {N : Marking D}
    {F G : Functor C D} (same : F = G)
    (first : ∀ {X Y} (f : C.Hom X Y), M.weak f → N.weak (F.map f))
    (next : ∀ {X Y} (f : C.Hom X Y), M.weak f → N.weak (G.map f))
    (X Y : C.Obj) (known : Inverse (nativeRealization.functor.map (mapMappingSpace N G next X Y))) :
    Inverse (nativeRealization.functor.map (mapMappingSpace N F first X Y)) := by
  cases same
  exact known

private theorem rowRetag {C D : SortCategory.{u,u}} {M : Marking C} {N : Marking D}
    {F G : Functor C D} (same : F = G)
    (first : ∀ {X Y} (f : C.Hom X Y), M.weak f → N.weak (F.map f))
    (next : ∀ {X Y} (f : C.Hom X Y), M.weak f → N.weak (G.map f)) (J : SortCategory.{j,j}) :
    SignatureMarkedDiagramRows.map J M N F first = SignatureMarkedDiagramRows.map J M N G next := by
  cases same
  rfl

variable (A : Chart M W) (B : Chart N W) (F : Functor C D)
  (keep : ∀ {X Y} (f : C.Hom X Y), M.weak f → N.weak (F.map f))
  (same : F.comp B.read = A.read)

/-- Two marked strict profile charts identify the exact transport
map, prior to any widening of its markings. -/
def hammockInverse (X Y : C.Obj) :
    Inverse (nativeRealization.functor.map (mapMappingSpace N F keep X Y)) := by
  let eval := nativeRealization
  let K := SignatureSimplicialKanHomotopyCategory.category
  let first := mapMappingSpace N F keep X Y
  let next := mapMappingSpace W B.read B.keep_read (F.obj X) (F.obj Y)
  let total := mapMappingSpace W (F.comp B.read) (fun f mark => B.keep_read _ (keep f mark)) X Y
  have cancel : Inverse (eval.functor.map total) :=
    invertRetag same (fun f mark => B.keep_read _ (keep f mark)) A.keep_read X Y (A.hammockInverse X Y)
  have reads := (eval.functor.map_comp first next).symm.trans
    (congrArg eval.functor.map (mapMappingSpace_comp N F keep W B.read B.keep_read X Y))
  exact InvertibleSquare.top (reads.trans (K.id_then _).symm) ⟨_, K.id_then _, K.id_then _⟩
    (B.hammockInverse (F.obj X) (F.obj Y)) cancel

/-- The corresponding original diagram rows are equivalent for any
horizontal shape. -/
def rowInverse (J : SortCategory.{j,j}) :
    Inverse (nativeRealization.nerveFunctor.map (SignatureMarkedDiagramRows.map J M N F keep)) := by
  let eval := nativeRealization.nerveFunctor
  let K := SignatureSimplicialKanHomotopyCategory.category
  let first := SignatureMarkedDiagramRows.map J M N F keep
  let next := SignatureMarkedDiagramRows.map J N W B.read B.keep_read
  have law : first.comp next = SignatureMarkedDiagramRows.map J M W A.read A.keep_read :=
    rowRetag same (fun f mark => B.keep_read _ (keep f mark)) A.keep_read J
  have reads := (eval.map_comp first next).symm.trans (congrArg eval.map law)
  exact InvertibleSquare.top (reads.trans (K.id_then _).symm) ⟨_, K.id_then _, K.id_then _⟩
    (B.rowInverse J) (A.rowInverse J)

end
end NatCubical.Glue.Sections.SignatureNativeRelativeProfileComparison

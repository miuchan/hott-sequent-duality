import CubicalSignatureSimplicialBarChange
import CubicalSignatureSimplicialDiagramPathNames

namespace NatCubical.Glue.Sections.SignatureSimplicialBarIndexMotion

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation)
open RoofNerves
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDiagramMapping (tensor transformation_ext)
open SignatureSimplicialRepresentableBar (diagram Simplex restrict toLast)
open SignatureSimplicialDiagramPathNames (endpoint)

universe u
noncomputable section

variable {D C : SortCategory.{u,u}} (P : Functor D C) {J : Functor D D}
  (motion : Transformation (Nerve.identity D) J)

private abbrev interval := SignatureBisimplicialSkeletalAttachment.representable.{u} 1

/-- The whole moving indexing chain has unchanged represented shape. -/
abbrev Unchanged :=
  ∀ {n} (chain : Nerve.Simplex D n) (time : Nerve.OrdinalMap n 1),
    (Nerve.homotopy motion chain time).comp P = chain.comp P

private def keep {n : Nat} {a b : Nerve.Simplex C n} (same : a = b) {Y : C.Obj}
    (arrow : C.Hom (b.obj (Fin.last n)) Y) : C.Hom (a.obj (Fin.last n)) Y :=
  same.symm ▸ arrow

private theorem keep_heq {n : Nat} {a b : Nerve.Simplex C n} (same : a = b) {Y : C.Obj}
    (arrow : C.Hom (b.obj (Fin.last n)) Y) : HEq (keep same arrow) arrow := by
  cases same
  rfl

private theorem keep_tail {m n : Nat} (shape : Nerve.OrdinalMap m n)
    {a b : Nerve.Simplex C n} (same : a = b) {Y : C.Obj} (arrow : C.Hom (b.obj (Fin.last n)) Y) :
    HEq (C.thenDo (a.map (toLast shape)) (keep same arrow))
      (C.thenDo (b.map (toLast shape)) arrow) := by
  cases same
  rfl

private theorem keep_post {n : Nat} {a b : Nerve.Simplex C n} (same : a = b) {Y Z : C.Obj}
    (first : C.Hom (b.obj (Fin.last n)) Y) (next : C.Hom Y Z) :
    keep same (C.thenDo first next) = C.thenDo (keep same first) next := by
  cases same
  rfl

variable (unchanged : Unchanged P motion)

private def value {Y : C.Obj} {n : Nat} (x : Simplex P Y n) (time : Nerve.OrdinalMap n 1) : Simplex P Y n :=
  ⟨Nerve.homotopy motion x.1 time, keep (unchanged x.1 time) x.2⟩

private theorem value_natural {Y : C.Obj} {m n : Nat} (a : Nerve.OrdinalMap m n) (x : Simplex P Y n)
    (time : Nerve.OrdinalMap n 1) :
    value P motion unchanged (restrict P a x) (a.comp time) = restrict P a (value P motion unchanged x time) :=
  Sigma.ext (Nerve.homotopy_restrict motion x.1 time a)
    ((keep_heq (unchanged (Nerve.restrict x.1 a) (a.comp time)) (C.thenDo (P.map (x.1.map (toLast a))) x.2)).trans
      (keep_tail a (unchanged x.1 time) x.2).symm)

/-- Render an actual moving chain of a represented bar that leaves its
    representing diagram unchanged. This gives a strict interval of
    diagram maps, with the same right arrow throughout. -/
def diagramMotion : Transformation (tensor (diagram P) interval) (diagram P) where
  component _ := ⟨fun x => value P motion unchanged x.1 x.2.down, fun a x => value_natural P motion unchanged a x.1 x.2.down⟩
  natural f := Simplicial.Map.ext fun x =>
    Sigma.ext rfl (heq_of_eq (keep_post (unchanged x.1.1 x.2.down) x.1.2 f))

theorem zero {Y : C.Obj} {n : Nat} (x : Simplex P Y n) :
    ((diagramMotion P motion unchanged).component Y).apply (x, ⟨Nerve.constantTime n false⟩) = x :=
  Sigma.ext (Nerve.homotopy_zero motion x.1) (keep_heq (unchanged x.1 (Nerve.constantTime n false)) x.2)

theorem one_read {Y : C.Obj} {n : Nat} (x y : Simplex P Y n)
    (chain : Nerve.map J x.1 = y.1) (name : HEq x.2 y.2) :
    ((diagramMotion P motion unchanged).component Y).apply (x, ⟨Nerve.constantTime n true⟩) = y :=
  Sigma.ext ((Nerve.homotopy_one motion x.1).trans chain)
    ((keep_heq (unchanged x.1 (Nerve.constantTime n true)) x.2).trans name)

end
end NatCubical.Glue.Sections.SignatureSimplicialBarIndexMotion

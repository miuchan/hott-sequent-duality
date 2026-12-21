import CubicalSignatureSimplicialBarIndexMotion
import SyntacticCwFHammockWords

namespace SyntacticCwF.Hammock.MarkedTail

open NatCubical.Glue.Sections
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Transformation Inverse)
open RoofNerves
open GuardedCarrierReflection (composeInverse)
open GuardedCarrierReflection.LocalizedEquivalence (compose)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDiagramMapping (Diagram pre pre_comp transformation_ext)
open SignatureSimplicialRepresentableBar (diagram)
open SignatureSimplicialBarChange (reindex names namesInverse)
open SignatureSimplicialBarIndexMotion (diagramMotion)
open SignatureSimplicialDiagramPathNames (endpoint preMotion)
open SignatureSimplicialFibrantReduction (nativeRealization)

universe u
noncomputable section

variable {J C : SortCategory.{u,u}} (M : Marking C) (P : Functor J C)
local infixr:70 " ≫ " => C.thenDo

/-- Appending one original backward arrow to an arbitrary represented
    prefix. The prefix itself can carry a word of any finite width. -/
structure Tail where
  earlier : J.Obj
  apex : C.Obj
  back : C.Hom apex (P.obj earlier)
  marked : M.weak back

/-- The last apex uses an originally marked move, and the square
    with the retained preceding prefix strictly commutes. -/
structure Move (a b : Tail M P) where
  earlier : J.Hom a.earlier b.earlier
  apex : C.Hom a.apex b.apex
  marked : M.weak apex
  square : a.back ≫ P.map earlier = apex ≫ b.back

private theorem Move.ext {a b : Tail M P} {f g : Move M P a b} (earlier : f.earlier = g.earlier)
    (apex : f.apex = g.apex) : f = g := by
  cases f
  cases g
  cases earlier
  cases apex
  rfl

/-- The category retains the entire earlier index, the last backward
    arrow, and their exact original marked squares. -/
def category : SortCategory.{u,u} where
  Obj := Tail M P
  Hom := Move M P
  id a := ⟨J.id a.earlier, C.id a.apex, M.identity a.apex,
    (congrArg (C.thenDo a.back) (P.map_id a.earlier)).trans
      ((C.then_id a.back).trans (C.id_then a.back).symm)⟩
  thenDo {a _b _c} f g :=
    ⟨J.thenDo f.earlier g.earlier, f.apex ≫ g.apex, M.compose f.marked g.marked,
      (congrArg (C.thenDo a.back) (P.map_comp f.earlier g.earlier)).trans
        ((C.assoc _ _ _).symm.trans
          ((congrArg (fun q => q ≫ P.map g.earlier) f.square).trans
            ((C.assoc _ _ _).trans
              ((congrArg (C.thenDo f.apex) g.square).trans (C.assoc _ _ _).symm))))⟩
  id_then f := Move.ext M P (J.id_then f.earlier) (C.id_then f.apex)
  then_id f := Move.ext M P (J.then_id f.earlier) (C.then_id f.apex)
  assoc f g h := Move.ext M P (J.assoc f.earlier g.earlier h.earlier) (C.assoc f.apex g.apex h.apex)

def forget : Functor (category M P) J :=
  ⟨Tail.earlier, Move.earlier, fun _ => rfl, fun _ _ => rfl⟩

def domains : Functor (category M P) C :=
  ⟨Tail.apex, Move.apex, fun _ => rfl, fun _ _ => rfl⟩

abbrev retained := (forget M P).comp P

def matchPrefix : Transformation (domains M P) (retained M P) :=
  ⟨Tail.back, fun move => move.square.symm⟩

variable (preserves : ∀ {a b} (f : J.Hom a b), M.weak (P.map f))

/-- The exact identity-tail section. Its induced vertical changes
    are the original marked changes of the represented prefix. -/
def identityTail : Functor J (category M P) where
  obj a := ⟨a, P.obj a, C.id _, M.identity _⟩
  map f := ⟨f, P.map f, preserves f, (C.id_then _).trans (C.then_id _).symm⟩
  map_id a := Move.ext M P rfl (P.map_id a)
  map_comp f g := Move.ext M P rfl (P.map_comp f g)

/-- Move a last backward arrow to the actual identity tail without
    changing any part of the retained earlier index. -/
def toIdentity : Transformation (Nerve.identity (category M P)) ((forget M P).comp (identityTail M P preserves)) where
  component a := ⟨J.id a.earlier, a.back, a.marked,
    congrArg (C.thenDo a.back) (P.map_id _)⟩
  natural f := Move.ext M P ((J.then_id f.earlier).trans (J.id_then f.earlier).symm) f.square.symm

abbrev prefixBar := diagram P
abbrev tailBar := diagram (domains M P)

def includeIdentity : Transformation (prefixBar P) (tailBar M P) :=
  reindex (identityTail M P preserves) (domains M P)

def collapse : Transformation (diagram (retained M P)) (prefixBar P) :=
  reindex (forget M P) P

def sectionMap : Transformation (prefixBar P) (diagram (retained M P)) :=
  reindex (identityTail M P preserves) (retained M P)

/-- Even at mixed time the move leaves the full prefix index chain,
    including its arrows, in place. -/
theorem projected (n : Nat) (chain : Nerve.Simplex (category M P) n) (time : Nerve.OrdinalMap n 1) :
    (Nerve.homotopy (toIdentity M P preserves) chain time).comp (forget M P) =
      chain.comp (forget M P) :=
  Nerve.homotopy_projected (forget M P) (toIdentity M P preserves) rfl (fun _ => HEq.rfl) chain time

theorem motion_fixed :
    SignatureSimplicialBarIndexMotion.Unchanged (retained M P) (toIdentity M P preserves) := by
  intro n chain time
  exact congrArg (fun q => q.comp P) (projected M P preserves n chain time)

def motion := diagramMotion (retained M P) (toIdentity M P preserves) (motion_fixed M P preserves)

private theorem motion_zero (H : Diagram.{u,u} C) :
    pre (G := H) (endpoint (motion M P preserves) false) = Simplicial.Map.identity _ := by
  apply Simplicial.Map.ext
  intro n row
  apply transformation_ext
  intro Y
  apply Simplicial.Map.ext
  intro m point
  exact congrArg (fun x => (row.component Y).apply (x, point.2))
    (SignatureSimplicialBarIndexMotion.zero (retained M P) (toIdentity M P preserves)
      (motion_fixed M P preserves) point.1)

private theorem motion_one :
    endpoint (motion M P preserves) true = compose (collapse M P) (sectionMap M P preserves) :=
  transformation_ext fun _ => Simplicial.Map.ext fun x =>
    SignatureSimplicialBarIndexMotion.one_read (retained M P) (toIdentity M P preserves)
      (motion_fixed M P preserves) x _ rfl HEq.rfl

private theorem section_collapse (H : Diagram.{u,u} C) :
    (pre (G := H) (collapse M P)).thenMap (pre (G := H) (sectionMap M P preserves)) = Simplicial.Map.identity _ :=
  Simplicial.Map.ext fun _ => transformation_ext fun _ => Simplicial.Map.ext fun _ => rfl

private abbrev R := nativeRealization.functor

private def sectionInverse (H : Diagram.{u,u} C) :
    Inverse (R.map (pre (G := H) (sectionMap M P preserves))) := by
  let up := pre (G := H) (collapse M P)
  let down := pre (G := H) (sectionMap M P preserves)
  have homotopy := preMotion (J := H) (motion M P preserves)
  have reads : Simplicial.Homotopy (Simplicial.Map.identity _) (down.thenMap up) := by
    rw [pre_comp (G := H) (collapse M P) (sectionMap M P preserves)]
    simpa only [motion_zero, motion_one] using homotopy
  exact ⟨R.map up,
    (R.map_comp down up).symm.trans ((nativeRealization.homotopy reads).symm.trans (R.map_id _)),
    (R.map_comp up down).symm.trans ((congrArg R.map (section_collapse M P preserves H)).trans (R.map_id _))⟩

theorem names_section :
    compose (sectionMap M P preserves) (names (matchPrefix M P)) = includeIdentity M P preserves :=
  transformation_ext fun _ => Simplicial.Map.ext fun x => Sigma.ext rfl (heq_of_eq (C.id_then x.2))

/-- A local pointwise fibrant diagram sees any represented prefix
    with a marked final backward column through the strict identity
    section of that column. -/
def includeIdentityInverse (H : Diagram.{u,u} C)
    (kan : ∀ Y, SignatureSimplicialHorn.Kan (Simplicial.point (H.obj Y)))
    (locality : ∀ {Y Z} (f : C.Hom Y Z), M.weak f → Inverse (R.map (H.map f))) :
    Inverse (R.map (pre (G := H) (includeIdentity M P preserves))) :=
  let l := namesInverse (matchPrefix M P) H kan (fun x => locality x.back x.marked)
  let r := sectionInverse M P preserves H
  have reads : (pre (G := H) (names (matchPrefix M P))).thenMap (pre (G := H) (sectionMap M P preserves)) =
      pre (G := H) (includeIdentity M P preserves) :=
    (pre_comp (sectionMap M P preserves) (names (matchPrefix M P))).trans
      (congrArg (pre (G := H)) (names_section M P preserves))
  reads ▸ nativeRealization.composed l r

end
end SyntacticCwF.Hammock.MarkedTail

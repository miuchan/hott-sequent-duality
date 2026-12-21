import CubicalSignatureSimplicialTrivialExtension
import CubicalSignatureSimplicialFiniteUnion
import CubicalSignatureSimplicialKanRealization

namespace NatCubical.Glue.Sections.SignatureSimplicialTrivialInversion

open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve (constantTime)
open SignatureSimplicialRealization (Simplicial Realization)
open SignatureSimplicialBoundaryProduct (Subobject)
open SignatureSimplicialFiltrationLifting (Square)
open SignatureSimplicialMappingObject (product)
open SignatureSimplicialFiniteUnion (intersect union intersectionLeft intersectionRight unionLeft unionRight unionPushout)
open SignatureSimplicialTrivialExtension (Trivial)

universe u v w

noncomputable section

variable {A B : Simplicial.{u}} (p : Simplicial.Map A B)

/-- A trivial fibration has a strict section by lifting from the
    empty simplicial set against its entire codomain. -/
def sectionMap (trivial : Trivial p) : {s : Simplicial.Map B A // s.thenMap p = Simplicial.Map.identity B} := by
  let empty : Simplicial.{u} := Simplicial.constant PEmpty
  let initialB : Simplicial.Map empty B := ⟨fun x => x.elim, fun _ x => x.elim⟩
  let initialA : Simplicial.Map empty A := ⟨fun x => x.elim, fun _ x => x.elim⟩
  let choose := trivial initialB (fun _ x _ _ => x.elim) ⟨initialA, Simplicial.Map.identity B, Simplicial.Map.ext fun x => x.elim⟩
  exact ⟨choose.map, choose.readsBottom⟩

private abbrev simplex := SignatureBisimplicialSkeletalAttachment.representable.{u}
private abbrev interval (A : Simplicial.{u}) := product A (simplex 1)

private def endSub (A : Simplicial.{u}) (side : Bool) : Subobject (interval A) where
  holds point := point.2.down = constantTime _ side
  restrict a point read := by
    change a.comp point.2.down = constantTime _ side
    rw [read]
    rfl

private def first (side : Bool) : Simplicial.Map (endSub A side).domain A :=
  ⟨fun point => point.val.1, fun _ _ => rfl⟩

private theorem endMismatch {n : Nat} (point : (intersect (endSub A false) (endSub A true)).domain.grade n) : False := by
  have low : point.val.2.down = constantTime n false := point.property.1
  have high : point.val.2.down = constantTime n true := point.property.2
  have same := congrArg (fun clock => (clock.value 0).val) (low.symm.trans high)
  contradiction

private def insertEnd (side : Bool) : Simplicial.Map A (endSub A side).domain :=
  ⟨fun point => ⟨(point, ⟨constantTime _ side⟩), rfl⟩, fun _ _ => rfl⟩

/-- Contract the source of a trivial fibration towards any specified
    section, by lifting an interval with both ends fixed over the base. -/
def contractionToSection (trivial : Trivial p) (s : {s : Simplicial.Map B A // s.thenMap p = Simplicial.Map.identity B}) :
    Simplicial.Homotopy (p.thenMap s.val) (Simplicial.Map.identity A) := by
  let ends := union (endSub A false) (endSub A true)
  let lower := (first (A := A) false).thenMap (p.thenMap s.val)
  let upper := first (A := A) true
  let property := unionPushout (endSub A false) (endSub A true)
  have agrees : (intersectionLeft _ _).thenMap lower = (intersectionRight _ _).thenMap upper :=
    Simplicial.Map.ext fun point => (endMismatch point).elim
  let top := property.glue lower upper agrees
  let bottom : Simplicial.Map (interval A) B := ⟨fun point => p.apply point.1, fun a point => p.natural a point.1⟩
  have reads : top.thenMap p = ends.include_.thenMap bottom := by
    apply property.unique
    · exact (congrArg (·.thenMap p) (property.readsLeft lower upper agrees)).trans
        (congrArg (fun map => ((first (A := A) false).thenMap p).thenMap map) s.property)
    · exact congrArg (·.thenMap p) (property.readsRight lower upper agrees)
  let lifted := trivial ends.include_ (fun _ _ _ eq => Subtype.ext eq) ⟨top, bottom, reads⟩
  have readLower : ((insertEnd (A := A) false).thenMap (unionLeft _ _)).thenMap (ends.include_.thenMap lifted.map) = p.thenMap s.val :=
    (congrArg (((insertEnd (A := A) false).thenMap (unionLeft _ _)).thenMap) lifted.readsTop).trans
      (congrArg (insertEnd false).thenMap (property.readsLeft lower upper agrees))
  have readUpper : ((insertEnd (A := A) true).thenMap (unionRight _ _)).thenMap (ends.include_.thenMap lifted.map) = Simplicial.Map.identity A :=
    (congrArg (((insertEnd (A := A) true).thenMap (unionRight _ _)).thenMap) lifted.readsTop).trans
      (congrArg (insertEnd true).thenMap (property.readsRight lower upper agrees))
  exact ⟨fun point time => lifted.map.apply (point, ⟨time⟩),
    fun point => congrArg (fun map : Simplicial.Map A A => map.apply point) readLower,
    fun point => congrArg (fun map : Simplicial.Map A A => map.apply point) readUpper,
    fun a point time => lifted.map.natural a (point, ⟨time⟩)⟩

/-- A specified ordinary trivial fibration has an actual simplicial
    homotopy inverse even when its codomain is not Kan. -/
def inverseInRealization {T : SortCategory.{v,w}} (eval : Realization.{u,v,w} T) (trivial : Trivial p) :
    Inverse (eval.functor.map p) := by
  let s := sectionMap p trivial
  let motion := contractionToSection p trivial s
  exact ⟨eval.functor.map s.val,
    (eval.functor.map_comp _ _).symm.trans ((eval.homotopy motion).trans (eval.functor.map_id _)),
    (eval.functor.map_comp _ _).symm.trans ((congrArg eval.functor.map s.property).trans (eval.functor.map_id _))⟩

end
end NatCubical.Glue.Sections.SignatureSimplicialTrivialInversion

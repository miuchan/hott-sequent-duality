import CubicalSignatureSimplicialPathLiftSpan
import CubicalSignatureSimplicialTelescopeExtension
import CubicalSignatureSimplicialFibrantTests

namespace NatCubical.Glue.Sections.SignatureSimplicialSingleHornExtension

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Inverse)
open GuardedCarrierReflection (composeInverse)
open RoofNerves.Nerve (constantTime)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDependentSections (pullback left right baseChangeKan)
open SignatureSimplicialTrivialExtension (Extension Monic Trivial extendTrivial)
open SignatureSimplicialTelescopeExtension (Anodyne extendTrivialRetract)
open SignatureSimplicialHornFrobenius (hornCollapse)
open SignatureSimplicialPathLiftSpan (paths endpointBase endpoint endpointTrivial)

universe u
noncomputable section

variable {A B D E P X : Simplicial.{u}}

/-- Transport a strict extension along an original isomorphism of fibrations. -/
def transport (i : Simplicial.Map A B) {p : Simplicial.Map X A} {r : Simplicial.Map E A}
    (f : Simplicial.Map E X) (over : f.thenMap p = r) (inverse : Inverse (E := Simplicial.category) f)
    (data : Extension i p) : Extension i r :=
  ⟨data.total, data.projection, data.kan, f.thenMap data.into, composeInverse inverse data.onto,
    (congrArg f.thenMap data.reads).trans over⟩

/-- A pullback family extends whenever its original base map extends strictly. -/
def extendBaseMap (i : Simplicial.Map A B) (g : Simplicial.Map B D) (q : Simplicial.Map E D)
    (kan : SignatureSimplicialHorn.Kan q) : Extension i (right q (i.thenMap g)) := by
  let upstairs := right q g
  let into : Simplicial.Map (pullback q (i.thenMap g)) (pullback i upstairs) :=
    ⟨fun point => ⟨(point.val.2, ⟨(point.val.1, i.apply point.val.2), point.property⟩), rfl⟩,
      fun a point => Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext rfl (i.natural a point.val.2))))⟩
  let back : Simplicial.Map (pullback i upstairs) (pullback q (i.thenMap g)) :=
    ⟨fun point => ⟨(point.val.2.val.1, point.val.1), point.val.2.property.trans (congrArg g.apply point.property.symm)⟩,
      fun _ _ => rfl⟩
  exact ⟨pullback q g, upstairs, baseChangeKan q g kan, into,
    ⟨back, rfl, Simplicial.Map.ext fun point => Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext rfl point.property)))⟩, rfl⟩

/-- A second, trivial fibration over an extendible fibration also extends
    as a composite, with strict pullback pasting. -/
def extendComposite (i : Simplicial.Map A B) (mono : Monic i) (p : Simplicial.Map X A) (data : Extension i p)
    (r : Simplicial.Map P X) (trivial : Trivial r) : Extension i (r.thenMap p) := by
  let q := data.projection
  let j := data.into.thenMap (right i q)
  have jMono : Monic j := by
    intro d x y same
    have first : (data.into.apply x).val.1 = (data.into.apply y).val.1 :=
      mono d ((data.into.apply x).property.trans ((congrArg q.apply same).trans (data.into.apply y).property.symm))
    have read (value : X.grade d) : data.onto.inv.apply (data.into.apply value) = value :=
      congrArg (fun map => map.apply value) data.onto.forward_inv
    exact (read x).symm.trans ((congrArg data.onto.inv.apply (Subtype.ext (Prod.ext first same))).trans (read y))
  let further := extendTrivial j r jMono trivial
  let composite := further.projection.thenMap q
  let paste : Simplicial.Map (pullback j further.projection) (pullback i composite) :=
    ⟨fun point => ⟨(p.apply point.val.1, point.val.2),
      (congrArg (fun map => i.apply (map.apply point.val.1)) data.reads).symm.trans
        ((data.into.apply point.val.1).property.trans (congrArg q.apply point.property))⟩,
      fun a point => Subtype.ext (Prod.ext (p.natural a point.val.1) rfl)⟩
  let intermediate {d : Nat} (point : (pullback i composite).grade d) : (pullback i q).grade d :=
    ⟨(point.val.1, further.projection.apply point.val.2), point.property⟩
  have middleRead {d : Nat} (point : (pullback i composite).grade d) :
      data.into.apply (data.onto.inv.apply (intermediate point)) = intermediate point :=
    congrArg (fun map => map.apply (intermediate point)) data.onto.inv_forward
  let back : Simplicial.Map (pullback i composite) (pullback j further.projection) :=
    ⟨fun point => ⟨(data.onto.inv.apply (intermediate point), point.val.2),
      congrArg (fun value => value.val.2) (middleRead point)⟩,
      fun a point => Subtype.ext (Prod.ext
        ((congrArg data.onto.inv.apply (Subtype.ext (Prod.ext rfl (further.projection.natural a point.val.2)))).trans
          (data.onto.inv.natural a (intermediate point))) rfl)⟩
  have readPast : paste.thenMap back = Simplicial.Map.identity _ := Simplicial.Map.ext fun point => by
    have exactData : intermediate (paste.apply point) = data.into.apply point.val.1 := Subtype.ext (Prod.ext
      (congrArg (fun map => map.apply point.val.1) data.reads).symm point.property.symm)
    exact Subtype.ext (Prod.ext ((congrArg data.onto.inv.apply exactData).trans
      (congrArg (fun map => map.apply point.val.1) data.onto.forward_inv)) rfl)
  have pasteBack : back.thenMap paste = Simplicial.Map.identity _ := Simplicial.Map.ext fun point =>
    Subtype.ext (Prod.ext ((congrArg (fun map => map.apply (data.onto.inv.apply (intermediate point))) data.reads).symm.trans
      (congrArg (fun z => z.val.1) (middleRead point))) rfl)
  exact ⟨further.total, composite, SignatureSimplicialFibrantTests.composeKan further.projection q further.kan data.kan,
    further.into.thenMap paste, composeInverse further.onto ⟨back, readPast, pasteBack⟩,
    congrArg (·.thenMap p) further.reads⟩

/-- Carry an extension from one endpoint pullback to the other. The
    original path-lift objects form a span of actual trivial fibrations. -/
def extendAlongHomotopy (i : Simplicial.Map A B) (iLift : Anodyne i) (mono : Monic i)
    (q : Simplicial.Map E D) (kan : SignatureSimplicialHorn.Kan q) {a b : Simplicial.Map A D}
    (motion : Simplicial.Homotopy a b) (side : Bool)
    (extension : Extension i (right q (endpointBase a b side))) : Extension i (right q (endpointBase a b (!side))) := by
  let firstLeg := endpoint q motion side
  let nextLeg := endpoint q motion (!side)
  let firstMap := right q (endpointBase a b side)
  let nextMap := right q (endpointBase a b (!side))
  let expanded := extendComposite i mono firstMap extension firstLeg (endpointTrivial q motion kan side)
  exact extendTrivialRetract i nextMap nextLeg iLift (endpointTrivial q motion kan (!side)) expanded

open SignatureSimplicialHorn (Shape subobject inclusion)

/-- A Kan fibration over a horn extends strictly to the whole simplex.
    The two original horn motions preserve the horn, and start with a
    constant map that literally extends to the whole simplex. -/
def extendAcrossHorn (horn : Shape) (q : Simplicial.Map E (SignatureSimplicialHorn.domain horn))
    (kan : SignatureSimplicialHorn.Kan q) : Extension (inclusion horn) q := by
  let wall := subobject.{u} horn
  let collapse := hornCollapse horn
  let i := inclusion.{u} horn
  let iMono : Monic i := fun _ _ _ same => Subtype.ext same
  let iLift : Anodyne i := fun test lifts => lifts horn
  let landing : Simplicial.Map (SignatureSimplicialHorn.simplex horn) wall.domain :=
    ⟨fun point => ⟨collapse.landing.apply point, collapse.landsInside point⟩,
      fun a point => Subtype.ext (collapse.landing.natural a point)⟩
  let pivot : Simplicial.Map wall.domain wall.domain :=
    ⟨fun point => ⟨collapse.pivot.apply point.val, (collapse.inward.one point.val) ▸
      collapse.inwardKeeps point (constantTime _ true)⟩, fun a point => Subtype.ext (collapse.pivot.natural a point.val)⟩
  let outward : Simplicial.Homotopy (i.thenMap landing) pivot :=
    ⟨fun point time => ⟨collapse.outward.value point.val time, collapse.outwardKeeps point time⟩,
      fun point => Subtype.ext (collapse.outward.zero point.val), fun point => Subtype.ext (collapse.outward.one point.val),
      fun a point time => Subtype.ext (collapse.outward.natural a point.val time)⟩
  let inward : Simplicial.Homotopy (Simplicial.Map.identity wall.domain) pivot :=
    ⟨fun point time => ⟨collapse.inward.value point.val time, collapse.inwardKeeps point time⟩,
      fun point => Subtype.ext (collapse.inward.zero point.val), fun point => Subtype.ext (collapse.inward.one point.val),
      fun a point time => Subtype.ext (collapse.inward.natural a point.val time)⟩
  let first := extendBaseMap i landing q kan
  let middle := extendAlongHomotopy i iLift iMono q kan outward false first
  let last := extendAlongHomotopy i iLift iMono q kan inward true middle
  let graph : Simplicial.Map E (pullback q (Simplicial.Map.identity wall.domain)) :=
    ⟨fun point => ⟨(point, q.apply point), rfl⟩, fun a point => Subtype.ext (Prod.ext rfl (q.natural a point))⟩
  exact transport i graph rfl
    ⟨left q _, rfl, Simplicial.Map.ext fun point => Subtype.ext (Prod.ext rfl point.property)⟩ last

end
end NatCubical.Glue.Sections.SignatureSimplicialSingleHornExtension

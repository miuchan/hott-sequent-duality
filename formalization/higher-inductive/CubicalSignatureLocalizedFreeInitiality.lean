import CubicalSignatureCertifiedRoofEndpointChange
import CubicalSignatureLocalizedInitialCone

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CertifiedRoofEndpointChange.StrictAdjunction

open RoofLocalization (Functor Inverse)
open GuardedDerivedInitiality (Initial)
open GuardedCarrierReflection.Localization (category includeMaps descend initialOfCone)

universe u v w x

noncomputable section

variable {C : SortCategory.{u,v}} {D : SortCategory.{w,x}} {F : Functor C D} {G : Functor D C}
  (adjunction : StrictAdjunction F G)
  (old : ∀ {a b : C.Obj}, C.Hom a b → Prop)
  (next : ∀ {a b : D.Obj}, D.Hom a b → Prop)
  (inverts : ∀ {a b : C.Obj} (f : C.Hom a b), old f → Inverse ((includeMaps next).map (F.map f)))

private abbrev lifted := descend old (F.comp (includeMaps next)) inverts

variable {start : C.Obj} (initial : Initial (D := category old) start)

private abbrev leg (target : D.Obj) : (category next).Hom (F.obj start) target :=
  (category next).thenDo ((lifted old next inverts).map (initial.arrow (G.obj target)))
    ((includeMaps next).map (adjunction.counit target))

private theorem leg_natural {X Y : D.Obj} (move : D.Hom X Y) :
    (category next).thenDo (leg adjunction old next inverts initial X) ((includeMaps next).map move) =
      leg adjunction old next inverts initial Y := by
  let L := category next
  let Q := includeMaps next
  let free := lifted old next inverts
  let atX := initial.arrow (G.obj X)
  let atY := initial.arrow (G.obj Y)
  let before := (includeMaps old).map (G.map move)
  have image : free.map before = Q.map (F.map (G.map move)) := rfl
  have commute : L.thenDo (Q.map (adjunction.counit X)) (Q.map move) =
      L.thenDo (Q.map (F.map (G.map move))) (Q.map (adjunction.counit Y)) :=
    (Q.map_comp _ _).symm.trans
      ((congrArg Q.map (adjunction.counit_comp move).symm).trans (Q.map_comp _ _))
  calc
    _ = L.thenDo (free.map atX) (L.thenDo (Q.map (adjunction.counit X)) (Q.map move)) :=
      L.assoc _ _ _
    _ = L.thenDo (L.thenDo (free.map atX) (free.map before)) (Q.map (adjunction.counit Y)) :=
      (congrArg (L.thenDo (free.map atX)) (commute.trans (congrArg (fun f => L.thenDo f (Q.map (adjunction.counit Y))) image.symm))).trans
        (L.assoc _ _ _).symm
    _ = L.thenDo (free.map atY) (Q.map (adjunction.counit Y)) :=
      congrArg (fun f => L.thenDo f (Q.map (adjunction.counit Y)))
        ((free.map_comp atX before).symm.trans (congrArg free.map (initial.unique (G.obj Y) _)))

private theorem leg_start :
    leg adjunction old next inverts initial (F.obj start) = (category next).id (F.obj start) := by
  let L := category next
  let Q := includeMaps next
  let free := lifted old next inverts
  let unit := adjunction.raise (D.id (F.obj start))
  let counit := adjunction.counit (F.obj start)
  have triangle : D.thenDo (F.map unit) counit = D.id (F.obj start) :=
    (adjunction.pre unit (C.id (G.obj (F.obj start)))).symm.trans
      ((congrArg adjunction.lower (C.then_id unit)).trans (adjunction.lower_raise (D.id (F.obj start))))
  have chosen := (initial.unique (G.obj (F.obj start)) ((includeMaps old).map unit)).symm
  calc
    _ = L.thenDo (Q.map (F.map unit)) (Q.map counit) :=
      congrArg (fun f => L.thenDo (free.map f) (Q.map counit)) chosen
    _ = _ := (Q.map_comp _ _).symm.trans ((congrArg Q.map triangle).trans (Q.map_id _))

/-- The strict free extension carries initiality in the ordinary marked
    localization when its free maps invert the earlier marks. -/
def localizedFreeInitial : Initial (D := category next) (F.obj start) :=
  initialOfCone next (leg adjunction old next inverts initial)
    (leg_natural adjunction old next inverts initial) (leg_start adjunction old next inverts initial)

end
end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CertifiedRoofEndpointChange.StrictAdjunction

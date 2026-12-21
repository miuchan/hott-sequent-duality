import CubicalSignatureNativeCodeLineTableMatching

namespace NatCubical.Glue.Sections.SignatureNativeCodeLineMatchingReindex

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open SignatureNativeCodeLineTableMatching (matching matchingIso)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {A B X Y : Context.{u}} {F : Displayed.{u+1,u} A} {G : Displayed.{u+1,u} B}
  {base : Map A B} (move : FamilyMap F.projection G.projection base)
  (before : Map X A) (after : Map Y B) (across : Map X Y)
  (square : before.thenMap base = across.thenMap after)

private abbrev readsF := F.reindexFamilyMap before
private abbrev readsG := G.reindexFamilyMap after
private abbrev liftG := G.reindexLift after

include square in
private theorem fits {d : Nat} (point : (F.reindex before).total.At d) :
    G.projection.apply (move.value.apply ((readsF (F := F) before).value.apply point)) =
      after.apply (across.apply point.1) :=
  (move.over ((readsF (F := F) before).value.apply point)).trans
    (congrArg (fun map => map.apply point.1) square)

/-- Apply a relative family map after reindexing both families along a
    commuting square, retaining the chosen lifted output value. -/
def reindexArrow : FamilyMap (F.reindex before).projection (G.reindex after).projection across where
  value := liftMap (liftG (G := G) after) ((F.reindex before).projection.thenMap across)
    ((readsF (F := F) before).value.thenMap move.value) (fits move before after across square)
  over point := (liftG (G := G) after).lift_parameter _ _ (fits move before after across square point)

theorem reads {d : Nat} (point : (F.reindex before).total.At d) :
    (readsG (G := G) after).value.apply ((reindexArrow move before after across square).value.apply point) =
      move.value.apply ((readsF (F := F) before).value.apply point) :=
  (liftG (G := G) after).lift_value _ _ (fits move before after across square point)

private abbrev OldMatching := base.pullback G.projection
private abbrev NewMatching := across.pullback (G.reindex after).projection
private def forward : Map (NewMatching (G := G) after across)
    (before.pullback (base.pullbackForget G.projection)) where
  apply point :=
    ⟨(⟨((readsG (G := G) after).value.apply point.val.1, before.apply point.val.2),
      (congrArg (fun map => map.apply point.val.2) square).trans (congrArg after.apply point.property)⟩,
      point.val.2), rfl⟩
  natural point sub := Subtype.ext (Prod.ext
    (Subtype.ext (Prod.ext ((readsG (G := G) after).value.natural point.val.1 sub) (before.natural point.val.2 sub))) rfl)

include square in
private theorem backward_fits {d : Nat} (point : (before.pullback (base.pullbackForget G.projection)).At d) :
    G.projection.apply point.val.1.val.1 = after.apply (across.apply point.val.2) :=
  point.val.1.property.symm.trans (((congrArg base.apply point.property).symm).trans
    (congrArg (fun map => map.apply point.val.2) square))

private def backwardValue {d : Nat} (point : (before.pullback (base.pullbackForget G.projection)).At d) :
    (G.reindex after).total.At d :=
  (liftG (G := G) after).lift (across.apply point.val.2) point.val.1.val.1 (backward_fits before after across square point)

private theorem backwardValue_reads {d : Nat} (point : (before.pullback (base.pullbackForget G.projection)).At d) :
    (readsG (G := G) after).value.apply (backwardValue before after across square point) = point.val.1.val.1 :=
  (liftG (G := G) after).lift_value _ _ (backward_fits before after across square point)

private def backward : Map (before.pullback (base.pullbackForget G.projection)) (NewMatching (G := G) after across) where
  apply point := ⟨(backwardValue before after across square point, point.val.2), rfl⟩
  natural point sub := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    apply (liftG (G := G) after).ext
    · change Y.restrict (across.apply point.val.2) sub = across.apply (X.restrict point.val.2 sub)
      exact across.natural point.val.2 sub
    · let landed := (before.pullback (base.pullbackForget G.projection)).restrict point sub
      change (readsG (G := G) after).value.apply ((G.reindex after).total.restrict (backwardValue before after across square point) sub) =
        (readsG (G := G) after).value.apply (backwardValue before after across square landed)
      exact ((readsG (G := G) after).value.natural (backwardValue before after across square point) sub).symm.trans
        ((congrArg (fun value => G.total.restrict value sub) (backwardValue_reads before after across square point)).trans
          (backwardValue_reads before after across square landed).symm)

/-- The relative matching object after reindexing is the literal
    pullback of the original relative matching object. -/
def reindexMatchingIso : Iso (NewMatching (G := G) after across)
    (before.pullback (base.pullbackForget G.projection)) where
  forward := forward (G := G) before after across square
  backward := backward (G := G) before after across square
  backward_forward point := by
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    apply (liftG (G := G) after).ext
    · exact point.property
    · exact backwardValue_reads before after across square _
  forward_backward point :=
    Subtype.ext (Prod.ext (Subtype.ext (Prod.ext (backwardValue_reads before after across square point) point.property)) rfl)

/-- Reindexing a commuting square preserves the original relative
    matching fillers, using only actual pullback and the matching chart. -/
def uniform (fill : UniformFillers (over := matching move) Cofibrations.original) :
    UniformFillers (over := matching (reindexArrow move before after across square)) Cofibrations.original := by
  let comparison := reindexMatchingIso (G := G) before after across square
  let pull := (matching move).pullbackProjection (before.pullbackProjection (base.pullbackForget G.projection))
  let fromSource := matchingIso (readsF (F := F) before) (F.reindexLift before)
  let front : Map (F.reindex before).total
      ((matching move).pullback (before.pullbackProjection (base.pullbackForget G.projection))) :=
    ⟨fun point => ⟨(comparison.forward.apply ((matching (reindexArrow move before after across square)).apply point),
      (readsF (F := F) before).value.apply point),
      Subtype.ext (Prod.ext (reads move before after across square point).symm rfl)⟩,
      fun point sub => Subtype.ext (Prod.ext
        (((matching (reindexArrow move before after across square)).thenMap comparison.forward).natural point sub)
        ((readsF (F := F) before).value.natural point sub))⟩
  let sourcePair : Map ((matching move).pullback (before.pullbackProjection (base.pullbackForget G.projection)))
      (before.pullback F.projection) :=
    ⟨fun point => ⟨(point.val.2, point.val.1.val.2),
      point.val.1.property.trans (congrArg (fun m => m.val.2) point.property).symm⟩,
      fun _ _ => rfl⟩
  let back := sourcePair.thenMap fromSource.backward
  refine UniformFillers.retract (larger := pull) {
    intoDomain := front
    backDomain := back
    intoBase := comparison.forward
    backBase := comparison.backward
    intoSquare _ := rfl
    backSquare point := ?_
    domainCancel point := fromSource.backward_forward point
    baseCancel := comparison.backward_forward } (fill.pullback _)
  apply Function.LeftInverse.injective (fun point => comparison.backward_forward point)
  refine Eq.trans ?_ (comparison.forward_backward point.val.1).symm
  have readBack := fromSource.forward_backward (sourcePair.apply point)
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · apply Subtype.ext
    refine Prod.ext ?_ ?_
    · exact (reads move before after across square (back.apply point)).trans
        ((congrArg move.value.apply (congrArg (fun total => total.val.1) readBack)).trans
          (congrArg (fun total => total.val.1) point.property))
    · exact (congrArg before.apply (congrArg (fun total => total.val.2) readBack)).trans
        point.val.1.property
  · exact congrArg (fun total => total.val.2) readBack

end
end NatCubical.Glue.Sections.SignatureNativeCodeLineMatchingReindex

import CubicalSignatureNativeSignedMappingPathFactor

namespace NatCubical.Glue.Sections.SignatureNativeSignedLineHomotopy

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeFixedCodeLineTransport (Line Move category)
open SignatureNativeUniverseRoofs (Arrow Marked)
open SignatureNativeUniverseMappingPaths (literal pack unpack pack_unpack unpack_pack graph first last trajectory_last)
open SignatureNativeSignedMappingPathFactor (middle left right graphMove graph_left graph_right left_marked nameMove
  nameMove_left nameMove_right)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection.Localization (includeMaps inverts)
open RoofLocalization (Inverse)

universe u

noncomputable section

variable {A : Context.{u}} {ends : Bool → SignatureNativeUniverseRoofs.Model A}

private abbrev mark {X Y : Line ends} (f : Move ends X Y) : Prop := Marked f.whole

abbrev Localized (ends : Bool → SignatureNativeUniverseRoofs.Model A) :=
  GuardedCarrierReflection.Localization.category (D := category ends) mark

abbrev maps (ends : Bool → SignatureNativeUniverseRoofs.Model A) := includeMaps (D := category ends) mark

variable {X Y : Line ends}

private abbrev idY (Y : Line ends) := (category ends).id Y

private theorem projections_equal (Y : Line ends) :
    (maps ends).map (left (idY Y)) = (maps ends).map (right (idY Y)) := by
  let L := Localized ends
  let Q := maps ends
  let cover := inverts (D := category ends) mark (left (idY Y)) (left_marked (idY Y))
  have readsLeft : L.thenDo (Q.map (graphMove (idY Y))) (Q.map (left (idY Y))) = L.id _ :=
    (Q.map_comp _ _).symm.trans ((congrArg Q.map (graph_left (idY Y))).trans (Q.map_id _))
  have readsRight : L.thenDo (Q.map (graphMove (idY Y))) (Q.map (right (idY Y))) = L.id _ :=
    (Q.map_comp _ _).symm.trans ((congrArg Q.map (graph_right (idY Y))).trans (Q.map_id _))
  have retr : L.thenDo (Q.map (left (idY Y))) (Q.map (graphMove (idY Y))) = L.id _ := by
    apply Inverse.cancel_right cover
    exact (L.assoc _ _ _).trans ((congrArg (L.thenDo (Q.map (left (idY Y)))) readsLeft).trans
      ((L.then_id _).trans (L.id_then _).symm))
  exact Inverse.cancel_left (E := L) ⟨Q.map (left (idY Y)), readsLeft, retr⟩ (readsLeft.trans readsRight.symm)

variable (f g : Move ends X Y)
  (motion : RelativeMapHomotopy X.whole.family.projection Y.whole.family.projection)
  (starts : (motion.atEnd false).value = f.whole.value)
  (endsAt : (motion.atEnd true).value = g.whole.value)
  (fixed : ∀ side {d} (point : (ends side).family.total.At d),
    motion.line ((X.include side).value.apply point) =
      Y.whole.family.total.restrict ((Y.include side).value.apply point) CubeSub.weaken)

private abbrev k := (idY Y).whole

private def literalName : Map X.whole.family.total (literal (k (Y := Y))) where
  apply point := ⟨(f.whole.value.apply point, motion.line point), Subtype.ext (Prod.ext
    (congrArg (fun map => map.apply point) starts)
    ((motion.lineAt point).trans (congrArg (fun base => (SignatureNativeCodeLinePullbacks.Cylinder A).restrict
      base CubeSub.weaken) (f.whole.over point)).symm))⟩
  natural point sub := Subtype.ext (Prod.ext (f.whole.value.natural point sub) (motion.natural point sub))

private def ambientName : Arrow X.whole (SignatureNativeUniverseMappingPaths.triples (k (Y := Y))) :=
  ⟨(literalName f motion starts).thenMap (unpack k), f.whole.over⟩

private theorem ambient_reads {d : Nat} (point : X.whole.family.total.At d) :
    (pack k).apply ((ambientName f motion starts).value.apply point) = (literalName f motion starts).apply point :=
  pack_unpack k _

private theorem graph_path {d : Nat} (point : Y.whole.family.total.At d) :
    ((pack k).apply ((graph (k (Y := Y))).value.apply point)).val.2 = Y.whole.family.total.restrict point CubeSub.weaken := by
  change ((SmallDisplayedPaths.Member.decode (family := Y.whole)
    (line := SignatureNativeUniverseMappingPaths.line (k (Y := Y))) _).encode).value = _
  exact congrArg PathLine.Member.value (SmallDisplayedPaths.Member.encode_decode _)

include fixed in
private theorem ambient_signed (side : Bool) {d : Nat} (point : (ends side).family.total.At d) :
    (ambientName f motion starts).value.apply ((X.include side).value.apply point) =
      (SignatureNativeSignedMappingPathFactor.signed (idY Y) side).value.apply point := by
  let before := (ambientName f motion starts).value.apply ((X.include side).value.apply point)
  let after := (graph (k (Y := Y))).value.apply ((Y.include side).value.apply point)
  have same : (pack k).apply before = (pack k).apply after :=
    (ambient_reads f motion starts _).trans (Subtype.ext (Prod.ext
      (congrArg (fun map => map.apply point) (f.signed side))
      ((fixed side point).trans (graph_path (Y := Y) _).symm)))
  exact (unpack_pack k before).symm.trans ((congrArg (unpack k).apply same).trans (unpack_pack k after))

private def named : Move ends X (middle (idY Y)) := nameMove (idY Y) (ambientName f motion starts)
  (ambient_signed f motion starts fixed)

private theorem named_lower : (category ends).thenDo (named f motion starts fixed) (left (idY Y)) = f :=
  Move.ext ends ((nameMove_left (idY Y) (ambientName f motion starts) (ambient_signed f motion starts fixed)).trans
    (FamilyMap.equal_of_value_eq fun point => congrArg (fun data => data.val.1) (ambient_reads f motion starts point)))

include endsAt in
private theorem named_upper : (category ends).thenDo (named f motion starts fixed) (right (idY Y)) = g := by
  apply Move.ext ends
  refine (nameMove_right (idY Y) (ambientName f motion starts) (ambient_signed f motion starts fixed)).trans ?_
  apply FamilyMap.equal_of_value_eq
  intro d point
  let chosen := (ambientName f motion starts).value.apply point
  exact (congrArg (fun map => map.value.apply chosen) (trajectory_last (k (Y := Y)))).symm.trans
    ((congrArg (fun data : (literal (k (Y := Y))).At d => Y.whole.family.total.restrict data.val.2 (CubeSub.close true))
      (ambient_reads f motion starts point)).trans (congrArg (fun map => map.apply point) endsAt))

include starts endsAt fixed in
/-- Relative homotopies constant on both original signed families
    identify their two strict arrows in the original marked localization. -/
theorem homotopy_equal : (maps ends).map f = (maps ends).map g :=
  (congrArg (maps ends).map (named_lower f motion starts fixed).symm).trans
    (((maps ends).map_comp _ _).trans ((congrArg ((Localized ends).thenDo ((maps ends).map (named f motion starts fixed)))
      (projections_equal Y)).trans (((maps ends).map_comp _ _).symm.trans
        (congrArg (maps ends).map (named_upper f g motion starts endsAt fixed)))))

end
end NatCubical.Glue.Sections.SignatureNativeSignedLineHomotopy

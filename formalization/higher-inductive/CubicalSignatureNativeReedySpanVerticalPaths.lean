import CubicalSignatureNativeEndpointSpanReedyUnit

namespace NatCubical.Glue.Sections.SignatureNativeReedySpanVerticalPaths

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model Arrow)
open SignatureNativeFixedCodeLineTransport (SpanMove)
open SignatureNativeEndpointSpanReedyReplacement (joint replacement unit)
open SignatureNativeEndpointSpanReedyFunctor (ReedySpan category replace joint_commutes)
open SignatureNativeEndpointSpanReedyUnit (unitFactor)
open SignatureNativeUniverseMappingPaths (literal pack unpack pack_unpack unpack_pack graph last trajectory_last)
open SignatureNativeReedyEndpointSpans (marks)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open GuardedCarrierReflection.Localization (includeMaps inverts)
open RoofLocalization (Inverse)

universe u

noncomputable section

variable {A : Context.{u}} {ends : Bool → Model A}

abbrev Localized (ends : Bool → Model A) :=
  GuardedCarrierReflection.Localization.category (D := category ends) (marks ends)

abbrev maps (ends : Bool → Model A) := includeMaps (D := category ends) (marks ends)

variable (X : ReedySpan ends)

private abbrev next := (replace ends).obj X.span
private abbrev eta : (category ends).Hom X (next X) := unit X.span
private abbrev factor := unitFactor X
private abbrev XId := (SignatureNativeUniverseRoofs.category A).id X.span.apex
private abbrev k := joint X.span
private abbrev pair := SignatureNativeEndpointSpanReedyReplacement.endpointPair ends

private def cone := SignatureNativeReedyEndpointSpans.pullback ends (eta X) (factor X).right (factor X).right_marked

/-- The actual vertical paths over the joint endpoint pair, formed by
    pulling back the marked relative lift of a whole path along the unit. -/
def paths : ReedySpan ends := (cone X).apex

def lower : (category ends).Hom (paths X) X := (cone X).left

def upper : (category ends).Hom (paths X) X := (category ends).thenDo (cone X).right (factor X).left

theorem lower_marked : marks ends (lower X) :=
  (SignatureNativeReedyEndpointSpans.hypercovers ends).baseChange (eta X) (factor X).right (factor X).right_marked |>.property

private theorem capSquare : (category ends).thenDo ((category ends).id X) (eta X) =
    (category ends).thenDo (factor X).graph (factor X).right :=
  ((category ends).id_then (eta X)).trans (factor X).graph_right.symm

private def constant : (category ends).Hom X (paths X) :=
  (cone X).lift ((category ends).id X) (factor X).graph (capSquare X)

private theorem constant_lower : (category ends).thenDo (constant X) (lower X) = (category ends).id X :=
  (cone X).lift_left ((category ends).id X) (factor X).graph (capSquare X)

private theorem constant_upper : (category ends).thenDo (constant X) (upper X) = (category ends).id X :=
  ((category ends).assoc _ _ _).symm.trans
    ((congrArg (fun map => (category ends).thenDo map (factor X).left)
      ((cone X).lift_right ((category ends).id X) (factor X).graph (capSquare X))).trans (factor X).graph_left)

theorem endpoints_equal : (maps ends).map (lower X) = (maps ends).map (upper X) := by
  let L := Localized ends
  let Q := maps ends
  let covered := inverts (D := category ends) (marks ends) (lower X) (lower_marked X)
  have left : L.thenDo (Q.map (constant X)) (Q.map (lower X)) = L.id _ :=
    (Q.map_comp _ _).symm.trans ((congrArg Q.map (constant_lower X)).trans (Q.map_id _))
  have right : L.thenDo (Q.map (constant X)) (Q.map (upper X)) = L.id _ :=
    (Q.map_comp _ _).symm.trans ((congrArg Q.map (constant_upper X)).trans (Q.map_id _))
  have other : L.thenDo (Q.map (lower X)) (Q.map (constant X)) = L.id _ := by
    apply Inverse.cancel_right covered
    exact (L.assoc _ _ _).trans ((congrArg (L.thenDo (Q.map (lower X))) left).trans
      ((L.then_id _).trans (L.id_then _).symm))
  exact Inverse.cancel_left (E := L) ⟨Q.map (lower X), left, other⟩ (left.trans right.symm)

section Name

variable {X} {S : ReedySpan ends} (f g : (category ends).Hom S X)
  (motion : RelativeMapHomotopy (joint S.span).value (joint X.span).value)
  (starts : (motion.atEnd false).value = f.value.value)
  (endsAt : (motion.atEnd true).value = g.value.value)

private theorem motion_constant {d : Nat} (point : S.span.apex.family.total.At d) :
    (k X).value.apply (motion.line point) =
      pair.family.total.restrict ((k X).value.apply (f.value.value.apply point)) CubeSub.weaken :=
  (motion.lineAt point).trans
    (congrArg (pair.family.total.restrict · CubeSub.weaken)
      (congrArg (fun map => map.value.apply point) (joint_commutes f)).symm)

private theorem motion_parameter {d : Nat} (point : S.span.apex.family.total.At d) :
    (motion.line point).1 = A.restrict (f.value.value.apply point).1 CubeSub.weaken :=
  ((k X).over (motion.line point)).symm.trans
    ((congrArg pair.family.projection.apply (motion_constant f motion point)).trans
      ((pair.family.projection.natural ((k X).value.apply (f.value.value.apply point)) CubeSub.weaken).symm.trans
        (congrArg (A.restrict · CubeSub.weaken) ((k X).over (f.value.value.apply point)))))

private def namedLiteral : Map S.span.apex.family.total (literal (XId X)) where
  apply point := ⟨(f.value.value.apply point, motion.line point), Subtype.ext (Prod.ext
    (congrArg (fun map => map.apply point) starts) (motion_parameter f motion point))⟩
  natural point sub := Subtype.ext (Prod.ext (f.value.value.natural point sub) (motion.natural point sub))

private def namedFactor : Arrow S.span.apex (factor X).apex.span.apex :=
  ⟨(namedLiteral f motion starts).thenMap (unpack (XId X)), f.value.over⟩

private theorem namedFactor_pack {d : Nat} (point : S.span.apex.family.total.At d) :
    (pack (XId X)).apply ((namedFactor f motion starts).value.apply point) = (namedLiteral f motion starts).apply point :=
  pack_unpack (XId X) _

include endsAt in
private theorem namedFactor_upper : (namedFactor f motion starts).thenFamily (factor X).left.value = g.value := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  let chosen := (namedFactor f motion starts).value.apply point
  change (last (XId X)).value.apply chosen = g.value.value.apply point
  exact (congrArg (fun map => map.value.apply chosen) (trajectory_last (XId X))).symm.trans
    ((congrArg (fun value : (literal (XId X)).At d => X.span.apex.family.total.restrict value.val.2 (CubeSub.close true))
      (namedFactor_pack f motion starts point)).trans (congrArg (fun map => map.apply point) endsAt))

private def namedMove : (category ends).Hom S (factor X).apex :=
  ⟨namedFactor f motion starts, fun side =>
    (congrArg (fun map => map.thenFamily (X.span.leg side)) (namedFactor_upper f g motion starts endsAt)).trans
      (g.commutes side)⟩

private theorem packed_graph {d : Nat} (point : X.span.apex.family.total.At d) :
    ((pack (k X)).apply ((graph (k X)).value.apply point)).val.2 =
      pair.family.total.restrict ((k X).value.apply point) CubeSub.weaken := by
  change ((SmallDisplayedPaths.Member.decode (family := pair)
    (line := SignatureNativeUniverseMappingPaths.line (k X)) _).encode).value = _
  exact congrArg PathLine.Member.value (SmallDisplayedPaths.Member.encode_decode _)

private theorem packed_right {d : Nat} (point : (factor X).apex.span.apex.family.total.At d) :
    ((pack (k X)).apply ((factor X).right.value.value.apply point)).val =
      (((pack (XId X)).apply point).val.1, (k X).value.apply ((pack (XId X)).apply point).val.2) :=
  congrArg Subtype.val (pack_unpack (k X) _)

private theorem naming_square : (category ends).thenDo f (eta X) =
    (category ends).thenDo (namedMove f g motion starts endsAt) (factor X).right := by
  apply SpanMove.ext ends
  apply FamilyMap.equal_of_value_eq
  intro d point
  let left := (graph (k X)).value.apply (f.value.value.apply point)
  let right := (factor X).right.value.value.apply ((namedFactor f motion starts).value.apply point)
  have reads : ((pack (k X)).apply right).val = ((pack (k X)).apply left).val :=
    (packed_right (X := X) _).trans ((congrArg (fun data : (literal (XId X)).At d =>
      (data.val.1, (k X).value.apply data.val.2)) (namedFactor_pack f motion starts point)).trans
      (Prod.ext rfl ((motion_constant f motion point).trans (packed_graph (X := X) _).symm)))
  exact (unpack_pack (k X) left).symm.trans ((congrArg (unpack (k X)).apply (Subtype.ext reads.symm)).trans
    (unpack_pack (k X) right))

/-- Name the whole given homotopy in the actual Reedy vertical path
    object. Its signed evaluations are the original strict refinements. -/
def name : (category ends).Hom S (paths X) :=
  (cone X).lift f (namedMove f g motion starts endsAt) (naming_square f g motion starts endsAt)

theorem name_lower : (category ends).thenDo (name f g motion starts endsAt) (lower X) = f :=
  (cone X).lift_left f (namedMove f g motion starts endsAt) (naming_square f g motion starts endsAt)

theorem name_upper : (category ends).thenDo (name f g motion starts endsAt) (upper X) = g :=
  ((category ends).assoc _ _ _).symm.trans
    ((congrArg (fun map => (category ends).thenDo map (factor X).left)
      ((cone X).lift_right f (namedMove f g motion starts endsAt) (naming_square f g motion starts endsAt))).trans
        (SpanMove.ext ends (namedFactor_upper f g motion starts endsAt)))

include starts endsAt in
/-- An actual vertical homotopy over both endpoint maps identifies its
    two refinements in the original marked localization of Reedy spans. -/
theorem homotopy_equal : (maps ends).map f = (maps ends).map g :=
  (congrArg (maps ends).map (name_lower f g motion starts endsAt).symm).trans
    (((maps ends).map_comp _ _).trans ((congrArg ((Localized ends).thenDo ((maps ends).map (name f g motion starts endsAt)))
      (endpoints_equal X)).trans (((maps ends).map_comp _ _).symm.trans
        (congrArg (maps ends).map (name_upper f g motion starts endsAt)))))

end Name

end
end NatCubical.Glue.Sections.SignatureNativeReedySpanVerticalPaths

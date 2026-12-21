import CubicalSignatureNativeUniverseRoofs

namespace NatCubical.Glue.Sections.SignatureNativeTargetMappingPaths

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model Arrow)
open SignatureNativeUniverseMappingPaths
  (triples literal pack unpack pack_unpack unpack_pack first last graph graph_first trajectory_last)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open BrownMappingPaths (relativeLower relativeLowerUniform endpoint)

universe u

noncomputable section

variable {A : Context.{u}} {X Y E : Model A} {f : Arrow X Y} {p : Arrow X E}
  (q : Arrow Y E) (square : f.thenFamily q = p)

private theorem lower_read {d : Nat} {U V : Model A} {a : Arrow U V} (point : (literal a).At d) :
    V.family.total.restrict point.val.2 (CubeSub.close false) = a.value.apply point.val.1 :=
  congrArg (fun value => value.val.1) point.property

private theorem base_read {d : Nat} {U V : Model A} {a : Arrow U V} (point : (literal a).At d) :
    point.val.2.1 = A.restrict point.val.1.1 CubeSub.weaken :=
  congrArg (fun value => value.val.2) point.property

private def projectPath : Map (literal f) (literal p) where
  apply point := ⟨(point.val.1, q.value.apply point.val.2),
    Subtype.ext (Prod.ext
      ((q.value.natural point.val.2 (CubeSub.close false)).trans
        ((congrArg q.value.apply (lower_read point)).trans
          (congrArg (fun arrow => arrow.value.apply point.val.1) square)))
      ((q.over point.val.2).trans (base_read point)))⟩
  natural point sub := Subtype.ext (Prod.ext rfl (q.value.natural point.val.2 sub.lift))

private def targetName : Map (literal p) ((endpoint E.family.total false).pullback q.value) where
  apply point := ⟨(f.value.apply point.val.1, point.val.2),
    (lower_read point).trans (congrArg (fun arrow => arrow.value.apply point.val.1) square).symm⟩
  natural point sub := Subtype.ext (Prod.ext (f.value.natural point.val.1 sub) rfl)

private abbrev readTarget := (pack p).thenMap (targetName q square)
private abbrev Larger := (relativeLower q.value).pullback (readTarget q square)

/-- Change the entire target path of a mapping path while retaining
    its original lower source cube. -/
def map : Arrow (triples f) (triples p) :=
  ⟨(pack f).thenMap ((projectPath q square).thenMap (unpack p)), fun _ => rfl⟩

private theorem packed {d : Nat} (point : (triples f).family.total.At d) :
    (pack p).apply ((map q square).value.apply point) = (projectPath q square).apply ((pack f).apply point) :=
  pack_unpack _ _

/-- The target change retains the entire literal path, applying
    the original map in the raised cubical degree. -/
theorem map_packed_values {d : Nat} (point : (triples f).family.total.At d) :
    ((pack p).apply ((map q square).value.apply point)).val =
      (((pack f).apply point).val.1, q.value.apply ((pack f).apply point).val.2) :=
  congrArg Subtype.val (packed q square point)

private def into : Map (triples f).family.total (Larger q square) where
  apply point := by
    let old := (pack f).apply point
    have reads : (relativeLower q.value).apply old.val.2 = (targetName q square).apply ((projectPath q square).apply old) :=
      Subtype.ext (Prod.ext (lower_read old) rfl)
    exact ⟨((map q square).value.apply point, old.val.2),
      reads.trans (congrArg (targetName q square).apply (packed q square point)).symm⟩
  natural point sub := by
    apply Subtype.ext
    apply Prod.ext
    · exact (map q square).value.natural point sub
    · exact congrArg (fun member => member.val.2) ((pack f).natural point sub)

private theorem namePath_read {d : Nat} (point : (Larger q square).At d) :
    q.value.apply point.val.2 = ((pack p).apply point.val.1).val.2 :=
  congrArg (fun data => data.val.2) point.property

private def namePath {d : Nat} (point : (Larger q square).At d) : (literal f).At d :=
  ⟨(((pack p).apply point.val.1).val.1, point.val.2),
    Subtype.ext (Prod.ext (congrArg (fun data => data.val.1) point.property)
      ((q.over point.val.2).symm.trans
        ((congrArg Sigma.fst (namePath_read q square point)).trans (base_read ((pack p).apply point.val.1)))))⟩

private def back : Map (Larger q square) (triples f).family.total :=
  (⟨namePath q square, fun point sub => Subtype.ext (Prod.ext
    (congrArg (fun member => member.val.1) ((pack p).natural point.val.1 sub)) rfl)⟩ :
      Map (Larger q square) (literal f)).thenMap (unpack f)

private theorem back_forward {d : Nat} (point : (triples f).family.total.At d) :
    (back q square).apply ((into q square).apply point) = point := by
  have same : namePath q square ((into q square).apply point) = (pack f).apply point :=
    Subtype.ext (Prod.ext (congrArg (fun member => member.val.1) (packed q square point)) rfl)
  exact (congrArg (unpack f).apply same).trans (unpack_pack _ _)

private theorem forward_back {d : Nat} (point : (Larger q square).At d) :
    (map q square).value.apply ((back q square).apply point) = point.val.1 := by
  have reads : (projectPath q square).apply (namePath q square point) = (pack p).apply point.val.1 :=
    Subtype.ext (Prod.ext rfl (namePath_read q square point))
  exact (congrArg (fun member => (unpack p).apply ((projectPath q square).apply member))
    (pack_unpack f (namePath q square point))).trans
    ((congrArg (unpack p).apply reads).trans (unpack_pack _ _))

/-- A target Kan operation lifts the complete mapped trajectory with
    its prescribed lower value and original partial wall. -/
def mapUniform (kan : Kan Cofibrations.original q.value) :
    UniformFillers (over := (map q square).value) Cofibrations.original :=
  UniformFillers.retract (larger := (relativeLower q.value).pullbackProjection (readTarget q square))
    { intoDomain := into q square
      backDomain := back q square
      intoBase := Map.identityMap _
      backBase := Map.identityMap _
      intoSquare := fun _ => rfl
      backSquare := forward_back q square
      domainCancel := back_forward q square
      baseCancel := fun _ => rfl }
    ((relativeLowerUniform q.value kan).pullback (readTarget q square))

private theorem last_reads {d : Nat} {U V : Model A} (a : Arrow U V) (point : (triples a).family.total.At d) :
    V.family.total.restrict ((pack a).apply point).val.2 (CubeSub.close true) = (last a).value.apply point :=
  congrArg (fun map => map.value.apply point) (trajectory_last a)

theorem map_last : (map q square).thenFamily (last p) = (last f).thenFamily q :=
  FamilyMap.equal_of_value_eq fun point => (last_reads p _).symm.trans
    ((congrArg (fun member : (literal p).At _ => E.family.total.restrict member.val.2 (CubeSub.close true))
      (packed q square point)).trans
      ((q.value.natural ((pack f).apply point).val.2 (CubeSub.close true)).trans
        (congrArg q.value.apply (last_reads f point))))

private theorem graph_path {U V : Model A} (arrow : Arrow U V) {d : Nat} (point : U.family.total.At d) :
    ((pack arrow).apply ((graph arrow).value.apply point)).val.2 =
      V.family.total.restrict (arrow.value.apply point) CubeSub.weaken := by
  change ((SmallDisplayedPaths.Member.decode (family := V) (line := SignatureNativeUniverseMappingPaths.line arrow) _).encode).value = _
  exact congrArg PathLine.Member.value (SmallDisplayedPaths.Member.encode_decode _)

theorem map_graph : (graph f).thenFamily (map q square) = graph p := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  have same : (pack p).apply ((map q square).value.apply ((graph f).value.apply point)) =
      (pack p).apply ((graph p).value.apply point) := by
    refine (packed q square _).trans (Subtype.ext (Prod.ext ?_ ?_))
    · exact (congrArg (fun map => map.value.apply point) (graph_first f)).trans
        (congrArg (fun map => map.value.apply point) (graph_first p)).symm
    · exact (congrArg q.value.apply (graph_path f point)).trans
        (((q.value.natural (f.value.apply point) CubeSub.weaken).symm.trans
          (congrArg (fun map => E.family.total.restrict (map.value.apply point) CubeSub.weaken) square)).trans
            (graph_path p point).symm)
  exact (unpack_pack _ _).symm.trans ((congrArg (unpack p).apply same).trans (unpack_pack _ _))

end
end NatCubical.Glue.Sections.SignatureNativeTargetMappingPaths

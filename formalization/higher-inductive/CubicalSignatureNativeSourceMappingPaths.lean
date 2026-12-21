import CubicalSignatureNativeUniverseRoofs

namespace NatCubical.Glue.Sections.SignatureNativeSourceMappingPaths

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model Arrow)
open SignatureNativeUniverseMappingPaths (triples first last graph graph_first trajectory literal pack unpack pack_unpack unpack_pack)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open CubicalMaps (Iso)

universe u

noncomputable section

variable {A : Context.{u}} {X Y Z T : Model A}
  {f : Arrow X T} {g : Arrow Y T} {h : Arrow Z T}
  (move : Arrow X Y) (square : move.thenFamily g = f)

private theorem lower_read {d : Nat} (point : (literal f).At d) :
    T.family.total.restrict point.val.2 (CubeSub.close false) = f.value.apply point.val.1 :=
  congrArg (fun q => q.val.1) point.property

private theorem base_read {d : Nat} (point : (literal f).At d) :
    point.val.2.1 = A.restrict point.val.1.1 CubeSub.weaken :=
  congrArg (fun q => q.val.2) point.property

private def moveLiteral : Map (literal f) (literal g) where
  apply point := ⟨(move.value.apply point.val.1, point.val.2), Subtype.ext (Prod.ext
    ((lower_read point).trans (congrArg (fun arrow => arrow.value.apply point.val.1) square).symm)
    ((base_read point).trans (congrArg (A.restrict · CubeSub.weaken) (move.over point.val.1)).symm))⟩
  natural point sub := Subtype.ext (Prod.ext (move.value.natural point.val.1 sub) rfl)

/-- A source map over a fixed target changes only the source cube of
    the actual mapping path. -/
def map : Arrow (triples f) (triples g) :=
  ⟨(pack f).thenMap ((moveLiteral move square).thenMap (unpack g)),
    fun point => move.over ((first f).value.apply point)⟩

private theorem packed {d : Nat} (point : (triples f).family.total.At d) :
    (pack g).apply ((map move square).value.apply point) =
      (moveLiteral move square).apply ((pack f).apply point) := pack_unpack g _

theorem map_first : (map move square).thenFamily (first g) = (first f).thenFamily move :=
  FamilyMap.equal_of_value_eq fun _ => rfl

private theorem upper_read (arrow : Arrow X T) {d : Nat} (point : (triples arrow).family.total.At d) :
    T.family.total.restrict ((pack arrow).apply point).val.2 (CubeSub.close true) = (last arrow).value.apply point :=
  congrArg (fun endpoint => endpoint.value.apply point)
    (SignatureNativeUniverseMappingPaths.trajectory_last arrow)

theorem map_last : (map move square).thenFamily (last g) = last f :=
  FamilyMap.equal_of_value_eq fun point => (upper_read g _).symm.trans
    ((congrArg (fun member : (literal g).At _ => T.family.total.restrict member.val.2 (CubeSub.close true))
      (packed move square point)).trans (upper_read f point))

theorem map_id (same : ((SignatureNativeUniverseRoofs.category A).id X).thenFamily f = f) :
    map ((SignatureNativeUniverseRoofs.category A).id X) same = (SignatureNativeUniverseRoofs.category A).id (triples f) :=
  FamilyMap.equal_of_value_eq fun point => unpack_pack f point

theorem map_comp (next : Arrow Y Z) (nextSquare : next.thenFamily h = g)
    (outer : (move.thenFamily next).thenFamily h = f) :
    (map move square).thenFamily (map next nextSquare) = map (move.thenFamily next) outer :=
  FamilyMap.equal_of_value_eq fun point => congrArg
    (fun member => (unpack h).apply ((moveLiteral next nextSquare).apply member)) (packed move square point)

private theorem graph_path {source : Model A} (arrow : Arrow source T)
    {d : Nat} (point : source.family.total.At d) :
    ((pack arrow).apply ((graph arrow).value.apply point)).val.2 =
      T.family.total.restrict (arrow.value.apply point) CubeSub.weaken := by
  change ((SmallDisplayedPaths.Member.decode (family := T) (line := SignatureNativeUniverseMappingPaths.line arrow) _).encode).value = _
  exact congrArg PathLine.Member.value (SmallDisplayedPaths.Member.encode_decode _)

/-- Changing the source preserves the graph with its exact constant path. -/
theorem map_graph : (graph f).thenFamily (map move square) = move.thenFamily (graph g) := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  have same : (pack g).apply ((map move square).value.apply ((graph f).value.apply point)) =
      (pack g).apply ((graph g).value.apply (move.value.apply point)) := by
    refine (packed move square _).trans (Subtype.ext (Prod.ext ?_ ?_))
    · exact (congrArg move.value.apply (congrArg (fun arrow => arrow.value.apply point) (graph_first f))).trans
        (congrArg (fun arrow => arrow.value.apply (move.value.apply point)) (graph_first g)).symm
    · exact (graph_path f point).trans
        ((congrArg (fun arrow => T.family.total.restrict (arrow.value.apply point) CubeSub.weaken) square.symm).trans
          (graph_path g (move.value.apply point)).symm)
  exact (unpack_pack g _).symm.trans ((congrArg (unpack g).apply same).trans (unpack_pack g _))

private abbrev Larger := move.value.pullback (first g).value

private def into : Map (triples f).family.total (Larger move (g := g)) where
  apply point := ⟨((map move square).value.apply point, (first f).value.apply point), rfl⟩
  natural point sub := Subtype.ext (Prod.ext ((map move square).value.natural point sub) ((first f).value.natural point sub))

private def backLiteral {d : Nat} (point : (Larger move (g := g)).At d) : (literal f).At d :=
  let whole := (pack g).apply point.val.1
  ⟨(point.val.2, whole.val.2), Subtype.ext (Prod.ext
    ((lower_read whole).trans ((congrArg g.value.apply point.property.symm).trans
      (congrArg (fun arrow => arrow.value.apply point.val.2) square)))
    ((base_read whole).trans (congrArg (A.restrict · CubeSub.weaken)
      ((congrArg Sigma.fst point.property).symm.trans (move.over point.val.2)))))⟩

private def fromPullback : Map (Larger move (g := g)) (triples f).family.total :=
  (⟨backLiteral move square, fun point sub =>
    Subtype.ext (Prod.ext rfl (congrArg (fun member => member.val.2) ((pack g).natural point.val.1 sub)))⟩ :
      Map (Larger move (g := g)) (literal f)).thenMap (unpack f)

private theorem backLiteral_reads {d : Nat} (point : (Larger move (g := g)).At d) :
    (moveLiteral move square).apply (backLiteral move square point) = (pack g).apply point.val.1 :=
  Subtype.ext (Prod.ext point.property rfl)

/-- The source-change square at the first projection is an actual
    pullback, retaining all target path data. -/
def sourcePullback : Iso (triples f).family.total (Larger move (g := g)) where
  forward := into move square
  backward := fromPullback move square
  backward_forward point := by
    have same : backLiteral move square ((into move square).apply point) = (pack f).apply point :=
      Subtype.ext (Prod.ext rfl (congrArg (fun member => member.val.2) (packed move square point)))
    exact (congrArg (unpack f).apply same).trans (unpack_pack f point)
  forward_backward point := by
    apply Subtype.ext
    apply Prod.ext
    · exact (congrArg (fun member => (unpack g).apply ((moveLiteral move square).apply member))
        (pack_unpack f (backLiteral move square point))).trans
          ((congrArg (unpack g).apply (backLiteral_reads move square point)).trans (unpack_pack g point.val.1))
    · rfl

/-- Changing the source by an original mark remains originally marked.
    The uniform lifting operation is precisely the one on the pullback. -/
def mapUniform (uniform : UniformFillers (over := move.value) Cofibrations.original) :
    UniformFillers (over := (map move square).value) Cofibrations.original :=
  UniformFillers.retract (larger := move.value.pullbackProjection (first g).value)
    { intoDomain := (sourcePullback move square).forward
      backDomain := (sourcePullback move square).backward
      intoBase := Map.identityMap _
      backBase := Map.identityMap _
      intoSquare := fun _ => rfl
      backSquare := fun point => congrArg (fun member : (Larger move (g := g)).At _ => member.val.1) ((sourcePullback move square).forward_backward point)
      domainCancel := (sourcePullback move square).backward_forward
      baseCancel := fun _ => rfl }
    (uniform.pullback (first g).value)

end
end NatCubical.Glue.Sections.SignatureNativeSourceMappingPaths

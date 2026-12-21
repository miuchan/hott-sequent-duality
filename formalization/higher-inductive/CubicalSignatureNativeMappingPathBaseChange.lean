import CubicalSignatureNativeTargetMappingPaths

namespace NatCubical.Glue.Sections.SignatureNativeMappingPathBaseChange

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model Arrow)
open SignatureNativeUniverseMappingPaths
  (literal triples first last graph pack unpack pack_unpack unpack_pack trajectory_last)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u
noncomputable section

variable {A B D : Context.{u}} {X Y : Model A} {X' Y' : Model B} {X'' Y'' : Model D}
  {f : Arrow X Y} {g : Arrow X' Y'} {h : Arrow X'' Y''}

structure Square (f : Arrow X Y) (g : Arrow X' Y') (base : Map A B) where
  source : FamilyMap X.family.projection X'.family.projection base
  target : FamilyMap Y.family.projection Y'.family.projection base
  commutes : source.value.thenMap g.value = f.value.thenMap target.value

variable {base : Map A B} (move : Square f g base)

private theorem lower_read {d : Nat} (point : (literal f).At d) :
    Y.family.total.restrict point.val.2 (CubeSub.close false) = f.value.apply point.val.1 :=
  congrArg (fun value => value.val.1) point.property

private theorem base_read {d : Nat} (point : (literal f).At d) :
    point.val.2.1 = A.restrict point.val.1.1 CubeSub.weaken :=
  congrArg (fun value => value.val.2) point.property

/-- An actual arrow square acts on the full literal mapping path,
    including its base parameter and complete target trajectory. -/
def raw : Map (literal f) (literal g) where
  apply point := ⟨(move.source.value.apply point.val.1, move.target.value.apply point.val.2),
    Subtype.ext (Prod.ext
      ((move.target.value.natural point.val.2 (CubeSub.close false)).trans
        ((congrArg move.target.value.apply (lower_read point)).trans
          (congrArg (fun m => m.apply point.val.1) move.commutes).symm))
      ((move.target.over point.val.2).trans
        ((congrArg base.apply (base_read point)).trans
          (((base.natural point.val.1.1 CubeSub.weaken).symm).trans
            (congrArg (B.restrict · CubeSub.weaken) (move.source.over point.val.1).symm)))))⟩
  natural point sub := Subtype.ext (Prod.ext
    (move.source.value.natural point.val.1 sub) (move.target.value.natural point.val.2 sub.lift))

def mapped : FamilyMap (triples f).family.projection (triples g).family.projection base :=
  ⟨(pack f).thenMap ((raw move).thenMap (unpack g)), fun point =>
    move.source.over ((first f).value.apply point)⟩

theorem packed {d : Nat} (point : (triples f).family.total.At d) :
    (pack g).apply ((mapped move).value.apply point) = (raw move).apply ((pack f).apply point) :=
  pack_unpack g _

theorem first_reads :
    (mapped move).value.thenMap (first g).value = (first f).value.thenMap move.source.value :=
  Map.equal_of_apply_eq fun point => congrArg (fun value => value.val.1) (packed move point)

private theorem last_at {A : Context.{u}} {L R : Model A} (q : Arrow L R)
    {d : Nat} (point : (triples q).family.total.At d) :
    R.family.total.restrict ((pack q).apply point).val.2 (CubeSub.close true) = (last q).value.apply point :=
  congrArg (fun value => value.value.apply point) (trajectory_last q)

theorem last_reads :
    (mapped move).value.thenMap (last g).value = (last f).value.thenMap move.target.value :=
  Map.equal_of_apply_eq fun point => (last_at g _).symm.trans
    ((congrArg (fun value => Y'.family.total.restrict value.val.2 (CubeSub.close true)) (packed move point)).trans
      ((move.target.value.natural ((pack f).apply point).val.2 (CubeSub.close true)).trans
        (congrArg move.target.value.apply (last_at f point))))

private theorem graph_at {A : Context.{u}} {L R : Model A} (q : Arrow L R)
    {d : Nat} (point : L.family.total.At d) :
    ((pack q).apply ((graph q).value.apply point)).val.2 =
      R.family.total.restrict (q.value.apply point) CubeSub.weaken := by
  change ((SmallDisplayedPaths.Member.decode (family := R) (line := SignatureNativeUniverseMappingPaths.line q) _).encode).value = _
  exact congrArg PathLine.Member.value (SmallDisplayedPaths.Member.encode_decode _)

theorem graph_reads :
    (graph f).value.thenMap (mapped move).value = move.source.value.thenMap (graph g).value := by
  apply Map.equal_of_apply_eq
  intro d point
  have value : (pack g).apply ((mapped move).value.apply ((graph f).value.apply point)) =
      (pack g).apply ((graph g).value.apply (move.source.value.apply point)) := by
    refine (packed move _).trans (Subtype.ext (Prod.ext ?_ ?_))
    · exact (congrArg move.source.value.apply (congrArg (fun value => value.value.apply point)
        (SignatureNativeUniverseMappingPaths.graph_first f))).trans
        (congrArg (fun value => value.value.apply (move.source.value.apply point))
          (SignatureNativeUniverseMappingPaths.graph_first g)).symm
    · exact (congrArg move.target.value.apply (graph_at f point)).trans
        (((move.target.value.natural (f.value.apply point) CubeSub.weaken).symm.trans
          (congrArg (fun m => Y'.family.total.restrict (m.apply point) CubeSub.weaken) move.commutes.symm)).trans
          (graph_at g (move.source.value.apply point)).symm)
  exact (unpack_pack g _).symm.trans ((congrArg (unpack g).apply value).trans (unpack_pack g _))

def identity (f : Arrow X Y) : Square f f (Map.identityMap A) :=
  ⟨FamilyMap.identityFamily _, FamilyMap.identityFamily _, rfl⟩

theorem mapped_id : (mapped (identity f)).value = Map.identityMap (triples f).family.total :=
  Map.equal_of_apply_eq (unpack_pack f)

variable {nextBase : Map B D} (next : Square g h nextBase)

def thenSquare : Square f h (base.thenMap nextBase) where
  source := move.source.thenFamily next.source
  target := move.target.thenFamily next.target
  commutes := (congrArg move.source.value.thenMap next.commutes).trans
    (congrArg (fun m => m.thenMap next.target.value) move.commutes)

theorem mapped_comp :
    (mapped (thenSquare move next)).value = (mapped move).value.thenMap (mapped next).value :=
  Map.equal_of_apply_eq fun point =>
    (congrArg (fun m => (unpack h).apply ((raw next).apply m)) (packed move point)).symm

/-- Readback of a mapping path ignores the proof-valued base equations
    when the two actual maps on its coordinates are unchanged. -/
theorem mapped_values {anotherBase : Map A B} (other : Square f g anotherBase)
    (source : move.source.value = other.source.value) (target : move.target.value = other.target.value) :
    (mapped move).value = (mapped other).value := by
  apply Map.equal_of_apply_eq
  intro d x
  apply congrArg (unpack g).apply
    (show (raw move).apply ((pack f).apply x) = (raw other).apply ((pack f).apply x) from
      Subtype.ext (Prod.ext (congrArg (fun m => m.apply ((pack f).apply x).val.1) source)
        (congrArg (fun m => m.apply ((pack f).apply x).val.2) target)))

theorem mapped_identity {base : Map A A} (loop : Square f f base)
    (source : loop.source.value = Map.identityMap X.family.total)
    (target : loop.target.value = Map.identityMap Y.family.total) :
    (mapped loop).value = Map.identityMap (triples f).family.total :=
  (mapped_values loop (identity f) source target).trans mapped_id

theorem mapped_trans {otherBase : Map A D} (both : Square f h otherBase)
    (source : both.source.value = move.source.value.thenMap next.source.value)
    (target : both.target.value = move.target.value.thenMap next.target.value) :
    (mapped both).value = (mapped move).value.thenMap (mapped next).value :=
  (mapped_values both (thenSquare move next) source target).trans (mapped_comp move next)

end
end NatCubical.Glue.Sections.SignatureNativeMappingPathBaseChange

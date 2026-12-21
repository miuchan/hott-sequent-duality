import CubicalSignatureNativeDependentSorts
import CubicalSignatureAdaptiveCoverLifting
import CubicalSignatureBrownDenominatorComparison
import CubicalSignatureNativeCodeLineInitiality
import CubicalRussellCompositionIso

namespace NatCubical.Glue.Sections.SignatureNativeDependentSortDisplays

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeDependentSorts (Model Arrow)
open SignatureNativeUniverseMappingPaths (nativeGraph nativeFirst nativeLast nativeLastKan)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators (UniformFillers)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

variable {B : Context.{u}}

/-- A fibre of the actual relative projection, at the specified index cube.
    The projection's base equation makes the total payload small. -/
abbrev Fibre (X : Model B) {d : Nat} (a : X.index.family.total.At d) :=
  {x : X.total.family.fibre a.1 // X.projection.value.apply ⟨a.1, x⟩ = a}

private theorem fibre_heq (X : Model B) {d : Nat} {a a' : X.index.family.total.At d} (idx : a = a')
    {v : Fibre X a} {v' : Fibre X a'} (values : HEq v.val v'.val) : HEq v v' := by
  cases idx
  exact heq_of_eq (Subtype.ext (eq_of_heq values))

/-- The chosen small displayed family on the actual total index presheaf. -/
def displayed (X : Model B) : Displayed.{u+1,u} X.index.family.total where
  fibre := Fibre X
  restrict {_ _ a} v sub := ⟨X.total.family.restrict v.val sub,
    (X.projection.value.natural ⟨a.1, v.val⟩ sub).symm.trans
      (congrArg (fun point => X.index.family.total.restrict point sub) v.property)⟩
  identity {_ a} v :=
    fibre_heq X (X.index.family.total.identity a) (X.total.family.identity v.val)
  compose {_ _ _ a} v first next :=
    fibre_heq X (X.index.family.total.compose a first next) (X.total.family.compose v.val first next)
  congruent {_ _ a} v _ _ same :=
    fibre_heq X (X.index.family.total.congruent a same) (X.total.family.congruent v.val same)

/-- Forget the separately written index, retaining the actual external base and
    original total payload. -/
def unpack (X : Model B) : Map (displayed X).total X.total.family.total :=
  ⟨fun point => ⟨point.1.1, point.2.val⟩, fun _ _ => rfl⟩

theorem unpack_projection (X : Model B) :
    (unpack X).thenMap X.projection.value = (displayed X).projection :=
  Map.equal_of_apply_eq fun point => point.2.property

private theorem cast_heq {U V : Type u} (same : U = V) (value : U) :
    HEq (cast same value) value := by
  cases same
  rfl

private def packedMember (X : Model B) {d : Nat} (point : X.total.family.total.At d) :
    X.total.family.fibre (X.projection.value.apply point).1 :=
  cast (congrArg X.total.family.fibre (X.projection.over point).symm) point.2

private theorem packedMember_total (X : Model B) {d : Nat} (point : X.total.family.total.At d) :
    (⟨(X.projection.value.apply point).1, packedMember X point⟩ : X.total.family.total.At d) = point :=
  Sigma.ext (X.projection.over point) (cast_heq _ _)

private def packedPoint (X : Model B) {d : Nat} (point : X.total.family.total.At d) :
    (displayed X).total.At d :=
  ⟨X.projection.value.apply point, ⟨packedMember X point,
    congrArg (fun value : X.total.family.total.At d => X.projection.value.apply value)
      (packedMember_total X point)⟩⟩

private theorem joint_ext (X : Model B) {d : Nat} {first next : (displayed X).total.At d}
    (index : first.1 = next.1) (underlying : (unpack X).apply first = (unpack X).apply next) :
    first = next :=
  Sigma.ext index (fibre_heq X index (Sigma.ext_iff.mp underlying).2)

/-- Reinsert the actual index, transporting the payload along the map's named
    external-base equation. -/
def pack (X : Model B) : Map X.total.family.total (displayed X).total where
  apply := packedPoint X
  natural point sub := by
    apply joint_ext X (X.projection.value.natural point sub)
    exact (((unpack X).natural (packedPoint X point) sub).symm.trans
      (congrArg (fun value => X.total.family.total.restrict value sub) (packedMember_total X point))).trans
        (packedMember_total X _).symm

theorem pack_projection (X : Model B) :
    (pack X).thenMap (displayed X).projection = X.projection.value :=
  Map.equal_of_apply_eq fun _ => rfl

theorem unpack_pack (X : Model B) {d : Nat} (point : X.total.family.total.At d) :
    (unpack X).apply ((pack X).apply point) = point :=
  packedMember_total X point

theorem pack_unpack (X : Model B) {d : Nat} (point : (displayed X).total.At d) :
    (pack X).apply ((unpack X).apply point) = point :=
  joint_ext X point.2.property (unpack_pack X ((unpack X).apply point))

def iso (X : Model B) : Iso (displayed X).total X.total.family.total :=
  ⟨unpack X, pack X, pack_unpack X, unpack_pack X⟩

/-- Transport the actual relative composition along the exact packing maps. -/
def fibrant (X : Model B) : Fibrant.{u+1,u} X.index.family.total where
  family := displayed X
  kan := (iso X).readKan (displayed X).projection X.kan

theorem pack_preserves (X : Model B) :
    ((iso X).backwardFamily (displayed X).projection).Preserves X.kan (fibrant X).kan :=
  (iso X).read_preserves (displayed X).projection X.kan

theorem unpack_preserves (X : Model B) :
    ((iso X).forwardFamily (displayed X).projection).Preserves (fibrant X).kan X.kan := by
  rw [← (iso X).move_read (displayed X).projection X.kan]
  exact (iso X).move_preserves (displayed X).projection _

def classify (X : Model B) : Map X.index.family.total russellUniverse.{u} :=
  (fibrant X).classify

theorem decode_classify (X : Model B) : Russell.decodeFibrant (classify X) = fibrant X :=
  Russell.decodeFibrant_classify _

section Display

variable (index : SignatureNativeUniverseRoofs.Model B)
  (display : Fibrant.{u+1,u} index.family.total)

/-- Reassociation between the original iterated total and the total of the
    small dependent sum. -/
def sigmaIso : Iso display.family.total (index.sigma display).family.total where
  forward := ⟨fun value => ⟨value.1.1, ⟨value.1.2, value.2⟩⟩, fun _ _ => rfl⟩
  backward := (index.family.sigmaNested display.family).value
  backward_forward _ := rfl
  forward_backward _ := rfl

/-- A small relative display over the actual index determines a native
    two-sort model by the original dependent sum Kan operation. -/
def ofDisplay : Model B where
  index := index
  total := index.sigma display
  projection := ⟨(sigmaIso index display).over display.family.projection, fun _ => rfl⟩
  kan := (sigmaIso index display).moveKan display.family.projection display.kan

theorem ofDisplay_projection :
    (sigmaIso index display).forward.thenMap (ofDisplay index display).projection.value =
      display.family.projection :=
  Map.equal_of_apply_eq fun _ => rfl

def ofDecoded (code : Map index.family.total russellUniverse.{u}) : Model B :=
  ofDisplay index (Russell.decodeFibrant code)

/-- The reconstructed display is isomorphic over the same actual index and
    transports the selected Kan operation in both directions. -/
def displayRoundtrip : FibrantIso display (fibrant (ofDisplay index display)) where
  forward := ((sigmaIso index display).forwardFamily display.family.projection).thenFamily
    ((iso (ofDisplay index display)).backwardFamily (displayed (ofDisplay index display)).projection)
  backward := ((iso (ofDisplay index display)).forwardFamily (displayed (ofDisplay index display)).projection).thenFamily
    ((sigmaIso index display).backwardFamily display.family.projection)
  backward_forward member :=
    (congrArg (sigmaIso index display).backward.apply
      (unpack_pack (ofDisplay index display) ((sigmaIso index display).forward.apply member))).trans
      ((sigmaIso index display).backward_forward member)
  forward_backward member :=
    (congrArg (pack (ofDisplay index display)).apply
      ((sigmaIso index display).forward_backward ((unpack (ofDisplay index display)).apply member))).trans
      (pack_unpack (ofDisplay index display) member)
  forward_preserves := FamilyMap.Preserves.thenFamily
    ((sigmaIso index display).move_preserves display.family.projection display.kan)
    (pack_preserves (ofDisplay index display))
  backward_preserves := FamilyMap.Preserves.thenFamily (unpack_preserves (ofDisplay index display)) (by
    rw [← (sigmaIso index display).read_move display.family.projection display.kan]
    exact (sigmaIso index display).read_preserves display.family.projection _)

end Display

section Roundtrip

variable (X : Model B)

theorem ofDecoded_classify : ofDecoded X.index (classify X) = ofDisplay X.index (fibrant X) :=
  congrArg (ofDisplay X.index) (decode_classify X)

/-- Read back the original native model, preserving the literal index and the
    relative projection. -/
def toOriginal : Arrow (ofDisplay X.index (fibrant X)) X where
  index := FamilyMap.identityFamily X.index.family.projection
  total := ⟨(sigmaIso X.index (fibrant X)).backward.thenMap (unpack X), fun _ => rfl⟩
  commutes := FamilyMap.equal_of_value_eq fun value =>
    ((sigmaIso X.index (fibrant X)).backward.apply value).2.property.symm

/-- The inverse map reinstalls the actual index from the native projection. -/
def fromOriginal : Arrow X (ofDisplay X.index (fibrant X)) where
  index := FamilyMap.identityFamily X.index.family.projection
  total := ⟨(pack X).thenMap (sigmaIso X.index (fibrant X)).forward, X.projection.over⟩
  commutes := FamilyMap.equal_of_value_eq fun _ => rfl

theorem to_from :
    (toOriginal X).thenMap (fromOriginal X) = Arrow.id (ofDisplay X.index (fibrant X)) := by
  refine Arrow.ext (FamilyMap.equal_of_value_eq fun _ => rfl) ?_
  apply FamilyMap.equal_of_value_eq
  intro d point
  exact (congrArg (sigmaIso X.index (fibrant X)).forward.apply
    (pack_unpack X ((sigmaIso X.index (fibrant X)).backward.apply point))).trans
      ((sigmaIso X.index (fibrant X)).forward_backward point)

theorem from_to : (fromOriginal X).thenMap (toOriginal X) = Arrow.id X := by
  refine Arrow.ext (FamilyMap.equal_of_value_eq fun _ => rfl) ?_
  apply FamilyMap.equal_of_value_eq
  intro d point
  exact (congrArg (unpack X).apply
    ((sigmaIso X.index (fibrant X)).backward_forward ((pack X).apply point))).trans
      (unpack_pack X point)

end Roundtrip

section ConstantSorts

variable (index : SignatureNativeUniverseRoofs.Model B) {X : Model B}

/-- The terminal relative sort over the given index is its identity family. -/
def identitySort : Model B :=
  ⟨index, index, FamilyMap.identityFamily index.family.projection,
    (UniformFillers.identity index.family.total Cofibrations.original).kan⟩

def toIdentity (change : SignatureNativeUniverseRoofs.Arrow X.index index) : Arrow X (identitySort index) :=
  ⟨change, X.projection.thenFamily change, FamilyMap.equal_of_value_eq fun _ => rfl⟩

theorem toIdentity_unique (move : Arrow X (identitySort index)) : move = toIdentity index move.index :=
  Arrow.ext rfl (FamilyMap.equal_of_value_eq fun point => (move.commutes_at point).symm)

/-- The empty relative sort has a small empty fibre at each actual index cube. -/
def emptySort : Model B :=
  ofDisplay index (SignatureNativeCodeLineInitiality.emptyFamily index.family.total)

def fromEmpty (change : SignatureNativeUniverseRoofs.Arrow index X.index) : Arrow (emptySort index) X where
  index := change
  total := ⟨⟨fun point => point.2.2.elim, fun point _ => point.2.2.elim⟩, fun point => point.2.2.elim⟩
  commutes := FamilyMap.equal_of_value_eq fun point => point.2.2.elim

theorem fromEmpty_unique (move : Arrow (emptySort index) X) : move = fromEmpty index move.index :=
  Arrow.ext rfl (FamilyMap.equal_of_value_eq fun point => point.2.2.elim)

end ConstantSorts

section MappingPath

variable {source target : SignatureNativeUniverseRoofs.Model B}
  (f : SignatureNativeUniverseRoofs.Arrow source target)

/-- The small chosen native mapping-path factor is a relative sort over its
    actual target, with its original right-leg composition. -/
def mappingPathSort : Model B :=
  ⟨target, (SignatureNativeUniverseMappingPaths.model f).family, nativeLast f, nativeLastKan f⟩

def mappingPathCode : Map target.family.total russellUniverse.{u} :=
  classify (mappingPathSort f)

theorem mappingPathCode_decodes :
    Russell.decodeFibrant (mappingPathCode f) = fibrant (mappingPathSort f) :=
  decode_classify _

theorem mappingPath_graph_projection :
    (nativeGraph f).thenFamily (mappingPathSort f).projection = f :=
  SignatureNativeUniverseMappingPaths.nativeGraph_last f

theorem mappingPath_graph_retraction :
    (nativeGraph f).thenFamily (nativeFirst f) = FamilyMap.identityFamily source.family.projection :=
  SignatureNativeUniverseMappingPaths.nativeGraph_first f

end MappingPath

end
end NatCubical.Glue.Sections.SignatureNativeDependentSortDisplays

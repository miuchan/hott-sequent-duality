import CubicalSignatureNativeTorusJTransport

namespace NatCubical.Glue.Sections.SignatureNativeTorusRawTransport

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeTorusCompositeSource (PrefixRead)
open SignatureNativeTorusCheckedFillers (data loop)
open SignatureNativeCheckedTorusProofNames (RawSectionAt)
open SignatureNativeCheckedTorusFreeModel (RawMaps wedgeCube wedgeCube_first wedgeCube_second circleCube
  circleCube_vertex circleCube_clock)
open SignatureNativeTorusJTransport (OriginalReads loopName)
open SignatureNativeRawTorusProduct (Torus Wedge Circle wedge vertex torusVertex firstAxis secondAxis
  clock firstLoop secondLoop)
open SignatureNativeGuardedCellCorners (onePoint precompose)
open SignatureNativePointedChoiceFilling (Cube)
open SignatureNativePathInputRule (Clock)
open SignatureNativeTorusSquareCubeChart (nameBlock readBlock readBlock_nameBlock)

universe u

noncomputable section

private def axis (side : Bool) : Map Circle.{u} Wedge.{u} :=
  if side then secondAxis else firstAxis

private def generator (side : Bool) : Map Clock.{u} Torus.{u} :=
  if side then secondLoop else firstLoop

section Read

variable {host : Host.{u}} {scope : Scope.{u}} (reader : PrefixRead host scope)

private theorem raw_wedge {d : Nat} (point : (RawMaps reader).At d) :
    (precompose wedge (data reader).total).apply point.val.2 = wedgeCube reader point.val.1 :=
  congrArg Prod.fst point.property

private theorem raw_circle {d : Nat} (side : Bool) (point : (RawMaps reader).At d) :
    (precompose (axis side) (data reader).total).apply ((precompose wedge (data reader).total).apply point.val.2) =
      circleCube reader side point.val.1 :=
  (congrArg (precompose (axis side) (data reader).total).apply (raw_wedge reader point)).trans (by
    cases side
    · exact wedgeCube_first reader point.val.1
    · exact wedgeCube_second reader point.val.1)

private theorem raw_loop_cube {d : Nat} (side : Bool) (point : (RawMaps reader).At d) :
    (precompose (generator side) (data reader).total).apply point.val.2 =
      nameBlock (data reader).total (n := 1) (d := d) ((loop reader side).line point.val.1) := by
  cases side
  · exact (congrArg (precompose clock (data reader).total).apply (raw_circle reader false point)).trans
      (circleCube_clock reader false point.val.1)
  · exact (congrArg (precompose clock (data reader).total).apply (raw_circle reader true point)).trans
      (circleCube_clock reader true point.val.1)

def readRawLoop {d : Nat} (side : Bool) (cube : Cube Torus.{u} (data reader).total d) :=
  readBlock (data reader).total (n := 1) (d := d) ((precompose (generator side) (data reader).total).apply cube)

theorem raw_loop {d : Nat} (side : Bool) (point : (RawMaps reader).At d) :
    readRawLoop reader side point.val.2 = (loop reader side).line point.val.1 :=
  (congrArg (readBlock (data reader).total (n := 1) (d := d)) (raw_loop_cube reader side point)).trans
    (readBlock_nameBlock (data reader).total _)

def readRawPoint {d : Nat} (cube : Cube Torus.{u} (data reader).total d) :=
  ((precompose torusVertex (data reader).total).apply cube).apply (PUnit.unit, genericCube d)

theorem raw_point {d : Nat} (point : (RawMaps reader).At d) :
    readRawPoint reader point.val.2 = (data reader).point.apply point.val.1 := by
  have current := (congrArg (precompose vertex (data reader).total).apply (raw_circle reader false point)).trans
    (circleCube_vertex reader false point.val.1)
  exact (congrArg (fun cube : Cube onePoint.{u+1} (data reader).total d =>
    cube.apply (PUnit.unit, genericCube d)) current).trans
      (nameMap_generic ((data reader).point.apply point.val.1))

end Read

variable {oldHost newHost : Host.{u}} {oldScope newScope : Scope.{u}}
  (old : PrefixRead oldHost oldScope) (new : PrefixRead newHost newScope)
  {S : Context.{u}} (fromSite : Map S oldScope.total) (toSite : Map S newScope.total)
  {base : Map oldScope.total newScope.total}
  (family : FamilyMap (data old).over (data new).over base)
  (oldSection : RawSectionAt old fromSite) (newSection : RawSectionAt new toSite)

/-- The ordinary arrow preserves the literal raw torus map at the
    actual pair of evaluated sites, before any chosen composition. -/
structure RawAgreement : Prop where
  index : fromSite.thenMap base = toSite
  preserves : ∀ {d : Nat} (point : S.At d),
    ((oldSection.value.apply point).val.2.thenMap family.value) = (newSection.value.apply point).val.2

/-- In a strict raw torus triangle the original point and both whole
    loops satisfy the exact premises of J-result transport. -/
theorem originalReads (agrees : RawAgreement old new fromSite toSite family oldSection newSection) :
    OriginalReads old new fromSite toSite family where
  index := agrees.index
  point := Map.equal_of_apply_eq fun point =>
    have oldPoint := (raw_point old (oldSection.value.apply point)).trans
      (congrArg (data old).point.apply (oldSection.over point))
    have newPoint := (raw_point new (newSection.value.apply point)).trans
      (congrArg (data new).point.apply (newSection.over point))
    (congrArg family.value.apply oldPoint).symm.trans
      ((congrArg (readRawPoint new) (agrees.preserves point)).trans newPoint)
  loops side := Map.equal_of_apply_eq fun point =>
    have oldLoop := (raw_loop old side (oldSection.value.apply point)).trans
      (congrArg (loop old side).line (oldSection.over point))
    have newLoop := (raw_loop new side (newSection.value.apply point)).trans
      (congrArg (loop new side).line (newSection.over point))
    (congrArg family.value.apply oldLoop).symm.trans
      ((congrArg (readRawLoop new side) (agrees.preserves point)).trans newLoop)


/-- The strict raw torus triangle composes on the original seed,
    loops, and entire square. -/
theorem RawAgreement.thenMap
    (first : RawAgreement old new fromSite toSite family oldSection newSection)
    {finalHost : Host.{u}} {finalScope : Scope.{u}} {last : PrefixRead finalHost finalScope}
    {finalSite : Map S finalScope.total} {finalSection : RawSectionAt last finalSite}
    {forward : Map newScope.total finalScope.total}
    {g : FamilyMap (data new).over (data last).over forward}
    (second : RawAgreement new last toSite finalSite g newSection finalSection) :
    RawAgreement old last fromSite finalSite (family.thenFamily g) oldSection finalSection where
  index := (congrArg (fun name => name.thenMap forward) first.index).trans second.index
  preserves point := (congrArg (fun name => name.thenMap g.value) (first.preserves point)).trans
    (second.preserves point)

end
end NatCubical.Glue.Sections.SignatureNativeTorusRawTransport

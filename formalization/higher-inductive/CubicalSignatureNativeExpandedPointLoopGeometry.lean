import CubicalSignatureNativeExpandedPointLoopRead

namespace NatCubical.Glue.Sections.SignatureNativeExpandedPointLoopGeometry

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeEmptySeedContinuationExample (head)
open SignatureNativeExpandedAttachmentDownstream (Reflexive)
open SignatureNativeExpandedAttachmentSite (memberSite)
open SignatureNativeExpandedAttachmentLoop (RawLoop toLoop)
open SignatureNativeExpandedPointDisplay (code out back natural out_back)
open SignatureNativeExpandedPointModel (Pointed point pointRule preserves_iff)
open SignatureNativeExpandedPointLoopWrite (native circle geometric support)
open SignatureNativeExpandedPointLoopRead (read readAt readName read_point)
open SignatureNativeSmallAttachmentModels (Arrow Marked)
open SignatureNativePrefixLoopAttachment (mapAlong mapAlong_point vertex)
open SignatureNativeGuardedCellCorners (onePoint)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u
noncomputable section

set_option maxHeartbeats 850000

private theorem cast_triangle {A C L R X Y : Context.{u}}
    (first : Map A L) (last : Map C R) (new : Map L R) (old : Map X Y)
    (source : Map L X) (target : Map R Y) (back : Map Y R) (change : Map A C)
    (natural : new.thenMap target = source.thenMap old) (cancels : target.thenMap back = Map.identityMap R) :
    (first.thenMap new = change.thenMap last) ↔
      ((first.thenMap source).thenMap old = change.thenMap (last.thenMap target)) := by
  constructor
  · intro compared
    exact (congrArg first.thenMap natural).symm.trans (congrArg (fun map => map.thenMap target) compared)
  · intro compared
    have exported := (congrArg first.thenMap natural).trans compared
    exact (congrArg (first.thenMap new).thenMap cancels).symm.trans
      ((congrArg (fun map => map.thenMap back) exported).trans (congrArg (change.thenMap last).thenMap cancels))

private theorem read_triangle {A C LX LY X Y : Context.{u}} (source : Map A LX) (target : Map C LY)
    (edge : Map LX LY) (move : Map X Y) (change : Map A C)
    (first : Map LX X) (last : Map LY Y) (firstPoint : Map A X) (lastPoint : Map C Y)
    (reads : first.thenMap move = edge.thenMap last)
    (sourceReads : source.thenMap first = firstPoint) (targetReads : target.thenMap last = lastPoint)
    (edges : source.thenMap edge = change.thenMap target) :
    firstPoint.thenMap move = change.thenMap lastPoint :=
  (congrArg (fun name => name.thenMap move) sourceReads).symm.trans
    ((congrArg source.thenMap reads).trans
      ((congrArg (fun name => name.thenMap last) edges).trans (congrArg change.thenMap targetReads)))

variable {B : Context.{u}} (P : Prefix B) (host : Host.{u}) (reflexive : Reflexive host)

private abbrev checked := head P host
private abbrev Names (X : Pointed P host) := RawLoop (checked P host) reflexive X

private theorem parameter_change {X Z : Pointed P host} (f : Arrow X Z) :
    (mapAlong ((memberSite (checked P host)).input.change f)).value = ((circle P).map f.old).value :=
  rfl

set_option maxHeartbeats 2200000 in
private theorem folds_iff {X Z : Pointed P host} (f : Arrow X Z)
    (first : Names P host reflexive X) (last : Names P host reflexive Z) :
    (first.val.name.value.thenMap ((code P host).endpoint.change f).value =
      ((circle P).map f.old).value.thenMap last.val.name.value) ↔
    ((readName P host reflexive X first).value.thenMap f.value =
      ((circle P).map f.old).value.thenMap (readName P host reflexive Z last).value) :=
  @cast_triangle ((circle P).total X.old) ((circle P).total Z.old)
    ((code P host).endpoint.family X).family.total ((code P host).endpoint.family Z).family.total
    X.total Z.total first.val.name.value last.val.name.value
    ((code P host).endpoint.change f).value f.value (out P host X) (out P host Z) (back P host Z)
    ((circle P).map f.old).value (natural P host f) (out_back P host Z)

private abbrev named (Y : (native P host reflexive).models.Obj) :=
  toLoop (checked P host) reflexive (support P host) Y

variable {Y Z : (native P host reflexive).models.Obj}

set_option maxHeartbeats 1600000 in
private theorem circle_triangle (f : Arrow Y.old Z.old) :
    (Y.value.thenMap ((SignatureNativeExpandedAttachmentIdentity.identity (checked P host) reflexive).endpoint.change f).value =
      ((memberSite (checked P host)).input.change f).thenMap Z.value) ↔
    ((read P host reflexive Y).name.value.thenMap f.value =
      ((circle P).map f.old).value.thenMap (read P host reflexive Z).name.value) := by
  have change := parameter_change P host f
  have preserving := SignatureNativeExpandedAttachmentLoop.preserves_iff (checked P host) reflexive (support P host) (Y := Y) (Z := Z) f
  have physical := folds_iff P host reflexive (X := Y.old) (Z := Z.old) f (named P host reflexive Y) (named P host reflexive Z)
  have exact := congrArg (fun map => map.thenMap (named P host reflexive Z).val.name.value) change
  let source := (named P host reflexive Y).val.name.value.thenMap ((code P host).endpoint.change f).value
  exact preserving.trans ((Iff.of_eq (congrArg (fun target => source = target) exact)).trans physical)

/-- Read a native proof-preserving arrow as a refinement of its raw circle. -/
def readArrow (f : (native P host reflexive).models.Hom Y Z) :
    Arrow (read P host reflexive Y) (read P host reflexive Z) :=
  ⟨f.old.display, (circle_triangle P host reflexive (Y := Y) (Z := Z) f.old).1 f.preserves⟩

private theorem point_triangle (f : Arrow (read P host reflexive Y) (read P host reflexive Z)) :
    ((point P host Y.old).value).thenMap f.value =
      ((pointRule P host).input.change f.old).thenMap (point P host Z.old).value :=
  read_triangle (vertex onePoint.{u+1}) (vertex onePoint.{u+1}) ((circle P).map f.old).value
    f.value ((pointRule P host).input.change f.old)
    (read P host reflexive Y).name.value (read P host reflexive Z).name.value
    (point P host Y.old).value (point P host Z.old).value f.reads
    (read_point P host reflexive Y) (read_point P host reflexive Z)
    (mapAlong_point ((pointRule P host).input.change f.old))

private def pointedArrow (f : Arrow (read P host reflexive Y) (read P host reflexive Z)) : Arrow Y.old Z.old :=
  ⟨f.display, (preserves_iff P host f.display).2 (point_triangle P host reflexive f)⟩

/-- Both the prior chosen point and the compact proof are preserved
    by the uniquely reconstructed checked arrow. -/
def writeArrow (f : Arrow (read P host reflexive Y) (read P host reflexive Z)) :
    (native P host reflexive).models.Hom Y Z :=
  ⟨pointedArrow P host reflexive f, (circle_triangle P host reflexive (Y := Y) (Z := Z) (pointedArrow P host reflexive f)).2 f.reads⟩

theorem read_writeArrow (f : Arrow (read P host reflexive Y) (read P host reflexive Z)) :
    readArrow P host reflexive (writeArrow P host reflexive f) = f := Arrow.ext rfl rfl

theorem write_readArrow (f : (native P host reflexive).models.Hom Y Z) :
    writeArrow P host reflexive (readArrow P host reflexive f) = f :=
  SignatureNativePrefixGuardedEndpoints.Arrow.ext (Arrow.ext rfl rfl)

theorem read_marks (f : (native P host reflexive).models.Hom Y Z) :
    Marked (circle P) (readArrow P host reflexive f) ↔ (native P host reflexive).Marked f := Iff.rfl

end
end NatCubical.Glue.Sections.SignatureNativeExpandedPointLoopGeometry

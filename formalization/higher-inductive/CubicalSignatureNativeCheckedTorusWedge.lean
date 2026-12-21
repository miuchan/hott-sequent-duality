import CubicalSignatureNativeCheckedLoopAttachmentModels
import CubicalSignatureNativeCheckedTorusLoops
import CubicalSignatureNativeWedgeAttachmentMaps

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusWedge

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusLoops (display familyArrow firstLoop secondLoop firstLoop_point secondLoop_point point_natural
  firstLoop_natural secondLoop_natural)
open SignatureNativeSmallAttachmentModels (Attachment Model Arrow Marked category)
open SignatureNativePrefixRelativeMapSpaces (Product snd tensor)
open SignatureNativeRawTorusProduct (Wedge)
open SignatureNativeWedgeAttachmentMaps (wedgeName wedge_natural readLoop read_wedgeName)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization
  (Functor)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}} (site : Site P.paths scope)

/-- The literal wedge retains the evaluated arity while the earlier
    arrow changes its parameter and leaves both geometric axes fixed. -/
def attached : Attachment site.input where
  total X := Product Wedge.{u} (site.input.space X)
  project X := snd Wedge.{u} (site.input.space X)
  map f := ⟨tensor (Map.identityMap Wedge.{u}) (site.input.change f), fun _ => rfl⟩
  map_id X := Map.equal_of_apply_eq fun point =>
    Prod.ext rfl (congrArg (fun map => map.apply point.2) (site.input.change_id X))
  map_comp f g := Map.equal_of_apply_eq fun point =>
    Prod.ext rfl (congrArg (fun map => map.apply point.2) (site.input.change_comp f g))

variable (host : Host.{u}) (converts : Reflexive host)

private theorem samePoint (X : (installed site host converts).models.Obj) :
    (firstLoop site host converts X).point = (secondLoop site host converts X).point :=
  (firstLoop_point site host converts X).trans (secondLoop_point site host converts X).symm

/-- The checked four-declaration model reads as a strict geometric
    wedge with the same chosen display. -/
def read (X : (installed site host converts).models.Obj) : Model (attached site) where
  display := display site host converts X
  name := wedgeName (firstLoop site host converts X) (secondLoop site host converts X) (samePoint site host converts X)

theorem read_loop (X : (installed site host converts).models.Obj) (side : Bool) :
    readLoop (read site host converts X).name side =
      if side then secondLoop site host converts X else firstLoop site host converts X :=
  read_wedgeName (firstLoop site host converts X) (secondLoop site host converts X) (samePoint site host converts X) side

def readArrow {X Y : (installed site host converts).models.Obj}
    (f : (installed site host converts).models.Hom X Y) : Arrow (read site host converts X) (read site host converts Y) where
  display := familyArrow site host converts f
  reads := wedge_natural (site.input.change (familyArrow site host converts f).old) (familyArrow site host converts f).value.value
    (firstLoop site host converts X) (secondLoop site host converts X) (samePoint site host converts X)
    (firstLoop site host converts Y) (secondLoop site host converts Y) (samePoint site host converts Y)
    ((congrArg (fun map => map.thenMap (familyArrow site host converts f).value.value) (firstLoop_point site host converts X)).trans
      ((point_natural site host converts f).trans
        (congrArg (site.input.change (familyArrow site host converts f).old).thenMap (firstLoop_point site host converts Y)).symm))
    (firstLoop_natural site host converts f) (secondLoop_natural site host converts f)

def readFunctor : Functor (installed site host converts).models (category (attached site)) where
  obj := read site host converts
  map := readArrow site host converts
  map_id _ := Arrow.ext rfl rfl
  map_comp _ _ := Arrow.ext rfl rfl

theorem mark_agrees {X Y : (installed site host converts).models.Obj} (f : (installed site host converts).models.Hom X Y) :
    Marked (attached site) (readArrow site host converts f) ↔ (installed site host converts).Marked f := Iff.rfl

section Inverse

open SignatureNativeCheckedPointedDisplays (point)
open SignatureNativeCheckedLoopDisplays (fromDisplay read_from reads_point fromArrow arrows_ext)
open SignatureNativeCheckedTorusLoops (ofSecondLoop read_ofSecondLoop ofSecondLoop_read ofSecondLoop_congr ofSecondLoopArrow secondPath secondLoop_path)
open SignatureNativeCheckedTorusPrefix (admitted)
open SignatureNativeWedgeAttachmentMaps (readLoop_point readLoop_name_natural readLoop_path_natural)
open SignatureNativePrefixLoopAttachment (Loop mapAlong)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths (applyPaths)

private abbrev earlier (X : Model (attached site)) :=
  fromDisplay site host (admitted site host converts) X.display (readLoop X.name false).name

private theorem earlierLoop (X : Model (attached site)) :
    Loop.read (SignatureNativeCheckedLoopDisplays.readAttachment site host (admitted site host converts)
      (earlier site host converts X)) = readLoop X.name false :=
  (congrArg Loop.read (read_from site host (admitted site host converts) X.display (readLoop X.name false).name)).trans
    (Loop.read_name (readLoop X.name false))

private theorem sharedVertex (X : Model (attached site)) :
    (readLoop X.name true).point = point site host (earlier site host converts X).old :=
  (readLoop_point X.name true false).trans ((congrArg Loop.point (earlierLoop site host converts X)).symm.trans
    (reads_point site host (admitted site host converts) (earlier site host converts X)))

/-- Install both loops of the literal wedge in the exact original
    third and fourth slots of the checked telescope. -/
def write (X : Model (attached site)) : (installed site host converts).models.Obj :=
  ofSecondLoop site host converts (earlier site host converts X) (readLoop X.name true) (sharedVertex site host converts X)

private theorem model_ext {X Y : Model (attached site)} (sameDisplay : X.display = Y.display)
    (sameName : HEq X.name Y.name) : X = Y := by
  cases X
  cases Y
  cases sameDisplay
  cases sameName
  rfl

private theorem wedgeName_congr {A E : Context.{u}} {projection : Map E A} {first next first' next' : Loop projection}
    (firstEq : first = first') (nextEq : next = next') (agrees : first.point = next.point)
    (agrees' : first'.point = next'.point) :
    wedgeName first next agrees = wedgeName first' next' agrees' := by
  cases firstEq
  cases nextEq
  rfl

private theorem write_first (X : Model (attached site)) :
    firstLoop site host converts (write site host converts X) = readLoop X.name false :=
  earlierLoop site host converts X

private theorem write_second (X : Model (attached site)) :
    secondLoop site host converts (write site host converts X) = readLoop X.name true :=
  read_ofSecondLoop site host converts (earlier site host converts X) (readLoop X.name true) (sharedVertex site host converts X)

theorem read_write (X : Model (attached site)) : read site host converts (write site host converts X) = X := by
  apply model_ext site (X := read site host converts (write site host converts X)) (Y := X) rfl
  apply heq_of_eq
  exact (wedgeName_congr (write_first site host converts X) (write_second site host converts X)
    (samePoint site host converts (write site host converts X)) (readLoop_point X.name false true)).trans
      (SignatureNativeWedgeAttachmentMaps.wedgeName_read X.name)

private theorem earlier_read (X : (installed site host converts).models.Obj) :
    earlier site host converts (read site host converts X) = X.old := by
  let admitted' := admitted site host converts
  let field := SignatureNativeCheckedLoopDisplays.readAttachment site host admitted' X.old
  have first := congrArg (fun loop => fromDisplay site host admitted' (display site host converts X) loop.name)
    (read_loop site host converts X false)
  exact first.trans ((congrArg (fromDisplay site host admitted' (display site host converts X)) (Loop.name_read field)).trans
    (SignatureNativeCheckedLoopAttachmentModels.write_read site host admitted' X.old))

theorem write_read (X : (installed site host converts).models.Obj) : write site host converts (read site host converts X) = X :=
  (ofSecondLoop_congr site host converts (earlier_read site host converts X)
    (heq_of_eq (read_loop site host converts X true)) (sharedVertex site host converts (read site host converts X))
    (secondLoop_point site host converts X)).trans (ofSecondLoop_read site host converts X)


private def earlierArrow {X Y : Model (attached site)} (f : Arrow X Y) :
    SignatureNativePrefixGuardedEndpoints.Arrow (earlier site host converts X) (earlier site host converts Y) :=
  let parameter := site.input.change f.display.old
  let move := f.display.value.value
  let admitted' := admitted site host converts
  fromArrow site host admitted' f.display (by
    have before := read_from site host admitted' X.display (readLoop X.name false).name
    have after := read_from site host admitted' Y.display (readLoop Y.name false).name
    exact (congrArg (fun name => name.value.thenMap move) before).trans
      ((readLoop_name_natural parameter move X.name Y.name false f.reads).trans
        (congrArg (fun name => (mapAlong parameter).value.thenMap name.value) after.symm)))

/-- A strict geometric wedge arrow gives an actual strict checked
    arrow preserving every earlier field and both whole loops. -/
def writeArrow {X Y : Model (attached site)} (f : Arrow X Y) :
    (installed site host converts).models.Hom (write site host converts X) (write site host converts Y) :=
  let prior := earlierArrow site host converts f
  let parameter := site.input.change f.display.old
  let move := f.display.value.value
  ofSecondLoopArrow site host converts prior (by
    have first := (secondLoop_path site host converts (write site host converts X)).symm.trans
      (congrArg (fun loop => loop.pathMap) (write_second site host converts X))
    have next := (secondLoop_path site host converts (write site host converts Y)).symm.trans
      (congrArg (fun loop => loop.pathMap) (write_second site host converts Y))
    exact (congrArg (fun path => path.thenMap (applyPaths move)) first).trans
      ((readLoop_path_natural parameter move X.name Y.name true f.reads).trans
        (congrArg parameter.thenMap next.symm)))

def writeFunctor : Functor (category (attached site)) (installed site host converts).models where
  obj := write site host converts
  map := writeArrow site host converts
  map_id _ := SignatureNativePrefixGuardedEndpoints.Arrow.ext (arrows_ext site host (admitted site host converts) rfl)
  map_comp _ _ := SignatureNativePrefixGuardedEndpoints.Arrow.ext (arrows_ext site host (admitted site host converts) rfl)

theorem write_mark_agrees {X Y : Model (attached site)} (f : Arrow X Y) :
    (installed site host converts).Marked (writeArrow site host converts f) ↔ Marked (attached site) f := Iff.rfl

private theorem wedgeArrow_heq {X Y first next : Model (attached site)} (source : X = first) (target : Y = next)
    {f : Arrow X Y} {g : Arrow first next} (display : HEq f.display g.display) : HEq f g := by
  cases source
  cases target
  have same := eq_of_heq display
  cases f
  cases g
  cases same
  rfl

theorem read_write_map {X Y : Model (attached site)} (f : Arrow X Y) :
    HEq (readArrow site host converts (writeArrow site host converts f)) f :=
  wedgeArrow_heq site (read_write site host converts X) (read_write site host converts Y) HEq.rfl

private theorem checkedArrow_heq {X Y first next : (installed site host converts).models.Obj}
    (source : X = first) (target : Y = next)
    {f : (installed site host converts).models.Hom X Y}
    {g : (installed site host converts).models.Hom first next}
    (display : HEq f.old.old.old g.old.old.old) : HEq f g := by
  cases source
  cases target
  exact heq_of_eq (SignatureNativePrefixGuardedEndpoints.Arrow.ext
    (arrows_ext site host (admitted site host converts) (eq_of_heq display)))

theorem write_read_map {X Y : (installed site host converts).models.Obj} (f : (installed site host converts).models.Hom X Y) :
    HEq (writeArrow site host converts (readArrow site host converts f)) f :=
  checkedArrow_heq site host converts (write_read site host converts X) (write_read site host converts Y) HEq.rfl

private theorem functor_eq {C : SortCategory} {D : SortCategory} {first next : Functor C D}
    (objects : first.obj = next.obj)
    (arrows : ∀ {X Y : C.Obj} (f : C.Hom X Y), HEq (first.map f) (next.map f)) : first = next := by
  apply Functor.ext objects
  cases first
  cases next
  cases objects
  apply heq_of_eq
  funext _ _ f
  exact eq_of_heq (arrows f)

theorem read_then_write : (readFunctor site host converts).comp (writeFunctor site host converts) =
    Nerve.identity (installed site host converts).models :=
  functor_eq (funext (write_read site host converts)) (write_read_map site host converts)

theorem write_then_read : (writeFunctor site host converts).comp (readFunctor site host converts) =
    Nerve.identity (category (attached site)) :=
  functor_eq (funext (read_write site host converts)) (read_write_map site host converts)

end Inverse

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusWedge

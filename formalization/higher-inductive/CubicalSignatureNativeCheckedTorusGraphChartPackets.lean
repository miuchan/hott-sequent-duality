import CubicalSignatureNativeCheckedTorusGraphCharts

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusGraphChartPackets

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusLoops (display familyArrow)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open PrincipalMatching (SortCategory)

universe u v w x y
noncomputable section

/-- An earlier arrow and the literal geometric display arrow it reads
    at its two endpoints. The carrier comparisons are retained. -/
structure Reading (old : SortCategory.{u,v}) (actual : Type w)
    (physicalHom : actual → actual → Type x) (model : old.Obj → actual)
    (display : ∀ {X Y : old.Obj}, old.Hom X Y → physicalHom (model X) (model Y)) where
  origin : old.Obj
  target : old.Obj
  literalSource : actual
  literalTarget : actual
  origin_reads : model origin = literalSource
  target_reads : model target = literalTarget
  earlier : old.Hom origin target
  physical : physicalHom literalSource literalTarget
  reads : HEq (display earlier) physical

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option allowUnsafeReducibility true in
attribute [local reducible] SignatureNativeCheckedTorusRecordedArrows.models SignatureNativeSmallAttachmentModels.category
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

private abbrev Old := (installed site host converts).models
private abbrev Physical := SignatureNativePrefixUniverseModels.Model site.input
private abbrev Move (a b : Physical site) := SignatureNativePrefixUniverseModels.Arrow a b
private abbrev readModel := @display K P scope site host converts
private abbrev readMove {X Y : (Old site host converts).Obj} (f : (Old site host converts).Hom X Y) :=
  @familyArrow K P scope site host converts X Y f

abbrev Packet := Reading (Old site host converts) (Physical site) (Move site) (readModel site host converts) (fun {X Y} f => @readMove K P scope site host converts X Y f)

/-- Pin the native category and displayed-arrow family before
    elaborating the concrete source and target readings. -/
def build (origin target : (Old site host converts).Obj)
    (literalSource literalTarget : Physical site)
    (origin_reads : readModel site host converts origin = literalSource)
    (target_reads : readModel site host converts target = literalTarget)
    (earlier : (Old site host converts).Hom origin target)
    (physical : Move site literalSource literalTarget)
    (reads : HEq (@readMove K P scope site host converts origin target earlier) physical) :
    Packet site host converts :=
  @Reading.mk (Old site host converts) (Physical site) (Move site) (readModel site host converts)
    (fun {X Y} f => @readMove K P scope site host converts X Y f)
    origin target literalSource literalTarget origin_reads target_reads earlier physical reads

variable (r : Packet site host converts)

abbrev indices :=
  @SignatureNativeCheckedTorusGraphCharts.indices K P scope site host converts
    r.origin r.literalSource r.origin_reads r.target r.literalTarget r.target_reads r.earlier r.physical r.reads

abbrev commutes :=
  @SignatureNativeCheckedTorusGraphCharts.commutes K P scope site host converts
    r.origin r.literalSource r.origin_reads r.target r.literalTarget r.target_reads r.earlier r.physical r.reads

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusGraphChartPackets

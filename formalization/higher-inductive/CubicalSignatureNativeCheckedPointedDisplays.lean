import CubicalSignatureNativeCheckedLoopArrows

namespace NatCubical.Glue.Sections.SignatureNativeCheckedPointedDisplays

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCheckedPointedUniverse (freshTree)
open SignatureNativePrefixCodeMeaningSubstitution (freshUniverse_endpoint)
open SignatureNativePrefixCodeLineEndpointPaths (readSame)
open SignatureNativeCheckedLoopArrows (read_projects read_change read_injective)
open SignatureNativePrefixUniverseModels (Model Arrow)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}} (site : Site P.paths scope) (host : Host.{u})

abbrev Pointed := (SignatureNativeCheckedPointedUniverse.installed site host).models.Obj
abbrev Underlying := Model site.input

abbrev endpoint := (freshTree site host).evaluate.endpoint

theorem chosenFamily (X : Underlying site) : (endpoint site host).family X = X.family :=
  congrArg (fun entry => entry.family X) (freshUniverse_endpoint host site)

theorem out_change {X Y : Underlying site} (f : Arrow X Y) :
    ((endpoint site host).change f).value.thenMap (readSame (chosenFamily site host Y).symm) =
      (readSame (chosenFamily site host X).symm).thenMap f.value.value :=
  read_change (P := (SignatureNativeCheckedPointedUniverse.universePrefix site).paths) f
    (freshUniverse_endpoint host site).symm

theorem retag_comp {A : Context.{u}} {F G H : Fibrant.{u+1,u} A} (first : F = G) (next : G = H) :
    (readSame next).thenMap (readSame first) = readSame (first.trans next) := by
  cases first
  cases next
  rfl

/-- Read the actual new point in the original chosen universe display. -/
def point (X : Pointed site host) : Map (site.input.space X.old.old) X.old.family.family.total :=
  X.value.thenMap (readSame (chosenFamily site host X.old).symm)

theorem point_over (X : Pointed site host) :
    (point site host X).thenMap X.old.family.family.projection = Map.identityMap _ :=
  (congrArg X.value.thenMap (read_projects (chosenFamily site host X.old).symm)).trans X.over

/-- Every section of an actual chosen fibrant universe gives a model of
    the original checked point declaration. -/
def fromPoint (X : Underlying site) (selected : Map (site.input.space X.old) X.family.family.total)
    (over : selected.thenMap X.family.family.projection = Map.identityMap _) : Pointed site host where
  old := X
  value := selected.thenMap (readSame (chosenFamily site host X))
  over := (congrArg selected.thenMap (read_projects (chosenFamily site host X))).trans over
  onBoundary := Map.equal_of_apply_eq fun point => (Extent.empty_elim point.property).elim

theorem fromPoint_reads (X : Underlying site) (selected : Map (site.input.space X.old) X.family.family.total)
    (over : selected.thenMap X.family.family.projection = Map.identityMap _) :
    point site host (fromPoint site host X selected over) = selected :=
  congrArg selected.thenMap (retag_comp (chosenFamily site host X).symm (chosenFamily site host X))

variable {X Y : Pointed site host} (f : Arrow X.old Y.old)

/-- Preservation of the checked point is detected by its original
    section in the chosen universe. -/
theorem arrow_iff :
    (X.value.thenMap ((endpoint site host).change f).value = (site.input.change f.old).thenMap Y.value) ↔
      ((point site host X).thenMap f.value.value = (site.input.change f.old).thenMap (point site host Y)) := by
  have same := out_change site host f
  constructor
  · intro preserved
    exact (congrArg X.value.thenMap same).symm.trans
      (congrArg (fun name => name.thenMap (readSame (chosenFamily site host Y.old).symm)) preserved)
  · intro preserved
    apply Map.equal_of_apply_eq
    intro d parameter
    apply read_injective (chosenFamily site host Y.old).symm
    exact congrArg (fun map => map.apply parameter) ((congrArg X.value.thenMap same).trans preserved)

/-- Realize an original family arrow as a map of the checked pointed
    models, using its ordinary section equation. -/
def ofArrow (preserved : (point site host X).thenMap f.value.value =
    (site.input.change f.old).thenMap (point site host Y)) :
    (SignatureNativeCheckedPointedUniverse.installed site host).models.Hom X Y :=
  ⟨f, (arrow_iff site host f).2 preserved⟩

theorem readArrow (f : (SignatureNativeCheckedPointedUniverse.installed site host).models.Hom X Y) :
    (point site host X).thenMap f.old.value.value =
      (site.input.change f.old.old).thenMap (point site host Y) :=
  (arrow_iff site host f.old).1 f.preserves

end
end NatCubical.Glue.Sections.SignatureNativeCheckedPointedDisplays

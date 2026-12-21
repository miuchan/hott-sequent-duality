import CubicalSignatureNativeCheckedTorusRecordedGlobal
import CubicalSignatureNativeCheckedTorusPathMatching

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusGraphCharts

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusLoops (display familyArrow)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusFifthModels (actualChart checkedReader chosen_family)
open SignatureNativeCheckedTorusFifthCoherentTransport (family_exact nativeBoundary)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeTorusCheckedFillers (data ambient)
open SignatureNativePrefixCodeLineEndpointPaths (readSame)
open SignatureNativeCheckedLoopArrows (read_projects)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

private def along {A B : Context.{u}} (same : A = B) : Map A B := by
  cases same
  exact Map.identityMap A

private def relabel {A : Context.{u}} {F G : Fibrant.{u+1,u} A} (same : F = G) :
    FamilyMap F.family.projection G.family.projection (Map.identityMap _) :=
  ⟨readSame same.symm, fun p => congrArg (fun m => m.apply p) (read_projects same.symm)⟩

private theorem relabel_preserves {A : Context.{u}} {F G : Fibrant.{u+1,u} A} (same : F = G) :
    (relabel same).Preserves F.kan G.kan := by
  cases same
  exact FamilyMap.identity_preserves F.kan

private theorem relabel_injective {A : Context.{u}} {F G : Fibrant.{u+1,u} A} (same : F = G) (d : Nat) :
    Function.Injective (@(relabel same).value.apply d) := by
  cases same
  exact fun _ _ h => h

private theorem relabel_square {A B : Context.{u}}
    {F F' : Fibrant.{u+1,u} A} {G G' : Fibrant.{u+1,u} B}
    (first : F = F') (next : G = G') (move : Map F'.family.total G'.family.total) :
    (relabel first).value.thenMap move =
      (((readSame first.symm).thenMap move).thenMap (readSame next)).thenMap (relabel next).value := by
  cases next
  rfl

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

private abbrev Old := (installed site host converts).models
private abbrev D := @diagram K P scope site host converts
private abbrev Disp := SignatureNativePrefixUniverseModels.Model site.input

variable (origin : (Old site host converts).Obj)
  {actual : Disp site} (reads : display site host converts origin = actual)

abbrev boundary := (D site host converts).object origin
private abbrev evaluated := (boundary site host converts origin).scope.total
private abbrev familyEq :=
  family_exact (nativeBoundary site host converts origin) (checkedReader site host converts)
    (actualChart site host converts origin) (chosen_family site host converts origin)

def base : Map (evaluated site host converts origin) (site.input.space actual.old) :=
  along (congrArg (fun m : Disp site => site.input.space m.old) reads)

theorem base_surjective (d : Nat) : Function.Surjective (@(base site host converts origin reads).apply d) := by
  cases reads
  exact fun p => ⟨p, rfl⟩

theorem base_injective (d : Nat) : Function.Injective (@(base site host converts origin reads).apply d) := by
  cases reads
  exact fun _ _ h => h

def chart :
    FamilyMap (boundary site host converts origin).projection actual.projection (base site host converts origin reads) := by
  cases reads
  exact relabel (familyEq site host converts origin)

theorem preserves :
    (chart site host converts origin reads).Preserves (ambient (boundary site host converts origin).reader) actual.family.kan := by
  cases reads
  exact relabel_preserves (familyEq site host converts origin)

theorem injective (d : Nat) : Function.Injective (@(chart site host converts origin reads).value.apply d) := by
  cases reads
  exact relabel_injective (familyEq site host converts origin) d

private def equalityChart {A B : Context.{u}} (same : A = B) : Iso A B := by
  cases same
  exact ⟨Map.identityMap _, Map.identityMap _, fun _ => rfl, fun _ => rfl⟩

private def reidentifyFamily {A : Context.{u}} {F G : Fibrant.{u+1,u} A} (same : F = G) :
    Iso F.family.total G.family.total where
  forward := (relabel same).value
  backward := readSame same
  backward_forward _ := by cases same; rfl
  forward_backward _ := by cases same; rfl

/-- The original geometric arity is the recovered checker arity
    under its literal display identification. -/
def baseIso : Iso (evaluated site host converts origin) (site.input.space actual.old) := by
  cases reads
  exact equalityChart rfl

theorem baseIso_forward : (baseIso site host converts origin reads).forward =
    base site host converts origin reads := by
  cases reads
  rfl

/-- The full lexical-to-geometric chart before any truncation. -/
def chartIso : Iso (boundary site host converts origin).E actual.total := by
  cases reads
  exact reidentifyFamily (familyEq site host converts origin)

theorem chartIso_forward : (chartIso site host converts origin reads).forward =
    (chart site host converts origin reads).value := by
  cases reads
  rfl

variable {origin} {next : (Old site host converts).Obj}
  {target : Disp site} (after : display site host converts next = target)
  (native : (Old site host converts).Hom origin next) (physical : SignatureNativePrefixUniverseModels.Arrow actual target)
  (same : HEq (familyArrow site host converts native) physical)

include same in
theorem indices :
    (base site host converts origin reads).thenMap (site.input.change physical.old) =
      ((D site host converts).base native).thenMap (base site host converts next after) := by
  cases reads
  cases after
  cases eq_of_heq same
  rfl

private abbrev physicalMap (arrow : (Old site host converts).Hom origin next) :=
  (familyArrow site host converts arrow).value.value

private abbrev lexicalMap (arrow : (Old site host converts).Hom origin next) :=
  ((D site host converts).family arrow).value

private theorem lexical_eq (arrow : (Old site host converts).Hom origin next) :
    lexicalMap site host converts arrow =
      (((relabel (familyEq site host converts origin)).value).thenMap (physicalMap site host converts arrow)).thenMap
        (readSame (familyEq site host converts next)) :=
  rfl

private theorem exact_commutes (arrow : (Old site host converts).Hom origin next) :
    (relabel (familyEq site host converts origin)).value.thenMap (physicalMap site host converts arrow) =
      (lexicalMap site host converts arrow).thenMap (relabel (familyEq site host converts next)).value :=
  (relabel_square (familyEq site host converts origin) (familyEq site host converts next)
    (physicalMap site host converts arrow)).trans
      (congrArg (fun move => move.thenMap (relabel (familyEq site host converts next)).value)
        (lexical_eq site host converts arrow).symm)

private theorem commutesMaps {A B C D : Context.{u}}
    (readFrom : Map A B) (readTo : Map C D)
    (first next : Map B D) (lexical : Map A C)
    (value : first = next) (square : readFrom.thenMap first = lexical.thenMap readTo) :
    readFrom.thenMap next = lexical.thenMap readTo :=
  (congrArg readFrom.thenMap value).symm.trans square

include same in
theorem commutes :
    (chart site host converts origin reads).value.thenMap physical.value.value =
      ((D site host converts).family native).value.thenMap (chart site host converts next after).value := by
  cases reads
  cases after
  have values : (physicalMap site host converts native) = physical.value.value :=
    congrArg (fun arrow : SignatureNativePrefixUniverseModels.Arrow (display site host converts origin)
      (display site host converts next) => arrow.value.value) (eq_of_heq same)
  exact commutesMaps (relabel (familyEq site host converts origin)).value
    (relabel (familyEq site host converts next)).value (physicalMap site host converts native)
    physical.value.value (lexicalMap site host converts native) values (exact_commutes site host converts native)

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusGraphCharts

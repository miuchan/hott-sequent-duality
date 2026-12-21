import CubicalSignatureNativeCheckedTorusRecordedGlobal
import CubicalSignatureNativeTorusAnchoredSelection
import CubicalSignatureNativeCheckedTorusHornReplacement

namespace NatCubical.Glue.Sections.SignatureNativeCheckedTorusGraphOriginalFills

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthModels (actualChart checkedReader chosen_family)
open SignatureNativeCheckedTorusFifthCoherentTransport (family_exact nativeBoundary)
open SignatureNativeCheckedTorusFifthStrict.Native (diagram)
open SignatureNativeCheckedTorusRecordedGlobal (global)
open SignatureNativeCheckedTorusRecordedArrows (RecordedModel RecordedArrow)
open SignatureNativeCheckedTorusRecordedGuard (horns seedIn)
open SignatureNativeCheckedTorusHornReplacement (atQ)
open SignatureNativeTorusCheckedFillers (data ambient)
open SignatureNativeTorusHornReads (ambientBox ambientAllowed)
open SignatureNativeTorusAnchoredSelection (original_fill)
open SignatureNativeTorusHornAttachment (FilledWedge)
open SignatureNativePrefixRelativeMapSpaces (tensor)
open SignatureNativePrefixCodeLineEndpointPaths (readSame)
open SignatureNativeCheckedLoopArrows (read_projects)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u

noncomputable section

private def retag {A : Context.{u}} {F G : Fibrant.{u+1,u} A} (same : F = G) :
    FamilyMap F.family.projection G.family.projection (Map.identityMap _) :=
  ⟨readSame same.symm, fun p => congrArg (fun m => m.apply p) (read_projects same.symm)⟩

private theorem retag_preserves {A : Context.{u}} {F G : Fibrant.{u+1,u} A} (same : F = G) :
    (retag same).Preserves F.kan G.kan := by
  cases same
  exact FamilyMap.identity_preserves F.kan

private theorem retag_commutes {A B : Context.{u}}
    {F F' : Fibrant.{u+1,u} A} {G G' : Fibrant.{u+1,u} B}
    (first : F = F') (next : G = G') (move : Map F'.family.total G'.family.total) :
    (retag first).value.thenMap move =
      (((readSame first.symm).thenMap move).thenMap (readSame next)).thenMap (retag next).value := by
  cases next
  rfl

variable {K : Context.{u}} {P : Prefix K} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private abbrev D := @diagram K P scope site host converts
private abbrev view := @global K P scope site host converts

variable (X : RecordedModel (D site host converts))

abbrev localEnd := (D site host converts).object X.old
private abbrev endReader := (localEnd site host converts X).reader
private abbrev displayEq :=
  family_exact (nativeBoundary site host converts X.old) (checkedReader site host converts)
    (actualChart site host converts X.old) (chosen_family site host converts X.old)

def chart : FamilyMap (localEnd site host converts X).projection ((view site host converts).obj X).project
    (Map.identityMap _) :=
  retag (displayEq site host converts X)

theorem chart_preserves :
    (chart site host converts X).Preserves (ambient (endReader site host converts X)) ((view site host converts).obj X).family.kan :=
  retag_preserves (displayEq site host converts X)

variable {X} {Y : RecordedModel (D site host converts)} (f : RecordedArrow (D site host converts) X Y)

abbrev physical := (view site host converts).map f
private abbrev lexical := (D site host converts).family f.old

private theorem chart_commutes :
    (chart site host converts X).value.thenMap (physical site host converts f).value =
      (lexical site host converts f).value.thenMap (chart site host converts Y).value :=
  retag_commutes (displayEq site host converts X) (displayEq site host converts Y) (physical site host converts f).value

private theorem selected_reads :
    (horns (localEnd site host converts X)).thenMap (lexical site host converts f).value =
      (tensor (Map.identityMap FilledWedge.{u}) ((D site host converts).base f.old)).thenMap
        (horns (localEnd site host converts Y)) :=
  (congrArg (fun name => name.thenMap (lexical site host converts f).value) X.geometry.selected_seed.symm).trans
    ((congrArg (atQ (localEnd site host converts X) seedIn).thenMap f.agrees).trans
      (congrArg (tensor (Map.identityMap FilledWedge.{u}) ((D site host converts).base f.old)).thenMap Y.geometry.selected_seed))

private abbrev sourceType := ((view site host converts).obj X).family
private abbrev targetType := ((view site host converts).obj Y).family
private abbrev geo := (physical site host converts f).display.value

def request (order : Bool) {d : Nat} (p : (localEnd site host converts X).scope.total.At d) :
    Box (sourceType site host converts (X := X)).family.projection ((d+1)+1) :=
  (chart site host converts X).mapBox (ambientBox (endReader site host converts X) order p)

theorem allowed (order : Bool) {d : Nat} (p : (localEnd site host converts X).scope.total.At d) :
    Cofibrations.original.allows (request site host converts (X := X) order p).extent :=
  ambientAllowed (endReader site host converts X) order p

private theorem base_square :
    (Map.identityMap _).thenMap (site.input.change (physical site host converts f).old) =
      ((D site host converts).base f.old).thenMap (Map.identityMap _) :=
  rfl

private def certified {E F A B : Context.{u}} {e : Map E A} {g : Map F B} {b : Map A B}
    (move : FamilyMap e g b) (source : Kan Cofibrations.original e) (target : Kan Cofibrations.original g)
    {d : Nat} (box : Box e d) (perm : Cofibrations.original.allows box.extent) : Prop :=
  move.value.apply (source.cchmFilling.fill box perm) = target.cchmFilling.fill (move.mapBox box) perm

/-- The original whole J requests really have matching selected
    fillers for the native geometric image of any strict recorded
    arrow. Only those requests are compared. -/
theorem known (order : Bool) {d : Nat} (p : (localEnd site host converts X).scope.total.At d) :
    certified (geo site host converts f) (sourceType site host converts (X := X)).kan
      (targetType site host converts (Y := Y)).kan
      (request site host converts (X := X) order p) (allowed site host converts (X := X) order p) := by
  exact original_fill (endReader site host converts X) (endReader site host converts Y)
    (geo site host converts f) (sourceType site host converts (X := X)).kan
    (targetType site host converts (Y := Y)).kan (lexical site host converts f)
    (chart site host converts X) (chart site host converts Y) (base_square site host converts f)
    (chart_commutes site host converts f) (chart_preserves site host converts X) (chart_preserves site host converts Y)
    (selected_reads site host converts f) order p

end
end NatCubical.Glue.Sections.SignatureNativeCheckedTorusGraphOriginalFills
